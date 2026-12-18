(** * The matcher's states and views

    A model of the library's incremental matcher, [matchIncrementalWith]
    in [Data.HoleyExp.HExpInternal], enough to say which expressions its
    results carry: the schema view ([incSchema]) and the prefix view
    ([incPrefix]). The library's matcher is a set of local functions
    ([node], [holes], [lit], [scan]) passing continuations; here, the
    arguments of [node] and [holes] become a state, their clauses
    become steps between states, and the views a result can carry at a
    state become a relation.

    The model leaves out what only chooses a step or stops the match:
    - [lit] and [scan] decide how much input is read, and the folds
      decide what filling a hole gets. Here the text read so far, the
      fold's reading and the filling are any values, so a claim proved
      for every value holds whatever the folds do.
    - The test for an ambiguous hole ([delimiter]) and every failure of
      [lit] and [scan] only stop the match, at a view that the model
      already has. So the model's steps are a superset of the library's.

    Type parameters: [Text] is the type of the text between holes, and
    [Filling] the type of the fillings. *)

From Stdlib Require Import NArith List Bool String.
From HoleyExp Require NatMap NatSet.
From HoleyExp Require Import HExp.
Import ListNotations.

(** ** The match state *)

(** Where the match is in the schema: at a node, before or inside its
    leading text ([node]); inside the hole run of a node ([holes]); or
    past the whole schema. *)
Inductive SchemaPosition (Text : Type) : Type :=
(** At the node [rest], the rest of the schema. *)
| AtNode (rest : IHExp Text)
(** In the hole run [holeRun] of the node with prefix [nodePrefix]:
    [doneHoles] are matched (latest first), [laterHoles] are still to
    match, and [rest] follows the node. *)
| InRun (nodePrefix : Text) (holeRun : NonEmpty HoleIndex)
    (doneHoles laterHoles : list HoleIndex) (rest : IHExp Text)
(** Past the whole schema. *)
| Finished.
Arguments AtNode {Text}.
Arguments InRun {Text}.
Arguments Finished {Text}.

(** A state of the match: the nodes matched so far, oldest first; the
    props of the holes reached so far; the schema props with the
    fillings read so far; and the position. *)
Record MatchState (Text Filling : Type) := MkMatchState {
  stateMatchedNodes : list (Text * NonEmpty HoleIndex);
  statePrefixProps : HoleProps Filling;
  stateSchemaProps : HoleProps Filling;
  statePosition : SchemaPosition Text
}.
Arguments MkMatchState {Text Filling}.
Arguments stateMatchedNodes {Text Filling}.
Arguments statePrefixProps {Text Filling}.
Arguments stateSchemaProps {Text Filling}.
Arguments statePosition {Text Filling}.

Section Matcher.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}.

(** The structure [last] placed after the matched nodes. The library's
    [context] is a function; here it is the list of the nodes that the
    function composes, oldest first. *)
Fixpoint inContext (matchedNodes : list (Text * NonEmpty HoleIndex))
    (last : IHExp Text) : IHExp Text :=
  match matchedNodes with
  | [] => last
  | (nodePrefix, holeRun) :: laterNodes =>
      ICompose nodePrefix holeRun (inContext laterNodes last)
  end.

(** Adding a node at the end of the list is the library's
    [context . ICompose nodePrefix holeRun]. *)
Lemma inContext_snoc (matchedNodes : list (Text * NonEmpty HoleIndex))
    (nodePrefix : Text) (holeRun : NonEmpty HoleIndex) (last : IHExp Text) :
  inContext (matchedNodes ++ [(nodePrefix, holeRun)]) last
  = inContext matchedNodes (ICompose nodePrefix holeRun last).
Proof.
  induction matchedNodes as [| [matchedPrefix matchedRun] laterNodes
                               laterSnoc];
    simpl; [reflexivity | rewrite laterSnoc; reflexivity].
Qed.

(** The props reached, [prefixProps], gaining the hole [hole] filled with
    [filling]. *)
Definition reachedFilled (hole : HoleIndex) (prefixProps : HoleProps Filling)
    (filling : Filling) : HoleProps Filling :=
  MkHProps (emptyHolesHP prefixProps)
    (NatMap.insert hole filling (filledHolesHP prefixProps))
    (pluggedHolesHP prefixProps).

(** The props reached, [prefixProps], gaining the hole [hole] plugged with
    [filling]. *)
Definition reachedPlugged (hole : HoleIndex) (prefixProps : HoleProps Filling)
    (filling : Filling) : HoleProps Filling :=
  MkHProps (emptyHolesHP prefixProps) (filledHolesHP prefixProps)
    (NatMap.insert hole filling (pluggedHolesHP prefixProps)).

(** The props reached and the schema props, with the hole [hole] filled
    with [filling]. *)
Definition filledWith (hole : HoleIndex)
    (prefixProps schemaProps : HoleProps Filling) (filling : Filling)
  : HoleProps Filling * HoleProps Filling :=
  (reachedFilled hole prefixProps filling,
   emptyHole2Filled schemaProps hole filling).

(** The props reached and the schema props, with the hole [hole]
    empty. *)
Definition stillEmpty (hole : HoleIndex)
    (prefixProps schemaProps : HoleProps Filling)
  : HoleProps Filling * HoleProps Filling :=
  (MkHProps (NatSet.insert hole (emptyHolesHP prefixProps))
     (filledHolesHP prefixProps) (pluggedHolesHP prefixProps),
   schemaProps).

(** The props the match goes on with past the hole [hole], as
    [caseHole] decides in the library's [holes]: the props reached gain
    the hole, with the kind and filling it has in the schema props, and
    an empty hole is filled with [chosen], the filling its fold reads,
    in both. [None] for an undefined hole, where the match fails. *)
Definition nextProps (hole : HoleIndex)
    (prefixProps schemaProps : HoleProps Filling) (chosen : Filling)
  : option (HoleProps Filling * HoleProps Filling) :=
  caseHole hole schemaProps None
    (Some (filledWith hole prefixProps schemaProps chosen))
    (fun filling => Some (reachedFilled hole prefixProps filling, schemaProps))
    (fun filling =>
       Some (reachedPlugged hole prefixProps filling, schemaProps)).

(** One step of the match, as a clause of the library's [node] or
    [holes] passes on to the next. *)
Inductive MatcherStep : MatchState Text Filling -> MatchState Text Filling
    -> Prop :=
(** [node] at a chunk: its text is matched, and so is the schema. *)
| S_nodeChunk (matchedNodes : list (Text * NonEmpty HoleIndex))
    (prefixProps schemaProps : HoleProps Filling) (chunkText : Text) :
    MatcherStep
      (MkMatchState matchedNodes prefixProps schemaProps
         (AtNode (IChunk chunkText)))
      (MkMatchState matchedNodes prefixProps schemaProps Finished)
(** [node] at a composition: its prefix is matched, and its hole run
    comes next. *)
| S_nodeCompose (matchedNodes : list (Text * NonEmpty HoleIndex))
    (prefixProps schemaProps : HoleProps Filling) (nodePrefix : Text)
    (holeRun : NonEmpty HoleIndex) (rest : IHExp Text) :
    MatcherStep
      (MkMatchState matchedNodes prefixProps schemaProps
         (AtNode (ICompose nodePrefix holeRun rest)))
      (MkMatchState matchedNodes prefixProps schemaProps
         (InRun nodePrefix holeRun [] (nonEmptyToList holeRun) rest))
(** [holes] with no hole left: the node is matched, and the rest of the
    schema comes next. *)
| S_holesDone (matchedNodes : list (Text * NonEmpty HoleIndex))
    (prefixProps schemaProps : HoleProps Filling) (nodePrefix : Text)
    (holeRun : NonEmpty HoleIndex) (doneHoles : list HoleIndex)
    (rest : IHExp Text) :
    MatcherStep
      (MkMatchState matchedNodes prefixProps schemaProps
         (InRun nodePrefix holeRun doneHoles [] rest))
      (MkMatchState (matchedNodes ++ [(nodePrefix, holeRun)]) prefixProps
         schemaProps (AtNode rest))
(** [holes] at the hole [hole]: it is matched, with the props
    [nextProps] gives ([next]). *)
| S_holesNext (matchedNodes : list (Text * NonEmpty HoleIndex))
    (prefixProps schemaProps : HoleProps Filling) (nodePrefix : Text)
    (holeRun : NonEmpty HoleIndex) (doneHoles : list HoleIndex)
    (hole : HoleIndex) (laterHoles : list HoleIndex) (rest : IHExp Text)
    (chosen : Filling) (nextPrefixProps nextSchemaProps : HoleProps Filling) :
    nextProps hole prefixProps schemaProps chosen
    = Some (nextPrefixProps, nextSchemaProps) ->
    MatcherStep
      (MkMatchState matchedNodes prefixProps schemaProps
         (InRun nodePrefix holeRun doneHoles (hole :: laterHoles) rest))
      (MkMatchState matchedNodes nextPrefixProps nextSchemaProps
         (InRun nodePrefix holeRun (hole :: doneHoles) laterHoles rest)).

(** The structure of the schema, which every view closes over, as the
    library's [where] clauses do. *)
Variable schema : IHExp Text.

(** The schema view, and the prefix view whose last node is a (partly
    matched) chunk with the text [seen]. *)
Definition chunkView (matchedNodes : list (Text * NonEmpty HoleIndex))
    (prefixProps schemaProps : HoleProps Filling) (seen : Text)
  : HExp Text Filling * HExp Text Filling :=
  (MkHExp schema schemaProps,
   MkHExp (inContext matchedNodes (IChunk seen)) prefixProps).

(** The schema view, and the prefix view whose last node is a partly
    matched hole run: the prefix [nodePrefix] and the holes
    [doneHoles] (latest first). *)
Definition runView (matchedNodes : list (Text * NonEmpty HoleIndex))
    (nodePrefix : Text) (doneHoles : list HoleIndex)
    (prefixProps schemaProps : HoleProps Filling)
  : HExp Text Filling * HExp Text Filling :=
  (* The last node of the prefix view. *)
  let prefixExp : IHExp Text :=
    match rev doneHoles with
    | [] => IChunk nodePrefix
    | firstHole :: laterRunHoles =>
        ICompose nodePrefix (firstHole, laterRunHoles) (IChunk textUnit)
    end in
  (MkHExp schema schemaProps,
   MkHExp (inContext matchedNodes prefixExp) prefixProps).

(** The views while the fold of the empty hole [hole] reads: the hole is
    filled with the fold's reading so far, when it makes a filling, and
    empty otherwise. The library's reading is an [Either] whose [Left]
    reason is unused here, so it is an [option]. *)
Definition tentativeViews (matchedNodes : list (Text * NonEmpty HoleIndex))
    (nodePrefix : Text) (doneHoles : list HoleIndex) (hole : HoleIndex)
    (prefixProps schemaProps : HoleProps Filling) (reading : option Filling)
  : HExp Text Filling * HExp Text Filling :=
  (* The props of the views, with the hole as the reading leaves it. *)
  let viewProps : HoleProps Filling * HoleProps Filling :=
    match reading with
    | None => stillEmpty hole prefixProps schemaProps
    | Some filling => filledWith hole prefixProps schemaProps filling
    end in
  runView matchedNodes nodePrefix (hole :: doneHoles) (fst viewProps)
    (snd viewProps).

(** The two views, schema view first, that a result at a state can
    carry. *)
Inductive ViewPair : MatchState Text Filling ->
    HExp Text Filling * HExp Text Filling -> Prop :=
(** At a node, while [lit] reads its leading text: any text read. *)
| V_chunkView (matchedNodes : list (Text * NonEmpty HoleIndex))
    (prefixProps schemaProps : HoleProps Filling) (rest : IHExp Text)
    (seen : Text) :
    ViewPair (MkMatchState matchedNodes prefixProps schemaProps (AtNode rest))
      (chunkView matchedNodes prefixProps schemaProps seen)
(** At a hole of a run, before it is matched: the library's [here]. *)
| V_runView (matchedNodes : list (Text * NonEmpty HoleIndex))
    (prefixProps schemaProps : HoleProps Filling) (nodePrefix : Text)
    (holeRun : NonEmpty HoleIndex) (doneHoles : list HoleIndex)
    (hole : HoleIndex) (laterHoles : list HoleIndex) (rest : IHExp Text) :
    ViewPair
      (MkMatchState matchedNodes prefixProps schemaProps
         (InRun nodePrefix holeRun doneHoles (hole :: laterHoles) rest))
      (runView matchedNodes nodePrefix doneHoles prefixProps schemaProps)
(** At an empty hole of a run, while its fold reads: any reading. *)
| V_tentativeViews (matchedNodes : list (Text * NonEmpty HoleIndex))
    (prefixProps schemaProps : HoleProps Filling) (nodePrefix : Text)
    (holeRun : NonEmpty HoleIndex) (doneHoles : list HoleIndex)
    (hole : HoleIndex) (laterHoles : list HoleIndex) (rest : IHExp Text)
    (reading : option Filling) :
    caseHole hole schemaProps false true (fun _ => false) (fun _ => false)
    = true ->
    ViewPair
      (MkMatchState matchedNodes prefixProps schemaProps
         (InRun nodePrefix holeRun doneHoles (hole :: laterHoles) rest))
      (tentativeViews matchedNodes nodePrefix doneHoles hole prefixProps
         schemaProps reading)
(** Past the schema: [IncDone]'s one view, which is both. *)
| V_done (matchedNodes : list (Text * NonEmpty HoleIndex))
    (prefixProps schemaProps : HoleProps Filling) :
    ViewPair (MkMatchState matchedNodes prefixProps schemaProps Finished)
      (MkHExp schema schemaProps, MkHExp schema schemaProps).

End Matcher.

Section Views.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}.

(** The states a match on [schemaExpression] reaches, from the library's
    [node id emptyHoleProps schemaHP schema]. *)
Inductive ReachableState (schemaExpression : HExp Text Filling)
  : MatchState Text Filling -> Prop :=
(** The state the match starts in. *)
| RS_start :
    ReachableState schemaExpression
      (MkMatchState [] emptyHoleProps (props schemaExpression)
         (AtNode (structure schemaExpression)))
(** A step from a state the match reaches. *)
| RS_step (state next : MatchState Text Filling) :
    ReachableState schemaExpression state -> MatcherStep state next ->
    ReachableState schemaExpression next.

(** [view] is the schema view or the prefix view of a result of a match
    on [schemaExpression]. *)
Definition MatcherView (schemaExpression view : HExp Text Filling) : Prop :=
  exists (state : MatchState Text Filling)
         (viewPair : HExp Text Filling * HExp Text Filling),
    ReachableState schemaExpression state
    /\ ViewPair (structure schemaExpression) state viewPair
    /\ (view = fst viewPair \/ view = snd viewPair).

End Views.

(** ** Worked examples

    Each one is also evaluated against the Haskell library, with the same
    expected value, to catch a misreading of it. They all match on one
    schema, and the fold the library reads each hole with is named. *)

Local Open Scope string_scope.
Local Open Scope N_scope.

(** The schema of the examples: [ab], an empty hole 1, [.], and hole 2
    filled with [y]. *)
Definition matcherSchema : StringExp :=
  chunk "ab" +> empty 1 +> chunk "." +> filled 2 "y".

(** The schema after its first node. *)
Definition matcherSchemaRest : IHExp string :=
  ICompose "." (2, []) (IChunk "").

(** Inside the first chunk, having read [a]: the prefix view is the
    text read. *)
Example matcher_view_inside_a_chunk :
  exists view : StringExp,
    MatcherView matcherSchema view
    /\ structure view = IChunk "a" /\ propsView view = ([], [], []).
Proof.
  eexists. split; [| split].
  1: {
    exists (MkMatchState [] emptyHoleProps (props matcherSchema)
              (AtNode (structure matcherSchema))).
    eexists. split; [apply RS_start | split].
    - apply (V_chunkView _ [] _ _ _ "a").
    - right. reflexivity.
  }
  all: reflexivity.
Qed.

(** The state after the first prefix, [ab], at hole 1. *)
Lemma matcher_reaches_hole_one :
  ReachableState matcherSchema
    (MkMatchState [] emptyHoleProps (props matcherSchema)
       (InRun "ab" (1, []) [] [1] matcherSchemaRest)).
Proof.
  eapply RS_step; [apply RS_start |].
  apply (S_nodeCompose [] emptyHoleProps (props matcherSchema) "ab" (1, [])
           matcherSchemaRest).
Qed.

(** Reading [abx] with a fold that reads to the end of input
    ([textFold]): hole 1 is filled with [x] so far, in both views. *)
Example matcher_views_while_reading_a_hole :
  exists schemaView prefixView : StringExp,
    MatcherView matcherSchema schemaView
    /\ MatcherView matcherSchema prefixView
    /\ propsView schemaView = ([], [(1, "x"); (2, "y")], [])
    /\ structure prefixView = ICompose "ab" (1, []) (IChunk "")
    /\ propsView prefixView = ([], [(1, "x")], []).
Proof.
  (* Both views come from one pair, at hole 1. *)
  assert (atHoleOne :
    ViewPair (structure matcherSchema)
      (MkMatchState [] emptyHoleProps (props matcherSchema)
         (InRun "ab" (1, []) [] [1] matcherSchemaRest))
      (tentativeViews (structure matcherSchema) [] "ab" [] 1 emptyHoleProps
         (props matcherSchema) (Some "x")))
    by (apply V_tentativeViews; reflexivity).
  do 2 eexists. split; [| split; [| split; [| split]]].
  - exists (MkMatchState [] emptyHoleProps (props matcherSchema)
              (InRun "ab" (1, []) [] [1] matcherSchemaRest)).
    eexists. split; [apply matcher_reaches_hole_one | split];
      [exact atHoleOne | left; reflexivity].
  - exists (MkMatchState [] emptyHoleProps (props matcherSchema)
              (InRun "ab" (1, []) [] [1] matcherSchemaRest)).
    eexists. split; [apply matcher_reaches_hole_one | split];
      [exact atHoleOne | right; reflexivity].
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** Reading [abx] with a fold that rejects every filling
    ([rejectedFold]): the failure's prefix view has hole 1 empty. *)
Example matcher_view_of_a_rejected_filling :
  exists view : StringExp,
    MatcherView matcherSchema view
    /\ structure view = ICompose "ab" (1, []) (IChunk "")
    /\ propsView view = ([1], [], []).
Proof.
  eexists. split; [| split].
  1: {
    exists (MkMatchState [] emptyHoleProps (props matcherSchema)
              (InRun "ab" (1, []) [] [1] matcherSchemaRest)).
    eexists. split; [apply matcher_reaches_hole_one | split].
    - apply (V_tentativeViews _ _ _ _ _ _ _ _ _ _ None). reflexivity.
    - right. reflexivity.
  }
  all: reflexivity.
Qed.

(** The schema props once hole 1 is filled with [x]. *)
Definition schemaPropsWithX : HoleProps string :=
  emptyHole2Filled (props matcherSchema) 1 "x".

(** The props reached once hole 1 is filled with [x]. *)
Definition prefixPropsWithX : HoleProps string :=
  MkHProps NatSet.empty (NatMap.insert 1 "x" NatMap.empty) NatMap.empty.

(** The state at hole 2, after hole 1 is filled with [x] and the
    prefix [.] is matched. *)
Lemma matcher_reaches_hole_two :
  ReachableState matcherSchema
    (MkMatchState [("ab", (1, []))] prefixPropsWithX schemaPropsWithX
       (InRun "." (2, []) [] [2] (IChunk ""))).
Proof.
  eapply RS_step; [eapply RS_step; [eapply RS_step |] |].
  - apply matcher_reaches_hole_one.
  - apply (S_holesNext [] emptyHoleProps (props matcherSchema) "ab" (1, [])
             [] 1 [] matcherSchemaRest "x").
    reflexivity.
  - apply (S_holesDone [] prefixPropsWithX schemaPropsWithX "ab" (1, [])
             [1] matcherSchemaRest).
  - apply (S_nodeCompose [("ab", (1, []))] prefixPropsWithX
             schemaPropsWithX "." (2, []) (IChunk "")).
Qed.

(** Reading [abx.] with a fold of x's that ends at the first other
    character ([spanFold]): hole 1 is filled with [x], [.] is matched,
    and the match waits for hole 2's filling, [y]. *)
Example matcher_view_after_a_fold_ends :
  exists view : StringExp,
    MatcherView matcherSchema view
    /\ structure view = ICompose "ab" (1, []) (IChunk ".")
    /\ propsView view = ([], [(1, "x")], []).
Proof.
  eexists. split; [| split].
  1: {
    exists (MkMatchState [("ab", (1, []))] prefixPropsWithX
              schemaPropsWithX (InRun "." (2, []) [] [2] (IChunk ""))).
    eexists. split; [apply matcher_reaches_hole_two | split].
    - apply V_runView.
    - right. reflexivity.
  }
  all: reflexivity.
Qed.

(** Reading [abx.y] with the same fold: the whole schema is matched,
    with hole 1 filled with [x]. *)
Example matcher_view_when_done :
  exists view : StringExp,
    MatcherView matcherSchema view
    /\ structure view = structure matcherSchema
    /\ propsView view = ([], [(1, "x"); (2, "y")], []).
Proof.
  eexists. split; [| split].
  1: {
    eexists. eexists. split; [| split; [apply V_done | left; reflexivity]].
    eapply RS_step; [eapply RS_step; [eapply RS_step |] |].
    - apply matcher_reaches_hole_two.
    - apply (S_holesNext _ _ _ "." (2, []) [] 2 [] (IChunk "") "x").
      reflexivity.
    - apply S_holesDone.
    - apply S_nodeChunk.
  }
  all: reflexivity.
Qed.
