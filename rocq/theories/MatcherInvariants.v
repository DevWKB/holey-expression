(** * The matcher's views are well formed

    Every view of a match on a well-formed schema ([HoleyExp.Matcher]) is
    well formed ([HoleyExp.Reachable]). The proof follows the match from
    state to state with an invariant of four parts:
    - the schema, with the schema props so far, is well formed;
    - the schema is the matched nodes followed by what the position has
      left;
    - the props reached agree with the schema props on the indices
      reached, and define no other index;
    - no index reached is empty in the schema props.
    A prefix view is a cut of the schema with agreeing props, so it is
    well formed too.

    Type parameters: [Text] is the type of the text between holes, and
    [Filling] the type of the fillings. *)

From Stdlib Require Import NArith List Bool.
From HoleyExp Require NatMap NatSet.
From HoleyExp Require Import HExp Reachable Matcher.
Import ListNotations.

Section Invariants.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}.

(* Reduces the projections of states and props, and nothing else, so
   that the lemmas on maps and sets still find their terms. *)
Local Ltac projections :=
  cbn [statePrefixProps stateSchemaProps stateMatchedNodes statePosition
       emptyHolesHP filledHolesHP pluggedHolesHP].

(** ** Indices and agreement *)

(** The hole indices of the matched nodes, in order. *)
Definition matchedIndices (matchedNodes : list (Text * NonEmpty HoleIndex))
  : list HoleIndex :=
  flat_map (fun node => nonEmptyToList (snd node)) matchedNodes.

(** The indices of a structure after the matched nodes: theirs, then its
    own. *)
Lemma holeIndices_inContext (matchedNodes : list (Text * NonEmpty HoleIndex))
    (last : IHExp Text) :
  holeIndices (inContext matchedNodes last)
  = matchedIndices matchedNodes ++ holeIndices last.
Proof.
  induction matchedNodes as [| [nodePrefix holeRun] laterNodes
                               laterIndices];
    [reflexivity |].
  cbn [inContext]. rewrite holeIndices_ICompose, laterIndices.
  unfold matchedIndices. cbn [flat_map snd]. apply app_assoc.
Qed.

(** The indices the match has reached at a state: those of the matched
    nodes, and inside a run, those of the holes matched. *)
Definition reachedIndices (state : MatchState Text Filling)
  : list HoleIndex :=
  matchedIndices (stateMatchedNodes state)
  ++ match statePosition state with
     | InRun _ _ doneHoles _ _ => doneHoles
     | _ => []
     end.

(** Two props give the index [holeIndex] the same kind and filling. *)
Definition SameAt (holeIndex : HoleIndex) (first second : HoleProps Filling)
  : Prop :=
  NatSet.member holeIndex (emptyHolesHP first)
  = NatSet.member holeIndex (emptyHolesHP second)
  /\ NatMap.lookup holeIndex (filledHolesHP first)
     = NatMap.lookup holeIndex (filledHolesHP second)
  /\ NatMap.lookup holeIndex (pluggedHolesHP first)
     = NatMap.lookup holeIndex (pluggedHolesHP second).

(** The props reached agree with the schema props on the indices
    [reached], kind and filling, and define no other index. Stated index
    by index: insertions and a filter build different lists for the same
    map. *)
Definition AgreesOn (reached : list HoleIndex)
    (prefixProps schemaProps : HoleProps Filling) : Prop :=
  forall holeIndex : HoleIndex,
    (In holeIndex reached -> SameAt holeIndex prefixProps schemaProps)
    /\ (~ In holeIndex reached -> ~ IsDefined holeIndex prefixProps).

(** Props that agree at an index define it alike. *)
Lemma isDefined_sameAt (holeIndex : HoleIndex)
    (first second : HoleProps Filling) :
  SameAt holeIndex first second ->
  IsDefined holeIndex first <-> IsDefined holeIndex second.
Proof.
  intros [sameEmpty [sameFilled samePlugged]].
  unfold IsDefined, isDefined, NatMap.member.
  rewrite sameEmpty, sameFilled, samePlugged. reflexivity.
Qed.

(** Agreement depends only on which indices are reached, not on their
    order. *)
Lemma agreesOn_sameElements (first second : list HoleIndex)
    (prefixProps schemaProps : HoleProps Filling) :
  (forall holeIndex : HoleIndex, In holeIndex first <-> In holeIndex second) ->
  AgreesOn first prefixProps schemaProps ->
  AgreesOn second prefixProps schemaProps.
Proof.
  intros sameElements agreeing holeIndex.
  specialize (sameElements holeIndex). specialize (agreeing holeIndex).
  split; intros reached; apply agreeing; tauto.
Qed.

(** Agreement reaches one index more, [hole], when the new props agree
    there, and look like the old ones everywhere else. *)
Lemma agreesOn_add (reached : list HoleIndex) (hole : HoleIndex)
    (prefixProps schemaProps nextPrefixProps nextSchemaProps
     : HoleProps Filling) :
  AgreesOn reached prefixProps schemaProps ->
  SameAt hole nextPrefixProps nextSchemaProps ->
  (forall otherIndex : HoleIndex, otherIndex <> hole ->
     SameAt otherIndex nextPrefixProps prefixProps
     /\ SameAt otherIndex nextSchemaProps schemaProps) ->
  AgreesOn (hole :: reached) nextPrefixProps nextSchemaProps.
Proof.
  intros agreeing sameAtHole elsewhere otherIndex.
  destruct (N.eq_dec otherIndex hole) as [isHole | notHole].
  - subst otherIndex. split; [intros _; exact sameAtHole |].
    intros notReached. exfalso. apply notReached. left. reflexivity.
  - destruct (elsewhere otherIndex notHole)
      as [[prefixEmpty [prefixFilled prefixPlugged]]
          [schemaEmpty [schemaFilled schemaPlugged]]].
    destruct (agreeing otherIndex) as [whenReached whenNot].
    split.
    + intros [isHole | inReached]; [congruence |].
      destruct (whenReached inReached)
        as [sameEmpty [sameFilled samePlugged]].
      repeat split; congruence.
    + intros notReached.
      rewrite (isDefined_sameAt otherIndex nextPrefixProps prefixProps
                 (conj prefixEmpty (conj prefixFilled prefixPlugged))).
      apply whenNot. intros inReached. apply notReached. right.
      exact inReached.
Qed.

(** An empty hole is placed by [emptyHole2Filled]. *)
Lemma place_isEmpty (subStructure : IHExp Text) (hprops : HoleProps Filling)
    (holeIndex : HoleIndex) (filling : Filling) :
  IsEmpty holeIndex hprops ->
  place (MkHExp subStructure hprops) holeIndex filling
  = Some (MkHExp subStructure (emptyHole2Filled hprops holeIndex filling)).
Proof.
  unfold IsEmpty, place, caseHole. cbn [props structure].
  intros isEmpty. rewrite isEmpty. reflexivity.
Qed.

(** ** Cuts of a well-formed schema *)

(** A structure whose indices are among the schema's, and whose props
    agree with the schema props on them, is well formed when its runs are
    maximal, and the schema props are consistent and define every index
    of the schema. The schema's own runs, and whether the schema props
    define more than the schema's indices, play no part. Each hypothesis
    is needed. The structure of [expSplitRuns] as the prefix breaks
    maximal runs. A prefix index the schema lacks may be undefined in the
    schema props, and so in the prefix props, which agree with them on it.
    Prefix props that differ from the schema props on a prefix hole may
    leave it undefined. Schema props that leave a schema index undefined,
    or give a hole two kinds, pass that on to agreeing prefix props. *)
Lemma wellFormed_agreeing (schema prefix : IHExp Text)
    (prefixProps schemaProps : HoleProps Filling) :
  HPropsOk schemaProps -> IndicesDefined schema schemaProps ->
  RunsMaximal prefix ->
  (forall holeIndex : HoleIndex,
     In holeIndex (holeIndices prefix) -> In holeIndex (holeIndices schema)) ->
  AgreesOn (holeIndices prefix) prefixProps schemaProps ->
  WellFormed (MkHExp prefix prefixProps).
Proof.
  intros consistent indicesDefined maximal within agreeing.
  unfold WellFormed. cbn [structure props] in *.
  split; [exact maximal | split]; intros holeIndex;
    destruct (agreeing holeIndex) as [whenReached whenNot];
    destruct (in_dec N.eq_dec holeIndex (holeIndices prefix))
      as [inPrefix | notInPrefix].
  - specialize (consistent holeIndex).
    destruct (whenReached inPrefix) as [sameEmpty [sameFilled samePlugged]].
    unfold IsEmpty, IsFilled, IsPlugged, NatMap.member in *.
    rewrite sameEmpty, sameFilled, samePlugged. exact consistent.
  - pose proof (whenNot notInPrefix) as undefined.
    split; [intros isEmpty | intros isFilled]; exfalso; apply undefined;
      apply isDefined_kinds; tauto.
  - split; [intros _ |].
    + apply (isDefined_sameAt holeIndex prefixProps schemaProps
               (whenReached inPrefix)).
      apply indicesDefined, within, inPrefix.
    + intros _. exact inPrefix.
  - split; [intros reached; contradiction |].
    intros defined. exfalso. exact (whenNot notInPrefix defined).
Qed.

(** A cut after the matched nodes keeps runs maximal when the part
    replaced, [last], is cut to a part [cut] whose prefixes are among
    its own. *)
Lemma runsMaximal_inContext_cut
    (matchedNodes : list (Text * NonEmpty HoleIndex)) (last cut : IHExp Text) :
  (RunsMaximal last -> RunsMaximal cut) ->
  (noUnitPrefixes last -> noUnitPrefixes cut) ->
  RunsMaximal (inContext matchedNodes last) ->
  RunsMaximal (inContext matchedNodes cut).
Proof.
  intros cutMaximal cutNoUnit.
  destruct matchedNodes as [| [firstPrefix firstRun] laterNodes];
    [exact cutMaximal |].
  cbn [inContext RunsMaximal].
  induction laterNodes as [| [nodePrefix holeRun] laterNodes laterCut];
    [exact cutNoUnit |].
  cbn [inContext noUnitPrefixes].
  intros [prefixNotUnit laterNoUnit].
  split; [exact prefixNotUnit | exact (laterCut laterNoUnit)].
Qed.

(** Cutting the schema after matched nodes, at a chunk, keeps runs
    maximal. *)
Lemma runsMaximal_cutAtChunk (matchedNodes : list (Text * NonEmpty HoleIndex))
    (last : IHExp Text) (seen : Text) :
  RunsMaximal (inContext matchedNodes last) ->
  RunsMaximal (inContext matchedNodes (IChunk seen)).
Proof.
  apply runsMaximal_inContext_cut; cbn; trivial.
Qed.

(** Cutting the schema after matched nodes, inside a node's run, keeps
    runs maximal. *)
Lemma runsMaximal_cutInRun (matchedNodes : list (Text * NonEmpty HoleIndex))
    (nodePrefix chunkText : Text) (holeRun otherRun : NonEmpty HoleIndex)
    (rest : IHExp Text) :
  RunsMaximal (inContext matchedNodes (ICompose nodePrefix holeRun rest)) ->
  RunsMaximal (inContext matchedNodes
                 (ICompose nodePrefix otherRun (IChunk chunkText))).
Proof.
  apply runsMaximal_inContext_cut; cbn; [trivial |].
  intros [prefixNotUnit _]. split; [exact prefixNotUnit | trivial].
Qed.

(** ** The state invariant *)

(** The schema is the matched nodes followed by what the position has
    left; inside a run, the holes matched (reversed) then the holes left
    make up the run. *)
Definition SchemaShape (schema : IHExp Text)
    (state : MatchState Text Filling) : Prop :=
  match statePosition state with
  | AtNode rest => schema = inContext (stateMatchedNodes state) rest
  | InRun nodePrefix holeRun doneHoles laterHoles rest =>
      schema = inContext (stateMatchedNodes state)
                 (ICompose nodePrefix holeRun rest)
      /\ rev doneHoles ++ laterHoles = nonEmptyToList holeRun
  | Finished => True
  end.

(** What a state's views need: the schema stays well formed with the
    schema props, the shape holds, and the props agree. *)
Definition ViewInvariant (schema : IHExp Text)
    (state : MatchState Text Filling) : Prop :=
  WellFormed (MkHExp schema (stateSchemaProps state))
  /\ SchemaShape schema state
  /\ AgreesOn (reachedIndices state) (statePrefixProps state)
       (stateSchemaProps state).

(** The view invariant, and no hole reached is empty in the schema props:
    a hole read once is filled there for good. Without this, reading a
    repeated empty hole could leave it in two kinds in the props
    reached. *)
Definition StateInvariant (schema : IHExp Text)
    (state : MatchState Text Filling) : Prop :=
  ViewInvariant schema state
  /\ (forall holeIndex : HoleIndex,
        In holeIndex (reachedIndices state) ->
        ~ IsEmpty holeIndex (stateSchemaProps state)).

(** The match starts in the invariant. *)
Lemma stateInvariant_start (schemaExpression : HExp Text Filling) :
  WellFormed schemaExpression ->
  StateInvariant (structure schemaExpression)
    (MkMatchState [] emptyHoleProps (props schemaExpression)
       (AtNode (structure schemaExpression))).
Proof.
  destruct schemaExpression as [schema schemaProps].
  intros wellFormed. cbn [structure props].
  split; [split; [exact wellFormed | split; [reflexivity |]] |];
    cbn [reachedIndices stateMatchedNodes statePosition matchedIndices
         flat_map app In];
    [| intros _ []].
  intros holeIndex. split; [intros [] |].
  intros _. unfold IsDefined. cbn. discriminate.
Qed.

(** The kinds of the hole [hole] in the schema props decide the props
    after it, in [nextProps]. *)
Lemma nextProps_cases (hole : HoleIndex)
    (prefixProps schemaProps nextPrefixProps nextSchemaProps
     : HoleProps Filling) (chosen : Filling) :
  nextProps hole prefixProps schemaProps chosen
  = Some (nextPrefixProps, nextSchemaProps) ->
  (IsEmpty hole schemaProps
   /\ (nextPrefixProps, nextSchemaProps)
      = filledWith hole prefixProps schemaProps chosen)
  \/ (exists filling : Filling,
        NatSet.member hole (emptyHolesHP schemaProps) = false
        /\ NatMap.lookup hole (filledHolesHP schemaProps) = Some filling
        /\ nextSchemaProps = schemaProps
        /\ nextPrefixProps
           = MkHProps (emptyHolesHP prefixProps)
               (NatMap.insert hole filling (filledHolesHP prefixProps))
               (pluggedHolesHP prefixProps))
  \/ (exists filling : Filling,
        NatSet.member hole (emptyHolesHP schemaProps) = false
        /\ NatMap.lookup hole (filledHolesHP schemaProps) = None
        /\ NatMap.lookup hole (pluggedHolesHP schemaProps) = Some filling
        /\ nextSchemaProps = schemaProps
        /\ nextPrefixProps
           = MkHProps (emptyHolesHP prefixProps)
               (filledHolesHP prefixProps)
               (NatMap.insert hole filling (pluggedHolesHP prefixProps))).
Proof.
  unfold nextProps, caseHole, IsEmpty, reachedFilled, reachedPlugged.
  destruct (NatSet.member hole (emptyHolesHP schemaProps)) eqn:emptyThere.
  - intros nextIs. injection nextIs as prefixIs schemaIs. left.
    split; [reflexivity |]. rewrite <- prefixIs, <- schemaIs. reflexivity.
  - destruct (NatMap.lookup hole (filledHolesHP schemaProps))
      as [filling |] eqn:filledThere.
    + intros nextIs. injection nextIs as prefixIs schemaIs.
      right; left. exists filling. repeat split; congruence.
    + destruct (NatMap.lookup hole (pluggedHolesHP schemaProps))
        as [filling |] eqn:pluggedThere; [| discriminate].
      intros nextIs. injection nextIs as prefixIs schemaIs.
      right; right. exists filling. repeat split; congruence.
Qed.

(** Where the hole [hole] is not reached, the props reached give it no
    kind. *)
Lemma notReached_lookups (reached : list HoleIndex) (hole : HoleIndex)
    (prefixProps schemaProps : HoleProps Filling) :
  AgreesOn reached prefixProps schemaProps -> ~ In hole reached ->
  NatSet.member hole (emptyHolesHP prefixProps) = false
  /\ NatMap.lookup hole (filledHolesHP prefixProps) = None
  /\ NatMap.lookup hole (pluggedHolesHP prefixProps) = None.
Proof.
  intros agreeing notReached.
  pose proof (proj2 (agreeing hole) notReached) as undefined.
  unfold IsDefined, isDefined, NatMap.member in undefined.
  destruct (NatSet.member hole (emptyHolesHP prefixProps));
    destruct (NatMap.lookup hole (filledHolesHP prefixProps));
    destruct (NatMap.lookup hole (pluggedHolesHP prefixProps));
    cbn in undefined; tauto.
Qed.

(** In consistent props, a hole that is not plugged has no plugged
    filling, and one that is not filled has no filling. *)
Lemma lookups_of_kinds (holeIndex : HoleIndex) (hprops : HoleProps Filling) :
  (~ IsPlugged holeIndex hprops ->
     NatMap.lookup holeIndex (pluggedHolesHP hprops) = None)
  /\ (~ IsFilled holeIndex hprops ->
        NatMap.lookup holeIndex (filledHolesHP hprops) = None).
Proof.
  unfold IsPlugged, IsFilled, NatMap.member.
  split; intros notThere;
    [destruct (NatMap.lookup holeIndex (pluggedHolesHP hprops))
    | destruct (NatMap.lookup holeIndex (filledHolesHP hprops))];
    tauto.
Qed.

(** Every step keeps the invariant. *)
Lemma stateInvariant_step (schema : IHExp Text)
    (state next : MatchState Text Filling) :
  StateInvariant schema state -> MatcherStep state next ->
  StateInvariant schema next.
Proof.
  intros [[wellFormed [shape agreeing]] notEmpty] step.
  destruct step as
    [matchedNodes prefixProps schemaProps chunkText
    | matchedNodes prefixProps schemaProps nodePrefix holeRun rest
    | matchedNodes prefixProps schemaProps nodePrefix holeRun doneHoles
      rest
    | matchedNodes prefixProps schemaProps nodePrefix holeRun doneHoles
      hole laterHoles rest chosen nextPrefixProps nextSchemaProps
      nextIs];
    unfold reachedIndices in *;
    cbn [SchemaShape stateMatchedNodes statePrefixProps stateSchemaProps
         statePosition] in *.
  - (* The last chunk: nothing but the position changes. *)
    split; [split; [exact wellFormed | split; [exact I | exact agreeing]] |].
    exact notEmpty.
  - (* A node's prefix: its run comes next, with no hole matched. *)
    split; [split; [exact wellFormed | split; [split |]] |].
    + exact shape.
    + reflexivity.
    + exact agreeing.
    + exact notEmpty.
  - (* A whole run: the node joins the matched nodes. *)
    destruct shape as [schemaIs runIs].
    rewrite app_nil_r in runIs.
    (* The indices reached, before and after the step, are the same. *)
    assert (sameReached : forall holeIndex : HoleIndex,
      In holeIndex (matchedIndices matchedNodes ++ doneHoles)
      <-> In holeIndex
            (matchedIndices (matchedNodes ++ [(nodePrefix, holeRun)])
             ++ [])).
    { intros holeIndex.
      unfold matchedIndices. rewrite flat_map_app, app_nil_r.
      cbn [flat_map snd]. rewrite app_nil_r, <- runIs, !in_app_iff, <- in_rev.
      reflexivity. }
    split; [split; [exact wellFormed | split] |].
    + rewrite schemaIs. symmetry. apply inContext_snoc.
    + exact (agreesOn_sameElements _ _ _ _ sameReached agreeing).
    + intros holeIndex reached.
      apply notEmpty, sameReached, reached.
  - (* A hole: it is reached, with the kind the schema props give it. *)
    destruct shape as [schemaIs runIs].
    (* The hole is in the schema, so the schema props define it. *)
    assert (inSchema : In hole (holeIndices schema)).
    { rewrite schemaIs, holeIndices_inContext, holeIndices_ICompose,
        <- runIs.
      apply in_app_iff. right. apply in_app_iff. left.
      apply in_app_iff. right. left. reflexivity. }
    pose proof wellFormed as [_ [consistent agree]].
    cbn [structure props] in consistent, agree.
    (* The indices reached after the step: the hole, then the others. *)
    assert (sameReached : forall holeIndex : HoleIndex,
      In holeIndex (hole :: matchedIndices matchedNodes ++ doneHoles)
      <-> In holeIndex (matchedIndices matchedNodes ++ hole :: doneHoles)).
    { intros holeIndex. cbn [In]. rewrite !in_app_iff. cbn [In]. tauto. }
    (* The run is still the holes matched, then the holes left. *)
    assert (nextShape : rev (hole :: doneHoles) ++ laterHoles
                        = nonEmptyToList holeRun).
    { cbn [rev]. rewrite <- app_assoc. exact runIs. }
    destruct (nextProps_cases _ _ _ _ _ _ nextIs)
      as [[isEmpty nextAre]
         | [[filling [notEmptyThere [filledThere [schemaSame prefixIs]]]]
           | [filling [notEmptyThere [notFilledThere [pluggedThere
               [schemaSame prefixIs]]]]]]].
    + (* An empty hole, now filled with what its fold read. *)
      injection nextAre as prefixIs schemaIsFilled.
      subst nextPrefixProps nextSchemaProps. unfold reachedFilled.
      (* The hole was not reached, since it is still empty. *)
      assert (notReached :
        ~ In hole (matchedIndices matchedNodes ++ doneHoles))
        by (intros reached; exact (notEmpty hole reached isEmpty)).
      destruct (notReached_lookups _ _ _ _ agreeing notReached)
        as [prefixNotEmpty [prefixNotFilled prefixNotPlugged]].
      pose proof (proj2 (proj1 (consistent hole) isEmpty)) as notPlugged.
      split; [split; [| split; [split; [exact schemaIs | exact nextShape] |]]
             |].
      * apply wellFormed_place with (MkHExp schema schemaProps) hole chosen;
          [exact wellFormed |].
        apply place_isEmpty, isEmpty.
      * apply (agreesOn_sameElements _ _ _ _ sameReached).
        apply agreesOn_add with prefixProps schemaProps;
          [exact agreeing | |].
        -- unfold SameAt, emptyHole2Filled. projections.
           rewrite NatSet.member_delete, !NatMap.lookup_insert, N.eqb_refl.
           repeat split; [exact prefixNotEmpty |].
           rewrite prefixNotPlugged.
           symmetry. apply (proj1 (lookups_of_kinds hole schemaProps)),
             notPlugged.
        -- intros otherIndex notHole.
           apply N.eqb_neq in notHole.
           unfold SameAt, emptyHole2Filled. projections.
           rewrite NatSet.member_delete, !NatMap.lookup_insert, notHole.
           repeat split; reflexivity.
      * intros otherIndex reached.
        unfold IsEmpty, emptyHole2Filled. projections.
        rewrite NatSet.member_delete.
        destruct (N.eqb_spec otherIndex hole) as [isHole | notHole];
          [discriminate |].
        apply notEmpty.
        apply in_app_iff in reached as [inMatched | [isHole | inDone]];
          [apply in_app_iff; left; exact inMatched | congruence
          | apply in_app_iff; right; exact inDone].
    + (* A filled hole: the props reached gain it with its filling. *)
      subst nextSchemaProps nextPrefixProps.
      pose proof (consistent hole) as [_ notPluggedWhenFilled].
      (* The hole's plugged filling in the schema props: none. *)
      assert (schemaNotPlugged :
        NatMap.lookup hole (pluggedHolesHP schemaProps) = None).
      { apply (proj1 (lookups_of_kinds hole schemaProps)),
          notPluggedWhenFilled.
        unfold IsFilled, NatMap.member. rewrite filledThere. reflexivity. }
      (* The props reached give the hole the schema props' kind, or
         none, so it is neither empty nor plugged there. *)
      assert (prefixKind :
        NatSet.member hole (emptyHolesHP prefixProps) = false
        /\ NatMap.lookup hole (pluggedHolesHP prefixProps) = None).
      { destruct (in_dec N.eq_dec hole
                    (matchedIndices matchedNodes ++ doneHoles))
          as [reached | notReached].
        - destruct (proj1 (agreeing hole) reached)
            as [sameEmpty [_ samePlugged]].
          split; congruence.
        - destruct (notReached_lookups _ _ _ _ agreeing notReached)
            as [prefixNotEmpty [_ prefixNotPlugged]].
          split; assumption. }
      split; [split; [exact wellFormed
                     | split; [split; [exact schemaIs | exact nextShape] |]]
             |].
      * apply (agreesOn_sameElements _ _ _ _ sameReached).
        apply agreesOn_add with prefixProps schemaProps;
          [exact agreeing | |].
        -- unfold SameAt. projections.
           rewrite NatMap.lookup_insert, N.eqb_refl.
           destruct prefixKind as [prefixNotEmpty prefixNotPlugged].
           repeat split; congruence.
        -- intros otherIndex notHole.
           apply N.eqb_neq in notHole.
           unfold SameAt. projections.
           rewrite NatMap.lookup_insert, notHole.
           repeat split; reflexivity.
      * intros otherIndex reached.
        apply in_app_iff in reached as [inMatched | [isHole | inDone]].
        -- apply notEmpty, in_app_iff. left. exact inMatched.
        -- subst otherIndex. unfold IsEmpty. projections. congruence.
        -- apply notEmpty, in_app_iff. right. exact inDone.
    + (* A plugged hole: the props reached gain it with its filling. *)
      subst nextSchemaProps nextPrefixProps.
      (* The props reached give the hole the schema props' kind, or
         none, so it is neither empty nor filled there. *)
      assert (prefixKind :
        NatSet.member hole (emptyHolesHP prefixProps) = false
        /\ NatMap.lookup hole (filledHolesHP prefixProps) = None).
      { destruct (in_dec N.eq_dec hole
                    (matchedIndices matchedNodes ++ doneHoles))
          as [reached | notReached].
        - destruct (proj1 (agreeing hole) reached)
            as [sameEmpty [sameFilled _]].
          split; congruence.
        - destruct (notReached_lookups _ _ _ _ agreeing notReached)
            as [prefixNotEmpty [prefixNotFilled _]].
          split; assumption. }
      split; [split; [exact wellFormed
                     | split; [split; [exact schemaIs | exact nextShape] |]]
             |].
      * apply (agreesOn_sameElements _ _ _ _ sameReached).
        apply agreesOn_add with prefixProps schemaProps;
          [exact agreeing | |].
        -- unfold SameAt. projections.
           rewrite NatMap.lookup_insert, N.eqb_refl.
           destruct prefixKind as [prefixNotEmpty prefixNotFilled].
           repeat split; congruence.
        -- intros otherIndex notHole.
           apply N.eqb_neq in notHole.
           unfold SameAt. projections.
           rewrite NatMap.lookup_insert, notHole.
           repeat split; reflexivity.
      * intros otherIndex reached.
        apply in_app_iff in reached as [inMatched | [isHole | inDone]].
        -- apply notEmpty, in_app_iff. left. exact inMatched.
        -- subst otherIndex. unfold IsEmpty. projections. congruence.
        -- apply notEmpty, in_app_iff. right. exact inDone.
Qed.

(** Every state a match on a well-formed schema reaches keeps the
    invariant. The schema must be well formed: at the first state, the
    invariant states that it is. *)
Lemma stateInvariant_reachable (schemaExpression : HExp Text Filling)
    (state : MatchState Text Filling) :
  WellFormed schemaExpression -> ReachableState schemaExpression state ->
  StateInvariant (structure schemaExpression) state.
Proof.
  intros wellFormed reached.
  induction reached as [| state next _ invariant step].
  - apply stateInvariant_start, wellFormed.
  - exact (stateInvariant_step _ _ _ invariant step).
Qed.

(** ** The views *)

(** Both views of [chunkView] at a node, in the view invariant, are well
    formed. *)
Lemma chunkView_wellFormed (schema : IHExp Text)
    (matchedNodes : list (Text * NonEmpty HoleIndex))
    (prefixProps schemaProps : HoleProps Filling) (rest : IHExp Text)
    (seen : Text) :
  ViewInvariant schema
    (MkMatchState matchedNodes prefixProps schemaProps (AtNode rest)) ->
  WellFormed (fst (chunkView schema matchedNodes prefixProps schemaProps seen))
  /\ WellFormed
       (snd (chunkView schema matchedNodes prefixProps schemaProps seen)).
Proof.
  intros [wellFormed [schemaIs agreeing]].
  unfold reachedIndices in agreeing.
  cbn [SchemaShape chunkView fst snd stateMatchedNodes statePrefixProps
       stateSchemaProps statePosition] in *.
  split; [exact wellFormed |].
  pose proof wellFormed as [maximal _]. cbn [structure] in maximal.
  apply wellFormed_agreeing with schema schemaProps;
    [exact (proj1 (proj2 wellFormed))
    | exact (propsAgree_indicesDefined _ _ (proj2 (proj2 wellFormed)))
    | | |].
  - rewrite schemaIs in maximal. exact (runsMaximal_cutAtChunk _ _ _ maximal).
  - intros holeIndex. rewrite schemaIs, !holeIndices_inContext.
    cbn [holeIndices holeRuns]. rewrite !in_app_iff. cbn. tauto.
  - apply (agreesOn_sameElements (matchedIndices matchedNodes ++ []));
      [| exact agreeing].
    intros holeIndex. rewrite holeIndices_inContext. reflexivity.
Qed.

(** Both views of [runView] inside a run, in the view invariant, are
    well formed. *)
Lemma runView_wellFormed (schema : IHExp Text)
    (matchedNodes : list (Text * NonEmpty HoleIndex))
    (prefixProps schemaProps : HoleProps Filling) (nodePrefix : Text)
    (holeRun : NonEmpty HoleIndex) (doneHoles laterHoles : list HoleIndex)
    (rest : IHExp Text) :
  ViewInvariant schema
    (MkMatchState matchedNodes prefixProps schemaProps
       (InRun nodePrefix holeRun doneHoles laterHoles rest)) ->
  WellFormed (fst (runView schema matchedNodes nodePrefix doneHoles
                     prefixProps schemaProps))
  /\ WellFormed (snd (runView schema matchedNodes nodePrefix doneHoles
                        prefixProps schemaProps)).
Proof.
  intros [wellFormed [[schemaIs runIs] agreeing]].
  unfold reachedIndices in agreeing.
  cbn [stateMatchedNodes statePrefixProps stateSchemaProps statePosition]
    in *.
  unfold runView. cbn [fst snd].
  split; [exact wellFormed |].
  pose proof wellFormed as [maximal _]. cbn [structure] in maximal.
  rewrite schemaIs in maximal.
  (* The last node of the prefix view holds the matched holes. *)
  assert (lastIndices : forall holeIndex : HoleIndex,
    In holeIndex (holeIndices
                    (match rev doneHoles with
                     | [] => IChunk nodePrefix
                     | firstHole :: laterRunHoles =>
                         ICompose nodePrefix (firstHole, laterRunHoles)
                           (IChunk textUnit)
                     end))
    <-> In holeIndex doneHoles).
  { intros holeIndex. rewrite (in_rev doneHoles).
    destruct (rev doneHoles) as [| firstHole laterRunHoles];
      cbn; [tauto |].
    rewrite app_nil_r. reflexivity. }
  apply wellFormed_agreeing with schema schemaProps;
    [exact (proj1 (proj2 wellFormed))
    | exact (propsAgree_indicesDefined _ _ (proj2 (proj2 wellFormed)))
    | | |].
  - destruct (rev doneHoles) as [| firstHole laterRunHoles].
    + exact (runsMaximal_cutAtChunk _ _ _ maximal).
    + exact (runsMaximal_cutInRun _ _ _ _ _ _ maximal).
  - intros holeIndex. rewrite schemaIs, !holeIndices_inContext,
      holeIndices_ICompose, <- runIs, !in_app_iff, lastIndices,
      (in_rev doneHoles).
    tauto.
  - apply (agreesOn_sameElements (matchedIndices matchedNodes ++ doneHoles));
      [| exact agreeing].
    intros holeIndex.
    rewrite holeIndices_inContext, !in_app_iff, lastIndices. reflexivity.
Qed.

(** The props [stillEmpty] gives keep the view invariant one hole
    further on, for a hole that is empty in the schema props and not yet
    reached. *)
Lemma viewInvariant_stillEmpty (schema : IHExp Text)
    (matchedNodes : list (Text * NonEmpty HoleIndex))
    (prefixProps schemaProps : HoleProps Filling) (nodePrefix : Text)
    (holeRun : NonEmpty HoleIndex) (doneHoles : list HoleIndex)
    (hole : HoleIndex) (laterHoles : list HoleIndex) (rest : IHExp Text) :
  StateInvariant schema
    (MkMatchState matchedNodes prefixProps schemaProps
       (InRun nodePrefix holeRun doneHoles (hole :: laterHoles) rest)) ->
  IsEmpty hole schemaProps ->
  ViewInvariant schema
    (MkMatchState matchedNodes
       (fst (stillEmpty hole prefixProps schemaProps))
       (snd (stillEmpty hole prefixProps schemaProps))
       (InRun nodePrefix holeRun (hole :: doneHoles) laterHoles rest)).
Proof.
  intros [[wellFormed [[schemaIs runIs] agreeing]] notEmpty] isEmpty.
  unfold reachedIndices in *.
  cbn [stateMatchedNodes statePrefixProps stateSchemaProps statePosition
       SchemaShape stillEmpty fst snd] in *.
  pose proof wellFormed as [_ [consistent _]].
  cbn [props] in consistent.
  destruct (proj1 (consistent hole) isEmpty) as [notFilled notPlugged].
  (* The hole was not reached, since it is still empty. *)
  assert (notReached : ~ In hole (matchedIndices matchedNodes ++ doneHoles))
    by (intros reached; exact (notEmpty hole reached isEmpty)).
  destruct (notReached_lookups _ _ _ _ agreeing notReached)
    as [_ [prefixNotFilled prefixNotPlugged]].
  split; [exact wellFormed | split; [split |]].
  - exact schemaIs.
  - cbn [rev]. rewrite <- app_assoc. exact runIs.
  - apply (agreesOn_sameElements
             (hole :: matchedIndices matchedNodes ++ doneHoles));
      [intros holeIndex; unfold reachedIndices; projections; cbn [In];
       rewrite !in_app_iff; cbn [In]; tauto |].
    apply agreesOn_add with prefixProps schemaProps; [exact agreeing | |].
    + unfold SameAt. projections.
      rewrite NatSet.member_insert, N.eqb_refl.
      unfold IsEmpty in isEmpty. rewrite isEmpty, prefixNotFilled,
        prefixNotPlugged.
      repeat split; symmetry;
        [apply (proj2 (lookups_of_kinds hole schemaProps)), notFilled
        | apply (proj1 (lookups_of_kinds hole schemaProps)), notPlugged].
    + intros otherIndex notHole.
      apply N.eqb_neq in notHole.
      unfold SameAt. projections.
      rewrite NatSet.member_insert, notHole.
      repeat split; reflexivity.
Qed.

(** A hole whose case split takes the empty branch, as the views of an
    empty hole being read ask ([V_tentativeViews]), is empty in the
    props. *)
Lemma caseHole_emptyBranch (hole : HoleIndex) (hprops : HoleProps Filling) :
  caseHole hole hprops false true (fun _ => false) (fun _ => false) = true ->
  IsEmpty hole hprops.
Proof.
  unfold IsEmpty, caseHole.
  destruct (NatSet.member hole (emptyHolesHP hprops)); [reflexivity |].
  destruct (NatMap.lookup hole (filledHolesHP hprops)); [discriminate |].
  destruct (NatMap.lookup hole (pluggedHolesHP hprops)); discriminate.
Qed.

(** Every view of a match on a well-formed schema is well formed. *)
Theorem matcherView_wellFormed (schemaExpression view : HExp Text Filling) :
  WellFormed schemaExpression -> MatcherView schemaExpression view ->
  WellFormed view.
Proof.
  intros wellFormed [state [viewPair [reached [pairOf chosenView]]]].
  pose proof (stateInvariant_reachable _ _ wellFormed reached) as invariant.
  (* Both views of the pair are well formed, so the chosen one is. *)
  enough (bothWellFormed :
            WellFormed (fst viewPair) /\ WellFormed (snd viewPair))
    by (destruct bothWellFormed, chosenView; subst view; assumption).
  destruct pairOf as
    [matchedNodes prefixProps schemaProps rest seen
    | matchedNodes prefixProps schemaProps nodePrefix holeRun doneHoles
      hole laterHoles rest
    | matchedNodes prefixProps schemaProps nodePrefix holeRun doneHoles
      hole laterHoles rest reading emptyThere
    | matchedNodes prefixProps schemaProps].
  - exact (chunkView_wellFormed _ _ _ _ _ _ (proj1 invariant)).
  - exact (runView_wellFormed _ _ _ _ _ _ _ _ _ (proj1 invariant)).
  - pose proof (caseHole_emptyBranch _ _ emptyThere) as isEmpty.
    destruct reading as [filling |];
      cbn [tentativeViews filledWith stillEmpty fst snd].
    + (* A filling read so far: the props of the step that reads it. *)
      apply (runView_wellFormed _ _ _ _ _ holeRun _ laterHoles rest).
      apply (stateInvariant_step _ _ _ invariant).
      apply S_holesNext with filling.
      unfold nextProps, caseHole. unfold IsEmpty in isEmpty.
      rewrite isEmpty. reflexivity.
    + (* No filling yet: the hole is still empty. *)
      apply (runView_wellFormed _ _ _ _ _ holeRun _ laterHoles rest).
      exact (viewInvariant_stillEmpty _ _ _ _ _ _ _ _ _ _ invariant
               isEmpty).
  - pose proof (proj1 (proj1 invariant)) as schemaWellFormed.
    split; exact schemaWellFormed.
Qed.

End Invariants.
