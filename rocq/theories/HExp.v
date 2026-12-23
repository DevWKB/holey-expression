(** * Holey expressions: structure, composition and normal form

    A translation of the library's [Data.HoleyExp.HExpInternal]: the same
    names and the same clauses, over the map and set models of
    [HoleyExp.NatMap] and [HoleyExp.NatSet]. It differs in shape only
    where Rocq needs it to:
    - a [NonEmpty] list is its head and its tail;
    - [merge] recurses structurally, and [merge_emptyEmpty],
      [merge_otherwise] and [merge_nil] prove the library's equations for
      it;
    - [normalFormInline], which the library doesn't have, is the normal
      form with the merge inside the view; [normalForm_inline] proves it
      equal to [normalForm], so that the proofs may unfold it;
    - a map's size is a [nat];
    - [caseHole] spells out the tests that the library's view patterns
      stand for;
    - [renderA], generic over an applicative, is its two uses: [render]
      (in [option]) and [renderWith] (in the identity), which share
      [pieceText], with the applicative's [pure] as an argument;
    - [mconcat] is [concatTexts], a [fold_right] of the append, as the
      Monoid class's Concatenation law makes it;
    - the local [piecesFrom] of [expressionPieces] is at the top level,
      for proofs to induct over;
    - [normalForm]'s local relabelling of a hole is [renameHole], at the
      top level, so that a renaming of an expression shares it;
    - [group] is [groupEqual], written structurally, and [sort] is the
      Stdlib's merge sort;
    - [delimiter] is a nested fixpoint: over the rest of the run, then
      over the structure.

    Type parameters: [Text] is the type of the text between holes, and
    [Filling] the type of the fillings. *)

From Stdlib Require Import NArith List Bool String.
From Stdlib Require Mergesort Orders.
From HoleyExp Require NatMap NatSet.
Import ListNotations.

Definition HoleIndex : Type := N.

(** What the structure needs of its text type [Text]: an append, a unit,
    and a test for the unit. No law is assumed; a proof that needs one
    takes it as a hypothesis. *)
Class TextMonoid (Text : Type) := {
  textAppend : Text -> Text -> Text;
  textUnit : Text;
  isUnit : Text -> bool
}.

(** What a filling needs, to stand as text between holes: the library's
    [HoleFilling], with its [fillingToText]. [Text] is the type of the
    text, and [Filling] the type of the fillings. *)
Class HoleFilling (Text Filling : Type) := {
  fillingToText : Filling -> Text
}.

(** ** Non-empty lists: a head and a tail, of type [Element] *)

Definition NonEmpty (Element : Type) : Type := (Element * list Element)%type.

Definition nonEmptyToList {Element : Type} (nonEmpty : NonEmpty Element)
  : list Element :=
  fst nonEmpty :: snd nonEmpty.

Definition nonEmptyAppend {Element : Type}
    (first second : NonEmpty Element) : NonEmpty Element :=
  (fst first, snd first ++ nonEmptyToList second).

(** Applies [attempt] to each element in order, and gives every result,
    or [None] if any attempt gives [None]: Haskell's [traverse] in
    [Maybe]. [Element] is the type of the elements, and [Result] that of
    the results. *)
Fixpoint traverseOption {Element Result : Type}
    (attempt : Element -> option Result) (elements : list Element)
  : option (list Result) :=
  match elements with
  | [] => Some []
  | element :: later =>
      match attempt element with
      | None => None
      | Some result => option_map (cons result) (traverseOption attempt later)
      end
  end.

(** When [traverseOption] succeeds, each result is what [attempt] gives
    the element in the same place. *)
Lemma traverseOption_some {Element Result : Type}
    (attempt : Element -> option Result) (elements : list Element)
    (results : list Result) :
  traverseOption attempt elements = Some results ->
  Forall2 (fun element result => attempt element = Some result)
    elements results.
Proof.
  revert results.
  induction elements as [| element later laterResults];
    intros results traversed; simpl in traversed.
  - injection traversed as noResults. subst results. constructor.
  - destruct (attempt element) as [result |] eqn:attempted;
      [| discriminate].
    destruct (traverseOption attempt later) as [restResults |];
      simpl in traversed; [| discriminate].
    injection traversed as allResults. subst results.
    constructor; [exact attempted | apply laterResults; reflexivity].
Qed.

(** [traverseOption] succeeds when [attempt] succeeds on every element. *)
Lemma traverseOption_succeeds {Element Result : Type}
    (attempt : Element -> option Result) (elements : list Element) :
  (forall element, In element elements -> attempt element <> None) ->
  exists results, traverseOption attempt elements = Some results.
Proof.
  induction elements as [| element later laterSucceeds]; intros allSucceed.
  - exists []. reflexivity.
  - simpl. destruct (attempt element) as [result |] eqn:attempted.
    + destruct laterSucceeds as [laterResults traversed].
      * intros laterElement inLater. apply allSucceed. right. exact inLater.
      * exists (result :: laterResults). rewrite traversed. reflexivity.
    + exfalso.
      apply (allSucceed element); [left; reflexivity | exact attempted].
Qed.

(** [traverseOption] fails when [attempt] fails on some element. *)
Lemma traverseOption_fails {Element Result : Type}
    (attempt : Element -> option Result) (elements : list Element) :
  (exists element, In element elements /\ attempt element = None) ->
  traverseOption attempt elements = None.
Proof.
  intros [failing [inElements failed]].
  induction elements as [| element later laterFails];
    [contradiction inElements |].
  simpl. destruct inElements as [isFailing | inLater].
  - subst element. rewrite failed. reflexivity.
  - destruct (attempt element); [| reflexivity].
    rewrite (laterFails inLater). reflexivity.
Qed.

(** ** Hole properties *)

(** The empty holes, and the filled and the plugged holes with their
    fillings. *)
Record HoleProps (Filling : Type) := MkHProps {
  emptyHolesHP : NatSet.NatSet;
  filledHolesHP : NatMap.NatMap Filling;
  pluggedHolesHP : NatMap.NatMap Filling
}.
Arguments MkHProps {Filling}.
Arguments emptyHolesHP {Filling}.
Arguments filledHolesHP {Filling}.
Arguments pluggedHolesHP {Filling}.

Section Props.
Context {Filling : Type}.

Definition emptyHoleProps : HoleProps Filling :=
  MkHProps NatSet.empty NatMap.empty NatMap.empty.

(** Keep only the holes whose index satisfies [keep]. *)
Definition restrictHP (keep : HoleIndex -> bool) (hprops : HoleProps Filling)
  : HoleProps Filling :=
  MkHProps (NatSet.filter keep (emptyHolesHP hprops))
    (NatMap.filterKeys keep (filledHolesHP hprops))
    (NatMap.filterKeys keep (pluggedHolesHP hprops)).

(** Whether an index is defined in the props: empty, filled or
    plugged. *)
Definition isDefined (holeIndex : HoleIndex) (hprops : HoleProps Filling)
  : bool :=
  NatSet.member holeIndex (emptyHolesHP hprops)
  || NatMap.member holeIndex (filledHolesHP hprops)
  || NatMap.member holeIndex (pluggedHolesHP hprops).

(** A hole index defined in the second props wins, in kind and filling. *)
Definition union (hprops1 hprops2 : HoleProps Filling) : HoleProps Filling :=
  (* Whether the second props define the index. *)
  let inRight (holeIndex : HoleIndex) : bool :=
    isDefined holeIndex hprops2 in
  (* The first props without the indices the second define. *)
  let leftOnly : HoleProps Filling :=
    restrictHP (fun holeIndex => negb (inRight holeIndex)) hprops1 in
  MkHProps (NatSet.union (emptyHolesHP hprops2) (emptyHolesHP leftOnly))
    (NatMap.union (filledHolesHP hprops2) (filledHolesHP leftOnly))
    (NatMap.union (pluggedHolesHP hprops2) (pluggedHolesHP leftOnly)).

(** Case split over a hole: empty, else filled, else plugged, else
    undefined. [Result] is the type of the result. *)
Definition caseHole {Result : Type} (holeIndex : HoleIndex)
    (hprops : HoleProps Filling) (onUndef onEmpty : Result)
    (onFilled onPlugged : Filling -> Result) : Result :=
  if NatSet.member holeIndex (emptyHolesHP hprops) then onEmpty
  else match NatMap.lookup holeIndex (filledHolesHP hprops) with
       | Some filling => onFilled filling
       | None =>
           match NatMap.lookup holeIndex (pluggedHolesHP hprops) with
           | Some filling => onPlugged filling
           | None => onUndef
           end
       end.

(** Moves an empty hole to a filled hole, with [filling]. *)
Definition emptyHole2Filled (hprops : HoleProps Filling)
    (holeIndex : HoleIndex) (filling : Filling) : HoleProps Filling :=
  MkHProps (NatSet.delete holeIndex (emptyHolesHP hprops))
    (NatMap.insert holeIndex filling (filledHolesHP hprops))
    (pluggedHolesHP hprops).

(** Moves a filled hole back to an empty hole, dropping its filling. *)
Definition filledHole2Empty (hprops : HoleProps Filling)
    (holeIndex : HoleIndex) : HoleProps Filling :=
  MkHProps (NatSet.insert holeIndex (emptyHolesHP hprops))
    (NatMap.delete holeIndex (filledHolesHP hprops))
    (pluggedHolesHP hprops).

(** Moves an empty hole to a plugged hole, with [filling]. *)
Definition emptyHole2Plugged (hprops : HoleProps Filling)
    (holeIndex : HoleIndex) (filling : Filling) : HoleProps Filling :=
  MkHProps (NatSet.delete holeIndex (emptyHolesHP hprops))
    (filledHolesHP hprops)
    (NatMap.insert holeIndex filling (pluggedHolesHP hprops)).

(** Moves a filled hole to a plugged hole, with the filling it has. Props
    with no filled hole at the index are unchanged. *)
Definition filledHole2Plugged (holeIndex : HoleIndex)
    (hprops : HoleProps Filling) : HoleProps Filling :=
  match NatMap.lookup holeIndex (filledHolesHP hprops) with
  | None => hprops
  | Some filling =>
      MkHProps (emptyHolesHP hprops)
        (NatMap.delete holeIndex (filledHolesHP hprops))
        (NatMap.insert holeIndex filling (pluggedHolesHP hprops))
  end.

End Props.

(** ** Expressions *)

(** A chunk, or a chunk followed by a run of holes and the rest. *)
Inductive IHExp (Text : Type) : Type :=
| IChunk (chunk : Text)
| ICompose (prefix : Text) (holeRun : NonEmpty HoleIndex) (rest : IHExp Text).
Arguments IChunk {Text}.
Arguments ICompose {Text}.

Record HExp (Text Filling : Type) := MkHExp {
  structure : IHExp Text;
  props : HoleProps Filling
}.
Arguments MkHExp {Text Filling}.
Arguments structure {Text Filling}.
Arguments props {Text Filling}.

Section Structure.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}.

(** Composition of structures: a run whose prefix is the unit joins the
    run before it. *)
Fixpoint composeStructure (left right : IHExp Text) : IHExp Text :=
  match left, right with
  | IChunk leftChunk, IChunk rightChunk =>
      IChunk (textAppend leftChunk rightChunk)
  | IChunk leftChunk, ICompose prefix holeRun rest =>
      ICompose (textAppend leftChunk prefix) holeRun rest
  | ICompose prefix holeRun rest, _ =>
      match composeStructure rest right with
      | ICompose nextPrefix nextRun nextRest =>
          if isUnit nextPrefix
          then ICompose prefix (nonEmptyAppend holeRun nextRun) nextRest
          else ICompose prefix holeRun (ICompose nextPrefix nextRun nextRest)
      | composed => ICompose prefix holeRun composed
      end
  end.

(** Composition of expressions: the right one decides a shared index. *)
Definition compose (left right : HExp Text Filling) : HExp Text Filling :=
  MkHExp (composeStructure (structure left) (structure right))
    (union (props left) (props right)).

Definition chunk (text : Text) : HExp Text Filling :=
  MkHExp (IChunk text) emptyHoleProps.

Definition emptyExp : HExp Text Filling := chunk textUnit.

(** The structure of a single hole. *)
Definition singleHole (holeIndex : HoleIndex) : IHExp Text :=
  ICompose textUnit (holeIndex, []) (IChunk textUnit).

Definition empty (holeIndex : HoleIndex) : HExp Text Filling :=
  MkHExp (singleHole holeIndex)
    (MkHProps (NatSet.insert holeIndex NatSet.empty) NatMap.empty
       NatMap.empty).

Definition filled (holeIndex : HoleIndex) (filling : Filling)
  : HExp Text Filling :=
  MkHExp (singleHole holeIndex)
    (MkHProps NatSet.empty (NatMap.insert holeIndex filling NatMap.empty)
       NatMap.empty).

Definition plugged (holeIndex : HoleIndex) (filling : Filling)
  : HExp Text Filling :=
  MkHExp (singleHole holeIndex)
    (MkHProps NatSet.empty NatMap.empty
       (NatMap.insert holeIndex filling NatMap.empty)).

Fixpoint holeRuns (subStructure : IHExp Text) : list (NonEmpty HoleIndex) :=
  match subStructure with
  | IChunk _ => []
  | ICompose _ holeRun rest => holeRun :: holeRuns rest
  end.

Definition holeIndices (subStructure : IHExp Text) : list HoleIndex :=
  flat_map nonEmptyToList (holeRuns subStructure).

(** The top-level composition; the expression after the first run keeps
    only the holes it uses. *)
Definition decompose (expression : HExp Text Filling)
  : option (Text * NonEmpty HoleIndex * HExp Text Filling) :=
  match structure expression with
  | ICompose prefix holeRun rest =>
      (* The holes of the structure after the first run. *)
      let holesAfterFirstRun : NatSet.NatSet :=
        NatSet.fromList (holeIndices rest) in
      Some (prefix, holeRun,
            MkHExp rest
              (restrictHP
                 (fun holeIndex => NatSet.member holeIndex holesAfterFirstRun)
                 (props expression)))
  | IChunk _ => None
  end.

End Structure.

(* Haskell declares no fixity for these, so they are left-associative,
   as Haskell's default is. *)
Infix ">+>" := composeStructure (at level 50, left associativity).
Infix "+>" := compose (at level 50, left associativity).

(** Map [change] over the fillings, into fillings of type [Result]. *)
Definition fmap {Text Filling Result : Type} (change : Filling -> Result)
    (expression : HExp Text Filling) : HExp Text Result :=
  MkHExp (structure expression)
    (MkHProps (emptyHolesHP (props expression))
       (NatMap.map change (filledHolesHP (props expression)))
       (NatMap.map change (pluggedHolesHP (props expression)))).

(** ** Hole operations

    Each one changes only the props: the structure stays as it is. *)

Section HoleOperations.
Context {Text Filling : Type}.

(** Fills a hole with [Some filling], or empties it with [None]. Gives
    [None] for a plugged or undefined hole. *)
Definition update (expression : HExp Text Filling) (holeIndex : HoleIndex)
    (maybeFilling : option Filling) : option (HExp Text Filling) :=
  (* The props of the expression, which every case reads. *)
  let hprops : HoleProps Filling := props expression in
  match maybeFilling with
  | None =>
      caseHole holeIndex hprops None (Some expression)
        (fun _ =>
           Some (MkHExp (structure expression)
                   (filledHole2Empty hprops holeIndex)))
        (fun _ => None)
  | Some filling =>
      caseHole holeIndex hprops None
        (Some (MkHExp (structure expression)
                 (emptyHole2Filled hprops holeIndex filling)))
        (fun _ =>
           Some (MkHExp (structure expression)
                   (MkHProps (emptyHolesHP hprops)
                      (NatMap.insert holeIndex filling
                         (filledHolesHP hprops))
                      (pluggedHolesHP hprops))))
        (fun _ => None)
  end.

(** Like [update], but keeps the filling of a hole already filled. *)
Definition place (expression : HExp Text Filling) (holeIndex : HoleIndex)
    (filling : Filling) : option (HExp Text Filling) :=
  (* The props of the expression, which every case reads. *)
  let hprops : HoleProps Filling := props expression in
  caseHole holeIndex hprops None
    (Some (MkHExp (structure expression)
             (emptyHole2Filled hprops holeIndex filling)))
    (fun _ => Some expression)
    (fun _ => None).

(** Plugs an empty hole with [filling]. Gives [None] for any other hole. *)
Definition plug (expression : HExp Text Filling) (holeIndex : HoleIndex)
    (filling : Filling) : option (HExp Text Filling) :=
  (* The props of the expression, which every case reads. *)
  let hprops : HoleProps Filling := props expression in
  caseHole holeIndex hprops None
    (Some (MkHExp (structure expression)
             (emptyHole2Plugged hprops holeIndex filling)))
    (fun _ => None)
    (fun _ => None).

(** Plugs a filled hole with its filling. Gives [None] for any other
    hole. *)
Definition commit (expression : HExp Text Filling) (holeIndex : HoleIndex)
  : option (HExp Text Filling) :=
  (* The props of the expression, which every case reads. *)
  let hprops : HoleProps Filling := props expression in
  caseHole holeIndex hprops None None
    (fun _ =>
       Some (MkHExp (structure expression)
               (filledHole2Plugged holeIndex hprops)))
    (fun _ => None).

(** Plugs every empty hole with the filling [plugFunction] gives it, when
    the expression has no filled hole and every empty hole gets a
    filling. The plug function is given the empty holes in ascending
    order. *)
Definition plugAll (expression : HExp Text Filling)
    (plugFunction : list HoleIndex -> HoleIndex -> option Filling)
  : option (HExp Text Filling) :=
  (* The props of the expression, which every case reads. *)
  let hprops : HoleProps Filling := props expression in
  (* The empty holes, ascending: what the plug function is given. *)
  let emptyIndices : list HoleIndex :=
    NatSet.toAscList (emptyHolesHP hprops) in
  (* An empty hole with the filling the plug function gives it. *)
  let fillingFor (holeIndex : HoleIndex) : option (HoleIndex * Filling) :=
    option_map (pair holeIndex) (plugFunction emptyIndices holeIndex) in
  (* The expression with the new plugs, and no empty hole left. *)
  let plugEvery (newPlugs : list (HoleIndex * Filling))
    : HExp Text Filling :=
    MkHExp (structure expression)
      (MkHProps NatSet.empty (filledHolesHP hprops)
         (NatMap.union (NatMap.fromList newPlugs) (pluggedHolesHP hprops))) in
  if NatMap.null (filledHolesHP hprops)
  then option_map plugEvery (traverseOption fillingFor emptyIndices)
  else None.

(** Plugs every empty hole that [plugFunction] gives a filling for, and
    leaves the other holes as they are. The plug function is given the
    empty holes in ascending order. *)
Definition plugSome (expression : HExp Text Filling)
    (plugFunction : list HoleIndex -> HoleIndex -> option Filling)
  : HExp Text Filling :=
  (* The props of the expression, which every case reads. *)
  let hprops : HoleProps Filling := props expression in
  (* The empty holes, ascending: what the plug function is given. *)
  let emptyIndices : list HoleIndex :=
    NatSet.toAscList (emptyHolesHP hprops) in
  (* The props with one more hole plugged, if it gets a filling. *)
  let plugOne (propsSoFar : HoleProps Filling) (holeIndex : HoleIndex)
    : HoleProps Filling :=
    match plugFunction emptyIndices holeIndex with
    | None => propsSoFar
    | Some filling => emptyHole2Plugged propsSoFar holeIndex filling
    end in
  MkHExp (structure expression) (fold_left plugOne emptyIndices hprops).

(** Plugs every filled hole with its filling. Empty holes stay empty. *)
Definition commitAll (expression : HExp Text Filling) : HExp Text Filling :=
  (* The props of the expression, which every case reads. *)
  let hprops : HoleProps Filling := props expression in
  MkHExp (structure expression)
    (MkHProps (emptyHolesHP hprops) NatMap.empty
       (NatMap.union (filledHolesHP hprops) (pluggedHolesHP hprops))).

End HoleOperations.

(** ** Normal form *)

(** A hole as equality sees it. *)
Inductive NHole (Filling : Type) : Type :=
| NEmpty (holeIndex : HoleIndex)
| NFilled (holeIndex : HoleIndex) (filling : Filling)
| NPlugged (holeIndex : HoleIndex) (filling : Filling)
| NUndef (holeIndex : HoleIndex).
Arguments NEmpty {Filling}.
Arguments NFilled {Filling}.
Arguments NPlugged {Filling}.
Arguments NUndef {Filling}.

(** A hole with its index renamed by [renameIndex], and its kind and
    filling kept. *)
Definition renameHole {Filling : Type} (renameIndex : HoleIndex -> HoleIndex)
    (hole : NHole Filling) : NHole Filling :=
  match hole with
  | NEmpty holeIndex => NEmpty (renameIndex holeIndex)
  | NFilled holeIndex filling => NFilled (renameIndex holeIndex) filling
  | NPlugged holeIndex filling => NPlugged (renameIndex holeIndex) filling
  | NUndef holeIndex => NUndef (renameIndex holeIndex)
  end.

(** An expression as equality sees it. *)
Inductive NExp (Text Filling : Type) : Type :=
| NChunk (chunk : Text)
| NCompose (prefix : Text) (holes : list (NHole Filling))
    (rest : NExp Text Filling).
Arguments NChunk {Text Filling}.
Arguments NCompose {Text Filling}.

Section NormalForm.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}.

(** Drops an empty hole that directly follows a kept empty hole;
    [afterEmpty] says whether the last kept hole was empty. *)
Fixpoint mergeAfter (afterEmpty : bool) (holes : list (NHole Filling))
  : list (NHole Filling) :=
  match holes with
  | [] => []
  | NEmpty holeIndex :: later =>
      if afterEmpty then mergeAfter true later
      else NEmpty holeIndex :: mergeAfter true later
  | other :: later => other :: mergeAfter false later
  end.

(** Merges consecutive empty holes into the first of them. *)
Definition merge (holes : list (NHole Filling)) : list (NHole Filling) :=
  mergeAfter false holes.

Lemma merge_nil : merge [] = [].
Proof. reflexivity. Qed.

Lemma merge_emptyEmpty (first second : HoleIndex)
    (later : list (NHole Filling)) :
  merge (NEmpty first :: NEmpty second :: later)
  = merge (NEmpty first :: later).
Proof. reflexivity. Qed.

(** Whether the library's first [merge] equation does not apply. *)
Definition notBothEmpty (hole : NHole Filling) (later : list (NHole Filling))
  : Prop :=
  match hole, later with
  | NEmpty _, NEmpty _ :: _ => False
  | _, _ => True
  end.

Lemma merge_otherwise (hole : NHole Filling) (later : list (NHole Filling)) :
  notBothEmpty hole later -> merge (hole :: later) = hole :: merge later.
Proof.
  unfold merge. intros notBoth.
  destruct hole as [holeIndex | holeIndex filling | holeIndex filling
                   | holeIndex]; try reflexivity.
  destruct later as [| [laterIndex | laterIndex laterFilling
                        | laterIndex laterFilling | laterIndex] laterRest];
    simpl in *; try reflexivity; contradiction.
Qed.

Definition holeIndexOf (hole : NHole Filling) : HoleIndex :=
  match hole with
  | NEmpty holeIndex => holeIndex
  | NFilled holeIndex _ => holeIndex
  | NPlugged holeIndex _ => holeIndex
  | NUndef holeIndex => holeIndex
  end.

(** The kind of a hole, as equality sees it: the library's [holeKind]. *)
Definition holeKind (hprops : HoleProps Filling) (holeIndex : HoleIndex)
  : NHole Filling :=
  caseHole holeIndex hprops (NUndef holeIndex) (NEmpty holeIndex)
    (NFilled holeIndex) (NPlugged holeIndex).

(** A case split over a hole is one over its kind. [Result] is the type
    of the result. *)
Lemma caseHole_kind {Result : Type} (hole : HoleIndex)
    (hprops : HoleProps Filling) (onUndef onEmpty : Result)
    (onFilled onPlugged : Filling -> Result) :
  caseHole hole hprops onUndef onEmpty onFilled onPlugged
  = match holeKind hprops hole with
    | NUndef _ => onUndef
    | NEmpty _ => onEmpty
    | NFilled _ filling => onFilled filling
    | NPlugged _ filling => onPlugged filling
    end.
Proof.
  unfold holeKind, caseHole.
  destruct (NatSet.member hole (emptyHolesHP hprops)); [reflexivity |].
  destruct (NatMap.lookup hole (filledHolesHP hprops)); [reflexivity |].
  destruct (NatMap.lookup hole (pluggedHolesHP hprops)); reflexivity.
Qed.

(** Whether an index is an empty hole in [hprops], as [holeKind] decides
    it: the library's [isEmptyHole]. *)
Definition isEmptyHole (hprops : HoleProps Filling) (holeIndex : HoleIndex)
  : bool :=
  NatSet.member holeIndex (emptyHolesHP hprops).

(** The holes after the last kept one, [keptIndex], without each empty
    hole that follows an empty kept hole. It compares with the hole kept,
    so that a whole stretch merges, not only pairs. *)
Fixpoint keepAfter (hprops : HoleProps Filling) (keptIndex : HoleIndex)
    (laterIndices : list HoleIndex) : list HoleIndex :=
  match laterIndices with
  | [] => []
  | holeIndex :: afterIndices =>
      if isEmptyHole hprops keptIndex && isEmptyHole hprops holeIndex
      then keepAfter hprops keptIndex afterIndices
      else holeIndex :: keepAfter hprops holeIndex afterIndices
  end.

(** A run with each stretch of empty holes merged into its first. The
    first hole is always kept, so the run stays non-empty. *)
Definition mergeRun (hprops : HoleProps Filling)
    (holeRun : NonEmpty HoleIndex) : NonEmpty HoleIndex :=
  (fst holeRun, keepAfter hprops (fst holeRun) (snd holeRun)).

(** The structure from here on, run by run, each run merged. *)
Fixpoint mergeFrom (hprops : HoleProps Filling) (subStructure : IHExp Text)
  : IHExp Text :=
  match subStructure with
  | IChunk chunkText => IChunk chunkText
  | ICompose prefix holeRun structureAfterRun =>
      ICompose prefix (mergeRun hprops holeRun)
        (mergeFrom hprops structureAfterRun)
  end.

(** The expression with each stretch of consecutive empty holes in a run
    merged into its first hole, as the normal form merges them. The
    indices are kept, and an empty index that no longer occurs leaves the
    props. *)
Definition normalize (expression : HExp Text Filling) : HExp Text Filling :=
  let hprops : HoleProps Filling := props expression in
  (* The structure with every run merged. *)
  let structureMerged : IHExp Text := mergeFrom hprops (structure expression) in
  (* The indices that occur in the merged structure. *)
  let indicesMerged : NatSet.NatSet :=
    NatSet.fromList (holeIndices structureMerged) in
  (* Whether an index still occurs once the runs are merged. *)
  let stillOccurs (holeIndex : HoleIndex) : bool :=
    NatSet.member holeIndex indicesMerged in
  MkHExp structureMerged
    (MkHProps (NatSet.filter stillOccurs (emptyHolesHP hprops))
       (filledHolesHP hprops) (pluggedHolesHP hprops)).

(** [labels] with [holeIndex] given the next label, its rank among the
    indices labelled so far, unless it has one already. *)
Definition addLabel (labels : NatMap.NatMap HoleIndex)
    (holeIndex : HoleIndex) : NatMap.NatMap HoleIndex :=
  if NatMap.member holeIndex labels then labels
  else NatMap.insert holeIndex (N.of_nat (NatMap.size labels)) labels.

(** Each index of [indices] labelled by its rank in order of first
    occurrence: the normal form's renumbering. *)
Definition labelTable (indices : list HoleIndex)
  : NatMap.NatMap HoleIndex :=
  fold_left addLabel indices NatMap.empty.

(** The inline normal form: each run's holes merged inside the view, and
    indices renumbered by first occurrence in the merged runs. The library
    has no such function: it is what [normalForm] computed before
    [normalize] did the merge, and [normalForm_inline] proves the two
    equal, so that proofs may unfold either. *)
Definition normalFormInline (expression : HExp Text Filling)
  : NExp Text Filling :=
  (* The expression's props. *)
  let hprops : HoleProps Filling := props expression in
  (* A run's holes, with their kinds, merged. *)
  let run (holeRun : NonEmpty HoleIndex) : list (NHole Filling) :=
    merge (List.map (holeKind hprops) (nonEmptyToList holeRun)) in
  (* Each index's new label: its rank in order of first occurrence. *)
  let table : NatMap.NatMap HoleIndex :=
    labelTable
      (flat_map (fun holeRun => List.map holeIndexOf (run holeRun))
         (holeRuns (structure expression))) in
  (* The new label of an index. *)
  let new (holeIndex : HoleIndex) : HoleIndex :=
    match NatMap.lookup holeIndex table with
    | Some label => label
    | None => holeIndex
    end in
  (* The structure, run by run, each run merged and relabelled. *)
  let fix go (subStructure : IHExp Text) : NExp Text Filling :=
    match subStructure with
    | IChunk chunkText => NChunk chunkText
    | ICompose prefix holeRun rest =>
        NCompose prefix (List.map (renameHole new) (run holeRun)) (go rest)
    end in
  go (structure expression).

(** The normal form of an expression: [normalize], with each hole's kind
    and its index renumbered by first occurrence. The merge of empty holes
    is [normalize]'s alone. *)
Definition normalForm (expression : HExp Text Filling) : NExp Text Filling :=
  (* The expression, normalized. *)
  let expNormalized : HExp Text Filling := normalize expression in
  (* The normalized expression's props. *)
  let hprops : HoleProps Filling := props expNormalized in
  (* Each index's new label: its rank in order of first occurrence. *)
  let table : NatMap.NatMap HoleIndex :=
    labelTable (holeIndices (structure expNormalized)) in
  (* The new label of an index. *)
  let new (holeIndex : HoleIndex) : HoleIndex :=
    match NatMap.lookup holeIndex table with
    | Some label => label
    | None => holeIndex
    end in
  (* The structure, run by run, each hole with its kind and relabelled. *)
  let fix viewFrom (subStructure : IHExp Text) : NExp Text Filling :=
    match subStructure with
    | IChunk chunkText => NChunk chunkText
    | ICompose prefix holeRun structureAfterRun =>
        NCompose prefix
          (List.map (renameHole new)
             (List.map (holeKind hprops) (nonEmptyToList holeRun)))
          (viewFrom structureAfterRun)
    end in
  viewFrom (structure expNormalized).

End NormalForm.

(** ** Hole queries

    The holes an expression's props define, by kind, as the library's
    [emptyHoles], [filledHoles], [pluggedHoles] and [allHoles] list
    them. *)

Section HoleQueries.
Context {Text Filling : Type}.

(** The empty holes of [expression], in ascending order. *)
Definition emptyHoles (expression : HExp Text Filling) : list HoleIndex :=
  NatSet.toAscList (emptyHolesHP (props expression)).

(** The filled holes of [expression], in ascending order. *)
Definition filledHoles (expression : HExp Text Filling) : list HoleIndex :=
  NatMap.keys (filledHolesHP (props expression)).

(** The plugged holes of [expression], in ascending order. *)
Definition pluggedHoles (expression : HExp Text Filling) : list HoleIndex :=
  NatMap.keys (pluggedHolesHP (props expression)).

(** Every hole of [expression]: the empty ones, then the filled, then the
    plugged. *)
Definition allHoles (expression : HExp Text Filling) : list HoleIndex :=
  emptyHoles expression ++ filledHoles expression ++ pluggedHoles expression.

End HoleQueries.

(** ** Rendering

    The text of an expression, as the library's [render] and
    [renderWith] give it. *)

(** How [render] treats a filled hole. *)
Inductive FilledAs : Type :=
(** A filled hole has no text yet. *)
| FilledAsHole
(** A filled hole gives the text of its filling, as a plugged one does. *)
| FilledAsPlugged.

(** A piece of an expression, in reading order. *)
Inductive Piece (Text Filling : Type) : Type :=
(** A chunk of text. *)
| ChunkPiece (chunkText : Text)
(** A hole, with its kind. *)
| HolePiece (hole : NHole Filling).
Arguments ChunkPiece {Text Filling}.
Arguments HolePiece {Text Filling}.

Section Rendering.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}
  `{HoleFilling Text Filling}.

(** The pieces of [subStructure], in reading order, each hole with its
    kind in [hprops]: the library's local [piecesFrom]. *)
Fixpoint piecesFrom (hprops : HoleProps Filling) (subStructure : IHExp Text)
  : list (Piece Text Filling) :=
  match subStructure with
  | IChunk chunkText => [ChunkPiece chunkText]
  | ICompose prefix holeRun rest =>
      ChunkPiece prefix
      :: List.map (fun holeIndex => HolePiece (holeKind hprops holeIndex))
           (nonEmptyToList holeRun)
      ++ piecesFrom hprops rest
  end.

(** The chunks and holes of [expression], in reading order, each hole
    with its kind. *)
Definition expressionPieces (expression : HExp Text Filling)
  : list (Piece Text Filling) :=
  piecesFrom (props expression) (structure expression).

(** The text of [piece], through [withText], or [placeholder i] for a
    hole [i] that has no text in [mode]: the library's local [pieceText]
    of [renderA], with the applicative's [pure] as [withText]. [Result]
    is the type of the result. *)
Definition pieceText {Result : Type} (withText : Text -> Result)
    (placeholder : HoleIndex -> Result) (mode : FilledAs)
    (piece : Piece Text Filling) : Result :=
  match piece with
  | ChunkPiece chunkText => withText chunkText
  | HolePiece (NEmpty holeIndex) => placeholder holeIndex
  | HolePiece (NFilled holeIndex filling) =>
      match mode with
      | FilledAsHole => placeholder holeIndex
      | FilledAsPlugged => withText (fillingToText filling)
      end
  | HolePiece (NPlugged _ filling) => withText (fillingToText filling)
  | HolePiece (NUndef holeIndex) => placeholder holeIndex
  end.

(** [texts] joined in order: the library's [mconcat]. *)
Definition concatTexts (texts : list Text) : Text :=
  fold_right textAppend textUnit texts.

(** The text of [expression]: its chunks and the texts of its holes, in
    order. [None] if a hole is empty or undefined, or filled under
    [FilledAsHole]. *)
Definition render (mode : FilledAs) (expression : HExp Text Filling)
  : option Text :=
  option_map concatTexts
    (traverseOption (pieceText Some (fun _ => None) mode)
       (expressionPieces expression)).

(** The text of [expression], with [placeholder i] in place of each hole
    [i] that [render] gives no text for. *)
Definition renderWith (mode : FilledAs) (placeholder : HoleIndex -> Text)
    (expression : HExp Text Filling) : Text :=
  concatTexts
    (List.map (pieceText (fun text => text) placeholder mode)
       (expressionPieces expression)).

End Rendering.

(** ** Schema analysis

    The library's [repeatedHoles], [delimiter], [ambiguousHoles] and
    [isLinearDelimited]: what keeps a schema from matching structurally. *)

(** Hole indices in ascending order, by [N.leb]: the order the Stdlib's
    merge sort needs. *)
Module HoleIndexOrder <: Orders.TotalLeBool.
  (** The type of the elements: hole indices. *)
  Definition t : Type := HoleIndex.
  (** Less than or equal, as a test. *)
  Definition leb : HoleIndex -> HoleIndex -> bool := N.leb.
  (** Any two indices are ordered one way or the other. *)
  Theorem leb_total (first second : HoleIndex) :
    leb first second = true \/ leb second first = true.
  Proof.
    unfold leb. rewrite !N.leb_le. apply N.le_ge_cases.
  Qed.
End HoleIndexOrder.

(** The Stdlib's merge sort, over hole indices: the library's [sort]. *)
Module HoleIndexSort := Mergesort.Sort HoleIndexOrder.

(** [indices] cut into runs of equal neighbours, each the run's first
    element and the rest of the run: the library's [group]. *)
Fixpoint groupEqual (indices : list HoleIndex) : list (NonEmpty HoleIndex) :=
  match indices with
  | [] => []
  | holeIndex :: later =>
      match groupEqual later with
      | (groupHead, groupTail) :: laterGroups =>
          if N.eqb holeIndex groupHead
          then (holeIndex, groupHead :: groupTail) :: laterGroups
          else (holeIndex, []) :: (groupHead, groupTail) :: laterGroups
      | [] => [(holeIndex, [])]
      end
  end.

(** The index of [indexGroup], if it holds two or more. *)
Definition repeatedIndex (indexGroup : NonEmpty HoleIndex) : list HoleIndex :=
  match snd indexGroup with
  | [] => []
  | _ :: _ => [fst indexGroup]
  end.

Section SchemaAnalysis.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}
  `{HoleFilling Text Filling}.

(** The hole indices that occur more than once in [expression],
    ascending. *)
Definition repeatedHoles (expression : HExp Text Filling) : list HoleIndex :=
  flat_map repeatedIndex
    (groupEqual (HoleIndexSort.sort (holeIndices (structure expression)))).

(** The literal ending the filling of an empty hole followed by the holes
    [laterHoles] of its run and the structure [rest]: the first literal
    that is not the unit. [None] if an empty or undefined hole comes
    first; at the end of the expression, its last chunk. *)
Fixpoint delimiter (hprops : HoleProps Filling)
    (laterHoles : list HoleIndex) (rest : IHExp Text) {struct rest}
  : option Text :=
  (* The delimiter from the holes [runHoles] of the run on. *)
  let fix inRun (runHoles : list HoleIndex) : option Text :=
    match runHoles with
    | holeIndex :: afterHole =>
        (* The filling's text, or what follows if that is the unit. *)
        let literalOr (filling : Filling) : option Text :=
          if isUnit (fillingToText filling) then inRun afterHole
          else Some (fillingToText filling) in
        caseHole holeIndex hprops None None literalOr literalOr
    | [] =>
        match rest with
        | IChunk chunkText => Some chunkText
        | ICompose prefix holeRun afterNode =>
            if isUnit prefix
            then delimiter hprops (nonEmptyToList holeRun) afterNode
            else Some prefix
        end
    end in
  inRun laterHoles.

(** The search for a delimiter after the hole [hole], at the holes of
    its run still to come. *)
Lemma delimiter_cons (hprops : HoleProps Filling) (hole : HoleIndex)
    (afterHole : list HoleIndex) (rest : IHExp Text) :
  delimiter hprops (hole :: afterHole) rest
  = caseHole hole hprops None None
      (fun filling => if isUnit (fillingToText filling)
                      then delimiter hprops afterHole rest
                      else Some (fillingToText filling))
      (fun filling => if isUnit (fillingToText filling)
                      then delimiter hprops afterHole rest
                      else Some (fillingToText filling)).
Proof. destruct rest; reflexivity. Qed.

(** The search for a delimiter at the end of a run, before a node. *)
Lemma delimiter_nil_compose (hprops : HoleProps Filling) (prefix : Text)
    (holeRun : NonEmpty HoleIndex) (afterNode : IHExp Text) :
  delimiter hprops [] (ICompose prefix holeRun afterNode)
  = if isUnit prefix
    then delimiter hprops (nonEmptyToList holeRun) afterNode
    else Some prefix.
Proof. reflexivity. Qed.

(** The empty holes of [expression], in reading order, that have no
    delimiter: no non-empty literal comes before the next empty hole.
    Exact when no empty index repeats: then [matchIncremental] fails at
    the first of them as soon as it reaches it. With a repeated empty
    index it can list holes the matcher reads: the match fills every
    occurrence of an index when it fills the first, so it reads a later
    occurrence as a literal, which can also delimit the hole before it.
    Such a later occurrence is listed all the same, since matching
    respects equality only on schemas with none listed: [$1()-$1()$3()],
    whose second 1 is listed, is equal to [$1()-$1()], and the two match
    differently. A repeated filled or plugged index changes nothing. *)
Definition ambiguousHoles (expression : HExp Text Filling) : list HoleIndex :=
  let hprops : HoleProps Filling := props expression in
  (* Whether the hole at [holeIndex] is empty. *)
  let isEmpty (holeIndex : HoleIndex) : bool :=
    caseHole holeIndex hprops false true (fun _ => false) (fun _ => false) in
  (* The ambiguous holes among [runHoles], the rest of a run before
     [rest]. *)
  let fix inRun (runHoles : list HoleIndex) (rest : IHExp Text)
    : list HoleIndex :=
    match runHoles with
    | [] => []
    | holeIndex :: afterHole =>
        (* Whether no literal ends the hole's filling. *)
        let noDelimiter : bool :=
          match delimiter hprops afterHole rest with
          | None => true
          | Some _ => false
          end in
        if isEmpty holeIndex && noDelimiter
        then holeIndex :: inRun afterHole rest
        else inRun afterHole rest
    end in
  (* The ambiguous holes of [subStructure]. *)
  let fix fromNode (subStructure : IHExp Text) : list HoleIndex :=
    match subStructure with
    | IChunk _ => []
    | ICompose _ holeRun rest =>
        inRun (nonEmptyToList holeRun) rest ++ fromNode rest
    end in
  fromNode (structure expression).

(** Whether [expression] has no repeated and no ambiguous holes. *)
Definition isLinearDelimited (expression : HExp Text Filling) : bool :=
  match repeatedHoles expression, ambiguousHoles expression with
  | [], [] => true
  | _, _ => false
  end.

End SchemaAnalysis.

(** ** Worked examples

    Each one is also evaluated against the Haskell library, with the same
    expected value, to catch a misreading of it. *)

Local Open Scope string_scope.
Local Open Scope N_scope.

(** Strings as the text between holes, for the worked examples, here
    and in the files that import this one. *)
#[export] Instance stringTextMonoid : TextMonoid string := {
  textAppend := String.append;
  textUnit := "";
  isUnit := fun text => String.eqb text ""
}.

(** String fillings, which stand as their own text. *)
#[export] Instance stringHoleFilling : HoleFilling string string := {
  fillingToText := fun filling => filling
}.

Definition StringExp : Type := HExp string string.

Example runs_join_across_a_unit_prefix :
  holeRuns (structure (empty 1 +> empty 2 : StringExp)) = [(1, [2])].
Proof. reflexivity. Qed.

Example empty_holes_merge :
  normalForm (empty 1 +> empty 2 : StringExp)
  = NCompose "" [NEmpty 0] (NChunk "").
Proof. reflexivity. Qed.

Example right_side_decides :
  normalForm (filled 1 "a" +> empty 1 : StringExp)
  = NCompose "" [NEmpty 0] (NChunk "").
Proof. reflexivity. Qed.

Example decompose_keeps_holes_after_first_run :
  match decompose
          (chunk "a" +> filled 1 "x" +> chunk "b" +> empty 2 : StringExp)
  with
  | Some (_, _, expAfterFirstRun) =>
      (filledHoles expAfterFirstRun, emptyHoles expAfterFirstRun)
  | None => ([], [])
  end
  = ([], [2]).
Proof. reflexivity. Qed.

Example normalize_merges_a_stretch :
  let expNormalized : StringExp :=
    normalize (chunk "a" +> empty 1 +> chunk "-" +> empty 2 +> empty 3) in
  (structure expNormalized,
   NatSet.toAscList (emptyHolesHP (props expNormalized)))
  = (ICompose "a" (1, []) (ICompose "-" (2, []) (IChunk "")), [1; 2]).
Proof. reflexivity. Qed.

Example relabel_by_first_occurrence :
  normalForm ((empty 5 +> chunk "x") +> filled 3 "a" : StringExp)
  = NCompose "" [NEmpty 0] (NCompose "x" [NFilled 1 "a"] (NChunk "")).
Proof. reflexivity. Qed.

(** What the hole operations change: the empty holes, and the filled and
    the plugged holes with their fillings, each in ascending order. *)
Definition propsView (expression : StringExp)
  : list HoleIndex * list (HoleIndex * string) * list (HoleIndex * string) :=
  (NatSet.toAscList (emptyHolesHP (props expression)),
   NatMap.entries (filledHolesHP (props expression)),
   NatMap.entries (pluggedHolesHP (props expression))).

(** A plug function that gives hole 1 the filling "a", and every other
    hole "b". *)
Definition letterFor (_ : list HoleIndex) (holeIndex : HoleIndex)
  : option string :=
  Some (if N.eqb holeIndex 1 then "a" else "b").

(** A plug function that gives hole 1 the filling "a", and no other hole
    a filling. *)
Definition onlyHoleOne (_ : list HoleIndex) (holeIndex : HoleIndex)
  : option string :=
  if N.eqb holeIndex 1 then Some "a" else None.

(** [update] fills an empty hole, and gives a filled hole a new
    filling. *)
Example update_fills_and_refills :
  (option_map propsView (update (empty 1 +> chunk "x") 1 (Some "a")),
   option_map propsView (update (filled 1 "a") 1 (Some "b")))
  = (Some ([], [(1, "a")], []), Some ([], [(1, "b")], [])).
Proof. reflexivity. Qed.

(** [update] with no filling empties a filled hole. *)
Example update_empties_a_filled_hole :
  option_map propsView (update (filled 1 "a" +> empty 2) 1 None)
  = Some ([1; 2], [], []).
Proof. reflexivity. Qed.

(** [update] gives nothing for a plugged hole or an undefined index. *)
Example update_rejects_plugged_and_undefined_holes :
  (option_map propsView (update (plugged 1 "a") 1 (Some "b")),
   option_map propsView (update (empty 1) 2 (Some "b")))
  = (None, None).
Proof. reflexivity. Qed.

(** [place] leaves a filled hole's filling as it is. *)
Example place_keeps_the_old_filling :
  option_map propsView (place (filled 1 "a") 1 "b")
  = Some ([], [(1, "a")], []).
Proof. reflexivity. Qed.

(** [plug] plugs an empty hole, and gives nothing for a filled one. *)
Example plug_plugs_only_an_empty_hole :
  (option_map propsView (plug (empty 1) 1 "a"),
   option_map propsView (plug (filled 1 "a") 1 "b"))
  = (Some ([], [], [(1, "a")]), None).
Proof. reflexivity. Qed.

(** [commit] plugs a filled hole with its filling, and gives nothing
    for an empty one. *)
Example commit_plugs_only_a_filled_hole :
  (option_map propsView (commit (filled 1 "a" +> empty 2) 1),
   option_map propsView (commit (empty 2) 2))
  = (Some ([2], [], [(1, "a")]), None).
Proof. reflexivity. Qed.

(** [plugAll] plugs every empty hole, and keeps the plugged ones. *)
Example plugAll_plugs_every_empty_hole :
  option_map propsView
    (plugAll (empty 1 +> chunk "x" +> empty 2 +> plugged 3 "c") letterFor)
  = Some ([], [], [(1, "a"); (2, "b"); (3, "c")]).
Proof. reflexivity. Qed.

(** [plugAll] gives nothing when a hole is filled, or when an empty
    hole gets no filling. *)
Example plugAll_fails_on_a_filled_hole_or_a_missing_filling :
  (option_map propsView (plugAll (empty 1 +> filled 2 "x") letterFor),
   option_map propsView (plugAll (empty 1 +> empty 2) onlyHoleOne))
  = (None, None).
Proof. reflexivity. Qed.

(** [plugSome] plugs the holes it gets a filling for, and leaves the
    rest as they are. *)
Example plugSome_leaves_holes_without_a_filling :
  propsView (plugSome (empty 1 +> empty 2 +> filled 3 "f") onlyHoleOne)
  = ([2], [(3, "f")], [(1, "a")]).
Proof. reflexivity. Qed.

(** [commitAll] plugs every filled hole, and leaves empty holes
    empty. *)
Example commitAll_plugs_the_filled_holes :
  propsView (commitAll (filled 1 "a" +> empty 2 +> plugged 3 "c"))
  = ([2], [], [(1, "a"); (3, "c")]).
Proof. reflexivity. Qed.

(** [renderWith] puts the placeholder in place of an empty hole. *)
Example renderWith_an_empty_hole :
  renderWith FilledAsHole (fun _ => "_")
    (chunk "new " +> empty 1 +> chunk " program" : StringExp)
  = "new _ program".
Proof. reflexivity. Qed.

(** A filled hole has text only when filled holes count as plugged. *)
Example render_a_filled_hole_in_both_modes :
  let newProgram : StringExp :=
    chunk "new " +> filled 1 "4 week" +> chunk " program" in
  (render FilledAsHole newProgram, render FilledAsPlugged newProgram,
   renderWith FilledAsHole (fun _ => "_") newProgram,
   renderWith FilledAsPlugged (fun _ => "_") newProgram)
  = (None, Some "new 4 week program", "new _ program", "new 4 week program").
Proof. reflexivity. Qed.

(** [repeatedHoles] lists each repeated index once, ascending. *)
Example repeatedHoles_once_each_ascending :
  repeatedHoles
    (empty 3 +> chunk "a" +> empty 1 +> chunk "b" +> empty 3 +> chunk "c"
     +> empty 1 +> chunk "d" +> empty 2 : StringExp)
  = [1; 3].
Proof. reflexivity. Qed.

(** A literal after each empty hole delimits it. *)
Example ambiguousHoles_of_a_delimited_schema :
  ambiguousHoles
    (chunk "set " +> empty 1 +> plugged 2 " to " +> empty 3 : StringExp)
  = [].
Proof. reflexivity. Qed.

(** A filling whose text is the unit is no delimiter: the next hole
    decides. *)
Example ambiguousHoles_skips_a_unit_filling :
  let schema : StringExp := empty 1 +> plugged 2 "" +> empty 3 in
  (ambiguousHoles schema, isLinearDelimited schema) = ([1], false).
Proof. reflexivity. Qed.
