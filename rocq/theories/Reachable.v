(** * The invariants of holey expressions, and the operations that keep
    them

    An expression is well formed when its runs are maximal, no index has
    two kinds, and its structure and props name the same indices. The
    normal form's soundness rests on these. This file states them over
    the model of [HoleyExp.HExp], and proves that the leaves, composition,
    the rest of a composition, mapping and the hole operations keep them.
    So every expression in [Reachable], built by those operations, is
    well formed. None of the proofs needs a law of the text type.

    Type parameters: [Text] is the type of the text between holes,
    [Filling] the type of the fillings, and [Result] the type of the
    fillings after mapping. *)

From Stdlib Require Import NArith List Bool.
From HoleyExp Require NatMap NatSet.
From HoleyExp Require Import HExp.
Import ListNotations.

(** ** The invariants *)

Section Invariants.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}.

(** Whether no prefix in a structure is a unit, so that no run in it
    could join the run before it. *)
Fixpoint noUnitPrefixes (subStructure : IHExp Text) : Prop :=
  match subStructure with
  | IChunk _ => True
  | ICompose prefix _ rest => isUnit prefix = false /\ noUnitPrefixes rest
  end.

(** Every prefix but the first is not a unit, so no two runs could be
    joined. *)
Definition RunsMaximal (subStructure : IHExp Text) : Prop :=
  match subStructure with
  | IChunk _ => True
  | ICompose _ _ rest => noUnitPrefixes rest
  end.

(** The hole [holeIndex] is empty in [hprops]. *)
Definition IsEmpty (holeIndex : HoleIndex) (hprops : HoleProps Filling)
  : Prop :=
  NatSet.member holeIndex (emptyHolesHP hprops) = true.

(** The hole [holeIndex] is filled in [hprops]. *)
Definition IsFilled (holeIndex : HoleIndex) (hprops : HoleProps Filling)
  : Prop :=
  NatMap.member holeIndex (filledHolesHP hprops) = true.

(** The hole [holeIndex] is plugged in [hprops]. *)
Definition IsPlugged (holeIndex : HoleIndex) (hprops : HoleProps Filling)
  : Prop :=
  NatMap.member holeIndex (pluggedHolesHP hprops) = true.

(** [hprops] defines the hole [holeIndex], with any kind. *)
Definition IsDefined (holeIndex : HoleIndex) (hprops : HoleProps Filling)
  : Prop :=
  isDefined holeIndex hprops = true.

(** The hole [holeIndex] is defined and not filled, that is, empty or
    plugged: plugging it keeps the invariants. *)
Definition Pluggable (holeIndex : HoleIndex) (hprops : HoleProps Filling)
  : Prop :=
  IsDefined holeIndex hprops /\ ~ IsFilled holeIndex hprops.

(** [newProps] defines exactly the indices [hprops] defines. *)
Definition SameIndices (newProps hprops : HoleProps Filling) : Prop :=
  forall holeIndex : HoleIndex,
    IsDefined holeIndex newProps <-> IsDefined holeIndex hprops.

(** The props are consistent: no index has two kinds. The empty set and
    the filled and plugged maps are pairwise disjoint. *)
Definition HPropsOk (hprops : HoleProps Filling) : Prop :=
  forall holeIndex : HoleIndex,
    (IsEmpty holeIndex hprops ->
       ~ IsFilled holeIndex hprops /\ ~ IsPlugged holeIndex hprops) /\
    (IsFilled holeIndex hprops -> ~ IsPlugged holeIndex hprops).

(** The indices in the structure are exactly those the props define. *)
Definition PropsAgree (subStructure : IHExp Text)
    (hprops : HoleProps Filling) : Prop :=
  forall holeIndex : HoleIndex,
    In holeIndex (holeIndices subStructure) <-> IsDefined holeIndex hprops.

(** All three invariants. *)
Definition WellFormed (expression : HExp Text Filling) : Prop :=
  RunsMaximal (structure expression)
  /\ HPropsOk (props expression)
  /\ PropsAgree (structure expression) (props expression).

End Invariants.

(** ** Structure *)

Section StructureLemmas.
Context {Text : Type} `{TextMonoid Text}.

(** The indices of a joined run are those of the first run, then those of
    the second. [Element] is the type of the run's elements. *)
Lemma nonEmptyToList_append {Element : Type}
    (first second : NonEmpty Element) :
  nonEmptyToList (nonEmptyAppend first second)
  = nonEmptyToList first ++ nonEmptyToList second.
Proof. destruct first. reflexivity. Qed.

(** The indices of a composition: the run's, then the rest's. *)
Lemma holeIndices_ICompose (prefix : Text) (holeRun : NonEmpty HoleIndex)
    (rest : IHExp Text) :
  holeIndices (ICompose prefix holeRun rest)
  = nonEmptyToList holeRun ++ holeIndices rest.
Proof. reflexivity. Qed.

(** Composing structures appends their indices. *)
Lemma holeIndices_composeStructure (left right : IHExp Text) :
  holeIndices (left >+> right) = holeIndices left ++ holeIndices right.
Proof.
  induction left as [leftChunk | prefix holeRun rest restIndices].
  - destruct right; reflexivity.
  - simpl composeStructure.
    rewrite holeIndices_ICompose, <- app_assoc, <- restIndices.
    destruct (rest >+> right) as [composedChunk
                                 | nextPrefix nextRun nextRest].
    + reflexivity.
    + destruct (isUnit nextPrefix).
      * rewrite !holeIndices_ICompose, nonEmptyToList_append, app_assoc.
        reflexivity.
      * reflexivity.
Qed.

(** A structure with no unit prefix at all has maximal runs. *)
Lemma noUnitPrefixes_runsMaximal (subStructure : IHExp Text) :
  noUnitPrefixes subStructure -> RunsMaximal subStructure.
Proof.
  destruct subStructure as [chunkText | prefix holeRun rest]; simpl.
  - trivial.
  - intros [_ restNoUnit]. exact restNoUnit.
Qed.

(** Composing structures with maximal runs gives maximal runs. *)
Lemma runsMaximal_composeStructure (left right : IHExp Text) :
  RunsMaximal left -> RunsMaximal right -> RunsMaximal (left >+> right).
Proof.
  induction left as [leftChunk | prefix holeRun rest restMaximal];
    intros leftMaximal rightMaximal.
  - destruct right; exact rightMaximal.
  - simpl in leftMaximal.
    pose proof (restMaximal (noUnitPrefixes_runsMaximal rest leftMaximal)
                  rightMaximal) as composedMaximal.
    simpl composeStructure.
    destruct (rest >+> right) as [composedChunk
                                 | nextPrefix nextRun nextRest];
      simpl in *.
    + trivial.
    + destruct (isUnit nextPrefix) eqn:NextIsUnit; simpl.
      * exact composedMaximal.
      * split; [exact NextIsUnit | exact composedMaximal].
Qed.

End StructureLemmas.

(** ** Props *)

Section PropsLemmas.
Context {Filling : Type}.

(** An index is defined in a union exactly when either props define
    it. *)
Lemma isDefined_union (holeIndex : HoleIndex)
    (hprops1 hprops2 : HoleProps Filling) :
  isDefined holeIndex (union hprops1 hprops2)
  = isDefined holeIndex hprops1 || isDefined holeIndex hprops2.
Proof.
  unfold isDefined, union, restrictHP. simpl.
  rewrite NatSet.member_union, NatSet.member_filter,
    !NatMap.member_union, !NatMap.member_filterKeys.
  unfold isDefined.
  destruct (NatSet.member holeIndex (emptyHolesHP hprops1)),
    (NatMap.member holeIndex (filledHolesHP hprops1)),
    (NatMap.member holeIndex (pluggedHolesHP hprops1)),
    (NatSet.member holeIndex (emptyHolesHP hprops2)),
    (NatMap.member holeIndex (filledHolesHP hprops2)),
    (NatMap.member holeIndex (pluggedHolesHP hprops2));
    reflexivity.
Qed.

(** A union of props whose kinds are disjoint has disjoint kinds. *)
Lemma hPropsOk_union (hprops1 hprops2 : HoleProps Filling) :
  HPropsOk hprops1 -> HPropsOk hprops2 ->
  HPropsOk (union hprops1 hprops2).
Proof.
  unfold HPropsOk, IsEmpty, IsFilled, IsPlugged, union, restrictHP.
  intros leftDisjoint rightDisjoint holeIndex.
  specialize (leftDisjoint holeIndex).
  specialize (rightDisjoint holeIndex).
  simpl.
  rewrite NatSet.member_union, NatSet.member_filter,
    !NatMap.member_union, !NatMap.member_filterKeys.
  unfold isDefined.
  destruct (NatSet.member holeIndex (emptyHolesHP hprops1)),
    (NatMap.member holeIndex (filledHolesHP hprops1)),
    (NatMap.member holeIndex (pluggedHolesHP hprops1)),
    (NatSet.member holeIndex (emptyHolesHP hprops2)),
    (NatMap.member holeIndex (filledHolesHP hprops2)),
    (NatMap.member holeIndex (pluggedHolesHP hprops2));
    simpl in *; intuition discriminate.
Qed.

(** An index is defined in restricted props exactly when it is kept and
    defined. *)
Lemma isDefined_restrictHP (holeIndex : HoleIndex)
    (keep : HoleIndex -> bool) (hprops : HoleProps Filling) :
  isDefined holeIndex (restrictHP keep hprops)
  = keep holeIndex && isDefined holeIndex hprops.
Proof.
  unfold isDefined, restrictHP. simpl.
  rewrite NatSet.member_filter, !NatMap.member_filterKeys.
  destruct (keep holeIndex); reflexivity.
Qed.

(** Restricting props whose kinds are disjoint keeps them disjoint. *)
Lemma hPropsOk_restrictHP (keep : HoleIndex -> bool)
    (hprops : HoleProps Filling) :
  HPropsOk hprops -> HPropsOk (restrictHP keep hprops).
Proof.
  unfold HPropsOk, IsEmpty, IsFilled, IsPlugged, restrictHP.
  intros disjoint holeIndex. specialize (disjoint holeIndex). simpl.
  rewrite NatSet.member_filter, !NatMap.member_filterKeys.
  destruct (keep holeIndex); simpl; intuition discriminate.
Qed.

End PropsLemmas.

(** ** The leaves, composition and the rest keep the invariants *)

Section Preservation.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}.

(** A chunk is well formed. *)
Lemma wellFormed_chunk (chunkText : Text) :
  WellFormed (chunk chunkText : HExp Text Filling).
Proof.
  split; [| split]; simpl;
    unfold HPropsOk, PropsAgree, IsEmpty, IsFilled, IsPlugged, IsDefined in *.
  - trivial.
  - intros holeIndex. split; intros isMember; discriminate.
  - intros holeIndex. split; [contradiction | discriminate].
Qed.

(** The only index of a single hole is its own. *)
Lemma holeIndices_singleHole (holeIndex otherIndex : HoleIndex) :
  In otherIndex (holeIndices (singleHole holeIndex : IHExp Text))
  <-> otherIndex = holeIndex.
Proof.
  simpl. split.
  - intros [isIndex | []]. symmetry. exact isIndex.
  - intros isIndex. left. symmetry. exact isIndex.
Qed.

(** An empty hole is well formed. *)
Lemma wellFormed_empty (holeIndex : HoleIndex) :
  WellFormed (empty holeIndex : HExp Text Filling).
Proof.
  split; [| split]; simpl;
    unfold HPropsOk, PropsAgree, IsEmpty, IsFilled, IsPlugged, IsDefined in *.
  - trivial.
  - intros otherIndex.
    split; [intros _; split; discriminate | discriminate].
  - intros otherIndex. rewrite holeIndices_singleHole.
    unfold isDefined. simpl.
    rewrite NatSet.member_insert, NatSet.member_empty, !NatMap.member_empty,
      ?orb_false_l, ?orb_false_r.
    destruct (N.eqb_spec otherIndex holeIndex); simpl;
      split; intros isIndex; congruence.
Qed.

(** A filled hole is well formed. *)
Lemma wellFormed_filled (holeIndex : HoleIndex) (filling : Filling) :
  WellFormed (filled holeIndex filling : HExp Text Filling).
Proof.
  split; [| split]; simpl;
    unfold HPropsOk, PropsAgree, IsEmpty, IsFilled, IsPlugged, IsDefined in *.
  - trivial.
  - intros otherIndex. split; [discriminate |].
    intros _. discriminate.
  - intros otherIndex. rewrite holeIndices_singleHole.
    unfold isDefined. simpl.
    rewrite ?NatSet.member_empty, NatMap.member_insert,
      ?NatMap.member_empty, ?orb_false_l, ?orb_false_r.
    destruct (N.eqb_spec otherIndex holeIndex); simpl;
      split; intros isIndex; congruence.
Qed.

(** A plugged hole is well formed. *)
Lemma wellFormed_plugged (holeIndex : HoleIndex) (filling : Filling) :
  WellFormed (plugged holeIndex filling : HExp Text Filling).
Proof.
  split; [| split]; simpl;
    unfold HPropsOk, PropsAgree, IsEmpty, IsFilled, IsPlugged, IsDefined in *.
  - trivial.
  - intros otherIndex. split; discriminate.
  - intros otherIndex. rewrite holeIndices_singleHole.
    unfold isDefined. simpl.
    rewrite ?NatSet.member_empty, NatMap.member_insert,
      ?NatMap.member_empty, ?orb_false_l, ?orb_false_r.
    destruct (N.eqb_spec otherIndex holeIndex); simpl;
      split; intros isIndex; congruence.
Qed.

(** Composing well-formed expressions gives a well-formed expression. *)
Lemma wellFormed_compose (left right : HExp Text Filling) :
  WellFormed left -> WellFormed right -> WellFormed (left +> right).
Proof.
  intros [leftMaximal [leftDisjoint leftAgree]]
    [rightMaximal [rightDisjoint rightAgree]].
  split; [| split]; simpl;
    unfold HPropsOk, PropsAgree, IsEmpty, IsFilled, IsPlugged, IsDefined in *.
  - apply runsMaximal_composeStructure; assumption.
  - apply hPropsOk_union; assumption.
  - intros holeIndex.
    rewrite holeIndices_composeStructure, in_app_iff, isDefined_union,
      orb_true_iff.
    pose proof (leftAgree holeIndex). pose proof (rightAgree holeIndex).
    tauto.
Qed.

(** The rest of a well-formed composition is well formed. *)
Lemma wellFormed_decompose (expression : HExp Text Filling)
    (prefix : Text) (holeRun : NonEmpty HoleIndex)
    (rest : HExp Text Filling) :
  WellFormed expression ->
  decompose expression = Some (prefix, holeRun, rest) ->
  WellFormed rest.
Proof.
  destruct expression as [subStructure hprops].
  unfold decompose. simpl.
  destruct subStructure as [chunkText | firstPrefix firstRun restStructure];
    [discriminate |].
  intros [compositionMaximal [compositionDisjoint compositionAgree]]
    isDecomposed.
  injection isDecomposed as _ _ isRest. subst rest.
  split; [| split]; simpl;
    unfold HPropsOk, PropsAgree, IsEmpty, IsFilled, IsPlugged, IsDefined in *.
  - apply noUnitPrefixes_runsMaximal. exact compositionMaximal.
  - apply hPropsOk_restrictHP. exact compositionDisjoint.
  - intros holeIndex.
    rewrite isDefined_restrictHP, andb_true_iff, NatSet.member_fromList.
    split.
    + intros inRest. split; [exact inRest |].
      apply compositionAgree. cbn [structure].
      rewrite holeIndices_ICompose, in_app_iff.
      right. exact inRest.
    + intros [inRest _]. exact inRest.
Qed.

End Preservation.

(** Mapping over the fillings of a well-formed expression gives a
    well-formed expression. *)
Lemma wellFormed_fmap {Text : Type} `{TextMonoid Text}
    {Filling Result : Type} (change : Filling -> Result)
    (expression : HExp Text Filling) :
  WellFormed expression -> WellFormed (fmap change expression).
Proof.
  destruct expression as [subStructure hprops].
  intros [maximal [disjoint agree]].
  split; [| split].
  - exact maximal.
  - intros holeIndex. unfold IsEmpty, IsFilled, IsPlugged.
    cbn [props emptyHolesHP filledHolesHP pluggedHolesHP fmap].
    rewrite !NatMap.member_map. apply disjoint.
  - intros holeIndex. unfold IsDefined, isDefined.
    cbn [structure props emptyHolesHP filledHolesHP pluggedHolesHP fmap].
    rewrite !NatMap.member_map. apply agree.
Qed.

(** ** Moves between kinds *)

Section MoveLemmas.
Context {Filling : Type}.

(* Settles a claim about the memberships of one index by its truth table:
   splits on every membership in the goal, and checks each row. *)
Local Ltac truthTable :=
  repeat match goal with
         | |- context [NatSet.member ?index ?natSet] =>
             destruct (NatSet.member index natSet)
         | |- context [NatMap.member ?index ?natMap] =>
             destruct (NatMap.member index natMap)
         end;
  simpl in *; intuition discriminate.

(* Settles a claim about [otherIndex] after a change at [holeIndex]:
   splits on whether they are the same index, then on the truth table. *)
Local Ltac byChangedIndex otherIndex holeIndex :=
  destruct (N.eqb_spec otherIndex holeIndex); subst; simpl in *;
  truthTable.

(** An index is defined exactly when it has one of the three kinds. *)
Lemma isDefined_kinds (holeIndex : HoleIndex) (hprops : HoleProps Filling) :
  IsDefined holeIndex hprops
  <-> IsEmpty holeIndex hprops \/ IsFilled holeIndex hprops
      \/ IsPlugged holeIndex hprops.
Proof.
  unfold IsDefined, isDefined, IsEmpty, IsFilled, IsPlugged.
  rewrite !orb_true_iff. tauto.
Qed.

(** In consistent props, an empty hole is pluggable. *)
Lemma isEmpty_pluggable (holeIndex : HoleIndex) (hprops : HoleProps Filling) :
  HPropsOk hprops -> IsEmpty holeIndex hprops -> Pluggable holeIndex hprops.
Proof.
  intros consistent isEmpty.
  destruct (proj1 (consistent holeIndex) isEmpty) as [notFilled _].
  split; [apply isDefined_kinds; left; exact isEmpty | exact notFilled].
Qed.

(** Which branch [caseHole] took to give [chosen], and the kind of the
    hole behind it. [Result] is the type of the result. *)
Lemma caseHole_cases {Result : Type} (holeIndex : HoleIndex)
    (hprops : HoleProps Filling) (onUndef onEmpty chosen : Result)
    (onFilled onPlugged : Filling -> Result) :
  caseHole holeIndex hprops onUndef onEmpty onFilled onPlugged = chosen ->
  (~ IsDefined holeIndex hprops /\ chosen = onUndef)
  \/ (IsEmpty holeIndex hprops /\ chosen = onEmpty)
  \/ (exists filling : Filling,
        ~ IsEmpty holeIndex hprops /\ IsFilled holeIndex hprops
        /\ chosen = onFilled filling)
  \/ (exists filling : Filling,
        ~ IsEmpty holeIndex hprops /\ ~ IsFilled holeIndex hprops
        /\ IsPlugged holeIndex hprops /\ chosen = onPlugged filling).
Proof.
  intros chosenIs. subst chosen.
  unfold caseHole, IsDefined, isDefined, IsEmpty, IsFilled, IsPlugged.
  rewrite !NatMap.member_lookup.
  destruct (NatSet.member holeIndex (emptyHolesHP hprops)).
  - right; left. split; reflexivity.
  - destruct (NatMap.lookup holeIndex (filledHolesHP hprops))
      as [filling |].
    + right; right; left. exists filling.
      repeat split; (discriminate || reflexivity).
    + destruct (NatMap.lookup holeIndex (pluggedHolesHP hprops))
        as [filling |].
      * right; right; right. exists filling.
        repeat split; (discriminate || reflexivity).
      * left. split; [cbn; discriminate | reflexivity].
Qed.

(** Moving a hole that is not plugged to a filled hole keeps the props
    consistent. *)
Lemma hPropsOk_emptyHole2Filled (hprops : HoleProps Filling)
    (holeIndex : HoleIndex) (filling : Filling) :
  HPropsOk hprops -> ~ IsPlugged holeIndex hprops ->
  HPropsOk (emptyHole2Filled hprops holeIndex filling).
Proof.
  unfold HPropsOk, IsEmpty, IsFilled, IsPlugged, emptyHole2Filled.
  intros consistent notPlugged otherIndex.
  specialize (consistent otherIndex).
  cbn [emptyHolesHP filledHolesHP pluggedHolesHP].
  rewrite NatSet.member_delete, NatMap.member_insert.
  byChangedIndex otherIndex holeIndex.
Qed.

(** Moving a defined hole to a filled hole keeps the defined indices. *)
Lemma sameIndices_emptyHole2Filled (hprops : HoleProps Filling)
    (holeIndex : HoleIndex) (filling : Filling) :
  IsDefined holeIndex hprops ->
  SameIndices (emptyHole2Filled hprops holeIndex filling) hprops.
Proof.
  unfold SameIndices, IsDefined, isDefined, emptyHole2Filled.
  intros defined otherIndex.
  cbn [emptyHolesHP filledHolesHP pluggedHolesHP].
  rewrite NatSet.member_delete, NatMap.member_insert.
  byChangedIndex otherIndex holeIndex.
Qed.

(** Moving a hole that is not plugged to an empty hole keeps the props
    consistent. *)
Lemma hPropsOk_filledHole2Empty (hprops : HoleProps Filling)
    (holeIndex : HoleIndex) :
  HPropsOk hprops -> ~ IsPlugged holeIndex hprops ->
  HPropsOk (filledHole2Empty hprops holeIndex).
Proof.
  unfold HPropsOk, IsEmpty, IsFilled, IsPlugged, filledHole2Empty.
  intros consistent notPlugged otherIndex.
  specialize (consistent otherIndex).
  cbn [emptyHolesHP filledHolesHP pluggedHolesHP].
  rewrite NatSet.member_insert, NatMap.member_delete.
  byChangedIndex otherIndex holeIndex.
Qed.

(** Moving a defined hole to an empty hole keeps the defined indices. *)
Lemma sameIndices_filledHole2Empty (hprops : HoleProps Filling)
    (holeIndex : HoleIndex) :
  IsDefined holeIndex hprops ->
  SameIndices (filledHole2Empty hprops holeIndex) hprops.
Proof.
  unfold SameIndices, IsDefined, isDefined, filledHole2Empty.
  intros defined otherIndex.
  cbn [emptyHolesHP filledHolesHP pluggedHolesHP].
  rewrite NatSet.member_insert, NatMap.member_delete.
  byChangedIndex otherIndex holeIndex.
Qed.

(** Plugging a pluggable hole keeps the props consistent. *)
Lemma hPropsOk_emptyHole2Plugged (hprops : HoleProps Filling)
    (holeIndex : HoleIndex) (filling : Filling) :
  HPropsOk hprops -> Pluggable holeIndex hprops ->
  HPropsOk (emptyHole2Plugged hprops holeIndex filling).
Proof.
  unfold HPropsOk, Pluggable, IsDefined, isDefined, IsEmpty, IsFilled,
    IsPlugged, emptyHole2Plugged.
  intros consistent [_ notFilled] otherIndex.
  specialize (consistent otherIndex).
  cbn [emptyHolesHP filledHolesHP pluggedHolesHP].
  rewrite NatSet.member_delete, NatMap.member_insert.
  byChangedIndex otherIndex holeIndex.
Qed.

(** Plugging a defined hole keeps the defined indices. *)
Lemma sameIndices_emptyHole2Plugged (hprops : HoleProps Filling)
    (holeIndex : HoleIndex) (filling : Filling) :
  IsDefined holeIndex hprops ->
  SameIndices (emptyHole2Plugged hprops holeIndex filling) hprops.
Proof.
  unfold SameIndices, IsDefined, isDefined, emptyHole2Plugged.
  intros defined otherIndex.
  cbn [emptyHolesHP filledHolesHP pluggedHolesHP].
  rewrite NatSet.member_delete, NatMap.member_insert.
  byChangedIndex otherIndex holeIndex.
Qed.

(** Plugging any hole leaves every pluggable hole pluggable. *)
Lemma pluggable_emptyHole2Plugged (hprops : HoleProps Filling)
    (holeIndex otherIndex : HoleIndex) (filling : Filling) :
  Pluggable otherIndex hprops ->
  Pluggable otherIndex (emptyHole2Plugged hprops holeIndex filling).
Proof.
  unfold Pluggable, IsDefined, isDefined, IsFilled, emptyHole2Plugged.
  cbn [emptyHolesHP filledHolesHP pluggedHolesHP].
  rewrite NatSet.member_delete, NatMap.member_insert.
  byChangedIndex otherIndex holeIndex.
Qed.

(** Moving a filled hole to a plugged hole keeps the props consistent. *)
Lemma hPropsOk_filledHole2Plugged (hprops : HoleProps Filling)
    (holeIndex : HoleIndex) :
  HPropsOk hprops -> HPropsOk (filledHole2Plugged holeIndex hprops).
Proof.
  intros consistent. unfold filledHole2Plugged.
  destruct (NatMap.lookup holeIndex (filledHolesHP hprops))
    as [filling |] eqn:filledLookup; [| exact consistent].
  assert (isFilled : IsFilled holeIndex hprops)
    by (unfold IsFilled; rewrite NatMap.member_lookup, filledLookup;
        reflexivity).
  unfold HPropsOk, IsEmpty, IsFilled, IsPlugged in *.
  intros otherIndex. specialize (consistent otherIndex).
  cbn [emptyHolesHP filledHolesHP pluggedHolesHP].
  rewrite NatMap.member_delete, NatMap.member_insert.
  byChangedIndex otherIndex holeIndex.
Qed.

(** Moving a filled hole to a plugged hole keeps the defined indices. *)
Lemma sameIndices_filledHole2Plugged (hprops : HoleProps Filling)
    (holeIndex : HoleIndex) :
  SameIndices (filledHole2Plugged holeIndex hprops) hprops.
Proof.
  unfold filledHole2Plugged.
  destruct (NatMap.lookup holeIndex (filledHolesHP hprops))
    as [filling |] eqn:filledLookup; [| intros otherIndex; tauto].
  assert (isFilled : IsFilled holeIndex hprops)
    by (unfold IsFilled; rewrite NatMap.member_lookup, filledLookup;
        reflexivity).
  unfold SameIndices, IsDefined, isDefined, IsFilled in *.
  intros otherIndex.
  cbn [emptyHolesHP filledHolesHP pluggedHolesHP].
  rewrite NatMap.member_delete, NatMap.member_insert.
  byChangedIndex otherIndex holeIndex.
Qed.

(** Giving a filled hole a new filling keeps the props consistent. *)
Lemma hPropsOk_refill (hprops : HoleProps Filling) (holeIndex : HoleIndex)
    (filling : Filling) :
  HPropsOk hprops -> IsFilled holeIndex hprops ->
  HPropsOk (MkHProps (emptyHolesHP hprops)
              (NatMap.insert holeIndex filling (filledHolesHP hprops))
              (pluggedHolesHP hprops)).
Proof.
  unfold HPropsOk, IsEmpty, IsFilled, IsPlugged.
  intros consistent isFilled otherIndex.
  specialize (consistent otherIndex).
  cbn [emptyHolesHP filledHolesHP pluggedHolesHP].
  rewrite NatMap.member_insert.
  byChangedIndex otherIndex holeIndex.
Qed.

(** Giving a defined hole a new filling keeps the defined indices. *)
Lemma sameIndices_refill (hprops : HoleProps Filling)
    (holeIndex : HoleIndex) (filling : Filling) :
  IsDefined holeIndex hprops ->
  SameIndices (MkHProps (emptyHolesHP hprops)
                 (NatMap.insert holeIndex filling (filledHolesHP hprops))
                 (pluggedHolesHP hprops))
    hprops.
Proof.
  unfold SameIndices, IsDefined, isDefined.
  intros defined otherIndex.
  cbn [emptyHolesHP filledHolesHP pluggedHolesHP].
  rewrite NatMap.member_insert.
  byChangedIndex otherIndex holeIndex.
Qed.

(** Plugging holes one at a time, each pluggable, keeps the props
    consistent and the defined indices. [chooseFilling] gives each
    hole's filling, or [None] to skip it. *)
Lemma plugEach_keeps (chooseFilling : HoleIndex -> option Filling)
    (indices : list HoleIndex) (hprops : HoleProps Filling) :
  HPropsOk hprops ->
  Forall (fun holeIndex => Pluggable holeIndex hprops) indices ->
  (* The props once every chosen hole is plugged. *)
  let propsAfterPlugging : HoleProps Filling :=
    fold_left (fun propsSoFar holeIndex =>
                 match chooseFilling holeIndex with
                 | None => propsSoFar
                 | Some filling =>
                     emptyHole2Plugged propsSoFar holeIndex filling
                 end) indices hprops in
  HPropsOk propsAfterPlugging
  /\ SameIndices propsAfterPlugging hprops.
Proof.
  cbv zeta. revert hprops.
  induction indices as [| holeIndex later laterKeep];
    intros hprops consistent allPluggable; simpl.
  - split; [exact consistent | intros otherIndex; tauto].
  - inversion allPluggable as [| ? ? pluggable laterPluggable]; subst.
    destruct (chooseFilling holeIndex) as [filling |].
    + destruct (laterKeep (emptyHole2Plugged hprops holeIndex filling))
        as [afterConsistent afterSame].
      * apply hPropsOk_emptyHole2Plugged; assumption.
      * apply Forall_impl with (2 := laterPluggable).
        intros otherIndex. apply pluggable_emptyHole2Plugged.
      * split; [exact afterConsistent |].
        intros otherIndex.
        pose proof (afterSame otherIndex).
        pose proof (sameIndices_emptyHole2Plugged hprops holeIndex filling
                      (proj1 pluggable) otherIndex).
        tauto.
    + apply laterKeep; assumption.
Qed.

(** Plugging every filled hole with its filling keeps the props
    consistent. *)
Lemma hPropsOk_commitAll (hprops : HoleProps Filling) :
  HPropsOk hprops ->
  HPropsOk (MkHProps (emptyHolesHP hprops) NatMap.empty
              (NatMap.union (filledHolesHP hprops) (pluggedHolesHP hprops))).
Proof.
  unfold HPropsOk, IsEmpty, IsFilled, IsPlugged.
  intros consistent otherIndex. specialize (consistent otherIndex).
  cbn [emptyHolesHP filledHolesHP pluggedHolesHP].
  rewrite NatMap.member_empty, NatMap.member_union.
  truthTable.
Qed.

(** Plugging every filled hole with its filling keeps the defined
    indices. *)
Lemma sameIndices_commitAll (hprops : HoleProps Filling) :
  SameIndices
    (MkHProps (emptyHolesHP hprops) NatMap.empty
       (NatMap.union (filledHolesHP hprops) (pluggedHolesHP hprops)))
    hprops.
Proof.
  unfold SameIndices, IsDefined, isDefined. intros otherIndex.
  cbn [emptyHolesHP filledHolesHP pluggedHolesHP].
  rewrite NatMap.member_empty, NatMap.member_union.
  truthTable.
Qed.

End MoveLemmas.

(** ** The hole operations keep the invariants *)

Section HoleOperationPreservation.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}.

(** New props that keep the kinds disjoint and define the same indices
    keep an expression well formed, since the hole operations keep the
    structure. *)
Lemma wellFormed_sameIndices (subStructure : IHExp Text)
    (hprops newProps : HoleProps Filling) :
  WellFormed (MkHExp subStructure hprops) ->
  HPropsOk newProps -> SameIndices newProps hprops ->
  WellFormed (MkHExp subStructure newProps).
Proof.
  intros [maximal [_ agree]] consistent sameIndices.
  split; [exact maximal | split; [exact consistent |]].
  intros holeIndex. cbn [structure props] in *.
  pose proof (agree holeIndex). pose proof (sameIndices holeIndex).
  tauto.
Qed.

(** Updating a hole of a well-formed expression gives a well-formed
    expression. *)
Lemma wellFormed_update (expression result : HExp Text Filling)
    (holeIndex : HoleIndex) (maybeFilling : option Filling) :
  WellFormed expression ->
  update expression holeIndex maybeFilling = Some result ->
  WellFormed result.
Proof.
  destruct expression as [subStructure hprops].
  intros wellFormed updated.
  pose proof wellFormed as [_ [consistent _]]. cbn [props] in consistent.
  unfold update in updated. cbn [props structure] in updated.
  destruct maybeFilling as [filling |];
    destruct (caseHole_cases _ _ _ _ _ _ _ updated)
      as [[_ chosen]
         | [[isEmpty chosen]
           | [[oldFilling [_ [isFilled chosen]]]
             | [oldFilling [_ [_ [_ chosen]]]]]]];
    try discriminate chosen;
    injection chosen as resultIs; subst result.
  - apply wellFormed_sameIndices with hprops; [exact wellFormed | |].
    + apply hPropsOk_emptyHole2Filled; [exact consistent |].
      exact (proj2 (proj1 (consistent holeIndex) isEmpty)).
    + apply sameIndices_emptyHole2Filled, isDefined_kinds.
      left. exact isEmpty.
  - apply wellFormed_sameIndices with hprops; [exact wellFormed | |].
    + apply hPropsOk_refill; assumption.
    + apply sameIndices_refill, isDefined_kinds.
      right; left. exact isFilled.
  - exact wellFormed.
  - apply wellFormed_sameIndices with hprops; [exact wellFormed | |].
    + apply hPropsOk_filledHole2Empty; [exact consistent |].
      exact (proj2 (consistent holeIndex) isFilled).
    + apply sameIndices_filledHole2Empty, isDefined_kinds.
      right; left. exact isFilled.
Qed.

(** Placing a filling in a hole of a well-formed expression gives a
    well-formed expression. *)
Lemma wellFormed_place (expression result : HExp Text Filling)
    (holeIndex : HoleIndex) (filling : Filling) :
  WellFormed expression ->
  place expression holeIndex filling = Some result ->
  WellFormed result.
Proof.
  destruct expression as [subStructure hprops].
  intros wellFormed placed.
  pose proof wellFormed as [_ [consistent _]]. cbn [props] in consistent.
  unfold place in placed. cbn [props structure] in placed.
  destruct (caseHole_cases _ _ _ _ _ _ _ placed)
    as [[_ chosen]
       | [[isEmpty chosen]
         | [[oldFilling [_ [isFilled chosen]]]
           | [oldFilling [_ [_ [_ chosen]]]]]]];
    try discriminate chosen;
    injection chosen as resultIs; subst result.
  - apply wellFormed_sameIndices with hprops; [exact wellFormed | |].
    + apply hPropsOk_emptyHole2Filled; [exact consistent |].
      exact (proj2 (proj1 (consistent holeIndex) isEmpty)).
    + apply sameIndices_emptyHole2Filled, isDefined_kinds.
      left. exact isEmpty.
  - exact wellFormed.
Qed.

(** Plugging an empty hole of a well-formed expression gives a
    well-formed expression. *)
Lemma wellFormed_plug (expression result : HExp Text Filling)
    (holeIndex : HoleIndex) (filling : Filling) :
  WellFormed expression ->
  plug expression holeIndex filling = Some result ->
  WellFormed result.
Proof.
  destruct expression as [subStructure hprops].
  intros wellFormed pluggedHole.
  pose proof wellFormed as [_ [consistent _]]. cbn [props] in consistent.
  unfold plug in pluggedHole. cbn [props structure] in pluggedHole.
  destruct (caseHole_cases _ _ _ _ _ _ _ pluggedHole)
    as [[_ chosen]
       | [[isEmpty chosen]
         | [[oldFilling [_ [_ chosen]]]
           | [oldFilling [_ [_ [_ chosen]]]]]]];
    try discriminate chosen;
    injection chosen as resultIs; subst result.
  apply wellFormed_sameIndices with hprops; [exact wellFormed | |].
  - apply hPropsOk_emptyHole2Plugged; [exact consistent |].
    apply isEmpty_pluggable; assumption.
  - apply sameIndices_emptyHole2Plugged, isDefined_kinds.
    left. exact isEmpty.
Qed.

(** Committing a filled hole of a well-formed expression gives a
    well-formed expression. *)
Lemma wellFormed_commit (expression result : HExp Text Filling)
    (holeIndex : HoleIndex) :
  WellFormed expression ->
  commit expression holeIndex = Some result ->
  WellFormed result.
Proof.
  destruct expression as [subStructure hprops].
  intros wellFormed committed.
  pose proof wellFormed as [_ [consistent _]]. cbn [props] in consistent.
  unfold commit in committed. cbn [props structure] in committed.
  destruct (caseHole_cases _ _ _ _ _ _ _ committed)
    as [[_ chosen]
       | [[_ chosen]
         | [[oldFilling [_ [_ chosen]]]
           | [oldFilling [_ [_ [_ chosen]]]]]]];
    try discriminate chosen;
    injection chosen as resultIs; subst result.
  apply wellFormed_sameIndices with hprops; [exact wellFormed | |].
  - apply hPropsOk_filledHole2Plugged. exact consistent.
  - apply sameIndices_filledHole2Plugged.
Qed.

(** Plugging every empty hole of a well-formed expression gives a
    well-formed expression. *)
Lemma wellFormed_plugAll (expression result : HExp Text Filling)
    (plugFunction : list HoleIndex -> HoleIndex -> option Filling) :
  WellFormed expression ->
  plugAll expression plugFunction = Some result ->
  WellFormed result.
Proof.
  destruct expression as [subStructure hprops].
  intros wellFormed pluggedAll.
  pose proof wellFormed as [_ [consistent _]]. cbn [props] in consistent.
  unfold plugAll in pluggedAll. cbn [props structure] in pluggedAll.
  destruct (NatMap.null (filledHolesHP hprops)) eqn:noneFilled;
    [| discriminate pluggedAll].
  apply NatMap.null_empty in noneFilled.
  match type of pluggedAll with
  | context [traverseOption ?attempt ?elements] =>
      destruct (traverseOption attempt elements)
        as [newPlugs |] eqn:traversed;
        [| discriminate pluggedAll]
  end.
  injection pluggedAll as resultIs. subst result.
  (* The keys of the new plugs are the indices they were made for. The
     results' keys are typed [N], not [HoleIndex], so that the equation
     matches [NatMap.member_fromList]'s [fst] syntactically. *)
  assert (keysOfPlugs :
    forall (elements : list HoleIndex) (results : list (N * Filling)),
      Forall2 (fun element result =>
                 option_map (pair element)
                   (plugFunction (NatSet.toAscList (emptyHolesHP hprops))
                      element)
                 = Some result)
        elements results ->
      List.map fst results = elements).
  { intros elements results attempts.
    induction attempts
      as [| element result laterElements laterResults attempted _
            laterKeys];
      [reflexivity |].
    cbn. rewrite laterKeys. f_equal.
    destruct (plugFunction (NatSet.toAscList (emptyHolesHP hprops))
                element);
      cbn in attempted; [| discriminate attempted].
    injection attempted as <-. reflexivity. }
  (* The new plugs are exactly the empty holes. *)
  assert (plugsAreEmpties :
    forall holeIndex : HoleIndex,
      NatMap.member holeIndex (NatMap.fromList newPlugs)
      = NatSet.member holeIndex (emptyHolesHP hprops)).
  { intros holeIndex.
    rewrite NatMap.member_fromList,
      (keysOfPlugs _ _ (traverseOption_some _ _ _ traversed)).
    apply eq_true_iff_eq.
    rewrite existsb_exists, <- NatSet.toAscList_member.
    split.
    - intros [sameIndex [inList isSame]].
      apply N.eqb_eq in isSame. subst sameIndex. exact inList.
    - intros inList. exists holeIndex.
      split; [exact inList | apply N.eqb_refl]. }
  apply wellFormed_sameIndices with hprops; [exact wellFormed | |].
  - unfold HPropsOk, IsEmpty, IsFilled, IsPlugged. intros holeIndex.
    cbn [emptyHolesHP filledHolesHP pluggedHolesHP].
    rewrite noneFilled, NatSet.member_empty, NatMap.member_empty.
    split; intros isMember; discriminate isMember.
  - unfold SameIndices, IsDefined, isDefined. intros holeIndex.
    cbn [emptyHolesHP filledHolesHP pluggedHolesHP].
    rewrite noneFilled, NatSet.member_empty, NatMap.member_empty,
      NatMap.member_union, plugsAreEmpties.
    destruct (NatSet.member holeIndex (emptyHolesHP hprops)),
      (NatMap.member holeIndex (pluggedHolesHP hprops));
      simpl; tauto.
Qed.

(** Plugging the empty holes a function gives fillings for, in a
    well-formed expression, gives a well-formed expression. *)
Lemma wellFormed_plugSome (expression : HExp Text Filling)
    (plugFunction : list HoleIndex -> HoleIndex -> option Filling) :
  WellFormed expression -> WellFormed (plugSome expression plugFunction).
Proof.
  destruct expression as [subStructure hprops].
  intros wellFormed.
  pose proof wellFormed as [_ [consistent _]]. cbn [props] in consistent.
  unfold plugSome. cbn [props structure].
  destruct (plugEach_keeps
              (plugFunction (NatSet.toAscList (emptyHolesHP hprops)))
              (NatSet.toAscList (emptyHolesHP hprops)) hprops consistent)
    as [afterConsistent afterSame].
  - apply Forall_forall. intros holeIndex inList.
    apply isEmpty_pluggable; [exact consistent |].
    apply NatSet.toAscList_member. exact inList.
  - apply wellFormed_sameIndices with hprops; assumption.
Qed.

(** Committing every filled hole of a well-formed expression gives a
    well-formed expression. *)
Lemma wellFormed_commitAll (expression : HExp Text Filling) :
  WellFormed expression -> WellFormed (commitAll expression).
Proof.
  destruct expression as [subStructure hprops].
  intros wellFormed.
  pose proof wellFormed as [_ [consistent _]]. cbn [props] in consistent.
  unfold commitAll. cbn [props structure].
  apply wellFormed_sameIndices with hprops; [exact wellFormed | |].
  - apply hPropsOk_commitAll. exact consistent.
  - apply sameIndices_commitAll.
Qed.

End HoleOperationPreservation.

(** ** Reachable expressions *)

Section Reachability.
Context {Text : Type} `{TextMonoid Text}.

(** The expressions the public API builds, leaving out the matcher's
    views: the least set that holds the leaves and is closed under
    composition, the rest of a composition, mapping, and the hole
    operations whenever they give an expression. It is indexed by the
    filling type, since mapping changes it. *)
Inductive Reachable : forall Filling : Type, HExp Text Filling -> Prop :=
(** A chunk. *)
| R_chunk (Filling : Type) (chunkText : Text) :
    Reachable Filling (chunk chunkText)
(** An empty hole. *)
| R_empty (Filling : Type) (holeIndex : HoleIndex) :
    Reachable Filling (empty holeIndex)
(** A filled hole. *)
| R_filled (Filling : Type) (holeIndex : HoleIndex) (filling : Filling) :
    Reachable Filling (filled holeIndex filling)
(** A plugged hole. *)
| R_plugged (Filling : Type) (holeIndex : HoleIndex) (filling : Filling) :
    Reachable Filling (plugged holeIndex filling)
(** The composition of two reachable expressions. *)
| R_compose (Filling : Type) (left right : HExp Text Filling) :
    Reachable Filling left -> Reachable Filling right ->
    Reachable Filling (left +> right)
(** The rest of a reachable composition. *)
| R_rest (Filling : Type) (expression rest : HExp Text Filling)
    (prefix : Text) (holeRun : NonEmpty HoleIndex) :
    Reachable Filling expression ->
    decompose expression = Some (prefix, holeRun, rest) ->
    Reachable Filling rest
(** A mapping over the fillings of a reachable expression. *)
| R_fmap (Filling Result : Type) (change : Filling -> Result)
    (expression : HExp Text Filling) :
    Reachable Filling expression ->
    Reachable Result (fmap change expression)
(** What [update] gives from a reachable expression. *)
| R_update (Filling : Type) (expression result : HExp Text Filling)
    (holeIndex : HoleIndex) (maybeFilling : option Filling) :
    Reachable Filling expression ->
    update expression holeIndex maybeFilling = Some result ->
    Reachable Filling result
(** What [place] gives from a reachable expression. *)
| R_place (Filling : Type) (expression result : HExp Text Filling)
    (holeIndex : HoleIndex) (filling : Filling) :
    Reachable Filling expression ->
    place expression holeIndex filling = Some result ->
    Reachable Filling result
(** What [plug] gives from a reachable expression. *)
| R_plug (Filling : Type) (expression result : HExp Text Filling)
    (holeIndex : HoleIndex) (filling : Filling) :
    Reachable Filling expression ->
    plug expression holeIndex filling = Some result ->
    Reachable Filling result
(** What [commit] gives from a reachable expression. *)
| R_commit (Filling : Type) (expression result : HExp Text Filling)
    (holeIndex : HoleIndex) :
    Reachable Filling expression ->
    commit expression holeIndex = Some result ->
    Reachable Filling result
(** What [plugAll] gives from a reachable expression. *)
| R_plugAll (Filling : Type) (expression result : HExp Text Filling)
    (plugFunction : list HoleIndex -> HoleIndex -> option Filling) :
    Reachable Filling expression ->
    plugAll expression plugFunction = Some result ->
    Reachable Filling result
(** [plugSome] of a reachable expression. *)
| R_plugSome (Filling : Type) (expression : HExp Text Filling)
    (plugFunction : list HoleIndex -> HoleIndex -> option Filling) :
    Reachable Filling expression ->
    Reachable Filling (plugSome expression plugFunction)
(** [commitAll] of a reachable expression. *)
| R_commitAll (Filling : Type) (expression : HExp Text Filling) :
    Reachable Filling expression ->
    Reachable Filling (commitAll expression).

(** Every expression the public API builds, leaving out the matcher's
    views, is well formed. *)
Theorem reachable_wellFormed (Filling : Type)
    (expression : HExp Text Filling) :
  Reachable Filling expression -> WellFormed expression.
Proof.
  intros reachable.
  induction reachable.
  - apply wellFormed_chunk.
  - apply wellFormed_empty.
  - apply wellFormed_filled.
  - apply wellFormed_plugged.
  - apply wellFormed_compose; assumption.
  - eapply wellFormed_decompose; eassumption.
  - apply wellFormed_fmap; assumption.
  - eapply wellFormed_update; eassumption.
  - eapply wellFormed_place; eassumption.
  - eapply wellFormed_plug; eassumption.
  - eapply wellFormed_commit; eassumption.
  - eapply wellFormed_plugAll; eassumption.
  - apply wellFormed_plugSome; assumption.
  - apply wellFormed_commitAll; assumption.
Qed.

End Reachability.
