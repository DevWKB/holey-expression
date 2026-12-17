(** * The invariants of holey expressions, and the operations that keep
    them

    An expression is well formed when its runs are maximal, no index has
    two kinds, and its structure and props name the same indices. The
    normal form's soundness rests on these. This file states them over
    the model of [HoleyExp.HExp], and proves that the leaves, composition,
    the rest of a composition and mapping keep them. None of the proofs
    needs a law of the text type.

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

(** No index has two kinds: the empty set and the filled and plugged maps
    are pairwise disjoint. *)
Definition KindsDisjoint (hprops : HoleProps Filling) : Prop :=
  forall holeIndex : HoleIndex,
    (NatSet.member holeIndex (emptyHolesHP hprops) = true ->
       NatMap.member holeIndex (filledHolesHP hprops) = false /\
       NatMap.member holeIndex (pluggedHolesHP hprops) = false) /\
    (NatMap.member holeIndex (filledHolesHP hprops) = true ->
       NatMap.member holeIndex (pluggedHolesHP hprops) = false).

(** The indices in the structure are exactly those the props define. *)
Definition PropsAgree (subStructure : IHExp Text)
    (hprops : HoleProps Filling) : Prop :=
  forall holeIndex : HoleIndex,
    In holeIndex (holeIndices subStructure)
    <-> isDefined holeIndex hprops = true.

(** All three invariants. *)
Definition WellFormed (expression : HExp Text Filling) : Prop :=
  RunsMaximal (structure expression)
  /\ KindsDisjoint (props expression)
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
Lemma kindsDisjoint_union (hprops1 hprops2 : HoleProps Filling) :
  KindsDisjoint hprops1 -> KindsDisjoint hprops2 ->
  KindsDisjoint (union hprops1 hprops2).
Proof.
  unfold KindsDisjoint, union, restrictHP.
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
Lemma kindsDisjoint_restrictHP (keep : HoleIndex -> bool)
    (hprops : HoleProps Filling) :
  KindsDisjoint hprops -> KindsDisjoint (restrictHP keep hprops).
Proof.
  unfold KindsDisjoint, restrictHP.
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
  split; [| split]; simpl.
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
  split; [| split]; simpl.
  - trivial.
  - intros otherIndex. split; [intros _; split; reflexivity | discriminate].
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
  split; [| split]; simpl.
  - trivial.
  - intros otherIndex. split; [discriminate |].
    intros _. reflexivity.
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
  split; [| split]; simpl.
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
  split; [| split]; simpl.
  - apply runsMaximal_composeStructure; assumption.
  - apply kindsDisjoint_union; assumption.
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
  split; [| split]; simpl.
  - apply noUnitPrefixes_runsMaximal. exact compositionMaximal.
  - apply kindsDisjoint_restrictHP. exact compositionDisjoint.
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
  - intros holeIndex.
    cbn [props emptyHolesHP filledHolesHP pluggedHolesHP fmap].
    rewrite !NatMap.member_map. apply disjoint.
  - intros holeIndex. unfold isDefined.
    cbn [structure props emptyHolesHP filledHolesHP pluggedHolesHP fmap].
    rewrite !NatMap.member_map. apply agree.
Qed.
