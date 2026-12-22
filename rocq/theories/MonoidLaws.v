(** * The monoid laws, up to equality

    Composition is associative, and [emptyExp] is its unit, up to the
    library's equality, which compares normal forms. Associativity and the
    left unit hold for every expression. The right unit needs maximal
    runs, which every expression of the public API has: a structure whose
    runs are not maximal has two runs that composing with [emptyExp]
    joins. The proofs need the monoid laws of the text type. They are
    section hypotheses, so they are premises of the theorems, not axioms.

    Type parameters: [Text] is the type of the text between holes, and
    [Filling] the type of the fillings. *)

From Stdlib Require Import NArith List Bool.
From HoleyExp Require NatMap NatSet.
From HoleyExp Require Import HExp Reachable PublicExpressions Normalize.
Import ListNotations.

(** ** The kinds of a union *)

Section Kinds.
Context {Filling : Type}.

(** An index that the props don't define is an undefined hole. *)
Lemma holeKind_undefined (hprops : HoleProps Filling)
    (holeIndex : HoleIndex) :
  isDefined holeIndex hprops = false ->
  holeKind hprops holeIndex = NUndef holeIndex.
Proof.
  unfold isDefined, holeKind, caseHole.
  rewrite !NatMap.member_lookup.
  intros notDefined.
  destruct (NatSet.member holeIndex (emptyHolesHP hprops));
    [discriminate |].
  destruct (NatMap.lookup holeIndex (filledHolesHP hprops));
    [discriminate |].
  destruct (NatMap.lookup holeIndex (pluggedHolesHP hprops));
    [discriminate | reflexivity].
Qed.

(** In a union, the second props decide the kind of every index they
    define, and the first props decide the rest. *)
Lemma holeKind_union (hprops1 hprops2 : HoleProps Filling)
    (holeIndex : HoleIndex) :
  holeKind (union hprops1 hprops2) holeIndex
  = if isDefined holeIndex hprops2 then holeKind hprops2 holeIndex
    else holeKind hprops1 holeIndex.
Proof.
  unfold holeKind, caseHole, union, restrictHP, isDefined. simpl.
  rewrite NatSet.member_union, NatSet.member_filter,
    !NatMap.lookup_union, !NatMap.lookup_filterKeys,
    !NatMap.member_lookup.
  destruct (NatSet.member holeIndex (emptyHolesHP hprops2)),
    (NatMap.lookup holeIndex (filledHolesHP hprops2)),
    (NatMap.lookup holeIndex (pluggedHolesHP hprops2)),
    (NatSet.member holeIndex (emptyHolesHP hprops1)),
    (NatMap.lookup holeIndex (filledHolesHP hprops1)),
    (NatMap.lookup holeIndex (pluggedHolesHP hprops1));
    reflexivity.
Qed.

(** The union of props is associative, kind for kind. *)
Lemma holeKind_union_assoc (hprops1 hprops2 hprops3 : HoleProps Filling)
    (holeIndex : HoleIndex) :
  holeKind (union (union hprops1 hprops2) hprops3) holeIndex
  = holeKind (union hprops1 (union hprops2 hprops3)) holeIndex.
Proof.
  rewrite !holeKind_union, isDefined_union.
  destruct (isDefined holeIndex hprops3), (isDefined holeIndex hprops2);
    reflexivity.
Qed.

(** The empty props are a left unit of the union, kind for kind. *)
Lemma holeKind_union_empty_l (hprops : HoleProps Filling)
    (holeIndex : HoleIndex) :
  holeKind (union emptyHoleProps hprops) holeIndex
  = holeKind hprops holeIndex.
Proof.
  rewrite holeKind_union.
  destruct (isDefined holeIndex hprops) eqn:defined; [reflexivity |].
  rewrite (holeKind_undefined hprops holeIndex defined).
  apply holeKind_undefined. reflexivity.
Qed.

(** The empty props are a right unit of the union, kind for kind. *)
Lemma holeKind_union_empty_r (hprops : HoleProps Filling)
    (holeIndex : HoleIndex) :
  holeKind (union hprops emptyHoleProps) holeIndex
  = holeKind hprops holeIndex.
Proof. rewrite holeKind_union. reflexivity. Qed.

End Kinds.

(** ** Normal forms read the props only through kinds *)

Section NormalFormKinds.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}.

(** Two props that give every index the same kind give a structure the
    same normal form. *)
Lemma normalForm_ext (subStructure : IHExp Text)
    (hprops1 hprops2 : HoleProps Filling) :
  (forall holeIndex : HoleIndex,
      holeKind hprops1 holeIndex = holeKind hprops2 holeIndex) ->
  normalForm (MkHExp subStructure hprops1)
  = normalForm (MkHExp subStructure hprops2).
Proof.
  intros sameKinds.
  (* Each run's merged holes are the same under both props. *)
  assert (sameRuns : forall holeRun : NonEmpty HoleIndex,
             merge (List.map (holeKind hprops1) (nonEmptyToList holeRun))
             = merge (List.map (holeKind hprops2) (nonEmptyToList holeRun))).
  { intros holeRun. rewrite (map_ext _ _ sameKinds). reflexivity. }
  rewrite !normalForm_inline.
  unfold normalFormInline. cbv beta zeta. cbn [structure props].
  (* The renumbering table is a closed term, so rewriting it reaches
     under the binders of the local functions; then it is a variable,
     and the structure function is the same on both sides. *)
  rewrite (flat_map_ext _ _
             (fun holeRun => f_equal (List.map holeIndexOf)
                               (sameRuns holeRun))).
  match goal with
  | |- context [fold_left ?add ?indices NatMap.empty] =>
      generalize (fold_left add indices NatMap.empty)
  end.
  intros table.
  (* The run is kept folded, so that the run equation still matches. *)
  induction subStructure as [chunkText | prefix holeRun rest restSame];
    cbn -[nonEmptyToList].
  - reflexivity.
  - (* cbn reshapes the recursive call, so the induction hypothesis is
       used up to conversion rather than rewritten. *)
    rewrite sameRuns. f_equal. exact restSame.
Qed.

End NormalFormKinds.

(** ** The monoid laws *)

Section MonoidLaws.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}.

(** Appending texts is associative: a monoid law of the text type. *)
Hypothesis textAppend_assoc : forall first second third : Text,
  textAppend (textAppend first second) third
  = textAppend first (textAppend second third).

(** The unit text is a left unit of appending: a monoid law of the text
    type. *)
Hypothesis textAppend_unit_l : forall text : Text,
  textAppend textUnit text = text.

(** The unit text is a right unit of appending: a monoid law of the text
    type. *)
Hypothesis textAppend_unit_r : forall text : Text,
  textAppend text textUnit = text.

(** Appending runs is associative. *)
Lemma nonEmptyAppend_assoc (first second third : NonEmpty HoleIndex) :
  nonEmptyAppend (nonEmptyAppend first second) third
  = nonEmptyAppend first (nonEmptyAppend second third).
Proof.
  destruct first as [firstHead firstTail],
    second as [secondHead secondTail].
  unfold nonEmptyAppend, nonEmptyToList. simpl.
  rewrite <- app_assoc. reflexivity.
Qed.

(** Composing structures is associative, maximal runs or not. *)
Lemma composeStructure_assoc (first second third : IHExp Text) :
  (first >+> second) >+> third = first >+> (second >+> third).
Proof.
  revert second third.
  induction first as [firstChunk | prefix holeRun rest restAssoc];
    intros second third.
  - destruct second as [secondChunk | secondPrefix secondRun secondRest].
    + destruct third; simpl; rewrite textAppend_assoc; reflexivity.
    + simpl. destruct (secondRest >+> third) as [| nextPrefix nextRun
                                                   nextRest];
        [reflexivity |].
      destruct (isUnit nextPrefix); reflexivity.
  - simpl. rewrite <- restAssoc.
    destruct (rest >+> second) as [composedChunk
                                  | nextPrefix nextRun nextRest];
      [reflexivity |].
    destruct (isUnit nextPrefix) eqn:nextIsUnit; simpl.
    + destruct (nextRest >+> third) as [| laterPrefix laterRun laterRest];
        simpl; rewrite ?nextIsUnit; [reflexivity |].
      destruct (isUnit laterPrefix); simpl; rewrite ?nextIsUnit,
        ?nonEmptyAppend_assoc; reflexivity.
    + reflexivity.
Qed.

(** The unit chunk is a left unit of structure composition. *)
Lemma composeStructure_unit_l (subStructure : IHExp Text) :
  IChunk textUnit >+> subStructure = subStructure.
Proof.
  destruct subStructure; simpl; rewrite textAppend_unit_l; reflexivity.
Qed.

(** The unit chunk is a right unit of composition for a structure with
    maximal runs. *)
Lemma composeStructure_unit_r (subStructure : IHExp Text) :
  RunsMaximal subStructure -> subStructure >+> IChunk textUnit = subStructure.
Proof.
  induction subStructure as [chunkText | prefix holeRun rest restUnit];
    intros runsMaximal; simpl.
  - rewrite textAppend_unit_r. reflexivity.
  - simpl in runsMaximal.
    rewrite (restUnit (noUnitPrefixes_runsMaximal rest runsMaximal)).
    destruct rest as [| restPrefix restRun restRest]; [reflexivity |].
    destruct runsMaximal as [restPrefixNotUnit _].
    rewrite restPrefixNotUnit. reflexivity.
Qed.

(** Composition is associative, up to equality. *)
Theorem compose_assoc (first second third : HExp Text Filling) :
  normalForm (compose (compose first second) third)
  = normalForm (compose first (compose second third)).
Proof.
  unfold compose. simpl structure. simpl props.
  rewrite composeStructure_assoc.
  apply normalForm_ext. apply holeKind_union_assoc.
Qed.

(** [emptyExp] is a left unit of composition, up to equality. *)
Theorem compose_emptyExp_l (expression : HExp Text Filling) :
  normalForm (compose emptyExp expression) = normalForm expression.
Proof.
  destruct expression as [subStructure hprops].
  unfold compose, emptyExp, chunk. simpl structure. simpl props.
  rewrite composeStructure_unit_l.
  apply normalForm_ext. apply holeKind_union_empty_l.
Qed.

(** [emptyExp] is a right unit of composition, up to equality, for an
    expression with maximal runs. *)
Theorem compose_emptyExp_r (expression : HExp Text Filling) :
  RunsMaximal (structure expression) ->
  normalForm (compose expression emptyExp) = normalForm expression.
Proof.
  destruct expression as [subStructure hprops].
  simpl structure. intros runsMaximal.
  unfold compose, emptyExp, chunk. simpl structure. simpl props.
  rewrite (composeStructure_unit_r subStructure runsMaximal).
  apply normalForm_ext. apply holeKind_union_empty_r.
Qed.

(** [emptyExp] is a right unit of composition, up to equality, for every
    expression the public API builds. *)
Corollary reachable_compose_emptyExp_r (expression : HExp Text Filling) :
  Reachable Filling expression ->
  normalForm (compose expression emptyExp) = normalForm expression.
Proof.
  intros reachable.
  destruct (reachable_wellFormed Filling expression reachable)
    as [runsMaximal _].
  exact (compose_emptyExp_r expression runsMaximal).
Qed.

End MonoidLaws.
