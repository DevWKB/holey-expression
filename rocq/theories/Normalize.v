(** * The normal form through [normalize]

    The library's [normalForm] is the renumbered view of [normalize],
    which merges each stretch of consecutive empty holes in a run on the
    expression itself. The proofs of soundness and of the monoid laws
    unfold the inline normal form [normalFormInline] instead, which
    merges inside the view. [normalForm_inline] proves the two equal for
    every expression, so those proofs hold of the library's normal form.

    Run by run: [keepAfter] keeps exactly the indices of the holes that
    [merge] keeps ([keepAfter_indices], [mergeRun_indices]), and a kept
    index has the same kind in the normalized props as before, since only
    an empty index that no longer occurs leaves them
    ([normalize_kinds]).

    Type parameters: [Text] is the type of the text between holes, and
    [Filling] the type of the fillings. *)

From Stdlib Require Import List Bool.
From HoleyExp Require NatMap NatSet.
From HoleyExp Require Import HExp.
Import ListNotations.

Section Normalize.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}.

(** [mergeAfter] on a list that starts with a hole's kind: an empty hole
    is dropped after an empty kept hole, and kept otherwise; any other
    hole is kept. *)
Lemma mergeAfter_kind_cons (hprops : HoleProps Filling) (afterEmpty : bool)
    (holeIndex : HoleIndex) (laterHoles : list (NHole Filling)) :
  mergeAfter afterEmpty (holeKind hprops holeIndex :: laterHoles)
  = if isEmptyHole hprops holeIndex
    then if afterEmpty then mergeAfter true laterHoles
         else holeKind hprops holeIndex :: mergeAfter true laterHoles
    else holeKind hprops holeIndex :: mergeAfter false laterHoles.
Proof.
  unfold holeKind, caseHole, isEmptyHole.
  destruct (NatSet.member holeIndex (emptyHolesHP hprops)); [reflexivity |].
  destruct (NatMap.lookup holeIndex (filledHolesHP hprops)); [reflexivity |].
  destruct (NatMap.lookup holeIndex (pluggedHolesHP hprops)); reflexivity.
Qed.

(** A hole's kind carries its index. *)
Lemma holeIndexOf_holeKind (hprops : HoleProps Filling)
    (holeIndex : HoleIndex) :
  holeIndexOf (holeKind hprops holeIndex) = holeIndex.
Proof.
  unfold holeKind, caseHole.
  destruct (NatSet.member holeIndex (emptyHolesHP hprops)); [reflexivity |].
  destruct (NatMap.lookup holeIndex (filledHolesHP hprops)); [reflexivity |].
  destruct (NatMap.lookup holeIndex (pluggedHolesHP hprops)); reflexivity.
Qed.

(** [keepAfter] keeps the indices of the holes that [mergeAfter] keeps,
    with the flag saying whether the kept index is empty. *)
Lemma keepAfter_indices (hprops : HoleProps Filling)
    (laterIndices : list HoleIndex) (keptIndex : HoleIndex) :
  map holeIndexOf
    (mergeAfter (isEmptyHole hprops keptIndex)
       (map (holeKind hprops) laterIndices))
  = keepAfter hprops keptIndex laterIndices.
Proof.
  revert keptIndex.
  induction laterIndices as [| holeIndex afterIndices afterKept];
    intros keptIndex; [reflexivity |].
  cbn [map keepAfter]. rewrite mergeAfter_kind_cons.
  destruct (isEmptyHole hprops holeIndex) eqn:holeEmpty;
    destruct (isEmptyHole hprops keptIndex) eqn:keptEmpty;
    cbn [andb map]; rewrite ?holeIndexOf_holeKind.
  - rewrite <- keptEmpty. apply afterKept.
  - rewrite <- holeEmpty. f_equal. apply afterKept.
  - rewrite <- holeEmpty. f_equal. apply afterKept.
  - rewrite <- holeEmpty. f_equal. apply afterKept.
Qed.

(** The kinds of the indices [keepAfter] keeps are the holes that
    [mergeAfter] keeps. *)
Lemma keepAfter_kinds (hprops : HoleProps Filling)
    (laterIndices : list HoleIndex) (keptIndex : HoleIndex) :
  map (holeKind hprops) (keepAfter hprops keptIndex laterIndices)
  = mergeAfter (isEmptyHole hprops keptIndex)
      (map (holeKind hprops) laterIndices).
Proof.
  revert keptIndex.
  induction laterIndices as [| holeIndex afterIndices afterKept];
    intros keptIndex; [reflexivity |].
  cbn [map keepAfter]. rewrite mergeAfter_kind_cons.
  destruct (isEmptyHole hprops holeIndex) eqn:holeEmpty;
    destruct (isEmptyHole hprops keptIndex) eqn:keptEmpty;
    cbn [andb map].
  - rewrite <- keptEmpty. apply afterKept.
  - rewrite <- holeEmpty. f_equal. apply afterKept.
  - rewrite <- holeEmpty. f_equal. apply afterKept.
  - rewrite <- holeEmpty. f_equal. apply afterKept.
Qed.

(** A merged run lists the indices of the holes that [merge] keeps. *)
Lemma mergeRun_indices (hprops : HoleProps Filling)
    (holeRun : NonEmpty HoleIndex) :
  nonEmptyToList (mergeRun hprops holeRun)
  = map holeIndexOf
      (merge (map (holeKind hprops) (nonEmptyToList holeRun))).
Proof.
  destruct holeRun as [firstIndex laterIndices].
  unfold mergeRun, merge, nonEmptyToList. cbn [fst snd map].
  rewrite mergeAfter_kind_cons, <- keepAfter_indices.
  destruct (isEmptyHole hprops firstIndex) eqn:firstEmpty;
    cbn [map]; rewrite holeIndexOf_holeKind; reflexivity.
Qed.

(** The kinds of a merged run are the holes that [merge] keeps. *)
Lemma mergeRun_kinds (hprops : HoleProps Filling)
    (holeRun : NonEmpty HoleIndex) :
  map (holeKind hprops) (nonEmptyToList (mergeRun hprops holeRun))
  = merge (map (holeKind hprops) (nonEmptyToList holeRun)).
Proof.
  destruct holeRun as [firstIndex laterIndices].
  unfold mergeRun, merge, nonEmptyToList. cbn [fst snd map].
  rewrite mergeAfter_kind_cons, keepAfter_kinds.
  destruct (isEmptyHole hprops firstIndex); reflexivity.
Qed.

(** The runs of a merged structure are its runs, each merged. *)
Lemma holeRuns_mergeFrom (hprops : HoleProps Filling)
    (subStructure : IHExp Text) :
  holeRuns (mergeFrom hprops subStructure)
  = map (mergeRun hprops) (holeRuns subStructure).
Proof.
  induction subStructure as [chunkText | prefix holeRun rest restRuns];
    cbn [mergeFrom holeRuns map]; [reflexivity |].
  rewrite restRuns. reflexivity.
Qed.

(** An index that occurs in the normalized structure has the same kind in
    the normalized props as in the original ones: only an empty index
    that no longer occurs leaves them. *)
Lemma normalize_kinds (expression : HExp Text Filling)
    (holeIndex : HoleIndex) :
  In holeIndex (holeIndices (structure (normalize expression))) ->
  holeKind (props (normalize expression)) holeIndex
  = holeKind (props expression) holeIndex.
Proof.
  intros occurs.
  unfold normalize in *. cbv zeta in *. cbn [structure props] in *.
  unfold holeKind, caseHole. cbn [emptyHolesHP filledHolesHP pluggedHolesHP].
  rewrite NatSet.member_filter.
  apply NatSet.member_fromList in occurs. rewrite occurs.
  reflexivity.
Qed.

(** The normal form equals the inline normal form, for every expression,
    public or not. *)
Theorem normalForm_inline (expression : HExp Text Filling) :
  normalForm expression = normalFormInline expression.
Proof.
  destruct expression as [wholeStructure hprops].
  (* The index list the renumbering table is built from is the same. *)
  assert (sameIndices :
            holeIndices (mergeFrom hprops wholeStructure)
            = flat_map
                (fun holeRun =>
                   map holeIndexOf
                     (merge (map (holeKind hprops) (nonEmptyToList holeRun))))
                (holeRuns wholeStructure)).
  { unfold holeIndices. rewrite holeRuns_mergeFrom.
    induction (holeRuns wholeStructure) as [| holeRun laterRuns laterSame];
      cbn [map flat_map]; [reflexivity |].
    rewrite mergeRun_indices, laterSame. reflexivity. }
  (* Each index of the merged structure keeps its kind. *)
  pose proof (normalize_kinds (MkHExp wholeStructure hprops)) as keptKinds.
  unfold normalForm, normalFormInline. cbv zeta.
  unfold normalize in *. cbv zeta in *. cbn [structure props] in *.
  rewrite sameIndices.
  (* The table is now one closed term on both sides. *)
  match goal with
  | |- context [fold_left ?add ?indices NatMap.empty] =>
      generalize (fold_left add indices NatMap.empty)
  end.
  intros table.
  match goal with
  | |- context [holeKind ?propsTerm] =>
      set (hpropsNormalized := propsTerm)
  end.
  (* The agreement, restated for the props as the goal spells them, with
     the index list rewritten as in the table. *)
  assert (agreeKinds :
            forall holeIndex : HoleIndex,
              In holeIndex (holeIndices (mergeFrom hprops wholeStructure)) ->
              holeKind hpropsNormalized holeIndex = holeKind hprops holeIndex).
  { intros holeIndex occurs. unfold hpropsNormalized.
    rewrite <- sameIndices. exact (keptKinds holeIndex occurs). }
  clearbody hpropsNormalized. clear keptKinds sameIndices.
  rename agreeKinds into keptKinds.
  (* The props are now a variable that agrees with the original ones on
     every index of the merged structure; the induction keeps that for
     each sub-structure. *)
  revert keptKinds.
  induction wholeStructure as [chunkText | prefix holeRun rest restSame];
    intros keptKinds; [reflexivity |].
  cbn [mergeFrom].
  cbv beta iota fix.
  rewrite <- mergeRun_kinds.
  rewrite (map_ext_in _ _ _ (fun holeIndex inRun =>
             keptKinds holeIndex (in_or_app _ _ _ (or_introl inRun)))).
  f_equal.
  apply restSame. intros holeIndex inRest.
  apply keptKinds. apply in_or_app. right. exact inRest.
Qed.

End Normalize.
