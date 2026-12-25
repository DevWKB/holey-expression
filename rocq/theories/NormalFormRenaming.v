(** * A renaming is equal

    A renaming of an expression has the same normal form as the
    expression ([normalForm_renamed]), so the two are equal under the
    library's [==]. It holds for every expression, public or not, with
    ambiguous and repeated indices, and whatever the props say at
    indices outside the structure.

    The proof unfolds the inline normal form ([normalForm_inline]),
    which merges each run inside the view:
    - a renamed run's kinds are the run's kinds, renamed, and merging
      reads only the kinds ([merge_renamed]), so each merged run is the
      original one, renamed;
    - the indices the labels are built from are the original ones,
      renamed;
    - labelling by first occurrence gives a renamed index the label of
      the index, since the renaming is one to one on them
      ([labelTable_renamed]);
    - so relabelling the renamed holes gives the original's normal form.

    The renaming must be one to one: sending both holes of
    [empty 1 +> chunk "-" +> empty 2] to 1 gives a schema that is not
    equal to it ([NormalFormRenamingExamples.collapsed_not_equal]).

    Type parameters: [Text] is the type of the text between holes, and
    [Filling] the type of the fillings. *)

From Stdlib Require Import NArith List Bool Lia.
From HoleyExp Require NatMap NatSet.
From HoleyExp Require Import HExp Normalize NormalizeLaws Renaming.
Import ListNotations.

(** ** Labels by first occurrence *)

Section Labels.

(** [labelsRenamed] labels each index of [seen], renamed by
    [renameIndex], as [labels] labels the index; every key of [labels]
    is in [seen], and every key of [labelsRenamed] is a renamed index of
    [seen]; and the two have the same size. The invariant of
    [labelTable_renamed]'s fold. *)
Definition RenamedLabels (renameIndex : HoleIndex -> HoleIndex)
    (seen : list HoleIndex) (labels labelsRenamed : NatMap.NatMap HoleIndex)
  : Prop :=
  (forall holeIndex : HoleIndex,
     In holeIndex seen ->
     NatMap.lookup (renameIndex holeIndex) labelsRenamed
     = NatMap.lookup holeIndex labels)
  /\ (forall holeIndex : HoleIndex,
        NatMap.member holeIndex labels = true -> In holeIndex seen)
  /\ (forall renamedIndex : HoleIndex,
        NatMap.member renamedIndex labelsRenamed = true ->
        exists holeIndex : HoleIndex,
          In holeIndex seen /\ renameIndex holeIndex = renamedIndex)
  /\ NatMap.size labelsRenamed = NatMap.size labels.

(** One step of the fold keeps the invariant: the next index and its
    renaming get the same label, or neither gets one. *)
Lemma renamedLabels_addLabel (renameIndex : HoleIndex -> HoleIndex)
    (seen : list HoleIndex) (holeIndex : HoleIndex)
    (labels labelsRenamed : NatMap.NatMap HoleIndex) :
  InjectiveOn renameIndex (seen ++ [holeIndex]) ->
  RenamedLabels renameIndex seen labels labelsRenamed ->
  RenamedLabels renameIndex (seen ++ [holeIndex])
    (addLabel labels holeIndex)
    (addLabel labelsRenamed (renameIndex holeIndex)).
Proof.
  intros injective [sameLabels [keysSeen [keysRenamed sameSize]]].
  (* The index just added is in the extended list. *)
  assert (holeIn : In holeIndex (seen ++ [holeIndex])).
  { apply in_or_app. right. left. reflexivity. }
  (* An index of [seen] is in the extended list. *)
  assert (seenIn : forall someIndex : HoleIndex,
             In someIndex seen -> In someIndex (seen ++ [holeIndex])).
  { intros someIndex inSeen. apply in_or_app. left. exact inSeen. }
  (* An index of the extended list is one of [seen] or the new one. *)
  assert (inExtended : forall someIndex : HoleIndex,
             In someIndex (seen ++ [holeIndex]) ->
             In someIndex seen \/ someIndex = holeIndex).
  { intros someIndex inSome. apply in_app_or in inSome as [inSeen | inLast];
      [left; exact inSeen |].
    destruct inLast as [isLast | []]. right. symmetry. exact isLast. }
  unfold addLabel.
  destruct (NatMap.member holeIndex labels) eqn:holeLabelled.
  - (* Seen before: its renaming is labelled too, and nothing changes. *)
    pose proof (keysSeen holeIndex holeLabelled) as holeSeen.
    assert (renamedLabelled :
              NatMap.member (renameIndex holeIndex) labelsRenamed = true).
    { rewrite NatMap.member_lookup, (sameLabels holeIndex holeSeen).
      rewrite NatMap.member_lookup in holeLabelled. exact holeLabelled. }
    rewrite renamedLabelled.
    split; [| split; [| split]].
    + intros someIndex inSome.
      destruct (inExtended someIndex inSome) as [inSeen | isHole];
        [exact (sameLabels someIndex inSeen) |].
      subst someIndex. exact (sameLabels holeIndex holeSeen).
    + intros someIndex someLabelled.
      exact (seenIn someIndex (keysSeen someIndex someLabelled)).
    + intros renamedIndex renamedIn.
      destruct (keysRenamed renamedIndex renamedIn)
        as [someIndex [inSeen isRenamed]].
      exists someIndex.
      split; [exact (seenIn someIndex inSeen) | exact isRenamed].
    + exact sameSize.
  - (* New: its renaming is new too, by injectivity, and both get the
       label that is the common size. *)
    assert (renamedNew :
              NatMap.member (renameIndex holeIndex) labelsRenamed = false).
    { destruct (NatMap.member (renameIndex holeIndex) labelsRenamed)
        eqn:renamedLabelled; [| reflexivity].
      destruct (keysRenamed _ renamedLabelled)
        as [someIndex [inSeen isRenamed]].
      rewrite (injective someIndex holeIndex (seenIn someIndex inSeen)
                 holeIn isRenamed) in inSeen.
      rewrite NatMap.member_lookup, (sameLabels holeIndex inSeen) in
        renamedLabelled.
      rewrite NatMap.member_lookup in holeLabelled.
      rewrite holeLabelled in renamedLabelled. discriminate renamedLabelled. }
    rewrite renamedNew.
    split; [| split; [| split]].
    + intros someIndex inSome.
      rewrite !NatMap.lookup_insert, sameSize.
      destruct (N.eqb_spec someIndex holeIndex) as [isHole | otherIndex].
      * subst someIndex. rewrite N.eqb_refl. reflexivity.
      * destruct (N.eqb_spec (renameIndex someIndex) (renameIndex holeIndex))
          as [sameRenamed | _].
        -- exfalso. exact (otherIndex (injective _ _ inSome holeIn
                                         sameRenamed)).
        -- destruct (inExtended someIndex inSome) as [inSeen | isHole];
             [exact (sameLabels someIndex inSeen) | contradiction].
    + intros someIndex someLabelled.
      rewrite NatMap.member_insert in someLabelled.
      destruct (N.eqb_spec someIndex holeIndex) as [isHole | _].
      * subst someIndex. exact holeIn.
      * exact (seenIn someIndex (keysSeen someIndex someLabelled)).
    + intros renamedIndex renamedIn.
      rewrite NatMap.member_insert in renamedIn.
      destruct (N.eqb_spec renamedIndex (renameIndex holeIndex))
        as [isRenamed | _].
      * exists holeIndex. split; [exact holeIn | symmetry; exact isRenamed].
      * destruct (keysRenamed renamedIndex renamedIn)
          as [someIndex [inSeen isRenamed]].
        exists someIndex.
        split; [exact (seenIn someIndex inSeen) | exact isRenamed].
    + rewrite (NatMap.size_insert_new _ _ _ holeLabelled),
        (NatMap.size_insert_new _ _ _ renamedNew), sameSize.
      reflexivity.
Qed.

(** The fold over the rest of the indices keeps the invariant, from any
    pair of tables that has it. *)
Lemma renamedLabels_fold (renameIndex : HoleIndex -> HoleIndex) :
  forall (laterIndices seen : list HoleIndex)
         (labels labelsRenamed : NatMap.NatMap HoleIndex),
  InjectiveOn renameIndex (seen ++ laterIndices) ->
  RenamedLabels renameIndex seen labels labelsRenamed ->
  RenamedLabels renameIndex (seen ++ laterIndices)
    (fold_left addLabel laterIndices labels)
    (fold_left addLabel (map renameIndex laterIndices) labelsRenamed).
Proof.
  induction laterIndices as [| holeIndex afterIndices afterKeeps];
    intros seen labels labelsRenamed injective related.
  - rewrite app_nil_r. exact related.
  - cbn [fold_left map].
    (* The list is the same, with the next index moved to [seen]. *)
    assert (moved : seen ++ holeIndex :: afterIndices
                    = (seen ++ [holeIndex]) ++ afterIndices).
    { rewrite <- app_assoc. reflexivity. }
    rewrite moved in *.
    apply afterKeeps; [exact injective |].
    apply renamedLabels_addLabel; [| exact related].
    apply (injectiveOn_incl renameIndex _ _
             (fun someIndex inSome => in_or_app _ _ _ (or_introl inSome))
             injective).
Qed.

(** Labelling the renamed indices gives each renamed index the label of
    the index, when the renaming is one to one on them. Each hypothesis
    is needed: with [[1; 2]] sent to [[5; 5]], 5 is labelled 0 and 2 is
    labelled 1; and an index outside the list has no label, while its
    image may be a listed index's, which has one. *)
Lemma labelTable_renamed (renameIndex : HoleIndex -> HoleIndex)
    (indices : list HoleIndex) (holeIndex : HoleIndex) :
  InjectiveOn renameIndex indices -> In holeIndex indices ->
  NatMap.lookup (renameIndex holeIndex)
    (labelTable (map renameIndex indices))
  = NatMap.lookup holeIndex (labelTable indices).
Proof.
  intros injective holeIn.
  (* The empty tables are related, with nothing seen. *)
  assert (startRelated :
            RenamedLabels renameIndex [] NatMap.empty NatMap.empty).
  { split; [| split; [| split]].
    - intros someIndex [].
    - intros someIndex someLabelled.
      rewrite NatMap.member_empty in someLabelled. discriminate.
    - intros someIndex someLabelled.
      rewrite NatMap.member_empty in someLabelled. discriminate.
    - reflexivity. }
  destruct (renamedLabels_fold renameIndex indices [] NatMap.empty
              NatMap.empty injective startRelated) as [sameLabels _].
  exact (sameLabels holeIndex holeIn).
Qed.

(** The fold labels every index it reads, and keeps every label it
    starts from. *)
Lemma addLabel_fold_member :
  forall (indices : list HoleIndex) (labels : NatMap.NatMap HoleIndex)
         (holeIndex : HoleIndex),
  (In holeIndex indices \/ NatMap.member holeIndex labels = true) ->
  NatMap.member holeIndex (fold_left addLabel indices labels) = true.
Proof.
  induction indices as [| firstIndex laterIndices laterMember];
    intros labels holeIndex labelledOrRead.
  - destruct labelledOrRead as [[] | labelled]. exact labelled.
  - cbn [fold_left]. apply laterMember.
    destruct labelledOrRead as [[isFirst | inLater] | labelled];
      [| left; exact inLater |]; right; unfold addLabel.
    + subst firstIndex.
      destruct (NatMap.member holeIndex labels) eqn:labelled;
        [exact labelled |].
      rewrite NatMap.member_insert, N.eqb_refl. reflexivity.
    + destruct (NatMap.member firstIndex labels); [exact labelled |].
      rewrite NatMap.member_insert, labelled.
      destruct (N.eqb holeIndex firstIndex); reflexivity.
Qed.

(** Every index of the list has a label, and an index outside it has
    none. *)
Lemma labelTable_defined (indices : list HoleIndex) (holeIndex : HoleIndex) :
  In holeIndex indices ->
  NatMap.member holeIndex (labelTable indices) = true.
Proof.
  intros holeIn. apply addLabel_fold_member. left. exact holeIn.
Qed.

(** Every label of [labels] is below its size, and no two keys share a
    label. The invariant of [labelTable_injective]'s fold. *)
Definition DistinctLabels (labels : NatMap.NatMap HoleIndex) : Prop :=
  (forall holeIndex label : HoleIndex,
     NatMap.lookup holeIndex labels = Some label ->
     (label < N.of_nat (NatMap.size labels))%N)
  /\ (forall first second label : HoleIndex,
        NatMap.lookup first labels = Some label ->
        NatMap.lookup second labels = Some label -> first = second).

(** One step of the fold keeps the invariant: a new index gets the
    label [size], above every label so far. *)
Lemma distinctLabels_addLabel (labels : NatMap.NatMap HoleIndex)
    (holeIndex : HoleIndex) :
  DistinctLabels labels -> DistinctLabels (addLabel labels holeIndex).
Proof.
  intros [labelsBelow labelsDistinct]. unfold DistinctLabels, addLabel.
  destruct (NatMap.member holeIndex labels) eqn:holeLabelled;
    [split; assumption |].
  rewrite (NatMap.size_insert_new _ _ _ holeLabelled).
  split.
  - intros someIndex label lookedUp.
    rewrite NatMap.lookup_insert in lookedUp.
    destruct (N.eqb someIndex holeIndex).
    + injection lookedUp as <-. lia.
    + pose proof (labelsBelow _ _ lookedUp). lia.
  - intros first second label firstLooked secondLooked.
    rewrite NatMap.lookup_insert in firstLooked, secondLooked.
    destruct (N.eqb first holeIndex) eqn:firstIs,
      (N.eqb second holeIndex) eqn:secondIs.
    + apply N.eqb_eq in firstIs, secondIs. congruence.
    + injection firstLooked as <-.
      pose proof (labelsBelow _ _ secondLooked). lia.
    + injection secondLooked as <-.
      pose proof (labelsBelow _ _ firstLooked). lia.
    + exact (labelsDistinct _ _ _ firstLooked secondLooked).
Qed.

(** The fold keeps the invariant, from any table that has it. *)
Lemma distinctLabels_fold :
  forall (indices : list HoleIndex) (labels : NatMap.NatMap HoleIndex),
  DistinctLabels labels -> DistinctLabels (fold_left addLabel indices labels).
Proof.
  induction indices as [| holeIndex laterIndices laterDistinct];
    intros labels distinct; [exact distinct |].
  cbn [fold_left]. apply laterDistinct, distinctLabels_addLabel, distinct.
Qed.

(** No two indices get the same label. Each lookup is needed: without
    one, that index is any, such as 7 against 1 in the list [[1]]. *)
Lemma labelTable_injective (indices : list HoleIndex)
    (first second label : HoleIndex) :
  NatMap.lookup first (labelTable indices) = Some label ->
  NatMap.lookup second (labelTable indices) = Some label ->
  first = second.
Proof.
  intros firstLooked secondLooked.
  (* The empty table has no label at all. *)
  assert (startDistinct : DistinctLabels (@NatMap.empty HoleIndex)).
  { split; intros * lookedUp; rewrite NatMap.lookup_empty in lookedUp;
      discriminate. }
  destruct (distinctLabels_fold indices NatMap.empty startDistinct)
    as [_ distinct].
  exact (distinct _ _ _ firstLooked secondLooked).
Qed.

End Labels.

(** ** Renamed holes and runs *)

Section RenamedRuns.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}.

(** Renaming a hole renames its index. *)
Lemma holeIndexOf_renameHole (renameIndex : HoleIndex -> HoleIndex)
    (hole : NHole Filling) :
  holeIndexOf (renameHole renameIndex hole)
  = renameIndex (holeIndexOf hole).
Proof. destruct hole; reflexivity. Qed.

(** [mergeAfter] reads only the kinds, so it commutes with renaming,
    whatever its flag. *)
Lemma mergeAfter_renamed (renameIndex : HoleIndex -> HoleIndex) :
  forall (afterEmpty : bool) (holes : list (NHole Filling)),
  mergeAfter afterEmpty (map (renameHole renameIndex) holes)
  = map (renameHole renameIndex) (mergeAfter afterEmpty holes).
Proof.
  intros afterEmpty holes. revert afterEmpty.
  induction holes as [| [holeIndex | holeIndex filling | holeIndex filling
                         | holeIndex] later laterRenamed];
    intros afterEmpty; cbn [map mergeAfter renameHole];
    [reflexivity | destruct afterEmpty |..];
    rewrite laterRenamed; reflexivity.
Qed.

(** Merging reads only the kinds, so it commutes with renaming. *)
Lemma merge_renamed (renameIndex : HoleIndex -> HoleIndex)
    (holes : list (NHole Filling)) :
  merge (map (renameHole renameIndex) holes)
  = map (renameHole renameIndex) (merge holes).
Proof. apply mergeAfter_renamed. Qed.

(** The runs of a renamed structure are its runs, renamed. *)
Lemma holeRuns_renameStructure (renameIndex : HoleIndex -> HoleIndex)
    (subStructure : IHExp Text) :
  holeRuns (renameStructure renameIndex subStructure)
  = map (renameRun renameIndex) (holeRuns subStructure).
Proof.
  induction subStructure as [chunkText | prefix holeRun rest restRuns];
    [reflexivity |].
  cbn [renameStructure holeRuns map]. rewrite restRuns. reflexivity.
Qed.

(** A run of the structure, renamed and merged under the renamed props,
    is the run merged under the original props, renamed. *)
Lemma mergedRun_renamed (renameIndex : HoleIndex -> HoleIndex)
    (subStructure : IHExp Text) (hprops propsRenamed : HoleProps Filling)
    (holeRun : NonEmpty HoleIndex) :
  RenamedProps renameIndex (holeIndices subStructure) hprops propsRenamed ->
  In holeRun (holeRuns subStructure) ->
  merge (map (holeKind propsRenamed)
           (nonEmptyToList (renameRun renameIndex holeRun)))
  = map (renameHole renameIndex)
      (merge (map (holeKind hprops) (nonEmptyToList holeRun))).
Proof.
  intros kindsRenamed runIn.
  rewrite nonEmptyToList_renameRun, map_map, <- merge_renamed, map_map.
  f_equal. apply map_ext_in. intros holeIndex inRun.
  apply kindsRenamed. unfold holeIndices. apply in_flat_map.
  exists holeRun. split; [exact runIn | exact inRun].
Qed.

End RenamedRuns.

(** ** The theorem *)

Section NormalFormRenamed.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}.

(** A renaming is equal: it has the same normal form. *)
Theorem normalForm_renamed (renameIndex : HoleIndex -> HoleIndex)
    (expOriginal expRenamed : HExp Text Filling) :
  IsRenaming renameIndex expOriginal expRenamed ->
  normalForm expRenamed = normalForm expOriginal.
Proof.
  destruct expOriginal as [wholeStructure hprops],
    expRenamed as [structureRenamed propsRenamed].
  intros [injective [structureIs kindsRenamed]].
  cbn [structure props] in *. subst structureRenamed.
  (* Each run, renamed and merged, is the merged run, renamed. *)
  pose proof (fun holeRun runIn =>
                mergedRun_renamed renameIndex wholeStructure hprops
                  propsRenamed holeRun kindsRenamed runIn) as runsRenamed.
  (* The merged holes' indices, from which the labels are built. *)
  set (mergedIndices :=
         flat_map
           (fun holeRun =>
              map holeIndexOf
                (merge (map (holeKind hprops) (nonEmptyToList holeRun))))
           (holeRuns wholeStructure)).
  (* On the renamed side, they are the same indices, renamed. *)
  assert (indicesRenamed :
            flat_map
              (fun holeRun =>
                 map holeIndexOf
                   (merge (map (holeKind propsRenamed)
                             (nonEmptyToList holeRun))))
              (holeRuns (renameStructure renameIndex wholeStructure))
            = map renameIndex mergedIndices).
  { unfold mergedIndices. rewrite holeRuns_renameStructure.
    induction (holeRuns wholeStructure) as [| holeRun laterRuns laterSame];
      [reflexivity |].
    cbn [map flat_map]. rewrite map_app.
    rewrite (runsRenamed holeRun (or_introl eq_refl)), map_map.
    rewrite (map_ext _ _ (holeIndexOf_renameHole renameIndex)), <- map_map.
    rewrite laterSame; [reflexivity |].
    intros laterRun laterIn. exact (runsRenamed laterRun (or_intror laterIn)). }
  (* The merged indices are indices of the structure, so the renaming is
     one to one on them. *)
  assert (mergedInjective : InjectiveOn renameIndex mergedIndices).
  { apply (injectiveOn_incl renameIndex _ (holeIndices wholeStructure));
      [| exact injective].
    intros holeIndex inMerged. apply (mergeFrom_incl hprops).
    unfold holeIndices. rewrite holeRuns_mergeFrom, flat_map_concat_map,
      map_map.
    rewrite (map_ext _ _ (mergeRun_indices hprops)), <- flat_map_concat_map.
    exact inMerged. }
  (* Every merged index has its label, and its renaming the same one. *)
  assert (labelsAgree :
            forall holeIndex : HoleIndex,
              In holeIndex mergedIndices ->
              NatMap.member holeIndex (labelTable mergedIndices) = true
              /\ NatMap.lookup (renameIndex holeIndex)
                   (labelTable (map renameIndex mergedIndices))
                 = NatMap.lookup holeIndex (labelTable mergedIndices)).
  { intros holeIndex inMerged.
    split; [exact (labelTable_defined mergedIndices holeIndex inMerged) |].
    exact (labelTable_renamed renameIndex mergedIndices holeIndex
             mergedInjective inMerged). }
  (* Each hole of a merged run of the structure has its index merged. *)
  assert (holesMerged :
            forall (holeRun : NonEmpty HoleIndex) (hole : NHole Filling),
              In holeRun (holeRuns wholeStructure) ->
              In hole (merge (map (holeKind hprops)
                                (nonEmptyToList holeRun))) ->
              In (holeIndexOf hole) mergedIndices).
  { intros holeRun hole runIn holeIn. unfold mergedIndices.
    apply in_flat_map. exists holeRun.
    split; [exact runIn | apply in_map; exact holeIn]. }
  rewrite !normalForm_inline. unfold normalFormInline. cbv beta zeta.
  cbn [structure props].
  rewrite indicesRenamed. fold mergedIndices.
  clearbody mergedIndices. clear indicesRenamed mergedInjective.
  revert labelsAgree.
  generalize (labelTable (map renameIndex mergedIndices)) as tableRenamed.
  generalize (labelTable mergedIndices) as table.
  intros table tableRenamed labelsAgree.
  (* The structure function is the same on both sides, run by run; the
     induction keeps the facts for every later run. *)
  clear injective kindsRenamed.
  revert runsRenamed holesMerged.
  induction wholeStructure as [chunkText | prefix holeRun rest restSame];
    intros runsRenamed holesMerged; [reflexivity |].
  cbn -[nonEmptyToList merge renameRun].
  f_equal.
  - rewrite (runsRenamed holeRun (or_introl eq_refl)), map_map.
    apply map_ext_in. intros hole holeIn.
    pose proof (holesMerged holeRun hole (or_introl eq_refl) holeIn)
      as indexMerged.
    destruct (labelsAgree _ indexMerged) as [labelled sameLabel].
    rewrite NatMap.member_lookup in labelled.
    destruct hole as [holeIndex | holeIndex filling | holeIndex filling
                     | holeIndex];
      cbn [renameHole holeIndexOf] in *; rewrite sameLabel;
      destruct (NatMap.lookup holeIndex table);
      solve [reflexivity | discriminate labelled].
  - apply restSame.
    + intros laterRun laterIn. exact (runsRenamed laterRun (or_intror laterIn)).
    + intros laterRun hole laterIn holeIn.
      exact (holesMerged laterRun hole (or_intror laterIn) holeIn).
Qed.

End NormalFormRenamed.

(** ** Worked examples *)

Module NormalFormRenamingExamples.
Import RenamingExamples String.
Local Open Scope string_scope.
Local Open Scope N_scope.

(** [expDashedRenamed] is a renaming of [expDashed] by [renameDashed]. *)
Lemma dashed_isRenaming :
  IsRenaming renameDashed expDashed expDashedRenamed.
Proof.
  split; [| split].
  - intros first second firstIn secondIn.
    cbn in firstIn, secondIn.
    destruct firstIn as [<- | [<- | []]], secondIn as [<- | [<- | []]];
      cbn; congruence.
  - reflexivity.
  - intros holeIndex holeIn. cbn in holeIn.
    destruct holeIn as [<- | [<- | []]]; reflexivity.
Qed.

(** So the two are equal: an instance of the theorem. *)
Example dashed_equal : normalForm expDashedRenamed = normalForm expDashed.
Proof.
  exact (normalForm_renamed renameDashed expDashed expDashedRenamed
           dashed_isRenaming).
Qed.

(** The claim holds where [normalize] merges: two empty holes in one
    run, renamed, give the same normal form, with one hole. *)
Example merged_run_equal :
  normalForm (empty 7 +> empty 4 +> chunk "a" : StringExp)
  = normalForm (empty 1 +> empty 2 +> chunk "a" : StringExp).
Proof. reflexivity. Qed.

(** Without injectivity it fails: sending both holes of [expDashed] to 1
    gives a schema that is not equal to it, since the two occurrences
    now share an index. *)
Example collapsed_not_equal :
  normalForm (empty 1 +> chunk "-" +> empty 1 : StringExp)
  <> normalForm expDashed.
Proof. vm_compute. discriminate. Qed.

End NormalFormRenamingExamples.
