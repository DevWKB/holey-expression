(** * Matching respects equality on schemas with no ambiguous hole

    Two schemas with no ambiguous hole that are equal under the library's
    [==], that is, with the same normal form, are renamings of each
    other ([equal_isRenaming]). The renaming pairs each index of the
    first with the index of the second that has its label in the normal
    form ([partnerIndex]); it is the map that pairs their hole
    occurrences in reading order. So, with each hole of the second read
    by the fold of its partner, matching the two gives the same outcome,
    up to the hole a failure names, and views equal under [==]
    ([matchIncrementalWith_respectsEq]). With the first-delimiter folds
    of each schema, the folds correspond by themselves
    ([matchIncrementalWith_respectsEq_firstDelimited]), since the first
    delimiter of a renamed index is the index's
    ([firstDelimiter_renamed]).

    The proof of [equal_isRenaming]:
    - with no ambiguous hole no run has two adjacent empty holes, since
      the first of such a pair has no delimiter, so [normalize] keeps the
      structure ([normalize_unambiguous]);
    - equal normal forms then have the same chunks and runs, and at each
      position the same label and the same kind up to the index
      ([views_equal_renamed]);
    - labels are one to one ([labelTable_injective]), so the partner of
      each index is the index at its positions, and no two indices share
      a partner.

    The hypothesis is needed on both sides: [empty 1 +> empty 2 +> "a"]
    is equal to [empty 1 +> "a"], but not a renaming of it, and the two
    match differently
    ([MatcherRespectsEqualityExamples.ambiguous_matches_differently]).

    Type parameters: [Text] is the type of the text between holes,
    [Filling] the type of the fillings, and [Character] the type of the
    characters of the input. *)

From Stdlib Require Import NArith List Bool.
From HoleyExp Require NatMap NatSet.
From HoleyExp Require Import HExp Reachable Normalize Soundness NormalizeLaws
  Renaming NormalFormRenaming Matcher MatcherFunction MatcherFunctionViews
  Folds MatcherRoundTrip MatcherRenaming NormalizeAmbiguity.
Import ListNotations.

(** ** No ambiguous hole: [normalize] keeps the structure *)

Section Unambiguous.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}
  `{HoleFilling Text Filling}.

(** With no ambiguous hole among the holes [runHoles] of a run before
    [rest], no two of them are adjacent empty holes: the first of such a
    pair would have no delimiter. *)
Lemma noAmbiguousInRun_noAdjacentEmpty (hprops : HoleProps Filling)
    (rest : IHExp Text) :
  forall runHoles : list HoleIndex,
  ambiguousInRun hprops runHoles rest = [] ->
  NoAdjacentEmpty (map tok (map (holeKind hprops) runHoles)).
Proof.
  induction runHoles as [| hole afterHole afterOk];
    intros noneHere; [exact I |].
  cbn [ambiguousInRun] in noneHere.
  destruct (isAmbiguousAt hprops hole afterHole rest) eqn:ambiguousHere;
    [discriminate noneHere |].
  cbn [map]. apply noAdjacentEmpty_cons.
  split; [exact (afterOk noneHere) |].
  intros holeEmpty.
  destruct afterHole as [| nextHole laterHoles]; [discriminate |].
  cbn [map hd_error]. intros nextIsEmpty.
  injection nextIsEmpty as nextEmpty.
  apply tok_holeKind in holeEmpty, nextEmpty.
  unfold isAmbiguousAt in ambiguousHere.
  rewrite (delimiter_at_empty hprops nextHole laterHoles rest nextEmpty)
    in ambiguousHere.
  unfold isEmptyHole in holeEmpty. unfold caseHole in ambiguousHere.
  rewrite holeEmpty in ambiguousHere. discriminate ambiguousHere.
Qed.

(** With no ambiguous hole, no run has two adjacent empty holes. *)
Lemma noAmbiguous_noAdjacentEmpty (hprops : HoleProps Filling)
    (subStructure : IHExp Text) (holeRun : NonEmpty HoleIndex) :
  ambiguousFrom hprops subStructure = [] ->
  In holeRun (holeRuns subStructure) ->
  NoAdjacentEmpty
    (map tok (map (holeKind hprops) (nonEmptyToList holeRun))).
Proof.
  induction subStructure as [chunkText | prefix firstRun rest restOk];
    intros noneFrom runIn; [destruct runIn |].
  cbn [ambiguousFrom] in noneFrom.
  apply app_eq_nil in noneFrom as [noneInRun noneAfter].
  destruct runIn as [isFirst | inRest];
    [subst holeRun | exact (restOk noneAfter inRest)].
  exact (noAmbiguousInRun_noAdjacentEmpty hprops rest _ noneInRun).
Qed.

(** With no ambiguous hole, [normalize] keeps the structure. *)
Lemma normalize_unambiguous (expression : HExp Text Filling) :
  ambiguousHoles expression = [] ->
  structure (normalize expression) = structure expression.
Proof.
  intros noneAmbiguous. rewrite ambiguousHoles_from in noneAmbiguous.
  unfold normalize. cbv zeta. cbn [structure].
  apply mergeFrom_id. intros holeRun runIn.
  exact (noAmbiguous_noAdjacentEmpty _ _ _ noneAmbiguous runIn).
Qed.

End Unambiguous.

(** ** The partner of an index *)

Section Partners.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}.

(** The label of [holeIndex] in the normal form of [expression], if it
    occurs in the structure: its rank in order of first occurrence. *)
Definition labelOf (expression : HExp Text Filling) (holeIndex : HoleIndex)
  : option HoleIndex :=
  NatMap.lookup holeIndex (labelTable (holeIndices (structure expression))).

(** The hole of [expSecond] that [holeIndex] of [expFirst] pairs with:
    the first index of [expSecond] with the same label. [holeIndex]
    itself if there is none. *)
Definition partnerIndex (expFirst expSecond : HExp Text Filling)
    (holeIndex : HoleIndex) : HoleIndex :=
  (* Whether [candidate] has the label of [holeIndex]. *)
  let hasLabel (candidate : HoleIndex) : bool :=
    match labelOf expSecond candidate, labelOf expFirst holeIndex with
    | Some labelSecond, Some label => N.eqb labelSecond label
    | _, _ => false
    end in
  match find hasLabel (holeIndices (structure expSecond)) with
  | Some partner => partner
  | None => holeIndex
  end.

(** The partner of an index of [expFirst] is the index of [expSecond]
    with its label. *)
Lemma partnerIndex_label (expFirst expSecond : HExp Text Filling)
    (holeIndex partner : HoleIndex) :
  In holeIndex (holeIndices (structure expFirst)) ->
  In partner (holeIndices (structure expSecond)) ->
  labelOf expSecond partner = labelOf expFirst holeIndex ->
  partnerIndex expFirst expSecond holeIndex = partner.
Proof.
  intros holeIn partnerIn sameLabel.
  pose proof (labelTable_defined _ _ holeIn) as labelled.
  rewrite NatMap.member_lookup in labelled.
  unfold partnerIndex. cbv zeta.
  destruct (labelOf expFirst holeIndex) as [label |] eqn:holeLabel;
    [| unfold labelOf in holeLabel; rewrite holeLabel in labelled;
       discriminate labelled].
  destruct (find _ (holeIndices (structure expSecond)))
    as [found |] eqn:findIs.
  - apply find_some in findIs as [_ foundHasLabel].
    destruct (labelOf expSecond found) as [foundLabel |] eqn:foundLabelIs;
      [| discriminate foundHasLabel].
    apply N.eqb_eq in foundHasLabel. subst foundLabel.
    unfold labelOf in foundLabelIs, sameLabel.
    exact (labelTable_injective _ _ _ _ foundLabelIs sameLabel).
  - exfalso. apply (find_none _ _ findIs) in partnerIn.
    rewrite sameLabel, N.eqb_refl in partnerIn. discriminate partnerIn.
Qed.

End Partners.

(** ** Equal views are renamed *)

Section RenamedHoles.
Context {Filling : Type}.

(** Two holes equal after renaming have the same kind and filling: the
    second is the first with its index renamed by [renameBetween], when
    that sends the first's index to the second's. [renameIndex] and
    [renameSecond] are the renamings the two holes were equal under. *)
Lemma renameHole_sameKind
    (renameIndex renameSecond renameBetween : HoleIndex -> HoleIndex)
    (hole holeSecond : NHole Filling) :
  renameHole renameIndex hole = renameHole renameSecond holeSecond ->
  renameBetween (holeIndexOf hole) = holeIndexOf holeSecond ->
  renameHole renameBetween hole = holeSecond.
Proof.
  destruct hole, holeSecond; cbn [renameHole holeIndexOf];
    intros sameHoles toSecond; try discriminate sameHoles;
    injection sameHoles; intros; subst; reflexivity.
Qed.

End RenamedHoles.

Section EqualViews.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}.

(** The props of the first structure. *)
Variable hprops : HoleProps Filling.
(** The props of the second structure. *)
Variable propsSecond : HoleProps Filling.
(** The new label of an index of the first structure. *)
Variable relabel : HoleIndex -> HoleIndex.
(** The new label of an index of the second structure. *)
Variable relabelSecond : HoleIndex -> HoleIndex.
(** The first structure as equality sees it, from a sub-structure on. *)
Variable viewFirst : IHExp Text -> NExp Text Filling.
(** The second structure as equality sees it, from a sub-structure on. *)
Variable viewSecond : IHExp Text -> NExp Text Filling.

(** [viewFirst] of a chunk, as [normalForm] does it. *)
Hypothesis viewFirst_chunk : forall chunkText : Text,
  viewFirst (IChunk chunkText) = NChunk chunkText.
(** [viewFirst] of a composition, as [normalForm] does it. *)
Hypothesis viewFirst_compose :
  forall (prefix : Text) (holeRun : NonEmpty HoleIndex) (rest : IHExp Text),
  viewFirst (ICompose prefix holeRun rest)
  = NCompose prefix
      (map (renameHole relabel)
         (map (holeKind hprops) (nonEmptyToList holeRun)))
      (viewFirst rest).
(** [viewSecond] of a chunk, as [normalForm] does it. *)
Hypothesis viewSecond_chunk : forall chunkText : Text,
  viewSecond (IChunk chunkText) = NChunk chunkText.
(** [viewSecond] of a composition, as [normalForm] does it. *)
Hypothesis viewSecond_compose :
  forall (prefix : Text) (holeRun : NonEmpty HoleIndex) (rest : IHExp Text),
  viewSecond (ICompose prefix holeRun rest)
  = NCompose prefix
      (map (renameHole relabelSecond)
         (map (holeKind propsSecond) (nonEmptyToList holeRun)))
      (viewSecond rest).

(** The map of indices. *)
Variable renameIndex : HoleIndex -> HoleIndex.
(** The indices of the whole first structure. *)
Variable indicesFirst : list HoleIndex.
(** The indices of the whole second structure. *)
Variable indicesSecond : list HoleIndex.
(** [renameIndex] sends each index of the first structure to the index
    of the second with its new label. *)
Hypothesis renamesToPartner :
  forall holeIndex partner : HoleIndex,
  In holeIndex indicesFirst -> In partner indicesSecond ->
  relabelSecond partner = relabel holeIndex ->
  renameIndex holeIndex = partner.

(** Two runs, of the indices [runFirst] and [runSecond], with equal
    views: the second is the first renamed, a renamed index has the kind
    of the index, renamed, and it has the label of the index. *)
Lemma runs_equal_renamed :
  forall runFirst runSecond : list HoleIndex,
  incl runFirst indicesFirst -> incl runSecond indicesSecond ->
  map (renameHole relabel) (map (holeKind hprops) runFirst)
  = map (renameHole relabelSecond) (map (holeKind propsSecond) runSecond) ->
  runSecond = map renameIndex runFirst
  /\ RenamedProps renameIndex runFirst hprops propsSecond
  /\ (forall holeIndex : HoleIndex,
        In holeIndex runFirst ->
        relabelSecond (renameIndex holeIndex) = relabel holeIndex).
Proof.
  induction runFirst as [| hole afterFirst afterRenamed];
    intros runSecond firstIn secondIn sameViews;
    destruct runSecond as [| holeSecond afterSecond];
    try discriminate sameViews.
  - split; [reflexivity |]. split; intros holeIndex [].
  - cbn [map] in sameViews. injection sameViews as sameHole sameAfter.
    apply incl_cons_inv in firstIn as [holeIn afterFirstIn].
    apply incl_cons_inv in secondIn as [holeSecondIn afterSecondIn].
    (* The two holes have the same label. *)
    assert (sameLabel : relabelSecond holeSecond = relabel hole).
    { apply (f_equal holeIndexOf) in sameHole.
      rewrite !holeIndexOf_renameHole, !holeIndexOf_holeKind in sameHole.
      symmetry. exact sameHole. }
    (* So the second hole is the partner of the first. *)
    assert (toPartner : renameIndex hole = holeSecond)
      by exact (renamesToPartner _ _ holeIn holeSecondIn sameLabel).
    destruct (afterRenamed afterSecond afterFirstIn afterSecondIn sameAfter)
      as [afterIs [afterKinds afterLabels]].
    split; [| split].
    + cbn [map]. rewrite toPartner, afterIs. reflexivity.
    + intros holeIndex [isHole | inAfter]; [| exact (afterKinds _ inAfter)].
      subst holeIndex. rewrite toPartner. symmetry.
      apply (renameHole_sameKind relabel relabelSecond renameIndex _ _
               sameHole).
      rewrite !holeIndexOf_holeKind. exact toPartner.
    + intros holeIndex [isHole | inAfter]; [| exact (afterLabels _ inAfter)].
      subst holeIndex. rewrite toPartner. exact sameLabel.
Qed.

(** Two structures with equal views: the second is the first renamed, a
    renamed index has the kind of the index, renamed, and it has the
    label of the index. By induction on [structureFirst]. *)
Lemma views_equal_renamed (structureFirst : IHExp Text) :
  forall structureSecond : IHExp Text,
  incl (holeIndices structureFirst) indicesFirst ->
  incl (holeIndices structureSecond) indicesSecond ->
  viewFirst structureFirst = viewSecond structureSecond ->
  structureSecond = renameStructure renameIndex structureFirst
  /\ RenamedProps renameIndex (holeIndices structureFirst) hprops
       propsSecond
  /\ (forall holeIndex : HoleIndex,
        In holeIndex (holeIndices structureFirst) ->
        relabelSecond (renameIndex holeIndex) = relabel holeIndex).
Proof.
  induction structureFirst as [chunkText | prefix holeRun rest restRenamed];
    intros structureSecond firstIn secondIn sameViews;
    destruct structureSecond as [chunkSecond | prefixSecond holeRunSecond
                                 restSecond];
    rewrite ?viewFirst_chunk, ?viewFirst_compose, ?viewSecond_chunk,
      ?viewSecond_compose in sameViews;
    try discriminate sameViews.
  - injection sameViews as <-.
    split; [reflexivity |]. split; intros holeIndex [].
  - (* [injection] would split the runs too, so their equality is taken
       apart and put back together. *)
    destruct holeRun as [firstHole laterHoles],
      holeRunSecond as [firstHoleSecond laterHolesSecond].
    cbn [nonEmptyToList map] in sameViews.
    injection sameViews as <- sameFirst sameLater sameRests.
    assert (sameRuns :
              map (renameHole relabel)
                (map (holeKind hprops)
                   (nonEmptyToList (firstHole, laterHoles)))
              = map (renameHole relabelSecond)
                  (map (holeKind propsSecond)
                     (nonEmptyToList (firstHoleSecond, laterHolesSecond))))
      by (cbn [nonEmptyToList map]; f_equal; assumption).
    rewrite holeIndices_ICompose in firstIn, secondIn |- *.
    apply incl_app_inv in firstIn as [runIn restIn].
    apply incl_app_inv in secondIn as [runSecondIn restSecondIn].
    destruct (runs_equal_renamed _ _ runIn runSecondIn sameRuns)
      as [runIs [runKinds runLabels]].
    destruct (restRenamed _ restIn restSecondIn sameRests)
      as [restIs [restKinds restLabels]].
    split; [| split].
    + cbn [renameStructure]. rewrite restIs. f_equal.
      cbn in runIs. injection runIs as -> ->. reflexivity.
    + intros holeIndex holeIn.
      apply in_app_or in holeIn as [inRun | inRest];
        [exact (runKinds _ inRun) | exact (restKinds _ inRest)].
    + intros holeIndex holeIn.
      apply in_app_or in holeIn as [inRun | inRest];
        [exact (runLabels _ inRun) | exact (restLabels _ inRest)].
Qed.

End EqualViews.

(** ** Equal is a renaming *)

Section EqualIsRenaming.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}
  `{HoleFilling Text Filling}.

(** Equal schemas with no ambiguous hole are renamings of each other, by
    [partnerIndex]. Both must have no ambiguous hole:
    [empty 1 +> empty 2 +> "a"] is equal to [empty 1 +> "a"], but has
    one more occurrence. *)
Theorem equal_isRenaming (expFirst expSecond : HExp Text Filling) :
  ambiguousHoles expFirst = [] -> ambiguousHoles expSecond = [] ->
  normalForm expFirst = normalForm expSecond ->
  IsRenaming (partnerIndex expFirst expSecond) expFirst expSecond.
Proof.
  intros firstUnambiguous secondUnambiguous sameNormalForms.
  (* Normalizing keeps each structure, and the kinds on it. *)
  pose proof (normalize_unambiguous _ firstUnambiguous) as firstKept.
  pose proof (normalize_unambiguous _ secondUnambiguous) as secondKept.
  pose proof (normalize_kinds expFirst) as firstKinds.
  pose proof (normalize_kinds expSecond) as secondKinds.
  rewrite firstKept in firstKinds. rewrite secondKept in secondKinds.
  unfold normalForm in sameNormalForms. cbv zeta in sameNormalForms.
  rewrite firstKept, secondKept in sameNormalForms.
  (* The new label of an index of the first schema, as [normalForm]
     gives it. *)
  pose (relabelFirst := fun holeIndex : HoleIndex =>
          match NatMap.lookup holeIndex
                  (labelTable (holeIndices (structure expFirst))) with
          | Some label => label
          | None => holeIndex
          end).
  (* The new label of an index of the second schema. *)
  pose (relabelSecond := fun holeIndex : HoleIndex =>
          match NatMap.lookup holeIndex
                  (labelTable (holeIndices (structure expSecond))) with
          | Some label => label
          | None => holeIndex
          end).
  (* An index of the first schema has a label, which is its new one. *)
  assert (firstLabelled :
            forall holeIndex : HoleIndex,
            In holeIndex (holeIndices (structure expFirst)) ->
            labelOf expFirst holeIndex = Some (relabelFirst holeIndex)).
  { intros holeIndex holeIn.
    pose proof (labelTable_defined _ _ holeIn) as labelled.
    rewrite NatMap.member_lookup in labelled.
    unfold labelOf, relabelFirst.
    destruct (NatMap.lookup holeIndex _); [reflexivity | discriminate]. }
  (* So is one of the second. *)
  assert (secondLabelled :
            forall holeIndex : HoleIndex,
            In holeIndex (holeIndices (structure expSecond)) ->
            labelOf expSecond holeIndex = Some (relabelSecond holeIndex)).
  { intros holeIndex holeIn.
    pose proof (labelTable_defined _ _ holeIn) as labelled.
    rewrite NatMap.member_lookup in labelled.
    unfold labelOf, relabelSecond.
    destruct (NatMap.lookup holeIndex _); [reflexivity | discriminate]. }
  (* The partner of an index is the index with its new label. *)
  assert (toPartner :
            forall holeIndex partner : HoleIndex,
            In holeIndex (holeIndices (structure expFirst)) ->
            In partner (holeIndices (structure expSecond)) ->
            relabelSecond partner = relabelFirst holeIndex ->
            partnerIndex expFirst expSecond holeIndex = partner).
  { intros holeIndex partner holeIn partnerIn sameLabel.
    apply partnerIndex_label; [exact holeIn | exact partnerIn |].
    rewrite (firstLabelled _ holeIn), (secondLabelled _ partnerIn).
    f_equal. exact sameLabel. }
  (* The two views, as the goal spells them. *)
  match type of sameNormalForms with
  | ?viewOfFirst (structure expFirst)
    = ?viewOfSecond (structure expSecond) =>
      destruct (views_equal_renamed (props (normalize expFirst))
                  (props (normalize expSecond)) relabelFirst relabelSecond
                  viewOfFirst viewOfSecond
                  (fun _ => eq_refl) (fun _ _ _ => eq_refl)
                  (fun _ => eq_refl) (fun _ _ _ => eq_refl)
                  (partnerIndex expFirst expSecond)
                  (holeIndices (structure expFirst))
                  (holeIndices (structure expSecond)) toPartner
                  (structure expFirst) (structure expSecond)
                  (incl_refl _) (incl_refl _) sameNormalForms)
        as [structureIs [kindsRenamed labelsKept]]
  end.
  (* The partner of an index of the first schema is in the second. *)
  assert (partnerIn :
            forall holeIndex : HoleIndex,
            In holeIndex (holeIndices (structure expFirst)) ->
            In (partnerIndex expFirst expSecond holeIndex)
              (holeIndices (structure expSecond))).
  { intros holeIndex holeIn.
    rewrite structureIs, holeIndices_renameStructure.
    apply in_map. exact holeIn. }
  split; [| split; [exact structureIs |]].
  - (* Two indices with one partner have one label, so are equal. *)
    intros first second firstIn secondIn samePartner.
    pose proof (labelsKept first firstIn) as firstLabel.
    pose proof (labelsKept second secondIn) as secondLabel.
    rewrite samePartner in firstLabel.
    rewrite firstLabel in secondLabel.
    pose proof (firstLabelled first firstIn) as firstLooked.
    pose proof (firstLabelled second secondIn) as secondLooked.
    rewrite <- secondLabel in secondLooked.
    unfold labelOf in firstLooked, secondLooked.
    exact (labelTable_injective _ _ _ _ firstLooked secondLooked).
  - intros holeIndex holeIn.
    rewrite <- (firstKinds holeIndex holeIn),
      <- (secondKinds _ (partnerIn holeIndex holeIn)).
    exact (kindsRenamed holeIndex holeIn).
Qed.

End EqualIsRenaming.

(** ** The first delimiter of a renamed index *)

Section RenamedFirstDelimiter.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}
  `{HoleFilling Text Filling}.

(** An occurrence of an empty hole, with its delimiter, with the index
    renamed by [renameIndex]. *)
Definition renameOccurrence (renameIndex : HoleIndex -> HoleIndex)
    (occurrence : HoleIndex * option Text) : HoleIndex * option Text :=
  (renameIndex (fst occurrence), snd occurrence).

(** With the props related on [indices], an index of [indices] renamed
    is empty exactly when the index is. *)
Lemma isEmptyHole_renamed (renameIndex : HoleIndex -> HoleIndex)
    (indices : list HoleIndex) (hprops propsRenamed : HoleProps Filling)
    (holeIndex : HoleIndex) :
  RenamedProps renameIndex indices hprops propsRenamed ->
  In holeIndex indices ->
  NatSet.member (renameIndex holeIndex) (emptyHolesHP propsRenamed)
  = NatSet.member holeIndex (emptyHolesHP hprops).
Proof.
  intros related holeIn.
  pose proof (related holeIndex holeIn) as sameKind.
  apply Bool.eq_true_iff_eq.
  change (isEmptyHole propsRenamed (renameIndex holeIndex) = true
          <-> isEmptyHole hprops holeIndex = true).
  split; intros isEmpty; apply tok_holeKind; apply tok_holeKind in isEmpty;
    [rewrite sameKind in isEmpty | rewrite sameKind];
    destruct (holeKind hprops holeIndex); exact isEmpty.
Qed.

(** Renaming the holes [laterHoles] and the structure [rest], with the
    kinds related on them, renames the index of each occurrence of an
    empty hole and keeps its delimiter. *)
Lemma delimitersFrom_renamed (renameIndex : HoleIndex -> HoleIndex)
    (hprops propsRenamed : HoleProps Filling) :
  forall (rest : IHExp Text) (laterHoles : list HoleIndex),
  RenamedProps renameIndex (laterHoles ++ holeIndices rest) hprops
    propsRenamed ->
  delimitersFrom propsRenamed (map renameIndex laterHoles)
    (renameStructure renameIndex rest)
  = map (renameOccurrence renameIndex)
      (delimitersFrom hprops laterHoles rest).
Proof.
  (* The step at a hole of the run, for any rest of the search. *)
  assert (atHole : forall (rest : IHExp Text) (hole : HoleIndex)
                          (afterHole : list HoleIndex),
            (RenamedProps renameIndex (afterHole ++ holeIndices rest) hprops
               propsRenamed ->
             delimitersFrom propsRenamed (map renameIndex afterHole)
               (renameStructure renameIndex rest)
             = map (renameOccurrence renameIndex)
                 (delimitersFrom hprops afterHole rest)) ->
            RenamedProps renameIndex ((hole :: afterHole) ++ holeIndices rest)
              hprops propsRenamed ->
            delimitersFrom propsRenamed (map renameIndex (hole :: afterHole))
              (renameStructure renameIndex rest)
            = map (renameOccurrence renameIndex)
                (delimitersFrom hprops (hole :: afterHole) rest)).
  { intros rest hole afterHole laterSame related.
    (* The props stay related on the holes after this one. *)
    assert (laterRelated :
              RenamedProps renameIndex (afterHole ++ holeIndices rest) hprops
                propsRenamed)
      by exact (renamedProps_incl _ _ _ _ _ (incl_tl hole (incl_refl _))
                  related).
    cbn [map]. rewrite !delimitersFrom_cons, map_app.
    rewrite (isEmptyHole_renamed _ _ _ _ hole related (or_introl eq_refl)).
    rewrite (delimiter_renamed renameIndex hprops propsRenamed rest afterHole
               laterRelated).
    rewrite (laterSame laterRelated).
    destruct (NatSet.member hole (emptyHolesHP hprops)); reflexivity. }
  intros rest.
  induction rest as [chunkText | prefix holeRun afterNode afterSame];
    intros laterHoles;
    induction laterHoles as [| hole afterHole laterSame];
    try (apply atHole; exact laterSame).
  - intros _. reflexivity.
  - intros related. cbn [map renameStructure].
    rewrite !delimitersFrom_nil_compose, nonEmptyToList_renameRun.
    apply afterSame.
    rewrite app_nil_l, holeIndices_ICompose in related. exact related.
Qed.

(** Each occurrence of an empty hole from the holes [laterHoles] and
    the structure [rest] on has the index of one of their holes. *)
Lemma delimitersFrom_indices (hprops : HoleProps Filling) :
  forall (rest : IHExp Text) (laterHoles : list HoleIndex)
         (occurrence : HoleIndex * option Text),
  In occurrence (delimitersFrom hprops laterHoles rest) ->
  In (fst occurrence) (laterHoles ++ holeIndices rest).
Proof.
  (* The step at a hole of the run, for any rest of the search. *)
  assert (atHole : forall (rest : IHExp Text) (hole : HoleIndex)
                          (afterHole : list HoleIndex),
            (forall occurrence : HoleIndex * option Text,
               In occurrence (delimitersFrom hprops afterHole rest) ->
               In (fst occurrence) (afterHole ++ holeIndices rest)) ->
            forall occurrence : HoleIndex * option Text,
            In occurrence (delimitersFrom hprops (hole :: afterHole) rest) ->
            In (fst occurrence) ((hole :: afterHole) ++ holeIndices rest)).
  { intros rest hole afterHole laterIn occurrence occurrenceIn.
    rewrite delimitersFrom_cons in occurrenceIn.
    apply in_app_or in occurrenceIn as [inHead | inLater];
      [| right; exact (laterIn _ inLater)].
    destruct (NatSet.member hole (emptyHolesHP hprops));
      [| destruct inHead].
    destruct inHead as [<- | []]. left. reflexivity. }
  intros rest.
  induction rest as [chunkText | prefix holeRun afterNode afterIn];
    intros laterHoles;
    induction laterHoles as [| hole afterHole laterIn];
    try (apply atHole; exact laterIn).
  - intros occurrence occurrenceIn. destruct occurrenceIn.
  - intros occurrence occurrenceIn.
    rewrite delimitersFrom_nil_compose in occurrenceIn.
    rewrite app_nil_l, holeIndices_ICompose. exact (afterIn _ _ occurrenceIn).
Qed.

(** The first delimiter of a renamed index is the index's. The renaming
    must be one to one: [find] looks for the renamed index, and another
    index sent to it could come first. The index must be the schema's:
    in [empty 1 +> "-"] with every index sent to 1, the renamed index 2
    has the delimiter [-], and 2 has none. *)
Lemma firstDelimiter_renamed (renameIndex : HoleIndex -> HoleIndex)
    (expOriginal expRenamed : HExp Text Filling) (holeIndex : HoleIndex) :
  IsRenaming renameIndex expOriginal expRenamed ->
  In holeIndex (holeIndices (structure expOriginal)) ->
  firstDelimiter expRenamed (renameIndex holeIndex)
  = firstDelimiter expOriginal holeIndex.
Proof.
  intros [injective [structureIs related]] holeIn.
  unfold firstDelimiter. rewrite structureIs.
  pose proof (delimitersFrom_renamed renameIndex _ _ (structure expOriginal)
                [] related) as occurrencesRenamed.
  cbn [map] in occurrencesRenamed. rewrite occurrencesRenamed.
  clear occurrencesRenamed.
  (* Every occurrence has an index of the structure. *)
  pose proof (delimitersFrom_indices (props expOriginal)
                (structure expOriginal) []) as occurrencesIn.
  cbn [app] in occurrencesIn. revert occurrencesIn.
  induction (delimitersFrom (props expOriginal) [] (structure expOriginal))
    as [| [occurrenceIndex delimiterFound] laterOccurrences laterSame];
    intros occurrencesIn; [reflexivity |].
  cbn [map find renameOccurrence fst snd].
  assert (occurrenceIn :
            In occurrenceIndex (holeIndices (structure expOriginal)))
    by exact (occurrencesIn _ (or_introl eq_refl)).
  destruct (N.eqb occurrenceIndex holeIndex) eqn:isHole.
  - apply N.eqb_eq in isHole. subst occurrenceIndex.
    rewrite N.eqb_refl. reflexivity.
  - destruct (N.eqb (renameIndex occurrenceIndex) (renameIndex holeIndex))
      eqn:renamedIsHole.
    + exfalso. apply N.eqb_eq in renamedIsHole.
      apply injective in renamedIsHole; [| exact occurrenceIn | exact holeIn].
      subst occurrenceIndex. rewrite N.eqb_refl in isHole.
      discriminate isHole.
    + apply laterSame. intros laterOccurrence laterIn.
      apply occurrencesIn. right. exact laterIn.
Qed.

End RenamedFirstDelimiter.

(** ** Matching respects equality *)

Section MatcherRespectsEquality.
Context {Text Filling Character : Type} `{TextMonoid Text}
  `{CharacterEq Character} `{TextLike Text Character}
  `{HoleFilling Text Filling}.

(** Each of the views [viewsSecond], the schema view and the prefix view,
    is equal under [==] to the same view of [viewsFirst]. *)
Definition EqualViews (viewsFirst viewsSecond
    : HExp Text Filling * HExp Text Filling) : Prop :=
  normalForm (fst viewsSecond) = normalForm (fst viewsFirst)
  /\ normalForm (snd viewsSecond) = normalForm (snd viewsFirst).

(** The views [viewsSecond] are a renaming by [renameIndex] of
    [viewsFirst], and equal to them under [==]. *)
Definition RenamedEqualViews (renameIndex : HoleIndex -> HoleIndex)
    (viewsFirst viewsSecond : HExp Text Filling * HExp Text Filling)
  : Prop :=
  RenamedViews renameIndex viewsFirst viewsSecond
  /\ EqualViews viewsFirst viewsSecond.

(** Matching respects equality on schemas with no ambiguous hole. Let
    [expFirst] and [expSecond] be equal, with no ambiguous hole, and let
    each hole of [expSecond] be read by the fold of the hole of
    [expFirst] it pairs with. Then from any first input, and after any
    further pieces, the two matches have the same outcome, up to the
    hole a failure names, and views that are renamed and equal. The end
    of input is one more, empty, piece ([finish_feedPieces]), so the
    finish is covered too. *)
Theorem matchIncrementalWith_respectsEq
    (expFirst expSecond : HExp Text Filling)
    (holeFold holeFoldSecond : HoleIndex -> FillingFold Character Filling) :
  ambiguousHoles expFirst = [] -> ambiguousHoles expSecond = [] ->
  normalForm expFirst = normalForm expSecond ->
  (forall holeIndex : HoleIndex,
     In holeIndex (holeIndices (structure expFirst)) ->
     holeFoldSecond (partnerIndex expFirst expSecond holeIndex)
     = holeFold holeIndex) ->
  forall inputText : list Character,
  ResultsRelate (RenamedEqualViews (partnerIndex expFirst expSecond))
    (IsRenamedOutcome (partnerIndex expFirst expSecond))
    (matchIncrementalWith expFirst holeFold inputText)
    (matchIncrementalWith expSecond holeFoldSecond inputText).
Proof.
  intros firstUnambiguous secondUnambiguous sameNormalForms foldsCorrespond
    inputText further.
  pose proof (equal_isRenaming _ _ firstUnambiguous secondUnambiguous
                sameNormalForms) as renaming.
  destruct (matchIncrementalWith_renamed _ _ _ holeFold holeFoldSecond
              renaming foldsCorrespond inputText further)
    as [viewsRenamed outcomeRenamed].
  split; [| exact outcomeRenamed].
  split; [exact viewsRenamed |].
  destruct viewsRenamed as [schemaRenamed prefixRenamed].
  split; [exact (normalForm_renamed _ _ _ schemaRenamed)
        | exact (normalForm_renamed _ _ _ prefixRenamed)].
Qed.

End MatcherRespectsEquality.

Section FirstDelimitedFolds.
Context {Text Character : Type} `{TextMonoid Text} `{CharacterEq Character}
  `{TextLike Text Character} `{HoleFilling Text (list Character)}.

(** The theorem with the first-delimiter folds: each index of each schema
    read by the delimited fold up to its first delimiter in that schema,
    with a reason [pastDelimiterOf] and a rejection [rejectionOf], and
    [pastDelimiterOfSecond] and [rejectionOfSecond] on the second side.
    When each hole's partner has its reason and rejection, the folds
    correspond, since the first delimiter of a renamed index is the
    index's.

    The rejections must be shared: on [empty 1 +> "-"] paired with
    itself, a second side whose rejection forbids [x] fails [x-] with a
    rejection of hole 1, where the first is done. No counterexample is
    known for the reasons. The delimited fold shows its reason only once
    it has ended, and [scanFrom] never reads an ended fold, so on
    [empty 1 +> "-"] the input [x-] is done with any reason. The proof
    needs the folds to be equal, though, so the hypothesis stays until a
    proof over folds that agree until they end replaces it. *)
Corollary matchIncrementalWith_respectsEq_firstDelimited
    (expFirst expSecond : HExp Text (list Character))
    (pastDelimiterOf pastDelimiterOfSecond : HoleIndex -> list Character)
    (rejectionOf rejectionOfSecond
     : HoleIndex -> list Character -> option (list Character)) :
  ambiguousHoles expFirst = [] -> ambiguousHoles expSecond = [] ->
  normalForm expFirst = normalForm expSecond ->
  (forall holeIndex : HoleIndex,
     In holeIndex (holeIndices (structure expFirst)) ->
     pastDelimiterOfSecond (partnerIndex expFirst expSecond holeIndex)
     = pastDelimiterOf holeIndex
     /\ rejectionOfSecond (partnerIndex expFirst expSecond holeIndex)
        = rejectionOf holeIndex) ->
  forall inputText : list Character,
  ResultsRelate (RenamedEqualViews (partnerIndex expFirst expSecond))
    (IsRenamedOutcome (partnerIndex expFirst expSecond))
    (matchIncrementalWith expFirst
       (firstDelimitedFolds expFirst pastDelimiterOf rejectionOf) inputText)
    (matchIncrementalWith expSecond
       (firstDelimitedFolds expSecond pastDelimiterOfSecond rejectionOfSecond)
       inputText).
Proof.
  intros firstUnambiguous secondUnambiguous sameNormalForms sameReasons.
  apply matchIncrementalWith_respectsEq;
    [exact firstUnambiguous | exact secondUnambiguous | exact sameNormalForms
    |].
  intros holeIndex holeIn.
  destruct (sameReasons holeIndex holeIn) as [samePast sameRejection].
  unfold firstDelimitedFolds, firstDelimiterCharacters.
  rewrite samePast, sameRejection.
  rewrite (firstDelimiter_renamed _ _ _ _
             (equal_isRenaming _ _ firstUnambiguous secondUnambiguous
                sameNormalForms) holeIn).
  reflexivity.
Qed.

End FirstDelimitedFolds.

(** ** Worked examples *)

Module MatcherRespectsEqualityExamples.
Import FoldExamples MatcherFunctionExamples RenamingExamples Ascii String.
Local Open Scope string_scope.
Local Open Scope N_scope.

(** The pairing of [expDashed] with its renaming [expDashedRenamed]: 1
    with 5 and 2 with 3, the indices at the same positions. *)
Example dashed_partners :
  (partnerIndex expDashed expDashedRenamed 1,
   partnerIndex expDashed expDashedRenamed 2) = (5, 3).
Proof. reflexivity. Qed.

(** The two have no ambiguous hole and are equal, so they are renamings
    by the pairing: an instance of the theorem. *)
Example dashed_renamed_by_partners :
  IsRenaming (partnerIndex expDashed expDashedRenamed) expDashed
    expDashedRenamed.
Proof. apply equal_isRenaming; reflexivity. Qed.

(** The outcome of matching [expSchema] on [input], finished, with each
    index read by the tests' delimited fold up to its first delimiter. *)
Definition finishedOn (expSchema : HExp string (list ascii)) (input : string)
  : Outcome ascii :=
  resultOutcome
    (finish
       (matchIncrementalWith expSchema
          (firstDelimitedFolds expSchema (fun _ => pastDelimiterReason)
             (fun _ _ => None))
          (textOf input))).

(** Hole 1, [-], hole 1 again and [.]: not linear, since 1 repeats, but
    with no ambiguous hole. *)
Definition expRepeated : StringExp :=
  empty 1 +> chunk "-" +> empty 1 +> chunk ".".

(** [expRepeated] with 1 renamed to 4. *)
Definition expRepeatedRenamed : StringExp :=
  empty 4 +> chunk "-" +> empty 4 +> chunk ".".

(** With a repeated index, where [isLinearDelimited] is false, the two
    are equal, 1 pairs with 4, and on [x-x.], finished, both matches are
    done with nothing left over. *)
Example repeated_matches_alike :
  (isLinearDelimited expRepeated, ambiguousHoles expRepeated,
   partnerIndex expRepeated expRepeatedRenamed 1,
   finishedOn (fmap list_ascii_of_string expRepeated) "x-x.",
   finishedOn (fmap list_ascii_of_string expRepeatedRenamed) "x-x.")
  = (false, [], 4, Done [], Done [])
  /\ normalForm expRepeated = normalForm expRepeatedRenamed.
Proof. split; reflexivity. Qed.

(** Two empty holes in a run, then [a]: hole 1 is ambiguous. *)
Definition expTwoEmpty : StringExp := empty 1 +> empty 2 +> chunk "a".

(** One empty hole, then [a]. *)
Definition expOneEmpty : StringExp := empty 1 +> chunk "a".

(** The hypothesis is needed: [expTwoEmpty] is equal to [expOneEmpty],
    which has no ambiguous hole, but hole 1 of [expTwoEmpty] is
    ambiguous, and it has one more occurrence, so it is no renaming. *)
Example ambiguous_equal :
  normalForm expTwoEmpty = normalForm expOneEmpty
  /\ (ambiguousHoles expTwoEmpty, ambiguousHoles expOneEmpty) = ([1], []).
Proof. split; reflexivity. Qed.

(** And the two match differently: on [xa], finished, the first fails at
    its ambiguous hole 1 with all of [xa] unread, and the second is done
    with nothing left over. *)
Example ambiguous_matches_differently :
  (finishedOn (fmap list_ascii_of_string expTwoEmpty) "xa",
   finishedOn (fmap list_ascii_of_string expOneEmpty) "xa")
  = (Failed (textOf "xa") (AmbiguousHole 1), Done []).
Proof. reflexivity. Qed.

(** Hole 1, [-], hole 1 again and hole 3: the second 1 is followed by
    an empty hole. *)
Definition expLaterRepeat : StringExp :=
  empty 1 +> chunk "-" +> empty 1 +> empty 3.

(** Hole 1, [-] and hole 1 again. *)
Definition expLaterRepeatMerged : StringExp :=
  empty 1 +> chunk "-" +> empty 1.

(** The hypothesis is needed at a later occurrence of a repeated empty
    index too, though the matcher reads it as a literal: the two are
    equal, and the second 1 of [expLaterRepeat] is ambiguous. *)
Example later_repeat_equal :
  normalForm expLaterRepeat = normalForm expLaterRepeatMerged
  /\ (ambiguousHoles expLaterRepeat, ambiguousHoles expLaterRepeatMerged)
     = ([1], []).
Proof. split; reflexivity. Qed.

(** And the two match differently: on [x-xyz], finished, the first is
    done with nothing left over, and the second with [yz] left over. *)
Example later_repeat_matches_differently :
  (finishedOn (fmap list_ascii_of_string expLaterRepeat) "x-xyz",
   finishedOn (fmap list_ascii_of_string expLaterRepeatMerged) "x-xyz")
  = (Done [], Done (textOf "yz")).
Proof. reflexivity. Qed.

End MatcherRespectsEqualityExamples.
