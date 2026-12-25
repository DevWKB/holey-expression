(** * Rendering and the schema analysis

    When rendering gives text, and that [renderWith] agrees with [render]
    where it does. And what [repeatedHoles] lists: the indices that occur
    at least twice in the structure, ascending, each once; for a
    composition, those of each side and those the two sides share.

    Type parameters: [Text] is the type of the text between holes, and
    [Filling] the type of the fillings. *)

(* [String] is imported first, so that [List]'s [length] shadows its
   own. *)
From Stdlib Require Import String NArith List Bool Sorted Permutation Lia.
From HoleyExp Require NatMap NatSet.
From HoleyExp Require Import HExp Reachable PublicExpressions HoleQueries.
Import ListNotations.

(** A list is empty exactly when nothing is in it. [Element] is the type
    of its elements. *)
Lemma nil_notIn {Element : Type} (elements : list Element) :
  elements = [] <-> forall element : Element, ~ In element elements.
Proof.
  split.
  - intros isNil element. subst elements. intros [].
  - destruct elements as [| first later]; intros noneIn; [reflexivity |].
    exfalso. apply (noneIn first). left. reflexivity.
Qed.

(** ** Rendering *)

Section Rendering.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}
  `{HoleFilling Text Filling}.

(** The pieces of a node: its prefix, its run's holes, then the pieces
    after it. *)
Lemma piecesFrom_ICompose (hprops : HoleProps Filling) (prefix : Text)
    (holeRun : NonEmpty HoleIndex) (rest : IHExp Text) :
  piecesFrom hprops (ICompose prefix holeRun rest)
  = ChunkPiece prefix
    :: List.map (fun holeIndex => HolePiece (holeKind hprops holeIndex))
         (nonEmptyToList holeRun)
    ++ piecesFrom hprops rest.
Proof. reflexivity. Qed.

(** The hole pieces of a structure are the kinds of its indices. *)
Lemma piecesFrom_holes (hprops : HoleProps Filling)
    (subStructure : IHExp Text) (hole : NHole Filling) :
  In (HolePiece hole) (piecesFrom hprops subStructure)
  <-> exists holeIndex : HoleIndex,
        In holeIndex (holeIndices subStructure)
        /\ hole = holeKind hprops holeIndex.
Proof.
  induction subStructure as [chunkText | prefix holeRun rest restHoles].
  - simpl. split; [intros [isChunk | []]; discriminate |].
    intros [holeIndex [[] _]].
  - rewrite piecesFrom_ICompose, holeIndices_ICompose.
    split.
    + intros [isChunk | inLater]; [discriminate |].
      apply in_app_iff in inLater as [inRun | inRest].
      * apply in_map_iff in inRun as [holeIndex [isHole inRunIndices]].
        injection isHole as holeIs.
        exists holeIndex. rewrite in_app_iff. auto.
      * apply restHoles in inRest as [holeIndex [inIndices holeIs]].
        exists holeIndex. rewrite in_app_iff. auto.
    + intros [holeIndex [inIndices holeIs]]. subst hole. right.
      apply in_app_iff. apply in_app_iff in inIndices as [inRun | inRest].
      * left. apply in_map_iff. exists holeIndex. auto.
      * right. apply restHoles. exists holeIndex. auto.
Qed.

(** The hole pieces of an expression are the kinds of the indices in its
    structure. *)
Lemma expressionPieces_holes (expression : HExp Text Filling)
    (hole : NHole Filling) :
  In (HolePiece hole) (expressionPieces expression)
  <-> exists holeIndex : HoleIndex,
        In holeIndex (holeIndices (structure expression))
        /\ hole = holeKind (props expression) holeIndex.
Proof. apply piecesFrom_holes. Qed.

(** [render] gives text exactly when every piece has a text. *)
Lemma render_pieces (mode : FilledAs) (expression : HExp Text Filling) :
  render mode expression <> None
  <-> forall piece : Piece Text Filling,
        In piece (expressionPieces expression)
        -> pieceText Some (fun _ => None) mode piece <> None.
Proof.
  unfold render. split.
  - intros rendered piece inPieces noText. apply rendered.
    rewrite traverseOption_fails; [reflexivity |].
    exists piece. auto.
  - intros allHaveText.
    destruct (traverseOption_succeeds _ _ allHaveText)
      as [texts traversed].
    rewrite traversed. discriminate.
Qed.

(** [render] gives text exactly when the hole of every index in the
    structure has a text. *)
Lemma render_holes (mode : FilledAs) (expression : HExp Text Filling) :
  render mode expression <> None
  <-> forall holeIndex : HoleIndex,
        In holeIndex (holeIndices (structure expression))
        -> pieceText Some (fun _ => None) mode
             (HolePiece (holeKind (props expression) holeIndex)) <> None.
Proof.
  rewrite render_pieces. split.
  - intros allHaveText holeIndex inIndices. apply allHaveText.
    apply expressionPieces_holes. exists holeIndex. auto.
  - intros allHaveText [chunkText | hole] inPieces;
      [simpl; discriminate |].
    apply expressionPieces_holes in inPieces
      as [holeIndex [inIndices holeIs]].
    subst hole. apply allHaveText, inIndices.
Qed.

(** A defined hole has a text when filled holes count as holes exactly
    when it is neither empty nor filled; when they count as plugged,
    exactly when it is not empty. *)
Lemma holeText_kinds (hprops : HoleProps Filling) (holeIndex : HoleIndex) :
  IsDefined holeIndex hprops ->
  (pieceText Some (fun _ => None) FilledAsHole
     (HolePiece (holeKind hprops holeIndex)) <> None
   <-> ~ IsEmpty holeIndex hprops /\ ~ IsFilled holeIndex hprops)
  /\ (pieceText Some (fun _ => None) FilledAsPlugged
        (HolePiece (holeKind hprops holeIndex)) <> None
      <-> ~ IsEmpty holeIndex hprops).
Proof.
  unfold IsDefined, isDefined, IsEmpty, IsFilled, holeKind, caseHole.
  rewrite !NatMap.member_lookup.
  destruct (NatSet.member holeIndex (emptyHolesHP hprops));
    destruct (NatMap.lookup holeIndex (filledHolesHP hprops));
    destruct (NatMap.lookup holeIndex (pluggedHolesHP hprops));
    simpl; intros defined; intuition congruence.
Qed.

(** When the structure and the props agree, [render] gives text exactly
    when no hole is empty, nor filled when filled holes count as holes.
    Without that, an empty hole only in the props doesn't stop [render],
    and a hole only in the structure stops it though no hole is empty or
    filled ([render_needs_agreeing_props]). *)
Lemma render_defined (expression : HExp Text Filling) :
  PropsAgree (structure expression) (props expression) ->
  (render FilledAsHole expression <> None
   <-> emptyHoles expression = [] /\ filledHoles expression = [])
  /\ (render FilledAsPlugged expression <> None
      <-> emptyHoles expression = []).
Proof.
  intros agree.
  unfold emptyHoles, filledHoles.
  rewrite !nil_notIn.
  (* An empty or a filled hole is defined, so it is in the structure. *)
  assert (inStructure : forall holeIndex : HoleIndex,
             IsEmpty holeIndex (props expression)
             \/ IsFilled holeIndex (props expression)
             -> In holeIndex (holeIndices (structure expression))).
  { intros holeIndex kind. apply agree, isDefined_kinds. tauto. }
  rewrite !render_holes.
  setoid_rewrite NatSet.toAscList_member.
  setoid_rewrite NatMap.keys_member.
  (* What the hole at an index of the structure needs, to have a text
     in each mode. *)
  pose (holeText := fun (holeIndex : HoleIndex)
                        (inIndices : In holeIndex
                                       (holeIndices (structure expression)))
                    => holeText_kinds _ holeIndex
                         (proj1 (agree holeIndex) inIndices)).
  split; split.
  - intros allHaveText. split; intros holeIndex kind.
    + pose proof (inStructure holeIndex (or_introl kind)) as inIndices.
      destruct (proj1 (proj1 (holeText holeIndex inIndices))
                  (allHaveText holeIndex inIndices)) as [notEmpty _].
      exact (notEmpty kind).
    + pose proof (inStructure holeIndex (or_intror kind)) as inIndices.
      destruct (proj1 (proj1 (holeText holeIndex inIndices))
                  (allHaveText holeIndex inIndices)) as [_ notFilled].
      exact (notFilled kind).
  - intros [noEmpty noFilled] holeIndex inIndices.
    apply (proj2 (proj1 (holeText holeIndex inIndices))).
    split; [apply noEmpty | apply noFilled].
  - intros allHaveText holeIndex kind.
    pose proof (inStructure holeIndex (or_introl kind)) as inIndices.
    exact (proj1 (proj2 (holeText holeIndex inIndices))
             (allHaveText holeIndex inIndices) kind).
  - intros noEmpty holeIndex inIndices.
    apply (proj2 (proj2 (holeText holeIndex inIndices))), noEmpty.
Qed.

(** For a public expression, [render] gives text exactly when no hole is
    empty, nor filled when filled holes count as holes. *)
Corollary reachable_render_defined (expression : HExp Text Filling) :
  Reachable Filling expression ->
  (render FilledAsHole expression <> None
   <-> emptyHoles expression = [] /\ filledHoles expression = [])
  /\ (render FilledAsPlugged expression <> None
      <-> emptyHoles expression = []).
Proof.
  intros reachable.
  apply render_defined, (reachable_wellFormed Filling), reachable.
Qed.

(** A piece with a text gives that text in [renderWith] too. *)
Lemma pieceText_withText (mode : FilledAs)
    (placeholder : HoleIndex -> Text) (piece : Piece Text Filling)
    (text : Text) :
  pieceText Some (fun _ => None) mode piece = Some text ->
  pieceText (fun sameText => sameText) placeholder mode piece = text.
Proof.
  destruct piece as [chunkText | [holeIndex | holeIndex filling
                                  | holeIndex filling | holeIndex]];
    destruct mode; simpl; congruence.
Qed.

(** Where [render] gives text, [renderWith] gives the same text, whatever
    the placeholder. *)
Lemma renderWith_render (mode : FilledAs) (placeholder : HoleIndex -> Text)
    (expression : HExp Text Filling) (text : Text) :
  render mode expression = Some text ->
  renderWith mode placeholder expression = text.
Proof.
  unfold render, renderWith.
  destruct (traverseOption (pieceText Some (fun _ => None) mode)
              (expressionPieces expression)) as [texts |] eqn:traversed;
    simpl; [| discriminate].
  intros rendered. injection rendered as textIs. subst text.
  f_equal.
  apply traverseOption_some in traversed.
  induction traversed as [| piece firstText pieces texts hasText
                            _ laterTexts];
    simpl; [reflexivity |].
  rewrite (pieceText_withText _ placeholder _ _ hasText), laterTexts.
  reflexivity.
Qed.

End Rendering.

(** ** Groups of equal neighbours *)

(** Every element of [indexGroup], its first and the rest. *)
Definition groupElements (indexGroup : NonEmpty HoleIndex) : list HoleIndex :=
  nonEmptyToList indexGroup.

(** Each group holds one value: its first element. *)
Definition GroupConstant (indexGroup : NonEmpty HoleIndex) : Prop :=
  Forall (eq (fst indexGroup)) (snd indexGroup).

(** The groups' elements, in order, are the input. *)
Lemma groupEqual_elements (indices : list HoleIndex) :
  flat_map groupElements (groupEqual indices) = indices.
Proof.
  induction indices as [| holeIndex later laterElements]; [reflexivity |].
  simpl. destruct (groupEqual later) as [| [groupHead groupTail] laterGroups].
  - simpl in laterElements. subst later. reflexivity.
  - destruct (N.eqb_spec holeIndex groupHead); simpl in *;
      rewrite laterElements; reflexivity.
Qed.

(** Every group holds one value. *)
Lemma groupEqual_constant (indices : list HoleIndex) :
  Forall GroupConstant (groupEqual indices).
Proof.
  induction indices as [| holeIndex later laterConstant]; [constructor |].
  simpl. destruct (groupEqual later) as [| [groupHead groupTail] laterGroups].
  - repeat constructor.
  - apply Forall_inv in laterConstant as headConstant.
    apply Forall_inv_tail in laterConstant.
    destruct (N.eqb_spec holeIndex groupHead) as [same | different].
    + subst groupHead. constructor; [| exact laterConstant].
      unfold GroupConstant in *. simpl in *. constructor; auto.
    + constructor; [constructor |]. constructor; assumption.
Qed.

(** The groups of a list with a first element: those of the rest, with
    that element joined to the first group if it is equal to it. *)
Lemma groupEqual_cons (holeIndex : HoleIndex) (later : list HoleIndex) :
  groupEqual (holeIndex :: later)
  = match groupEqual later with
    | (groupHead, groupTail) :: laterGroups =>
        if N.eqb holeIndex groupHead
        then (holeIndex, groupHead :: groupTail) :: laterGroups
        else (holeIndex, []) :: (groupHead, groupTail) :: laterGroups
    | [] => [(holeIndex, [])]
    end.
Proof. reflexivity. Qed.

(** The first group starts with the first element. *)
Lemma groupEqual_first (holeIndex : HoleIndex) (later : list HoleIndex) :
  exists (groupTail : list HoleIndex) (laterGroups : list (NonEmpty HoleIndex)),
    groupEqual (holeIndex :: later)
    = (holeIndex, groupTail) :: laterGroups.
Proof.
  simpl. destruct (groupEqual later) as [| [groupHead groupTail] laterGroups].
  - exists [], []. reflexivity.
  - destruct (N.eqb holeIndex groupHead); eexists; eexists; reflexivity.
Qed.

(** The groups of an ascending input start with strictly ascending
    elements. The input ascends by [N.leb], the order the sort uses. *)
Lemma groupEqual_heads_ascend (indices : list HoleIndex) :
  StronglySorted (fun first second => N.leb first second = true) indices ->
  StronglySorted N.lt (map fst (groupEqual indices)).
Proof.
  induction indices as [| holeIndex later laterAscend]; intros ascending;
    [constructor |].
  apply StronglySorted_inv in ascending as [laterSorted headBelow].
  specialize (laterAscend laterSorted).
  destruct later as [| nextIndex afterNext].
  - repeat constructor.
  - destruct (groupEqual_first nextIndex afterNext)
      as [groupTail [laterGroups laterIs]].
    rewrite groupEqual_cons, laterIs.
    rewrite laterIs in laterAscend.
    destruct (N.eqb_spec holeIndex nextIndex) as [same | different].
    + subst nextIndex. exact laterAscend.
    + apply Forall_inv in headBelow as belowNext.
      apply N.leb_le in belowNext.
      simpl map. simpl map in laterAscend.
      pose proof (StronglySorted_inv laterAscend) as [_ nextBelow].
      constructor; [exact laterAscend |].
      constructor; [lia |].
      eapply Forall_impl; [| exact nextBelow]. intros laterHead. lia.
Qed.

(** Every element of the groups is one of their first elements. *)
Lemma groups_element_head (indexGroups : list (NonEmpty HoleIndex))
    (holeIndex : HoleIndex) :
  Forall GroupConstant indexGroups ->
  In holeIndex (flat_map groupElements indexGroups) ->
  In holeIndex (map fst indexGroups).
Proof.
  intros constant inElements.
  apply in_flat_map in inElements
    as [[groupHead groupTail] [inGroups inGroup]].
  apply in_map_iff. exists (groupHead, groupTail). split; [| exact inGroups].
  rewrite Forall_forall in constant.
  destruct inGroup as [isHead | inTail]; [exact isHead |].
  specialize (constant _ inGroups). unfold GroupConstant in constant.
  rewrite Forall_forall in constant. apply constant, inTail.
Qed.

(** Every repeated index of the groups is one of their first
    elements. *)
Lemma groups_repeated_head (indexGroups : list (NonEmpty HoleIndex))
    (holeIndex : HoleIndex) :
  In holeIndex (flat_map repeatedIndex indexGroups) ->
  In holeIndex (map fst indexGroups).
Proof.
  intros inRepeated.
  apply in_flat_map in inRepeated
    as [[groupHead groupTail] [inGroups inRepeatedIndex]].
  apply in_map_iff. exists (groupHead, groupTail). split; [| exact inGroups].
  unfold repeatedIndex in inRepeatedIndex. simpl in inRepeatedIndex.
  destruct groupTail as [| tailHead tailRest];
    [destruct inRepeatedIndex |].
  destruct inRepeatedIndex as [isHead | []]. exact isHead.
Qed.

(** In a list of one value, an index occurs as often as the list is long
    if it is that value, and never otherwise. *)
Lemma count_constant (value holeIndex : HoleIndex)
    (elements : list HoleIndex) :
  Forall (eq value) elements ->
  @count_occ HoleIndex N.eq_dec elements holeIndex
  = if N.eq_dec value holeIndex then length elements else 0.
Proof.
  induction elements as [| element later laterCount]; intros allValue.
  - destruct (N.eq_dec value holeIndex); reflexivity.
  - apply Forall_inv in allValue as isValue.
    apply Forall_inv_tail in allValue.
    subst element. simpl. rewrite (laterCount allValue).
    destruct (N.eq_dec value holeIndex); reflexivity.
Qed.

(** Over groups of one value each, with distinct first elements, an index
    occurs at least twice exactly when its group holds two or more. *)
Lemma groups_repeated (indexGroups : list (NonEmpty HoleIndex))
    (holeIndex : HoleIndex) :
  Forall GroupConstant indexGroups ->
  StronglySorted N.lt (map fst indexGroups) ->
  2 <= count_occ N.eq_dec (flat_map groupElements indexGroups) holeIndex
  <-> In holeIndex (flat_map repeatedIndex indexGroups).
Proof.
  induction indexGroups as [| [groupHead groupTail] laterGroups laterRepeated];
    intros constant ascending; [simpl; lia |].
  apply Forall_inv in constant as headConstant.
  apply Forall_inv_tail in constant.
  apply StronglySorted_inv in ascending as [laterAscend headBelow].
  specialize (laterRepeated constant laterAscend).
  cbn [flat_map]. rewrite count_occ_app, in_app_iff, <- laterRepeated.
  unfold GroupConstant in headConstant. simpl in headConstant.
  (* The count of [holeIndex] in the first group. *)
  unfold groupElements at 1.
  change (nonEmptyToList (groupHead, groupTail)) with (groupHead :: groupTail).
  rewrite (count_constant groupHead holeIndex (groupHead :: groupTail)
             (Forall_cons _ eq_refl headConstant)).
  cbn [length].
  unfold repeatedIndex. simpl.
  destruct (N.eq_dec groupHead holeIndex) as [same | different].
  - subst groupHead.
    (* The later groups don't hold [holeIndex]: their first elements
       are above it. *)
    assert (notLater : @count_occ HoleIndex N.eq_dec
                         (flat_map groupElements laterGroups) holeIndex = 0).
    { apply count_occ_not_In. intros inLater.
      apply groups_element_head in inLater; [| exact constant].
      rewrite Forall_forall in headBelow.
      specialize (headBelow _ inLater). cbn in headBelow. lia. }
    rewrite notLater.
    destruct groupTail as [| tailHead tailRest]; simpl.
    + split; [lia |]. intros [[] | inLater].
      rewrite laterRepeated in inLater.
      apply groups_repeated_head in inLater.
      rewrite Forall_forall in headBelow.
      specialize (headBelow _ inLater). cbn in headBelow. lia.
    + split; [auto | lia].
  - destruct groupTail as [| tailHead tailRest]; simpl;
      [split; [auto | intros [[] | inLater]; exact inLater] |].
    split; [auto |].
    intros [[isHead | []] | inLater]; [exfalso; apply different, isHead |].
    exact inLater.
Qed.

(** The repeated indices of groups with strictly ascending first elements
    ascend strictly. *)
Lemma groups_repeated_ascend (indexGroups : list (NonEmpty HoleIndex)) :
  StronglySorted N.lt (map fst indexGroups) ->
  StronglySorted N.lt (flat_map repeatedIndex indexGroups).
Proof.
  induction indexGroups as [| [groupHead groupTail] laterGroups laterAscend];
    intros ascending; [constructor |].
  apply StronglySorted_inv in ascending as [laterSorted headBelow].
  specialize (laterAscend laterSorted).
  unfold repeatedIndex. simpl.
  destruct groupTail as [| tailHead tailRest]; [exact laterAscend |].
  simpl. constructor; [exact laterAscend |].
  apply Forall_forall. intros laterIndex inLater.
  apply groups_repeated_head in inLater.
  rewrite Forall_forall in headBelow. apply headBelow, inLater.
Qed.

(** ** Repeated holes *)

Section RepeatedHoles.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}
  `{HoleFilling Text Filling}.

(** [repeatedHoles] is the paper's [repeated]: the indices that occur at
    least twice in the structure, ascending, each once. *)
Lemma repeatedHoles_spec (expression : HExp Text Filling) :
  StronglySorted N.lt (repeatedHoles expression)
  /\ forall holeIndex : HoleIndex,
       In holeIndex (repeatedHoles expression)
       <-> 2 <= count_occ N.eq_dec (holeIndices (structure expression))
                 holeIndex.
Proof.
  unfold repeatedHoles.
  (* The structure's indices, sorted. *)
  set (sortedIndices :=
         HoleIndexSort.sort (holeIndices (structure expression))).
  (* The sorted indices ascend. *)
  assert (ascending : StronglySorted
                        (fun first second => N.leb first second = true)
                        sortedIndices).
  { apply Sorted_StronglySorted; [| exact (HoleIndexSort.Sorted_sort _)].
    intros first second third firstBelow secondBelow.
    apply N.leb_le in firstBelow, secondBelow. apply N.leb_le. lia. }
  (* The groups' first elements ascend strictly. *)
  pose proof (groupEqual_heads_ascend _ ascending) as headsAscend.
  split; [apply groups_repeated_ascend, headsAscend |].
  intros holeIndex.
  rewrite (proj1 (Permutation_count_occ N.eq_dec _ _)
             (HoleIndexSort.Permuted_sort _) holeIndex).
  fold sortedIndices.
  rewrite <- (groups_repeated (groupEqual sortedIndices) holeIndex
                (groupEqual_constant sortedIndices) headsAscend),
    groupEqual_elements.
  reflexivity.
Qed.

(** The repeated holes of a composition of expressions whose structure
    and props agree: ascending, each once, and those of either side or in
    both. Without that, [allHoles] names the wrong holes of a side, and the
    law fails in both directions
    ([repeatedHoles_compose_needs_agreeing_props]). *)
Lemma repeatedHoles_compose (expression1 expression2 : HExp Text Filling) :
  PropsAgree (structure expression1) (props expression1) ->
  PropsAgree (structure expression2) (props expression2) ->
  StronglySorted N.lt (repeatedHoles (expression1 +> expression2))
  /\ forall holeIndex : HoleIndex,
       In holeIndex (repeatedHoles (expression1 +> expression2))
       <-> In holeIndex (repeatedHoles expression1)
           \/ In holeIndex (repeatedHoles expression2)
           \/ (In holeIndex (allHoles expression1)
               /\ In holeIndex (allHoles expression2)).
Proof.
  intros agree1 agree2.
  destruct (repeatedHoles_spec (expression1 +> expression2))
    as [ascending composedRepeated].
  split; [exact ascending |]. intros holeIndex.
  rewrite composedRepeated, (proj2 (repeatedHoles_spec expression1)),
    (proj2 (repeatedHoles_spec expression2)),
    (allHoles_holeIndices _ agree1), (allHoles_holeIndices _ agree2),
    !(count_occ_In N.eq_dec).
  unfold compose. simpl structure.
  rewrite holeIndices_composeStructure, count_occ_app.
  (* The counts above were elaborated at [N] and at its name [HoleIndex];
     one name makes them the same atoms for [lia]. *)
  change (@count_occ N N.eq_dec) with (@count_occ HoleIndex N.eq_dec).
  lia.
Qed.

(** The repeated holes of a composition of public expressions:
    ascending, each once, and those of either side or in both. *)
Corollary reachable_repeatedHoles_compose
    (expression1 expression2 : HExp Text Filling) :
  Reachable Filling expression1 -> Reachable Filling expression2 ->
  StronglySorted N.lt (repeatedHoles (expression1 +> expression2))
  /\ forall holeIndex : HoleIndex,
       In holeIndex (repeatedHoles (expression1 +> expression2))
       <-> In holeIndex (repeatedHoles expression1)
           \/ In holeIndex (repeatedHoles expression2)
           \/ (In holeIndex (allHoles expression1)
               /\ In holeIndex (allHoles expression2)).
Proof.
  intros reachable1 reachable2.
  apply repeatedHoles_compose;
    apply (reachable_wellFormed Filling); assumption.
Qed.

End RepeatedHoles.

(** ** The hypotheses are needed *)

Local Open Scope string_scope.
Local Open Scope N_scope.

(** [render] reads the kinds from the props. An empty hole only in the
    props doesn't stop it: [expEmptyOnlyInProps] renders, though it has an
    empty hole. A hole only in the structure stops it:
    [expHoleOnlyInStructure] doesn't render, though no hole is empty or
    filled. *)
Example render_needs_agreeing_props :
  render FilledAsPlugged (expEmptyOnlyInProps : StringExp) = Some "a"
  /\ emptyHoles (expEmptyOnlyInProps : StringExp) = [1]
  /\ render FilledAsHole (expHoleOnlyInStructure : StringExp) = None
  /\ emptyHoles (expHoleOnlyInStructure : StringExp) = []
  /\ filledHoles (expHoleOnlyInStructure : StringExp) = [].
Proof. vm_compute. repeat split. Qed.

(** With [expEmptyOnlyInProps] on the left, hole 1 is in both sides'
    [allHoles], yet the composition repeats nothing. With
    [expHoleOnlyInStructure] on the left, the composition repeats hole 1,
    yet neither side repeats it, and the left side's [allHoles] is
    empty. *)
Example repeatedHoles_compose_needs_agreeing_props :
  repeatedHoles (expEmptyOnlyInProps +> empty 1 : StringExp) = []
  /\ allHoles (expEmptyOnlyInProps : StringExp) = [1]
  /\ allHoles (empty 1 : StringExp) = [1]
  /\ repeatedHoles (expHoleOnlyInStructure +> empty 1 : StringExp) = [1]
  /\ repeatedHoles (expHoleOnlyInStructure : StringExp) = []
  /\ repeatedHoles (empty 1 : StringExp) = []
  /\ allHoles (expHoleOnlyInStructure : StringExp) = [].
Proof. vm_compute. repeat split. Qed.
