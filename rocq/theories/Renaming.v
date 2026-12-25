(** * Renaming the hole indices of an expression

    A renaming replaces each hole index of an expression by another, one
    to one on the expression's indices, and keeps each hole's kind and
    filling. The matcher uses an index only as a key: to look up its
    kind, to fill it in the props, and in a message. This file gives the
    renaming of a hole kind's index (the [renameHole] of
    [HoleyExp.HExp]), of a structure and of props, and proves that each
    part of the match that reads or writes an index keeps a renaming:
    [caseHole], the props updates of [HoleyExp.Matcher], [delimiter], and
    the views.

    Props are related by kind, as [holeKind] sees them: the kind of a
    renamed index is the kind of the index, renamed. On props where no
    index has two kinds ([HPropsOk]), as on every public expression's,
    that is the same as relating the empty set and the two maps entry by
    entry. No lemma here needs [HPropsOk], so none assumes it.

    Type parameters: [Text] is the type of the text between holes,
    [Filling] the type of the fillings, and [Result] the type of a case
    split's result. *)

From Stdlib Require Import NArith List Bool.
From HoleyExp Require NatMap NatSet.
From HoleyExp Require Import HExp Reachable Matcher MatcherInvariants.
Import ListNotations.

(** ** Renamed indices, structures and props *)

Section Renaming.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}.

(** No two indices of [indices] get the same new index from
    [renameIndex]. *)
Definition InjectiveOn (renameIndex : HoleIndex -> HoleIndex)
    (indices : list HoleIndex) : Prop :=
  forall first second : HoleIndex,
    In first indices -> In second indices ->
    renameIndex first = renameIndex second -> first = second.

(** A run of holes with each index renamed by [renameIndex]. *)
Definition renameRun (renameIndex : HoleIndex -> HoleIndex)
    (holeRun : NonEmpty HoleIndex) : NonEmpty HoleIndex :=
  (renameIndex (fst holeRun), map renameIndex (snd holeRun)).

(** A structure with each index renamed by [renameIndex]; its texts are
    kept. *)
Fixpoint renameStructure (renameIndex : HoleIndex -> HoleIndex)
    (subStructure : IHExp Text) : IHExp Text :=
  match subStructure with
  | IChunk chunkText => IChunk chunkText
  | ICompose prefix holeRun rest =>
      ICompose prefix (renameRun renameIndex holeRun)
        (renameStructure renameIndex rest)
  end.

(** A matched node, as the matcher keeps it, with its run renamed by
    [renameIndex]. *)
Definition renameNode (renameIndex : HoleIndex -> HoleIndex)
    (matchedNode : Text * NonEmpty HoleIndex) : Text * NonEmpty HoleIndex :=
  (fst matchedNode, renameRun renameIndex (snd matchedNode)).

(** [propsRenamed] gives each index of [indices], renamed by
    [renameIndex], the kind that [hprops] gives the index, renamed. *)
Definition RenamedProps (renameIndex : HoleIndex -> HoleIndex)
    (indices : list HoleIndex) (hprops propsRenamed : HoleProps Filling)
  : Prop :=
  forall holeIndex : HoleIndex,
    In holeIndex indices ->
    holeKind propsRenamed (renameIndex holeIndex)
    = renameHole renameIndex (holeKind hprops holeIndex).

(** [expRenamed] is a renaming of [expOriginal] by [renameIndex]:
    [renameIndex] is one to one on the indices of [expOriginal], the
    structure of [expRenamed] is that of [expOriginal] renamed, and so is
    the kind of each of its indices. Props at other indices are free:
    neither the matcher nor the normal form reads them. *)
Definition IsRenaming (renameIndex : HoleIndex -> HoleIndex)
    (expOriginal expRenamed : HExp Text Filling) : Prop :=
  InjectiveOn renameIndex (holeIndices (structure expOriginal))
  /\ structure expRenamed
     = renameStructure renameIndex (structure expOriginal)
  /\ RenamedProps renameIndex (holeIndices (structure expOriginal))
       (props expOriginal) (props expRenamed).

(** Each of the views [viewsRenamed], the schema view and the prefix
    view, is a renaming by [renameIndex] of the same view of
    [viewsOriginal]. *)
Definition RenamedViews (renameIndex : HoleIndex -> HoleIndex)
    (viewsOriginal viewsRenamed : HExp Text Filling * HExp Text Filling)
  : Prop :=
  IsRenaming renameIndex (fst viewsOriginal) (fst viewsRenamed)
  /\ IsRenaming renameIndex (snd viewsOriginal) (snd viewsRenamed).

(** ** Structures *)

(** A renamed run lists the run's indices, renamed. *)
Lemma nonEmptyToList_renameRun (renameIndex : HoleIndex -> HoleIndex)
    (holeRun : NonEmpty HoleIndex) :
  nonEmptyToList (renameRun renameIndex holeRun)
  = map renameIndex (nonEmptyToList holeRun).
Proof. destruct holeRun; reflexivity. Qed.

(** A renamed structure has the structure's indices, renamed, in the same
    order. *)
Lemma holeIndices_renameStructure (renameIndex : HoleIndex -> HoleIndex)
    (subStructure : IHExp Text) :
  holeIndices (renameStructure renameIndex subStructure)
  = map renameIndex (holeIndices subStructure).
Proof.
  induction subStructure as [chunkText | prefix holeRun rest restIndices];
    [reflexivity |].
  cbn [renameStructure]. rewrite !holeIndices_ICompose, map_app.
  rewrite nonEmptyToList_renameRun, restIndices. reflexivity.
Qed.

(** Renaming a structure placed after matched nodes renames the nodes and
    the structure. *)
Lemma inContext_renamed (renameIndex : HoleIndex -> HoleIndex)
    (matchedNodes : list (Text * NonEmpty HoleIndex)) (last : IHExp Text) :
  renameStructure renameIndex (inContext matchedNodes last)
  = inContext (map (renameNode renameIndex) matchedNodes)
      (renameStructure renameIndex last).
Proof.
  induction matchedNodes as [| [nodePrefix holeRun] laterNodes
                               laterRenamed];
    [reflexivity |].
  cbn [inContext map renameStructure]. rewrite laterRenamed. reflexivity.
Qed.

(** The identity renames a structure to itself. *)
Lemma renameStructure_id (subStructure : IHExp Text) :
  renameStructure (fun holeIndex => holeIndex) subStructure = subStructure.
Proof.
  induction subStructure as [chunkText | prefix [firstHole laterHoles] rest
                             restSame];
    [reflexivity |].
  cbn [renameStructure]. unfold renameRun. cbn [fst snd].
  rewrite map_id, restSame. reflexivity.
Qed.

(** The identity renames a hole kind to itself. *)
Lemma renameHole_id (hole : NHole Filling) :
  renameHole (fun holeIndex => holeIndex) hole = hole.
Proof. destruct hole; reflexivity. Qed.

(** A map one to one on some indices is one to one on fewer. *)
Lemma injectiveOn_incl (renameIndex : HoleIndex -> HoleIndex)
    (fewer indices : list HoleIndex) :
  incl fewer indices -> InjectiveOn renameIndex indices ->
  InjectiveOn renameIndex fewer.
Proof.
  intros fewerIn injective first second firstIn secondIn.
  apply injective; [apply fewerIn, firstIn | apply fewerIn, secondIn].
Qed.

(** ** Reading props *)

(** With the kinds related at [hole], a case split over the renamed hole
    in the renamed props is the case split over [hole]: a renaming keeps
    the kind and the filling. Without the kinds related, an empty hole
    against a filled one takes another branch. *)
Lemma caseHole_renamed {Result : Type}
    (renameIndex : HoleIndex -> HoleIndex) (hole : HoleIndex)
    (hprops propsRenamed : HoleProps Filling) (onUndef onEmpty : Result)
    (onFilled onPlugged : Filling -> Result) :
  holeKind propsRenamed (renameIndex hole)
  = renameHole renameIndex (holeKind hprops hole) ->
  caseHole (renameIndex hole) propsRenamed onUndef onEmpty onFilled onPlugged
  = caseHole hole hprops onUndef onEmpty onFilled onPlugged.
Proof.
  intros sameKind. rewrite !caseHole_kind, sameKind.
  destruct (holeKind hprops hole); reflexivity.
Qed.

(** Props related on some indices are related on fewer. Each hypothesis
    is needed: an index of [fewer] outside [indices] is unconstrained,
    and so are the indices of props that are not related. *)
Lemma renamedProps_incl (renameIndex : HoleIndex -> HoleIndex)
    (fewer indices : list HoleIndex)
    (hprops propsRenamed : HoleProps Filling) :
  incl fewer indices ->
  RenamedProps renameIndex indices hprops propsRenamed ->
  RenamedProps renameIndex fewer hprops propsRenamed.
Proof.
  intros fewerIn related holeIndex inFewer. apply related, fewerIn, inFewer.
Qed.

(** The props with no hole are related to themselves by any renaming. *)
Lemma renamedProps_emptyHoleProps (renameIndex : HoleIndex -> HoleIndex)
    (indices : list HoleIndex) :
  RenamedProps renameIndex indices emptyHoleProps emptyHoleProps.
Proof.
  intros holeIndex _. unfold holeKind, caseHole, emptyHoleProps.
  cbn [emptyHolesHP filledHolesHP pluggedHolesHP].
  rewrite !NatSet.member_empty, !NatMap.lookup_empty. reflexivity.
Qed.

(** ** Updating props at one hole *)

(** Props changed only at [hole] stay related, when they were related
    before, [hole] is among [indices], [renameIndex] is one to one on
    them, the renamed props changed only at the renamed hole, and the
    kinds after the change are related at [hole]. Injectivity keeps a
    change at the renamed hole from reaching another renamed index.

    Each hypothesis is needed. Take the indices [[1; 2]], both undefined,
    and a map sending both to 5. A change at 1, made at 5 on the renamed
    side, changes 2's image too: reaching 1 filled fills 5, while 2 stays
    undefined. The same happens with [hole] outside [indices] and its
    image that of 1. Props not related before,
    a change elsewhere on either side, or kinds not related at [hole]
    after the change leave props that are not related. The four lemmas
    that follow have the same three hypotheses as their first, and need
    them for the same reasons. *)
Lemma renamedProps_changedAt (renameIndex : HoleIndex -> HoleIndex)
    (indices : list HoleIndex) (hole : HoleIndex)
    (hprops propsRenamed propsAfter propsRenamedAfter : HoleProps Filling) :
  InjectiveOn renameIndex indices -> In hole indices ->
  RenamedProps renameIndex indices hprops propsRenamed ->
  (forall holeIndex : HoleIndex, holeIndex <> hole ->
     holeKind propsAfter holeIndex = holeKind hprops holeIndex) ->
  (forall holeIndex : HoleIndex, holeIndex <> renameIndex hole ->
     holeKind propsRenamedAfter holeIndex = holeKind propsRenamed holeIndex)
  ->
  holeKind propsRenamedAfter (renameIndex hole)
  = renameHole renameIndex (holeKind propsAfter hole) ->
  RenamedProps renameIndex indices propsAfter propsRenamedAfter.
Proof.
  intros injective holeIn related keptElsewhere renamedKeptElsewhere
    relatedAtHole holeIndex inIndices.
  destruct (N.eq_dec holeIndex hole) as [atHole | elsewhere];
    [subst holeIndex; exact relatedAtHole |].
  rewrite keptElsewhere, renamedKeptElsewhere by
    (try exact elsewhere;
     intros sameRenamed; apply elsewhere;
     exact (injective _ _ inIndices holeIn sameRenamed)).
  apply related, inIndices.
Qed.

(** The kinds after the hole [hole] is reached filled with [filling]: it
    is filled there unless it is empty in the props, and the rest is
    kept. *)
Lemma holeKind_reachedFilled (hole holeIndex : HoleIndex)
    (prefixProps : HoleProps Filling) (filling : Filling) :
  holeKind (reachedFilled hole prefixProps filling) holeIndex
  = if N.eqb holeIndex hole
    then match holeKind prefixProps hole with
         | NEmpty _ => NEmpty hole
         | _ => NFilled hole filling
         end
    else holeKind prefixProps holeIndex.
Proof.
  unfold holeKind, caseHole, reachedFilled.
  cbn [emptyHolesHP filledHolesHP pluggedHolesHP].
  rewrite NatMap.lookup_insert.
  destruct (N.eqb_spec holeIndex hole) as [atHole | _];
    [subst holeIndex |]; [| reflexivity].
  destruct (NatSet.member hole (emptyHolesHP prefixProps)); [reflexivity |].
  destruct (NatMap.lookup hole (filledHolesHP prefixProps));
    [reflexivity |].
  destruct (NatMap.lookup hole (pluggedHolesHP prefixProps)); reflexivity.
Qed.

(** The kinds after the hole [hole] is reached plugged with [filling]: it
    keeps an empty or a filled kind, is plugged otherwise, and the rest is
    kept. *)
Lemma holeKind_reachedPlugged (hole holeIndex : HoleIndex)
    (prefixProps : HoleProps Filling) (filling : Filling) :
  holeKind (reachedPlugged hole prefixProps filling) holeIndex
  = if N.eqb holeIndex hole
    then match holeKind prefixProps hole with
         | NEmpty _ => NEmpty hole
         | NFilled _ filledWith => NFilled hole filledWith
         | _ => NPlugged hole filling
         end
    else holeKind prefixProps holeIndex.
Proof.
  unfold holeKind, caseHole, reachedPlugged.
  cbn [emptyHolesHP filledHolesHP pluggedHolesHP].
  rewrite NatMap.lookup_insert.
  destruct (N.eqb_spec holeIndex hole) as [atHole | _];
    [subst holeIndex |]; [| reflexivity].
  destruct (NatSet.member hole (emptyHolesHP prefixProps)); [reflexivity |].
  destruct (NatMap.lookup hole (filledHolesHP prefixProps));
    [reflexivity |].
  destruct (NatMap.lookup hole (pluggedHolesHP prefixProps)); reflexivity.
Qed.

(** The kinds after the empty hole [hole] is filled with [filling] in the
    schema props: it is filled, and the rest is kept. *)
Lemma holeKind_emptyHole2Filled (hole holeIndex : HoleIndex)
    (schemaProps : HoleProps Filling) (filling : Filling) :
  holeKind (emptyHole2Filled schemaProps hole filling) holeIndex
  = if N.eqb holeIndex hole then NFilled hole filling
    else holeKind schemaProps holeIndex.
Proof.
  unfold holeKind, caseHole, emptyHole2Filled.
  cbn [emptyHolesHP filledHolesHP pluggedHolesHP].
  rewrite NatSet.member_delete, NatMap.lookup_insert.
  destruct (N.eqb_spec holeIndex hole) as [atHole | _];
    [subst holeIndex | ]; reflexivity.
Qed.

(** The kinds of the props reached after the hole [hole] is reached
    empty: it is empty, and the rest is kept. *)
Lemma holeKind_stillEmpty (hole holeIndex : HoleIndex)
    (prefixProps schemaProps : HoleProps Filling) :
  holeKind (fst (stillEmpty hole prefixProps schemaProps)) holeIndex
  = if N.eqb holeIndex hole then NEmpty hole
    else holeKind prefixProps holeIndex.
Proof.
  unfold holeKind, caseHole, stillEmpty.
  cbn [fst emptyHolesHP filledHolesHP pluggedHolesHP].
  rewrite NatSet.member_insert.
  destruct (N.eqb_spec holeIndex hole) as [atHole | _];
    [subst holeIndex | ]; reflexivity.
Qed.

(** Reaching the hole filled, and the renamed hole filled with the same
    filling, keeps the props reached related. Each hypothesis is needed,
    as for [renamedProps_changedAt]. *)
Lemma renamedProps_reachedFilled (renameIndex : HoleIndex -> HoleIndex)
    (indices : list HoleIndex) (hole : HoleIndex)
    (prefixProps prefixPropsRenamed : HoleProps Filling) (filling : Filling) :
  InjectiveOn renameIndex indices -> In hole indices ->
  RenamedProps renameIndex indices prefixProps prefixPropsRenamed ->
  RenamedProps renameIndex indices (reachedFilled hole prefixProps filling)
    (reachedFilled (renameIndex hole) prefixPropsRenamed filling).
Proof.
  intros injective holeIn related.
  apply (renamedProps_changedAt _ _ hole prefixProps prefixPropsRenamed);
    try assumption;
    try (intros holeIndex elsewhere; rewrite holeKind_reachedFilled;
         apply N.eqb_neq in elsewhere; rewrite elsewhere; reflexivity).
  rewrite !holeKind_reachedFilled, !N.eqb_refl, (related hole holeIn).
  destruct (holeKind prefixProps hole); reflexivity.
Qed.

(** Reaching the hole plugged, and the renamed hole plugged with the same
    filling, keeps the props reached related. Each hypothesis is needed,
    as for [renamedProps_changedAt]. *)
Lemma renamedProps_reachedPlugged (renameIndex : HoleIndex -> HoleIndex)
    (indices : list HoleIndex) (hole : HoleIndex)
    (prefixProps prefixPropsRenamed : HoleProps Filling) (filling : Filling) :
  InjectiveOn renameIndex indices -> In hole indices ->
  RenamedProps renameIndex indices prefixProps prefixPropsRenamed ->
  RenamedProps renameIndex indices (reachedPlugged hole prefixProps filling)
    (reachedPlugged (renameIndex hole) prefixPropsRenamed filling).
Proof.
  intros injective holeIn related.
  apply (renamedProps_changedAt _ _ hole prefixProps prefixPropsRenamed);
    try assumption;
    try (intros holeIndex elsewhere; rewrite holeKind_reachedPlugged;
         apply N.eqb_neq in elsewhere; rewrite elsewhere; reflexivity).
  rewrite !holeKind_reachedPlugged, !N.eqb_refl, (related hole holeIn).
  destruct (holeKind prefixProps hole); reflexivity.
Qed.

(** Filling the empty hole, and the renamed hole with the same filling,
    keeps the schema props related. Each hypothesis is needed, as for
    [renamedProps_changedAt]. *)
Lemma renamedProps_emptyHole2Filled (renameIndex : HoleIndex -> HoleIndex)
    (indices : list HoleIndex) (hole : HoleIndex)
    (schemaProps schemaPropsRenamed : HoleProps Filling) (filling : Filling) :
  InjectiveOn renameIndex indices -> In hole indices ->
  RenamedProps renameIndex indices schemaProps schemaPropsRenamed ->
  RenamedProps renameIndex indices (emptyHole2Filled schemaProps hole filling)
    (emptyHole2Filled schemaPropsRenamed (renameIndex hole) filling).
Proof.
  intros injective holeIn related.
  apply (renamedProps_changedAt _ _ hole schemaProps schemaPropsRenamed);
    try assumption;
    try (intros holeIndex elsewhere; rewrite holeKind_emptyHole2Filled;
         apply N.eqb_neq in elsewhere; rewrite elsewhere; reflexivity).
  rewrite !holeKind_emptyHole2Filled, !N.eqb_refl. reflexivity.
Qed.

(** Reaching the hole empty, and the renamed hole empty, keeps the props
    reached related. Each hypothesis is needed, as for
    [renamedProps_changedAt]. *)
Lemma renamedProps_stillEmpty (renameIndex : HoleIndex -> HoleIndex)
    (indices : list HoleIndex) (hole : HoleIndex)
    (prefixProps prefixPropsRenamed schemaProps schemaPropsRenamed
     : HoleProps Filling) :
  InjectiveOn renameIndex indices -> In hole indices ->
  RenamedProps renameIndex indices prefixProps prefixPropsRenamed ->
  RenamedProps renameIndex indices
    (fst (stillEmpty hole prefixProps schemaProps))
    (fst (stillEmpty (renameIndex hole) prefixPropsRenamed
            schemaPropsRenamed)).
Proof.
  intros injective holeIn related.
  apply (renamedProps_changedAt _ _ hole prefixProps prefixPropsRenamed);
    try assumption;
    try (intros holeIndex elsewhere; rewrite holeKind_stillEmpty;
         apply N.eqb_neq in elsewhere; rewrite elsewhere; reflexivity).
  rewrite !holeKind_stillEmpty, !N.eqb_refl. reflexivity.
Qed.

End Renaming.

(** ** The delimiter *)

Section RenamedDelimiter.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}
  `{HoleFilling Text Filling}.

(** The search for a delimiter reads only the kinds of the holes ahead,
    and their texts: renaming the holes [laterHoles] and the structure
    [rest], with the kinds related on them, gives the same delimiter. It
    only reads, so the renaming need not be one to one. The kinds must be
    related: a later hole filled on one side and empty on the other gives
    a delimiter on one side only. *)
Lemma delimiter_renamed (renameIndex : HoleIndex -> HoleIndex)
    (hprops propsRenamed : HoleProps Filling) :
  forall (rest : IHExp Text) (laterHoles : list HoleIndex),
  RenamedProps renameIndex (laterHoles ++ holeIndices rest) hprops
    propsRenamed ->
  delimiter propsRenamed (map renameIndex laterHoles)
    (renameStructure renameIndex rest)
  = delimiter hprops laterHoles rest.
Proof.
  (* The step at a hole of the run, for any rest of the search. *)
  assert (atHole : forall (rest : IHExp Text) (hole : HoleIndex)
                          (afterHole : list HoleIndex),
            (RenamedProps renameIndex (afterHole ++ holeIndices rest) hprops
               propsRenamed ->
             delimiter propsRenamed (map renameIndex afterHole)
               (renameStructure renameIndex rest)
             = delimiter hprops afterHole rest) ->
            RenamedProps renameIndex ((hole :: afterHole) ++ holeIndices rest)
              hprops propsRenamed ->
            delimiter propsRenamed (map renameIndex (hole :: afterHole))
              (renameStructure renameIndex rest)
            = delimiter hprops (hole :: afterHole) rest).
  { intros rest hole afterHole laterSame related.
    cbn [map]. rewrite !delimiter_cons, !caseHole_kind.
    rewrite (related hole (or_introl eq_refl)).
    rewrite laterSame;
      [| exact (renamedProps_incl _ _ _ _ _ (incl_tl hole (incl_refl _))
                  related)].
    destruct (holeKind hprops hole); reflexivity. }
  intros rest.
  induction rest as [chunkText | prefix holeRun afterNode afterSame];
    intros laterHoles;
    induction laterHoles as [| hole afterHole laterSame];
    try (apply atHole; exact laterSame).
  - intros _. reflexivity.
  - intros related. cbn [map renameStructure].
    rewrite !delimiter_nil_compose, nonEmptyToList_renameRun.
    rewrite afterSame; [reflexivity |].
    rewrite app_nil_l, holeIndices_ICompose in related. exact related.
Qed.

End RenamedDelimiter.

(** ** The views *)

Section RenamedViews.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}.

(** The map of indices. *)
Variable renameIndex : HoleIndex -> HoleIndex.
(** The structure of the schema, which every view closes over. *)
Variable schema : IHExp Text.
(** The map is one to one on the schema's indices. *)
Hypothesis injective : InjectiveOn renameIndex (holeIndices schema).

(** A view whose structure is renamed, with props related on the
    schema's indices and its own indices among them, is a renaming. *)
Lemma isRenaming_of_parts (viewStructure : IHExp Text)
    (viewProps viewPropsRenamed : HoleProps Filling) :
  incl (holeIndices viewStructure) (holeIndices schema) ->
  RenamedProps renameIndex (holeIndices schema) viewProps viewPropsRenamed ->
  IsRenaming renameIndex (MkHExp viewStructure viewProps)
    (MkHExp (renameStructure renameIndex viewStructure) viewPropsRenamed).
Proof.
  intros viewIn related.
  split; [apply (injectiveOn_incl _ _ _ viewIn injective) |].
  split; [reflexivity |].
  apply (renamedProps_incl _ _ _ _ _ viewIn related).
Qed.

(** The views while a node's leading text is read are renamed. Each
    hypothesis is needed. The views hold the schema, and a renaming is one
    to one on its indices. An index of a matched node outside the schema
    is unconstrained by the other hypotheses. Props that are not related
    show in the views. The two lemmas that follow need theirs for the
    same reasons. *)
Lemma chunkView_renamed (matchedNodes : list (Text * NonEmpty HoleIndex))
    (prefixProps prefixPropsRenamed schemaProps schemaPropsRenamed
     : HoleProps Filling) (seen : Text) :
  incl (matchedIndices matchedNodes) (holeIndices schema) ->
  RenamedProps renameIndex (holeIndices schema) prefixProps
    prefixPropsRenamed ->
  RenamedProps renameIndex (holeIndices schema) schemaProps
    schemaPropsRenamed ->
  RenamedViews renameIndex
    (chunkView schema matchedNodes prefixProps schemaProps seen)
    (chunkView (renameStructure renameIndex schema)
       (map (renameNode renameIndex) matchedNodes) prefixPropsRenamed
       schemaPropsRenamed seen).
Proof.
  intros matchedIn prefixRelated schemaRelated. unfold chunkView.
  split; cbn [fst snd].
  - apply isRenaming_of_parts; [apply incl_refl | exact schemaRelated].
  - change (IChunk seen) with (renameStructure renameIndex (IChunk seen)).
    rewrite <- inContext_renamed.
    apply isRenaming_of_parts; [| exact prefixRelated].
    rewrite holeIndices_inContext, app_nil_r. exact matchedIn.
Qed.

(** The views at a run whose holes [doneHoles] (latest first) are matched
    are renamed. Each hypothesis is needed, as for [chunkView_renamed]. *)
Lemma runView_renamed (matchedNodes : list (Text * NonEmpty HoleIndex))
    (nodePrefix : Text) (doneHoles : list HoleIndex)
    (prefixProps prefixPropsRenamed schemaProps schemaPropsRenamed
     : HoleProps Filling) :
  incl (matchedIndices matchedNodes ++ doneHoles) (holeIndices schema) ->
  RenamedProps renameIndex (holeIndices schema) prefixProps
    prefixPropsRenamed ->
  RenamedProps renameIndex (holeIndices schema) schemaProps
    schemaPropsRenamed ->
  RenamedViews renameIndex
    (runView schema matchedNodes nodePrefix doneHoles prefixProps
       schemaProps)
    (runView (renameStructure renameIndex schema)
       (map (renameNode renameIndex) matchedNodes) nodePrefix
       (map renameIndex doneHoles) prefixPropsRenamed schemaPropsRenamed).
Proof.
  intros reachedIn prefixRelated schemaRelated. unfold runView.
  rewrite <- map_rev.
  (* The last node of the prefix view, which the renaming renames. *)
  set (lastNode :=
         match rev doneHoles with
         | [] => IChunk nodePrefix
         | firstHole :: laterRunHoles =>
             ICompose nodePrefix (firstHole, laterRunHoles) (IChunk textUnit)
         end).
  assert (lastRenamed :
            match map renameIndex (rev doneHoles) with
            | [] => IChunk nodePrefix
            | firstHole :: laterRunHoles =>
                ICompose nodePrefix (firstHole, laterRunHoles)
                  (IChunk textUnit)
            end
            = renameStructure renameIndex lastNode)
    by (unfold lastNode; destruct (rev doneHoles); reflexivity).
  assert (lastIndices : holeIndices lastNode = rev doneHoles)
    by (unfold lastNode; destruct (rev doneHoles) as [| firstHole later];
        [reflexivity | cbn; rewrite app_nil_r; reflexivity]).
  rewrite lastRenamed, <- inContext_renamed.
  split; cbn [fst snd].
  - apply isRenaming_of_parts; [apply incl_refl | exact schemaRelated].
  - apply isRenaming_of_parts; [| exact prefixRelated].
    rewrite holeIndices_inContext, lastIndices.
    intros holeIndex inView. apply reachedIn.
    apply in_app_or in inView as [inMatched | inDone]; apply in_or_app;
      [left; exact inMatched | right; apply in_rev, inDone].
Qed.

(** The views while the fold of the empty hole [hole] reads, after the
    holes [doneHoles] of its run, are renamed, whatever the reading. Each
    hypothesis is needed, as for [chunkView_renamed]. *)
Lemma tentativeViews_renamed
    (matchedNodes : list (Text * NonEmpty HoleIndex)) (nodePrefix : Text)
    (doneHoles : list HoleIndex) (hole : HoleIndex)
    (prefixProps prefixPropsRenamed schemaProps schemaPropsRenamed
     : HoleProps Filling) (reading : option Filling) :
  incl (matchedIndices matchedNodes ++ hole :: doneHoles)
    (holeIndices schema) ->
  RenamedProps renameIndex (holeIndices schema) prefixProps
    prefixPropsRenamed ->
  RenamedProps renameIndex (holeIndices schema) schemaProps
    schemaPropsRenamed ->
  RenamedViews renameIndex
    (tentativeViews schema matchedNodes nodePrefix doneHoles hole
       prefixProps schemaProps reading)
    (tentativeViews (renameStructure renameIndex schema)
       (map (renameNode renameIndex) matchedNodes) nodePrefix
       (map renameIndex doneHoles) (renameIndex hole) prefixPropsRenamed
       schemaPropsRenamed reading).
Proof.
  intros reachedIn prefixRelated schemaRelated.
  assert (holeIn : In hole (holeIndices schema))
    by (apply reachedIn, in_or_app; right; left; reflexivity).
  unfold tentativeViews.
  change (renameIndex hole :: map renameIndex doneHoles)
    with (map renameIndex (hole :: doneHoles)).
  destruct reading as [filling |]; apply runView_renamed;
    try exact reachedIn; cbn [fst snd filledWith].
  - exact (renamedProps_reachedFilled _ _ _ _ _ _ injective holeIn
             prefixRelated).
  - exact (renamedProps_emptyHole2Filled _ _ _ _ _ _ injective holeIn
             schemaRelated).
  - exact (renamedProps_stillEmpty _ _ _ _ _ _ _ injective holeIn
             prefixRelated).
  - exact schemaRelated.
Qed.

End RenamedViews.

(** ** Worked examples *)

Module RenamingExamples.
Import String.
Local Open Scope string_scope.
Local Open Scope N_scope.

(** Holes 1 and 2, delimited by [-]. *)
Definition expDashed : StringExp := empty 1 +> chunk "-" +> empty 2.

(** Hole 1 to 5, hole 2 to 3, and every other index kept. *)
Definition renameDashed (holeIndex : HoleIndex) : HoleIndex :=
  match holeIndex with
  | 1 => 5
  | 2 => 3
  | _ => holeIndex
  end.

(** [expDashed] renamed by [renameDashed], built by the public
    operations. *)
Definition expDashedRenamed : StringExp := empty 5 +> chunk "-" +> empty 3.

(** The structure of the renaming is the renamed structure. *)
Example dashed_structure_renamed :
  structure expDashedRenamed
  = renameStructure renameDashed (structure expDashed).
Proof. reflexivity. Qed.

(** Each renamed index has the original kind, renamed. *)
Example dashed_kinds_renamed :
  map (fun holeIndex => holeKind (props expDashedRenamed)
                          (renameDashed holeIndex))
    (holeIndices (structure expDashed))
  = map (fun holeIndex => renameHole renameDashed
                            (holeKind (props expDashed) holeIndex))
      (holeIndices (structure expDashed)).
Proof. reflexivity. Qed.

(** After hole 1, the delimiter is [-] on both sides. *)
Example dashed_delimiter_renamed :
  match structure expDashed, structure expDashedRenamed with
  | ICompose _ _ restOriginal, ICompose _ _ restRenamed =>
      (delimiter (props expDashed) [] restOriginal,
       delimiter (props expDashedRenamed) [] restRenamed)
  | _, _ => (None, None)
  end
  = (Some "-", Some "-").
Proof. reflexivity. Qed.

End RenamingExamples.
