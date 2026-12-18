(** * The hole-kind laws

    How the operations that change kinds act on the props. Committing a
    hole that was just filled is the same as plugging it. [plugSome],
    [plugAll] and [commitAll] change exactly the kinds their
    specifications name: [plugSome] plugs the empty holes its function
    fills, [plugAll] does so for every empty hole or fails, and
    [commitAll] plugs every filled hole. Each law holds for every
    expression, with no invariant, and as an equality: the map and set
    model is canonical, so props with the same lookups are equal.

    Type parameters: [Text] is the type of the text between holes, and
    [Filling] the type of the fillings. *)

From Stdlib Require Import NArith List Bool.
From HoleyExp Require NatMap NatSet.
From HoleyExp Require Import HExp.
Import ListNotations.

(** ** Committing a filled hole *)

Section Commit.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}.

(** Committing a hole that was just filled plugs it with that filling:
    the result is the same expression with the hole plugged instead. *)
Lemma commit_compose_filled (expression : HExp Text Filling)
    (holeIndex : HoleIndex) (filling : Filling) :
  commit (compose expression (filled holeIndex filling)) holeIndex
  = Some (compose expression (plugged holeIndex filling)).
Proof.
  (* Only [holeIndex] is defined in the filled and in the plugged hole. *)
  assert (filledDefines : forall otherIndex,
    isDefined otherIndex (props (filled (Text:=Text) holeIndex filling))
    = N.eqb otherIndex holeIndex).
  { intros otherIndex. unfold isDefined.
    cbn [props filled emptyHolesHP filledHolesHP pluggedHolesHP].
    rewrite NatSet.member_empty, NatMap.member_insert, NatMap.member_empty.
    destruct (N.eqb otherIndex holeIndex); reflexivity. }
  assert (pluggedDefines : forall otherIndex,
    isDefined otherIndex (props (plugged (Text:=Text) holeIndex filling))
    = N.eqb otherIndex holeIndex).
  { intros otherIndex. unfold isDefined.
    cbn [props plugged emptyHolesHP filledHolesHP pluggedHolesHP].
    rewrite NatSet.member_empty, NatMap.member_insert, NatMap.member_empty.
    destruct (N.eqb otherIndex holeIndex); reflexivity. }
  unfold commit, compose, union, caseHole. cbv beta zeta.
  cbn [props structure emptyHolesHP filledHolesHP pluggedHolesHP restrictHP].
  (* The fields of the two single holes, by their definitions. *)
  change (emptyHolesHP (props (filled (Text:=Text) holeIndex filling)))
    with NatSet.empty.
  change (filledHolesHP (props (filled (Text:=Text) holeIndex filling)))
    with (NatMap.insert holeIndex filling NatMap.empty).
  change (pluggedHolesHP (props (filled (Text:=Text) holeIndex filling)))
    with (@NatMap.empty Filling).
  change (emptyHolesHP (props (plugged (Text:=Text) holeIndex filling)))
    with NatSet.empty.
  change (filledHolesHP (props (plugged (Text:=Text) holeIndex filling)))
    with (@NatMap.empty Filling).
  change (pluggedHolesHP (props (plugged (Text:=Text) holeIndex filling)))
    with (NatMap.insert holeIndex filling NatMap.empty).
  (* The hole is filled, and not empty, in the composition. *)
  rewrite NatSet.member_union, NatSet.member_empty, NatSet.member_filter,
    filledDefines, N.eqb_refl.
  cbn [negb andb orb].
  rewrite NatMap.lookup_union, NatMap.lookup_insert, N.eqb_refl.
  unfold filledHole2Plugged. cbn [emptyHolesHP filledHolesHP pluggedHolesHP].
  rewrite NatMap.lookup_union, NatMap.lookup_insert, N.eqb_refl.
  (* The filled and the plugged hole have the same structure. *)
  change (structure (filled (Text:=Text) holeIndex filling))
    with (structure (plugged (Text:=Text) holeIndex filling)).
  do 3 f_equal.
  - apply NatSet.extensionality. intros otherIndex.
    rewrite !NatSet.member_union, !NatSet.member_filter. cbv beta.
    rewrite filledDefines, pluggedDefines. reflexivity.
  - apply NatMap.extensionality. intros otherIndex.
    rewrite NatMap.lookup_delete, !NatMap.lookup_union,
      NatMap.lookup_insert, NatMap.lookup_empty, !NatMap.lookup_filterKeys.
    cbv beta. rewrite filledDefines, pluggedDefines.
    destruct (N.eqb otherIndex holeIndex); reflexivity.
  - apply NatMap.extensionality. intros otherIndex.
    rewrite NatMap.lookup_insert, !NatMap.lookup_union, NatMap.lookup_insert,
      NatMap.lookup_empty, !NatMap.lookup_filterKeys.
    cbv beta. rewrite filledDefines, pluggedDefines.
    destruct (N.eqb otherIndex holeIndex); reflexivity.
Qed.

End Commit.

(** ** The bulk operations *)

Section Plugging.
Context {Text Filling : Type}.

(** Whether an optional filling is a filling. *)
Definition hasFilling (maybeFilling : option Filling) : bool :=
  match maybeFilling with
  | Some _ => true
  | None => false
  end.

(** One step of [plugSome]: plugs [holeIndex] if [choose] gives it a
    filling, and leaves the props as they are otherwise. [choose] is the
    plug function, already given the list of empty holes. *)
Definition plugStep (choose : HoleIndex -> option Filling)
    (propsSoFar : HoleProps Filling) (holeIndex : HoleIndex)
  : HoleProps Filling :=
  match choose holeIndex with
  | None => propsSoFar
  | Some filling => emptyHole2Plugged propsSoFar holeIndex filling
  end.

(** Folding [plugStep] over [indices] keeps the filled holes. An index
    that is in [indices] and gets a filling from [choose] leaves the empty
    holes and is plugged with that filling; every other index keeps its
    membership and its plug. A repeated index changes nothing, since
    [choose] gives it the same filling each time. *)
Lemma fold_plugStep (choose : HoleIndex -> option Filling)
    (indices : list HoleIndex) (start : HoleProps Filling)
    (holeIndex : HoleIndex) :
  (* What [choose] gives the index, if the fold reaches it. *)
  let chosen : option Filling :=
    if existsb (N.eqb holeIndex) indices then choose holeIndex else None in
  (* The props after the fold. *)
  let result : HoleProps Filling := fold_left (plugStep choose) indices start in
  filledHolesHP result = filledHolesHP start
  /\ NatSet.member holeIndex (emptyHolesHP result)
     = NatSet.member holeIndex (emptyHolesHP start) && negb (hasFilling chosen)
  /\ NatMap.lookup holeIndex (pluggedHolesHP result)
     = match chosen with
       | Some filling => Some filling
       | None => NatMap.lookup holeIndex (pluggedHolesHP start)
       end.
Proof.
  cbv zeta. revert start.
  induction indices as [| firstIndex laterIndices laterFold]; intros start.
  - cbn [fold_left existsb hasFilling negb]. rewrite andb_true_r. auto.
  - cbn [fold_left existsb].
    destruct (laterFold (plugStep choose start firstIndex))
      as [sameFilled [emptyMember pluggedLookup]].
    rewrite sameFilled, emptyMember, pluggedLookup.
    unfold plugStep.
    destruct (N.eqb_spec holeIndex firstIndex) as [isFirst | notFirst].
    + subst firstIndex. cbn [orb].
      destruct (choose holeIndex) as [filling |] eqn:chosenFilling.
      * cbn [emptyHole2Plugged emptyHolesHP filledHolesHP pluggedHolesHP].
        rewrite NatSet.member_delete, NatMap.lookup_insert, N.eqb_refl.
        destruct (existsb (N.eqb holeIndex) laterIndices);
          rewrite ?andb_false_r; auto.
      * destruct (existsb (N.eqb holeIndex) laterIndices); auto.
    + cbn [orb].
      destruct (choose firstIndex) as [filling |]; [| auto].
      cbn [emptyHole2Plugged emptyHolesHP filledHolesHP pluggedHolesHP].
      apply N.eqb_neq in notFirst.
      rewrite NatSet.member_delete, NatMap.lookup_insert, notFirst. auto.
Qed.

(** An index is in a set's ascending list exactly when it is a member. *)
Lemma existsb_toAscList (holeIndex : HoleIndex) (natSet : NatSet.NatSet) :
  existsb (N.eqb holeIndex) (NatSet.toAscList natSet)
  = NatSet.member holeIndex natSet.
Proof.
  destruct (existsb (N.eqb holeIndex) (NatSet.toAscList natSet)) eqn:found;
    destruct (NatSet.member holeIndex natSet) eqn:isMember;
    try reflexivity.
  - apply existsb_exists in found as [listed [inList sameIndex]].
    apply N.eqb_eq in sameIndex. subst listed.
    apply NatSet.toAscList_member in inList. congruence.
  - apply NatSet.toAscList_member in isMember.
    assert (foundTrue : existsb (N.eqb holeIndex) (NatSet.toAscList natSet)
                        = true).
    { apply existsb_exists. exists holeIndex. split;
        [exact isMember | apply N.eqb_refl]. }
    congruence.
Qed.

(** plugSome keeps the structure and the filled holes. An empty hole
    stays empty exactly when the plug function gives it no filling. An
    empty hole with a filling is plugged with it, and every other plug is
    kept. *)
Lemma plugSome_props (expression : HExp Text Filling)
    (plugFunction : list HoleIndex -> HoleIndex -> option Filling)
    (holeIndex : HoleIndex) :
  (* The props before. *)
  let hprops : HoleProps Filling := props expression in
  (* The empty holes, ascending: what the plug function is given. *)
  let emptyIndices : list HoleIndex :=
    NatSet.toAscList (emptyHolesHP hprops) in
  (* The props after. *)
  let result : HoleProps Filling :=
    props (plugSome expression plugFunction) in
  structure (plugSome expression plugFunction) = structure expression
  /\ filledHolesHP result = filledHolesHP hprops
  /\ NatSet.member holeIndex (emptyHolesHP result)
     = NatSet.member holeIndex (emptyHolesHP hprops)
       && negb (hasFilling (plugFunction emptyIndices holeIndex))
  /\ NatMap.lookup holeIndex (pluggedHolesHP result)
     = if NatSet.member holeIndex (emptyHolesHP hprops)
       then match plugFunction emptyIndices holeIndex with
            | Some filling => Some filling
            | None => NatMap.lookup holeIndex (pluggedHolesHP hprops)
            end
       else NatMap.lookup holeIndex (pluggedHolesHP hprops).
Proof.
  cbv zeta. unfold plugSome. cbv zeta. cbn [structure props].
  destruct (fold_plugStep
              (plugFunction
                 (NatSet.toAscList (emptyHolesHP (props expression))))
              (NatSet.toAscList (emptyHolesHP (props expression)))
              (props expression) holeIndex)
    as [sameFilled [emptyMember pluggedLookup]].
  (* plugSome folds its own step, which is [plugStep] unfolded. *)
  unfold plugStep in sameFilled, emptyMember, pluggedLookup.
  cbv beta zeta in sameFilled, emptyMember, pluggedLookup.
  rewrite existsb_toAscList in emptyMember, pluggedLookup.
  split; [reflexivity |].
  split; [exact sameFilled |].
  rewrite emptyMember, pluggedLookup.
  destruct (NatSet.member holeIndex (emptyHolesHP (props expression)));
    split; reflexivity.
Qed.

(** Entries made by giving each index the filling [choose] gives it
    have those indices as keys, and agree with [choose]. *)
Lemma chosenEntries (choose : HoleIndex -> option Filling)
    (indices : list HoleIndex) (entries : list (HoleIndex * Filling)) :
  Forall2 (fun index entry => option_map (pair index) (choose index)
                              = Some entry) indices entries ->
  List.map fst entries = indices
  /\ Forall (fun entry => choose (fst entry) = Some (snd entry)) entries.
Proof.
  intros madeFrom.
  induction madeFrom as [| index entry laterIndices laterEntries
                           madeEntry laterMade [laterKeys laterAgree]].
  - split; [reflexivity | constructor].
  - destruct (choose index) as [filling |] eqn:chosen; [| discriminate].
    injection madeEntry as isEntry. subst entry.
    split; [cbn; rewrite laterKeys; reflexivity |].
    constructor; [exact chosen | exact laterAgree].
Qed.

(** A map built from entries that agree with [choose] gives an index what
    [choose] gives it when some entry has the index, and nothing
    otherwise. *)
Lemma lookup_fromList_chosen (choose : HoleIndex -> option Filling)
    (entries : list (HoleIndex * Filling)) (holeIndex : HoleIndex) :
  Forall (fun entry => choose (fst entry) = Some (snd entry)) entries ->
  NatMap.lookup holeIndex (NatMap.fromList entries)
  = if existsb (N.eqb holeIndex) (List.map fst entries)
    then choose holeIndex else None.
Proof.
  induction entries as [| [inserted value] earlier earlierLookup]
    using rev_ind; intros agree.
  - rewrite NatMap.fromList_nil, NatMap.lookup_empty. reflexivity.
  - apply Forall_app in agree as [earlierAgree lastAgree].
    inversion lastAgree as [| lastEntry noMore insertedChosen].
    cbn in insertedChosen.
    rewrite NatMap.lookup_fromList_snoc, List.map_app, existsb_app.
    cbn [List.map fst existsb]. rewrite orb_false_r.
    destruct (N.eqb_spec holeIndex inserted) as [isInserted | notInserted].
    + subst inserted. rewrite orb_true_r. symmetry. exact insertedChosen.
    + rewrite orb_false_r. apply earlierLookup. exact earlierAgree.
Qed.

(** With no filled hole, and a filling for every empty hole, plugAll
    plugs as plugSome does. *)
Lemma plugAll_plugSome (expression : HExp Text Filling)
    (plugFunction : list HoleIndex -> HoleIndex -> option Filling) :
  (* The props before. *)
  let hprops : HoleProps Filling := props expression in
  (* The empty holes, ascending: what the plug function is given. *)
  let emptyIndices : list HoleIndex :=
    NatSet.toAscList (emptyHolesHP hprops) in
  NatMap.null (filledHolesHP hprops) = true ->
  (forall holeIndex, In holeIndex emptyIndices ->
     plugFunction emptyIndices holeIndex <> None) ->
  plugAll expression plugFunction = Some (plugSome expression plugFunction).
Proof.
  cbv zeta. intros noFilled everyFilled.
  unfold plugAll. cbv zeta. rewrite noFilled.
  match goal with
  | |- context [traverseOption ?attempt ?elements] =>
      destruct (traverseOption attempt elements) as [newPlugs |]
        eqn:traversed
  end.
  2: {
    exfalso.
    destruct (traverseOption_succeeds
                (fun holeIndex => option_map (pair holeIndex)
                   (plugFunction (NatSet.toAscList
                      (emptyHolesHP (props expression))) holeIndex))
                (NatSet.toAscList (emptyHolesHP (props expression))))
      as [results succeeded]; [| congruence].
    intros holeIndex inList.
    destruct (plugFunction _ holeIndex) eqn:chosen; [discriminate |].
    exfalso. exact (everyFilled holeIndex inList chosen).
  }
  apply traverseOption_some, chosenEntries in traversed
    as [newKeys newAgree].
  cbn [option_map]. f_equal.
  destruct (plugSome expression plugFunction)
    as [resultStructure [resultEmpty resultFilled resultPlugged]]
    eqn:plugged.
  (* What plugSome gives each index, read through its result. *)
  assert (plugSomeAt := fun holeIndex =>
    plugSome_props expression plugFunction holeIndex).
  cbv zeta in plugSomeAt. rewrite plugged in plugSomeAt.
  cbn [structure props emptyHolesHP filledHolesHP pluggedHolesHP]
    in plugSomeAt.
  destruct (plugSomeAt 0%N) as [sameStructure [sameFilled _]].
  rewrite sameStructure, sameFilled. f_equal. f_equal.
  - apply NatSet.extensionality. intros holeIndex.
    destruct (plugSomeAt holeIndex) as [_ [_ [emptyMember _]]].
    rewrite NatSet.member_empty, emptyMember.
    destruct (NatSet.member holeIndex (emptyHolesHP (props expression)))
      eqn:isEmpty; [| reflexivity].
    apply NatSet.toAscList_member, everyFilled in isEmpty.
    destruct (plugFunction _ holeIndex); [reflexivity | congruence].
  - apply NatMap.extensionality. intros holeIndex.
    destruct (plugSomeAt holeIndex) as [_ [_ [_ pluggedLookup]]].
    rewrite pluggedLookup, NatMap.lookup_union,
      (lookup_fromList_chosen _ _ _ newAgree), newKeys, existsb_toAscList.
    destruct (NatSet.member holeIndex (emptyHolesHP (props expression)));
      reflexivity.
Qed.

(** plugAll fails when the expression has a filled hole. *)
Lemma plugAll_filled (expression : HExp Text Filling)
    (plugFunction : list HoleIndex -> HoleIndex -> option Filling) :
  NatMap.null (filledHolesHP (props expression)) = false ->
  plugAll expression plugFunction = None.
Proof.
  intros someFilled. unfold plugAll. cbv zeta. rewrite someFilled.
  reflexivity.
Qed.

(** plugAll fails when some empty hole gets no filling. *)
Lemma plugAll_missing (expression : HExp Text Filling)
    (plugFunction : list HoleIndex -> HoleIndex -> option Filling) :
  (* The empty holes, ascending: what the plug function is given. *)
  let emptyIndices : list HoleIndex :=
    NatSet.toAscList (emptyHolesHP (props expression)) in
  (exists holeIndex, In holeIndex emptyIndices
     /\ plugFunction emptyIndices holeIndex = None) ->
  plugAll expression plugFunction = None.
Proof.
  cbv zeta. intros [missing [inList noFilling]].
  unfold plugAll. cbv zeta.
  rewrite traverseOption_fails.
  - destruct (NatMap.null _); reflexivity.
  - exists missing. split; [exact inList |]. rewrite noFilling. reflexivity.
Qed.

(** commitAll keeps the empty holes and plugs every filled hole with its
    filling. A filled index wins over a plugged one, as in the union. *)
Lemma commitAll_props (expression : HExp Text Filling) :
  commitAll expression
  = MkHExp (structure expression)
      (MkHProps (emptyHolesHP (props expression)) NatMap.empty
         (NatMap.union (filledHolesHP (props expression))
            (pluggedHolesHP (props expression)))).
Proof. reflexivity. Qed.

End Plugging.
