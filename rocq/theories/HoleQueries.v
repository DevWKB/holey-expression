(** * Hole queries and updates

    Three laws about the holes of an expression. [allHoles] lists every
    index in the structure of a well-formed expression, each once.
    Updating a hole, then writing back what it held, gives back the
    expression; filling an empty hole then emptying it, and emptying a
    filled hole then refilling it, are two cases of this law. And the
    expression after the first run of a composition gives each of its
    holes the kind it has in the whole expression.

    Type parameters: [Text] is the type of the text between holes, and
    [Filling] the type of the fillings. *)

From Stdlib Require Import NArith List Bool String.
From HoleyExp Require NatMap NatSet.
From HoleyExp Require Import HExp Reachable PublicExpressions.
Import ListNotations.

Section HoleQueries.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}.

(** ** Hole listing *)

(** [allHoles] lists exactly the indices the props define, on any
    expression. *)
Lemma allHoles_isDefined (expression : HExp Text Filling)
    (holeIndex : HoleIndex) :
  In holeIndex (allHoles expression)
  <-> IsDefined holeIndex (props expression).
Proof.
  unfold allHoles, emptyHoles, filledHoles, pluggedHoles, IsDefined,
    isDefined.
  rewrite !in_app_iff, NatSet.toAscList_member, !NatMap.keys_member,
    !orb_true_iff.
  tauto.
Qed.

(** [allHoles] lists every index in the structure, and no other, when the
    structure and the props agree. Without that, [allHoles] lists what the
    props define, so a hole only in the props is listed
    ([allHoles_needs_invariants]). *)
Lemma allHoles_holeIndices (expression : HExp Text Filling) :
  PropsAgree (structure expression) (props expression) ->
  forall holeIndex : HoleIndex,
    In holeIndex (allHoles expression)
    <-> In holeIndex (holeIndices (structure expression)).
Proof.
  intros agree holeIndex.
  rewrite allHoles_isDefined. symmetry. apply agree.
Qed.

(** [allHoles] lists each index once when the props are consistent.
    Without that, a hole with two kinds is listed twice
    ([allHoles_needs_invariants]). *)
Lemma allHoles_noDup (expression : HExp Text Filling) :
  HPropsOk (props expression) -> NoDup (allHoles expression).
Proof.
  intros consistent.
  unfold allHoles, emptyHoles, filledHoles, pluggedHoles.
  apply NoDup_app.
  - apply NatSet.toAscList_noDup.
  - apply NoDup_app; [apply NatMap.keys_noDup | apply NatMap.keys_noDup |].
    intros holeIndex inFilled inPlugged.
    rewrite NatMap.keys_member in inFilled, inPlugged.
    exact (proj2 (consistent holeIndex) inFilled inPlugged).
  - intros holeIndex inEmpty inLater.
    rewrite NatSet.toAscList_member in inEmpty.
    rewrite in_app_iff, !NatMap.keys_member in inLater.
    destruct (proj1 (consistent holeIndex) inEmpty)
      as [notFilled notPlugged].
    destruct inLater as [inFilled | inPlugged];
      [exact (notFilled inFilled) | exact (notPlugged inPlugged)].
Qed.

(** [allHoles] lists every index in the structure of an expression the
    public API builds, and no other, each once. *)
Corollary reachable_allHoles (expression : HExp Text Filling) :
  Reachable Filling expression ->
  (forall holeIndex : HoleIndex,
     In holeIndex (allHoles expression)
     <-> In holeIndex (holeIndices (structure expression)))
  /\ NoDup (allHoles expression).
Proof.
  intros reachable.
  destruct (reachable_wellFormed Filling expression reachable)
    as [_ [consistent agree]].
  split; [apply allHoles_holeIndices, agree |].
  apply allHoles_noDup, consistent.
Qed.

(** ** Updating and restoring a hole *)

(** [current] is what the hole [holeIndex] holds in [hprops], in the form
    [update] takes: [None] for an empty hole, and [Some filling] for a
    hole filled with [filling]. A plugged or undefined hole holds nothing
    that [update] can write back. *)
Definition HoldsForUpdate (holeIndex : HoleIndex)
    (hprops : HoleProps Filling) (current : option Filling) : Prop :=
  caseHole holeIndex hprops False (current = None)
    (fun filling => current = Some filling) (fun _ => False).

(** Updating a hole, then writing back what it held, gives back the
    expression. *)
Lemma update_restore (expression : HExp Text Filling)
    (holeIndex : HoleIndex) (current newValue : option Filling) :
  HPropsOk (props expression) ->
  HoldsForUpdate holeIndex (props expression) current ->
  match update expression holeIndex newValue with
  | Some expUpdated => update expUpdated holeIndex current
  | None => None
  end = Some expression.
Proof.
  destruct expression as [subStructure [emptySet filledMap pluggedMap]].
  unfold HoldsForUpdate, update, caseHole, emptyHole2Filled, filledHole2Empty.
  cbn [props structure emptyHolesHP filledHolesHP pluggedHolesHP].
  intros consistent.
  destruct (NatSet.member holeIndex emptySet) eqn:isEmpty.
  - (* An empty hole holds [None]. *)
    intros currentIsNone. subst current.
    destruct newValue as [filling |];
      cbn [props structure emptyHolesHP filledHolesHP pluggedHolesHP].
    + (* Fill, then empty: the hole wasn't also filled. *)
      assert (notFilled : NatMap.lookup holeIndex filledMap = None).
      { destruct (proj1 (consistent holeIndex) isEmpty) as [notFilledHole _].
        unfold IsFilled in notFilledHole. cbn [filledHolesHP] in notFilledHole.
        rewrite NatMap.member_lookup in notFilledHole.
        destruct (NatMap.lookup holeIndex filledMap); [| reflexivity].
        exfalso. apply notFilledHole. reflexivity. }
      rewrite NatSet.member_delete, NatMap.lookup_insert, N.eqb_refl.
      cbn [props structure emptyHolesHP filledHolesHP pluggedHolesHP].
      rewrite NatSet.insert_delete, NatMap.delete_insert by assumption.
      reflexivity.
    + (* Emptying an empty hole changes nothing, twice. *)
      rewrite isEmpty. reflexivity.
  - destruct (NatMap.lookup holeIndex filledMap) as [heldFilling |]
      eqn:isFilled.
    + (* A filled hole holds its filling. *)
      intros currentIsHeld. subst current.
      destruct newValue as [filling |];
        cbn [props structure emptyHolesHP filledHolesHP pluggedHolesHP].
      * (* Refill, then refill with the held filling. *)
        rewrite isEmpty, NatMap.lookup_insert, N.eqb_refl.
        cbn [props structure emptyHolesHP filledHolesHP pluggedHolesHP].
        rewrite NatMap.insert_insert by exact isFilled.
        reflexivity.
      * (* Empty, then refill: the hole wasn't also empty. *)
        rewrite NatSet.member_insert, N.eqb_refl.
        cbn [props structure emptyHolesHP filledHolesHP pluggedHolesHP].
        rewrite NatSet.delete_insert, NatMap.insert_delete by assumption.
        reflexivity.
    + (* A plugged or undefined hole holds nothing to write back. *)
      destruct (NatMap.lookup holeIndex pluggedMap);
        intros holdsNothing; contradiction.
Qed.

(** Filling an empty hole, then emptying it, gives back the expression,
    when its props are consistent; every public expression's are, by
    [reachable_wellFormed]. Without that, a hole that is also filled loses
    its filling ([update_round_trips_need_consistent_props]). *)
Corollary update_fillThenEmpty (expression : HExp Text Filling)
    (holeIndex : HoleIndex) (filling : Filling) :
  HPropsOk (props expression) ->
  IsEmpty holeIndex (props expression) ->
  match update expression holeIndex (Some filling) with
  | Some expFilled => update expFilled holeIndex None
  | None => None
  end = Some expression.
Proof.
  intros consistent isEmpty.
  apply update_restore; [exact consistent |].
  unfold HoldsForUpdate, caseHole. unfold IsEmpty in isEmpty.
  rewrite isEmpty. reflexivity.
Qed.

(** Emptying a filled hole, then refilling it with its filling, gives back
    the expression, when its props are consistent; every public
    expression's are, by [reachable_wellFormed]. Without that, a hole
    that is also empty stays filled and is no longer empty
    ([update_round_trips_need_consistent_props]). *)
Corollary update_emptyThenRefill (expression : HExp Text Filling)
    (holeIndex : HoleIndex) (filling : Filling) :
  HPropsOk (props expression) ->
  NatMap.lookup holeIndex (filledHolesHP (props expression)) = Some filling ->
  match update expression holeIndex None with
  | Some expEmptied => update expEmptied holeIndex (Some filling)
  | None => None
  end = Some expression.
Proof.
  intros consistent isFilled.
  apply update_restore; [exact consistent |].
  unfold HoldsForUpdate, caseHole.
  destruct (NatSet.member holeIndex (emptyHolesHP (props expression)))
    eqn:isEmpty.
  - (* An empty hole isn't also filled. *)
    exfalso. apply (proj1 (proj1 (consistent holeIndex) isEmpty)).
    unfold IsFilled. rewrite NatMap.member_lookup, isFilled. reflexivity.
  - rewrite isFilled. reflexivity.
Qed.

(** ** Decompose kinds *)

(** The expression after the first run gives each hole it defines the
    kind that hole has in the whole expression. *)
Lemma decompose_kinds (expression expAfterFirstRun : HExp Text Filling)
    (prefix : Text) (holeRun : NonEmpty HoleIndex) :
  decompose expression = Some (prefix, holeRun, expAfterFirstRun) ->
  forall holeIndex : HoleIndex,
    IsDefined holeIndex (props expAfterFirstRun) ->
    holeKind (props expAfterFirstRun) holeIndex
    = holeKind (props expression) holeIndex.
Proof.
  destruct expression as [subStructure hprops].
  unfold decompose. cbn [structure props].
  destruct subStructure as [chunkText | firstPrefix firstRun restStructure];
    [discriminate |].
  intros isDecomposed.
  injection isDecomposed as _ _ isExpAfterFirstRun.
  subst expAfterFirstRun. cbn [props].
  intros holeIndex isDefinedAfter.
  unfold IsDefined in isDefinedAfter.
  rewrite isDefined_restrictHP, andb_true_iff in isDefinedAfter.
  destruct isDefinedAfter as [isKept _].
  unfold holeKind, caseHole, restrictHP.
  cbn [emptyHolesHP filledHolesHP pluggedHolesHP].
  rewrite NatSet.member_filter, !NatMap.lookup_filterKeys.
  cbv beta in *. rewrite isKept. reflexivity.
Qed.

End HoleQueries.

(** ** The hypotheses are needed *)

Local Open Scope string_scope.
Local Open Scope N_scope.

(** [allHoles] lists what the props define. With a hole only in the props
    it lists an index the structure lacks, and with a hole of two kinds it
    lists that index twice. *)
Example allHoles_needs_invariants :
  allHoles (expEmptyOnlyInProps : StringExp) = [1]
  /\ holeIndices (structure (expEmptyOnlyInProps : StringExp)) = []
  /\ allHoles (expEmptyAndFilled "x" : StringExp) = [1; 1].
Proof. vm_compute. repeat split. Qed.

(** Hole 1 of [expEmptyAndFilled "x"] is empty and filled with [x]. Filling
    it then emptying it loses the filling [x], and emptying it then
    refilling it with [x] leaves it no longer empty: neither round trip
    gives back the props. The same case breaks [update_restore] without
    its [HPropsOk]. *)
Example update_round_trips_need_consistent_props :
  propsView (expEmptyAndFilled "x") = ([1], [(1, "x")], [])
  /\ option_map propsView
       match update (expEmptyAndFilled "x") 1 (Some "y") with
       | Some expFilled => update expFilled 1 None
       | None => None
       end
     = Some ([1], [], [])
  /\ option_map propsView
       match update (expEmptyAndFilled "x") 1 None with
       | Some expEmptied => update expEmptied 1 (Some "x")
       | None => None
       end
     = Some ([], [(1, "x")], []).
Proof. vm_compute. repeat split. Qed.
