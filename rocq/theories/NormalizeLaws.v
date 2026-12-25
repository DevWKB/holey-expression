(** * The laws of [normalize]

    [normalize] is idempotent ([normalize_idempotent]), so it keeps an
    expression equal under [==] ([normalize_equal]), and it keeps each
    invariant on its own: maximal runs ([normalize_runsMaximal]),
    consistent props ([normalize_hPropsOk]), and agreeing structure and
    props when the props are consistent ([normalize_propsAgree]).

    Idempotence rests on [normalize_noAdjacentEmpty] of
    [HoleyExp.Soundness]: merging a run with no two adjacent empty holes
    changes nothing.

    Type parameters: [Text] is the type of the text between holes, and
    [Filling] the type of the fillings. *)

From Stdlib Require Import List Bool String NArith.
From HoleyExp Require NatMap NatSet.
From HoleyExp Require Import HExp Reachable Normalize Soundness.
Import ListNotations.

Section NormalizeLaws.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}.

(** A hole's kind is an empty token exactly when the hole is empty. *)
Lemma tok_holeKind (hprops : HoleProps Filling) (holeIndex : HoleIndex) :
  tok (holeKind hprops holeIndex) = TEmpty
  <-> isEmptyHole hprops holeIndex = true.
Proof.
  unfold holeKind, caseHole, isEmptyHole.
  destruct (NatSet.member holeIndex (emptyHolesHP hprops));
    [split; reflexivity |].
  destruct (NatMap.lookup holeIndex (filledHolesHP hprops));
    [split; discriminate |].
  destruct (NatMap.lookup holeIndex (pluggedHolesHP hprops));
    split; discriminate.
Qed.

(** ** Idempotence *)

(** [keepAfter] keeps every index when the kept hole and the list have
    no two adjacent empty holes. *)
Lemma keepAfter_noAdjacentEmpty_id (hprops : HoleProps Filling)
    (laterIndices : list HoleIndex) (keptIndex : HoleIndex) :
  NoAdjacentEmpty
    (map tok (map (holeKind hprops) (keptIndex :: laterIndices))) ->
  keepAfter hprops keptIndex laterIndices = laterIndices.
Proof.
  revert keptIndex.
  induction laterIndices as [| holeIndex afterIndices afterSame];
    intros keptIndex noAdjacent; [reflexivity |].
  cbn [map] in noAdjacent.
  apply noAdjacentEmpty_cons in noAdjacent as [laterOk keptOk].
  cbn [keepAfter].
  (* The kept hole and the next are not both empty. *)
  destruct (isEmptyHole hprops keptIndex) eqn:keptEmpty;
    destruct (isEmptyHole hprops holeIndex) eqn:holeEmpty;
    cbn [andb].
  - exfalso. apply keptOk.
    + apply tok_holeKind. exact keptEmpty.
    + cbn [hd_error]. f_equal. apply tok_holeKind. exact holeEmpty.
  - f_equal. exact (afterSame holeIndex laterOk).
  - f_equal. exact (afterSame holeIndex laterOk).
  - f_equal. exact (afterSame holeIndex laterOk).
Qed.

(** A run with no two adjacent empty holes merges to itself. *)
Lemma mergeRun_noAdjacentEmpty_id (hprops : HoleProps Filling)
    (holeRun : NonEmpty HoleIndex) :
  NoAdjacentEmpty (map tok (map (holeKind hprops) (nonEmptyToList holeRun)))
  -> mergeRun hprops holeRun = holeRun.
Proof.
  destruct holeRun as [firstIndex laterIndices]. intros noAdjacent.
  unfold mergeRun. cbn [fst snd].
  rewrite (keepAfter_noAdjacentEmpty_id hprops laterIndices firstIndex
             noAdjacent).
  reflexivity.
Qed.

(** A structure whose runs have no two adjacent empty holes merges to
    itself. *)
Lemma mergeFrom_id (hprops : HoleProps Filling)
    (subStructure : IHExp Text) :
  (forall holeRun : NonEmpty HoleIndex,
      In holeRun (holeRuns subStructure) ->
      NoAdjacentEmpty
        (map tok (map (holeKind hprops) (nonEmptyToList holeRun)))) ->
  mergeFrom hprops subStructure = subStructure.
Proof.
  induction subStructure as [chunkText | prefix holeRun rest restSame];
    intros runsOk; [reflexivity |].
  cbn [mergeFrom].
  rewrite (mergeRun_noAdjacentEmpty_id hprops holeRun
             (runsOk holeRun (or_introl eq_refl))).
  rewrite restSame; [reflexivity |].
  intros laterRun inRest. exact (runsOk laterRun (or_intror inRest)).
Qed.

(** [normalize], spelled out: the merged structure, and the empty holes
    that still occur in it. *)
Lemma normalize_unfold (expression : HExp Text Filling) :
  normalize expression
  = MkHExp (mergeFrom (props expression) (structure expression))
      (MkHProps
         (NatSet.filter
            (fun holeIndex : HoleIndex =>
               NatSet.member holeIndex
                 (NatSet.fromList
                    (holeIndices
                       (mergeFrom (props expression)
                          (structure expression)))))
            (emptyHolesHP (props expression)))
         (filledHolesHP (props expression))
         (pluggedHolesHP (props expression))).
Proof. reflexivity. Qed.

(** [normalize] is idempotent, for every expression, public or not: the
    same structure and the same props. *)
Theorem normalize_idempotent (expression : HExp Text Filling) :
  normalize (normalize expression) = normalize expression.
Proof.
  (* The normalized structure has no two adjacent empty holes in a run,
     so merging it again changes nothing. *)
  assert (structureSame :
            mergeFrom (props (normalize expression))
              (structure (normalize expression))
            = structure (normalize expression)).
  { apply mergeFrom_id. intros holeRun inRuns.
    exact (normalize_noAdjacentEmpty expression holeRun inRuns). }
  rewrite (normalize_unfold (normalize expression)), structureSame.
  rewrite (normalize_unfold expression).
  cbn [structure props emptyHolesHP filledHolesHP pluggedHolesHP].
  (* Filtering the empty set twice by the same test is filtering once. *)
  f_equal. f_equal.
  apply NatSet.extensionality. intros holeIndex.
  rewrite !NatSet.member_filter.
  destruct (NatSet.member holeIndex
              (NatSet.fromList
                 (holeIndices
                    (mergeFrom (props expression) (structure expression)))));
    reflexivity.
Qed.

(** [normalize] keeps an expression equal: the same normal form. *)
Theorem normalize_equal (expression : HExp Text Filling) :
  normalForm (normalize expression) = normalForm expression.
Proof.
  unfold normalForm. rewrite normalize_idempotent. reflexivity.
Qed.

(** ** Invariants *)

(** [keepAfter] keeps only indices of its input. *)
Lemma keepAfter_incl (hprops : HoleProps Filling)
    (laterIndices : list HoleIndex) (keptIndex holeIndex : HoleIndex) :
  In holeIndex (keepAfter hprops keptIndex laterIndices) ->
  In holeIndex laterIndices.
Proof.
  revert keptIndex.
  induction laterIndices as [| firstIndex afterIndices afterIncl];
    intros keptIndex inKept; [exact inKept |].
  cbn [keepAfter] in inKept.
  destruct (isEmptyHole hprops keptIndex && isEmptyHole hprops firstIndex).
  - right. exact (afterIncl keptIndex inKept).
  - destruct inKept as [isFirst | inAfter];
      [left; exact isFirst | right; exact (afterIncl firstIndex inAfter)].
Qed.

(** [keepAfter] keeps every index of its input that is not empty. *)
Lemma keepAfter_keeps_nonEmpty (hprops : HoleProps Filling)
    (laterIndices : list HoleIndex) (keptIndex holeIndex : HoleIndex) :
  In holeIndex laterIndices ->
  isEmptyHole hprops holeIndex = false ->
  In holeIndex (keepAfter hprops keptIndex laterIndices).
Proof.
  revert keptIndex.
  induction laterIndices as [| firstIndex afterIndices afterKept];
    intros keptIndex inLater notEmpty; [contradiction |].
  cbn [keepAfter].
  destruct inLater as [isFirst | inAfter].
  - subst firstIndex. rewrite notEmpty, andb_false_r. left. reflexivity.
  - destruct (isEmptyHole hprops keptIndex && isEmptyHole hprops firstIndex).
    + exact (afterKept keptIndex inAfter notEmpty).
    + right. exact (afterKept firstIndex inAfter notEmpty).
Qed.

(** The indices of a merged structure are indices of the structure. *)
Lemma mergeFrom_incl (hprops : HoleProps Filling)
    (subStructure : IHExp Text) (holeIndex : HoleIndex) :
  In holeIndex (holeIndices (mergeFrom hprops subStructure)) ->
  In holeIndex (holeIndices subStructure).
Proof.
  induction subStructure as [chunkText | prefix holeRun rest restIncl];
    [intros inMerged; exact inMerged |].
  destruct holeRun as [firstIndex laterIndices].
  unfold holeIndices in *. cbn [mergeFrom holeRuns flat_map] in *.
  unfold mergeRun, nonEmptyToList. cbn [fst snd app].
  intros [isFirst | inMerged]; [left; exact isFirst | right].
  apply in_app_or in inMerged as [inRun | inRest]; apply in_or_app.
  - left. exact (keepAfter_incl hprops laterIndices firstIndex holeIndex
                   inRun).
  - right. exact (restIncl inRest).
Qed.

(** A merged structure keeps every index of the structure that is not
    empty. *)
Lemma mergeFrom_keeps_nonEmpty (hprops : HoleProps Filling)
    (subStructure : IHExp Text) (holeIndex : HoleIndex) :
  In holeIndex (holeIndices subStructure) ->
  isEmptyHole hprops holeIndex = false ->
  In holeIndex (holeIndices (mergeFrom hprops subStructure)).
Proof.
  intros inStructure notEmpty.
  induction subStructure as [chunkText | prefix holeRun rest restKept];
    [exact inStructure |].
  destruct holeRun as [firstIndex laterIndices].
  unfold holeIndices in *. cbn [mergeFrom holeRuns flat_map] in *.
  unfold mergeRun, nonEmptyToList in *. cbn [fst snd app] in *.
  destruct inStructure as [isFirst | inStructure]; [left; exact isFirst |].
  right. apply in_app_or in inStructure as [inRun | inRest];
    apply in_or_app.
  - left. exact (keepAfter_keeps_nonEmpty hprops laterIndices firstIndex
                   holeIndex inRun notEmpty).
  - right. exact (restKept inRest).
Qed.

(** Merging keeps the prefixes, so it keeps them all not units. *)
Lemma noUnitPrefixes_mergeFrom (hprops : HoleProps Filling)
    (subStructure : IHExp Text) :
  noUnitPrefixes subStructure ->
  noUnitPrefixes (mergeFrom hprops subStructure).
Proof.
  induction subStructure as [chunkText | prefix holeRun rest restKept];
    cbn [mergeFrom noUnitPrefixes]; [trivial |].
  intros [prefixNotUnit restNoUnit].
  split; [exact prefixNotUnit | exact (restKept restNoUnit)].
Qed.

(** [normalize] keeps the runs maximal. It only merges runs, so without
    maximal runs to begin with it keeps a split: the unit prefix of
    [expSplitRuns] stays. *)
Theorem normalize_runsMaximal (expression : HExp Text Filling) :
  RunsMaximal (structure expression) ->
  RunsMaximal (structure (normalize expression)).
Proof.
  rewrite normalize_unfold. cbn [structure].
  destruct (structure expression) as [chunkText | prefix holeRun rest];
    cbn [mergeFrom RunsMaximal]; [trivial |].
  apply noUnitPrefixes_mergeFrom.
Qed.

(** [normalize] keeps the props consistent: it only removes empty
    holes. For the same reason, a hole filled and plugged stays so. *)
Theorem normalize_hPropsOk (expression : HExp Text Filling) :
  HPropsOk (props expression) -> HPropsOk (props (normalize expression)).
Proof.
  rewrite normalize_unfold. cbn [props].
  unfold HPropsOk, IsEmpty, IsFilled, IsPlugged.
  cbn [emptyHolesHP filledHolesHP pluggedHolesHP].
  intros propsOk holeIndex.
  rewrite NatSet.member_filter.
  destruct (propsOk holeIndex) as [emptyOk filledOk].
  split; [| exact filledOk].
  intros isEmpty. apply andb_prop in isEmpty as [_ isEmpty].
  exact (emptyOk isEmpty).
Qed.

(** [normalize] keeps the structure and the props agreeing, when the
    props are consistent. Each hypothesis is needed. Without consistent
    props, an empty hole that is also filled leaves the structure but
    stays defined ([normalize_needs_consistent_props]). Without agreement,
    a hole only in the structure stays there, undefined. A hole only in
    the props doesn't serve: when empty, [normalize] drops it. *)
Theorem normalize_propsAgree (expression : HExp Text Filling) :
  HPropsOk (props expression) ->
  PropsAgree (structure expression) (props expression) ->
  PropsAgree (structure (normalize expression))
    (props (normalize expression)).
Proof.
  intros propsOk propsAgree holeIndex.
  rewrite normalize_unfold. cbn [structure props].
  unfold IsDefined, isDefined in *.
  cbn [emptyHolesHP filledHolesHP pluggedHolesHP].
  rewrite NatSet.member_filter.
  split.
  - (* An index that still occurs passes the filter, and was defined. *)
    intros occurs.
    pose proof (proj2 (NatSet.member_fromList _ _) occurs) as stillOccurs.
    rewrite stillOccurs. cbn [andb].
    apply propsAgree.
    exact (mergeFrom_incl (props expression) (structure expression)
             holeIndex occurs).
  - intros isDefinedNow.
    destruct (NatSet.member holeIndex
                (NatSet.fromList
                   (holeIndices
                      (mergeFrom (props expression) (structure expression)))))
      eqn:stillOccurs.
    + (* An index that passes the filter occurs. *)
      exact (proj1 (NatSet.member_fromList _ _) stillOccurs).
    + (* Otherwise it is filled or plugged: defined before, so it occurred,
         and, not being empty, it was kept. *)
      cbn [andb orb] in isDefinedNow.
      assert (wasDefined : IsDefined holeIndex (props expression)).
      { unfold IsDefined, isDefined.
        apply orb_prop in isDefinedNow as [isFilled | isPlugged];
          [rewrite isFilled | rewrite isPlugged];
          rewrite ?orb_true_r; reflexivity. }
      apply mergeFrom_keeps_nonEmpty.
      * exact (proj2 (propsAgree holeIndex) wasDefined).
      * unfold isEmptyHole.
        destruct (NatSet.member holeIndex (emptyHolesHP (props expression)))
          eqn:wasEmpty; [| reflexivity].
        destruct (propsOk holeIndex) as [emptyOk _].
        destruct (emptyOk wasEmpty) as [notFilled notPlugged].
        unfold IsFilled, IsPlugged in *.
        apply orb_prop in isDefinedNow as [isFilled | isPlugged];
          contradiction.
Qed.

(** [normalize] keeps an expression well formed. *)
Theorem normalize_wellFormed (expression : HExp Text Filling) :
  WellFormed expression -> WellFormed (normalize expression).
Proof.
  intros [runsMaximal [propsOk propsAgree]].
  split; [exact (normalize_runsMaximal expression runsMaximal) |].
  split; [exact (normalize_hPropsOk expression propsOk) |].
  exact (normalize_propsAgree expression propsOk propsAgree).
Qed.

End NormalizeLaws.

(** ** The hypotheses are needed *)

Local Open Scope string_scope.
Local Open Scope N_scope.

(** Holes 1 and 2 in one run, as [empty 1 +> empty 2] has them, both
    empty, and hole 2 also filled with [x]: its structure and props
    agree, but its props are not consistent. *)
Definition expMergedAndFilled : StringExp :=
  MkHExp (structure (empty 1 +> empty 2 : StringExp))
    (MkHProps (emptyHolesHP (props (empty 1 +> empty 2 : StringExp)))
       (filledHolesHP (props (filled 2 "x" : StringExp))) NatMap.empty).

(** [normalize] merges hole 2, as an empty hole, into hole 1, and drops it
    from the structure; but hole 2 stays filled, so the structure and the
    props no longer agree. *)
Example normalize_needs_consistent_props :
  PropsAgree (structure expMergedAndFilled) (props expMergedAndFilled)
  /\ ~ HPropsOk (props expMergedAndFilled)
  /\ holeIndices (structure (normalize expMergedAndFilled)) = [1]
  /\ IsDefined 2 (props (normalize expMergedAndFilled))
  /\ ~ PropsAgree (structure (normalize expMergedAndFilled))
         (props (normalize expMergedAndFilled)).
Proof.
  split; [| split; [| split; [| split]]].
  - intros holeIndex. unfold IsDefined, isDefined.
    rewrite !orb_true_iff, <- NatSet.toAscList_member,
      <- !NatMap.keys_member.
    vm_compute. tauto.
  - intros consistent.
    apply (proj1 (proj1 (consistent 2) eq_refl)). reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - intros agree.
    pose proof (proj2 (agree 2) eq_refl) as inStructure.
    vm_compute in inStructure. destruct inStructure as [isOne | []].
    discriminate isOne.
Qed.
