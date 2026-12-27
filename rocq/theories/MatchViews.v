(** * The kinds of a match's views

    Two claims about the views of every result of a match
    ([HoleyExp.MatcherFunction]), on any schema, with any folds, after
    any first input and any further pieces:
    - the schema view is the schema with holes filled: emptying again, in
      the schema view, the schema's empty holes that it has filled gives
      the schema's structure, and at every index the schema's kind;
    - the schema view agrees with the prefix view: every hole of the
      prefix view has the same kind in the schema view.

    Neither needs a well-formed schema. Kinds are compared as [holeKind]
    reads them, one kind per index, so a schema whose index has two kinds
    still has one kind there in each view. On a public schema, whose
    props give each index one kind, emptying again gives back the schema
    itself ([matchIncrementalWith_emptiedAgainIsSchema]).

    The proof follows the states of the relational model
    ([HoleyExp.Matcher]) with two invariants, then lifts them to the
    matcher function by [matchIncrementalWith_views]:
    - the schema props are the schema's with some holes filled where
      still empty ([fillEmptyHoles]);
    - every index the props reached define has its kind in the schema
      props, and that kind is not empty.

    Type parameters: [Text] is the type of the text between holes,
    [Filling] the type of the fillings, and [Character] the type of the
    characters of the input. *)

From Stdlib Require Import NArith List Bool.
From HoleyExp Require NatMap NatSet.
From HoleyExp Require Import HExp Reachable Matcher MatcherInvariants
  Normalize PublicExpressions Renaming HoleQueries Folds MatcherFunction
  MatcherFunctionViews MatcherRoundTrip.
Import ListNotations.

(** ** The kinds at the model's states *)

Section StateKinds.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}.

(** The schema props [schemaProps] are the props of [expSchema] with
    some holes filled where still empty. The first case is the start of a
    match, before any filling is read: [Filling] may have no value, and
    then there is no [fillingOf] to give [fillEmptyHoles]. *)
Definition SchemaPropsFilled (expSchema : HExp Text Filling)
    (schemaProps : HoleProps Filling) : Prop :=
  schemaProps = props expSchema
  \/ exists (fillingOf : HoleIndex -> Filling) (seenHoles : list HoleIndex),
       schemaProps = fillEmptyHoles fillingOf seenHoles (props expSchema).

(** Every index the props reached define has the kind it has in the
    schema props, and that kind is not empty. *)
Definition ReachedKindsAgree (prefixProps schemaProps : HoleProps Filling)
  : Prop :=
  forall holeIndex : HoleIndex,
    holeKind prefixProps holeIndex = NUndef holeIndex
    \/ (holeKind prefixProps holeIndex = holeKind schemaProps holeIndex
        /\ holeKind schemaProps holeIndex <> NEmpty holeIndex).

(** At a state of a match on [expSchema]: the schema props are
    [expSchema]'s with some holes filled where still empty, and the props
    reached agree with them. *)
Definition KindInvariant (expSchema : HExp Text Filling)
    (state : MatchState Text Filling) : Prop :=
  SchemaPropsFilled expSchema (stateSchemaProps state)
  /\ ReachedKindsAgree (statePrefixProps state) (stateSchemaProps state).

(** Filling a hole still empty in the schema props keeps them the
    schema's with holes filled: one more hole is filled. The hole must be
    empty: a schema whose hole 1 is filled with [g] keeps [g] in every
    [fillEmptyHoles], so refilling hole 1 with another filling leaves
    props that are not the schema's with holes filled. *)
Lemma schemaPropsFilled_emptyHole2Filled (expSchema : HExp Text Filling)
    (schemaProps : HoleProps Filling) (hole : HoleIndex) (filling : Filling) :
  SchemaPropsFilled expSchema schemaProps -> IsEmpty hole schemaProps ->
  SchemaPropsFilled expSchema (emptyHole2Filled schemaProps hole filling).
Proof.
  intros [schemaIs | [fillingOf [seenHoles schemaIs]]] isEmpty;
    subst schemaProps; right.
  - (* The first hole filled. *)
    exists (fun _ => filling), [hole].
    rewrite fillEmptyHoles_cons, isEmpty. reflexivity.
  - (* A hole still empty was not filled before. *)
    destruct (fillEmptyHoles_empty_unseen fillingOf (props expSchema)
                seenHoles hole (proj2 (holeKind_empty _ _) isEmpty))
      as [_ notSeen].
    eexists. eexists.
    exact (fillEmptyHoles_update fillingOf seenHoles hole filling
             (props expSchema) notSeen isEmpty).
Qed.

(** In schema props that are [expSchema]'s with holes filled, each index
    has its kind in [expSchema], or is empty there and filled here. *)
Lemma schemaPropsFilled_kinds (expSchema : HExp Text Filling)
    (schemaProps : HoleProps Filling) :
  SchemaPropsFilled expSchema schemaProps ->
  forall holeIndex : HoleIndex,
    holeKind schemaProps holeIndex = holeKind (props expSchema) holeIndex
    \/ (NatSet.member holeIndex (emptyHolesHP (props expSchema)) = true
        /\ exists filling : Filling,
             holeKind schemaProps holeIndex = NFilled holeIndex filling).
Proof.
  intros [schemaIs | [fillingOf [seenHoles schemaIs]]] holeIndex;
    subst schemaProps; [left; reflexivity |].
  rewrite fillEmptyHoles_kind.
  destruct (NatSet.member holeIndex (emptyHolesHP (props expSchema)))
    eqn:emptyInSchema; cbn [andb]; [| left; reflexivity].
  destruct (existsb (N.eqb holeIndex) seenHoles); [| left; reflexivity].
  right. split; [reflexivity |]. eexists. reflexivity.
Qed.

(** Filling a hole in both props keeps the props reached agreeing with
    the schema props: the hole is filled with the same filling in both.
    The hole need not be empty in the schema props, since the props
    reached never give an index the empty kind. *)
Lemma reachedKindsAgree_filledWith (hole : HoleIndex)
    (prefixProps schemaProps : HoleProps Filling) (filling : Filling) :
  ReachedKindsAgree prefixProps schemaProps ->
  ReachedKindsAgree (fst (filledWith hole prefixProps schemaProps filling))
    (snd (filledWith hole prefixProps schemaProps filling)).
Proof.
  intros agreeing holeIndex.
  cbn [filledWith fst snd].
  rewrite holeKind_reachedFilled, holeKind_emptyHole2Filled.
  destruct (N.eqb_spec holeIndex hole) as [atHole | _];
    [subst holeIndex | apply agreeing].
  right. split; [| discriminate].
  destruct (holeKind prefixProps hole) as [emptyIndex | | |] eqn:kindIs;
    try reflexivity.
  (* The props reached don't give the hole the empty kind. *)
  exfalso.
  pose proof (holeIndexOf_holeKind prefixProps hole) as indexIs.
  rewrite kindIs in indexIs. cbn [holeIndexOf] in indexIs.
  subst emptyIndex.
  destruct (agreeing hole) as [undefined | [sameKind notEmpty]];
    rewrite kindIs in *; [discriminate | exact (notEmpty (eq_sym sameKind))].
Qed.

(** Every step keeps the kind invariant. *)
Lemma kindInvariant_step (expSchema : HExp Text Filling)
    (state next : MatchState Text Filling) :
  KindInvariant expSchema state -> MatcherStep state next ->
  KindInvariant expSchema next.
Proof.
  intros [schemaFilled agreeing] step.
  destruct step as [| | | matchedNodes prefixProps schemaProps nodePrefix
                         holeRun doneHoles hole laterHoles rest chosen
                         nextPrefixProps nextSchemaProps nextIs];
    try (split; assumption).
  cbn [statePrefixProps stateSchemaProps] in *.
  destruct (nextProps_cases _ _ _ _ _ _ nextIs)
    as [[isEmpty pairIs]
       | [[filling [notEmpty [filledThere [schemaIs prefixIs]]]]
         | [filling [notEmpty [notFilled [pluggedThere
                                           [schemaIs prefixIs]]]]]]].
  - (* An empty hole: filled with the same filling in both props. *)
    injection pairIs as prefixIs schemaIs. subst.
    split; [apply schemaPropsFilled_emptyHole2Filled; assumption |].
    exact (reachedKindsAgree_filledWith _ _ _ _ agreeing).
  - (* A filled hole: the props reached gain its kind. *)
    subst nextSchemaProps nextPrefixProps.
    split; [exact schemaFilled |].
    assert (kindIs : holeKind schemaProps hole = NFilled hole filling)
      by (unfold holeKind, caseHole; rewrite notEmpty, filledThere;
          reflexivity).
    intros holeIndex.
    change (holeKind (reachedFilled hole prefixProps filling) holeIndex
            = NUndef holeIndex
            \/ (holeKind (reachedFilled hole prefixProps filling) holeIndex
                = holeKind schemaProps holeIndex
                /\ holeKind schemaProps holeIndex <> NEmpty holeIndex)).
    rewrite holeKind_reachedFilled.
    destruct (N.eqb_spec holeIndex hole) as [atHole | _];
      [subst holeIndex | apply agreeing].
    destruct (agreeing hole) as [undefined | [sameKind _]];
      [rewrite undefined | rewrite sameKind];
      rewrite kindIs; right; split; [reflexivity | discriminate
                                    | reflexivity | discriminate].
  - (* A plugged hole: the props reached gain its kind. *)
    subst nextSchemaProps nextPrefixProps.
    split; [exact schemaFilled |].
    assert (kindIs : holeKind schemaProps hole = NPlugged hole filling)
      by (unfold holeKind, caseHole;
          rewrite notEmpty, notFilled, pluggedThere; reflexivity).
    intros holeIndex.
    change (holeKind (reachedPlugged hole prefixProps filling) holeIndex
            = NUndef holeIndex
            \/ (holeKind (reachedPlugged hole prefixProps filling) holeIndex
                = holeKind schemaProps holeIndex
                /\ holeKind schemaProps holeIndex <> NEmpty holeIndex)).
    rewrite holeKind_reachedPlugged.
    destruct (N.eqb_spec holeIndex hole) as [atHole | _];
      [subst holeIndex | apply agreeing].
    destruct (agreeing hole) as [undefined | [sameKind _]];
      [rewrite undefined | rewrite sameKind];
      rewrite kindIs; right; split; [reflexivity | discriminate
                                    | reflexivity | discriminate].
Qed.

(** Every state a match on [expSchema] reaches keeps the kind invariant,
    whatever the schema. *)
Lemma kindInvariant_reachable (expSchema : HExp Text Filling)
    (state : MatchState Text Filling) :
  ReachableState expSchema state -> KindInvariant expSchema state.
Proof.
  intros reached.
  induction reached as [| state next _ invariant step];
    [| exact (kindInvariant_step _ _ _ invariant step)].
  split.
  - (* No hole is filled yet. *)
    left. reflexivity.
  - (* The props reached define nothing. *)
    intros holeIndex. left.
    unfold holeKind, caseHole, emptyHoleProps.
    cbn [statePrefixProps emptyHolesHP filledHolesHP pluggedHolesHP].
    rewrite NatSet.member_empty, !NatMap.lookup_empty. reflexivity.
Qed.

(** ** Emptying the filled holes again *)

(** The kinds after the filled hole [hole] is emptied again: it is
    empty, and the rest is kept. *)
Lemma holeKind_filledHole2Empty (hole holeIndex : HoleIndex)
    (hprops : HoleProps Filling) :
  holeKind (filledHole2Empty hprops hole) holeIndex
  = if N.eqb holeIndex hole then NEmpty hole
    else holeKind hprops holeIndex.
Proof.
  unfold holeKind, caseHole, filledHole2Empty.
  cbn [emptyHolesHP filledHolesHP pluggedHolesHP].
  rewrite NatSet.member_insert, NatMap.lookup_delete.
  destruct (N.eqb_spec holeIndex hole) as [atHole | _];
    [subst holeIndex |]; reflexivity.
Qed.

(** A hole whose kind is filled is in the filled map. *)
Lemma holeKind_filled_member (hprops : HoleProps Filling)
    (holeIndex : HoleIndex) (filling : Filling) :
  holeKind hprops holeIndex = NFilled holeIndex filling ->
  NatMap.member holeIndex (filledHolesHP hprops) = true.
Proof.
  unfold holeKind, caseHole. rewrite NatMap.member_lookup.
  destruct (NatSet.member holeIndex (emptyHolesHP hprops)); [discriminate |].
  destruct (NatMap.lookup holeIndex (filledHolesHP hprops)); [reflexivity |].
  destruct (NatMap.lookup holeIndex (pluggedHolesHP hprops)); discriminate.
Qed.

(** [expression] with each of [holes] emptied again, in turn, by
    [update]; [None] if one of them is plugged or undefined. The tests'
    fold of [emptyAgain] with [foldM]. *)
Fixpoint emptyHolesAgain (expression : HExp Text Filling)
    (holes : list HoleIndex) : option (HExp Text Filling) :=
  match holes with
  | [] => Some expression
  | hole :: laterHoles =>
      match update expression hole None with
      | Some expHoleEmptied => emptyHolesAgain expHoleEmptied laterHoles
      | None => None
      end
  end.

(** Emptying again a hole that is empty or filled gives the expression
    with that hole empty, and every other index kept. The hole must be
    one of the two: [update] gives [None] at a plugged or undefined
    hole. *)
Lemma update_emptyAgain (expression : HExp Text Filling) (hole : HoleIndex) :
  holeKind (props expression) hole = NEmpty hole
  \/ (exists filling : Filling,
        holeKind (props expression) hole = NFilled hole filling) ->
  exists expHoleEmptied : HExp Text Filling,
    update expression hole None = Some expHoleEmptied
    /\ structure expHoleEmptied = structure expression
    /\ forall holeIndex : HoleIndex,
         holeKind (props expHoleEmptied) holeIndex
         = if N.eqb holeIndex hole then NEmpty hole
           else holeKind (props expression) holeIndex.
Proof.
  intros kindAtHole. unfold update. cbv beta zeta iota.
  rewrite caseHole_kind.
  destruct kindAtHole as [emptyKind | [filling filledKind]];
    [rewrite emptyKind | rewrite filledKind].
  - (* An empty hole stays as it is. *)
    exists expression. split; [reflexivity | split; [reflexivity |]].
    intros holeIndex.
    destruct (N.eqb_spec holeIndex hole) as [atHole | _];
      [subst holeIndex; exact emptyKind | reflexivity].
  - (* A filled hole is emptied. *)
    eexists. split; [reflexivity | split; [reflexivity |]].
    intros holeIndex. cbn [props]. apply holeKind_filledHole2Empty.
Qed.

(** Emptying again holes that are each empty or filled gives the
    expression with each of them empty, and every other index kept. The
    holes must be so, as for [update_emptyAgain]. *)
Lemma emptyHolesAgain_kinds (holes : list HoleIndex) :
  forall expression : HExp Text Filling,
  (forall hole : HoleIndex, In hole holes ->
     holeKind (props expression) hole = NEmpty hole
     \/ exists filling : Filling,
          holeKind (props expression) hole = NFilled hole filling) ->
  exists expEmptied : HExp Text Filling,
    emptyHolesAgain expression holes = Some expEmptied
    /\ structure expEmptied = structure expression
    /\ forall holeIndex : HoleIndex,
         (In holeIndex holes ->
            holeKind (props expEmptied) holeIndex = NEmpty holeIndex)
         /\ (~ In holeIndex holes ->
               holeKind (props expEmptied) holeIndex
               = holeKind (props expression) holeIndex).
Proof.
  induction holes as [| hole laterHoles laterEmptied];
    intros expression kinds.
  - exists expression. split; [reflexivity | split; [reflexivity |]].
    intros holeIndex. split; [intros [] | reflexivity].
  - destruct (update_emptyAgain expression hole
                (kinds hole (or_introl eq_refl)))
      as [expHoleEmptied [updateIs [sameStructure kindsAfter]]].
    destruct (laterEmptied expHoleEmptied)
      as [expEmptied [emptiedIs [laterStructure laterKinds]]].
    { (* The later holes are still empty or filled. *)
      intros laterHole inLater. rewrite kindsAfter.
      destruct (N.eqb_spec laterHole hole) as [atHole | _];
        [left; subst laterHole; reflexivity |].
      apply kinds. right. exact inLater. }
    exists expEmptied. cbn [emptyHolesAgain]. rewrite updateIs.
    split; [exact emptiedIs | split; [congruence |]].
    intros holeIndex.
    destruct (laterKinds holeIndex) as [whenLater whenNotLater].
    split.
    + intros [isHole | inLater]; [| exact (whenLater inLater)].
      subst holeIndex.
      destruct (in_dec N.eq_dec hole laterHoles) as [inLater | notLater];
        [exact (whenLater inLater) |].
      rewrite (whenNotLater notLater), kindsAfter, N.eqb_refl.
      reflexivity.
    + intros notListed.
      rewrite whenNotLater
        by (intros inLater; apply notListed; right; exact inLater).
      rewrite kindsAfter.
      destruct (N.eqb_spec holeIndex hole) as [atHole | _];
        [| reflexivity].
      exfalso. apply notListed. left. symmetry. exact atHole.
Qed.

(** The empty holes of [expSchema] that [expSchemaView] has filled, in
    ascending order: the holes a match filled. The tests'
    [filledByMatch]. *)
Definition filledByMatch (expSchema expSchemaView : HExp Text Filling)
  : list HoleIndex :=
  filter (fun holeIndex =>
            NatMap.member holeIndex (filledHolesHP (props expSchemaView)))
    (emptyHoles expSchema).

(** The schema view [expSchemaView] is the schema [expSchema] with holes
    filled: emptying again, in [expSchemaView], the holes a match filled
    gives [expSchema]'s structure, and at every index [expSchema]'s
    kind. *)
Definition SchemaViewFilled (expSchema expSchemaView : HExp Text Filling)
  : Prop :=
  exists expEmptied : HExp Text Filling,
    emptyHolesAgain expSchemaView (filledByMatch expSchema expSchemaView)
    = Some expEmptied
    /\ structure expEmptied = structure expSchema
    /\ forall holeIndex : HoleIndex,
         holeKind (props expEmptied) holeIndex
         = holeKind (props expSchema) holeIndex.

(** A schema view over [expSchema]'s structure, whose props are
    [expSchema]'s with holes filled, is the schema with holes filled. *)
Lemma schemaViewFilled_of (expSchema : HExp Text Filling)
    (schemaProps : HoleProps Filling) :
  SchemaPropsFilled expSchema schemaProps ->
  SchemaViewFilled expSchema (MkHExp (structure expSchema) schemaProps).
Proof.
  intros schemaFilled.
  pose proof (schemaPropsFilled_kinds _ _ schemaFilled) as kindsAre.
  (* A hole a match filled is empty in the schema. *)
  assert (listedEmpty :
    forall hole : HoleIndex,
      In hole (filledByMatch expSchema
                 (MkHExp (structure expSchema) schemaProps)) ->
      NatSet.member hole (emptyHolesHP (props expSchema)) = true).
  { intros hole listed. unfold filledByMatch, emptyHoles in listed.
    apply filter_In in listed as [inEmpty _].
    apply NatSet.toAscList_member, inEmpty. }
  destruct (emptyHolesAgain_kinds
              (filledByMatch expSchema
                 (MkHExp (structure expSchema) schemaProps))
              (MkHExp (structure expSchema) schemaProps))
    as [expEmptied [emptiedIs [sameStructure kindsAfter]]].
  { (* Each hole a match filled is empty or filled in the view. *)
    intros hole listed. cbn [props].
    destruct (kindsAre hole) as [sameKind | [_ filledKind]];
      [left | right; exact filledKind].
    rewrite sameKind. apply holeKind_empty, listedEmpty, listed. }
  exists expEmptied. split; [exact emptiedIs | split; [exact sameStructure |]].
  intros holeIndex. destruct (kindsAfter holeIndex) as [whenListed whenNot].
  destruct (in_dec N.eq_dec holeIndex
              (filledByMatch expSchema
                 (MkHExp (structure expSchema) schemaProps)))
    as [listed | notListed].
  - (* Emptied again: empty, as in the schema. *)
    rewrite (whenListed listed). symmetry.
    apply holeKind_empty, listedEmpty, listed.
  - (* Not filled by the match: the kind it has in the schema. *)
    rewrite (whenNot notListed). cbn [props].
    destruct (kindsAre holeIndex)
      as [sameKind | [emptyInSchema [filling filledKind]]];
      [exact sameKind |].
    exfalso. apply notListed. unfold filledByMatch, emptyHoles.
    apply filter_In. split; [apply NatSet.toAscList_member, emptyInSchema |].
    exact (holeKind_filled_member _ _ _ filledKind).
Qed.

(** Consistent props are fixed by their kinds: two that give every index
    the same kind are equal. Both must be consistent: props with hole 1
    empty and also filled, and props with hole 1 only empty, give it the
    same kind and differ. *)
Lemma hPropsOk_kinds_equal (first second : HoleProps Filling) :
  HPropsOk first -> HPropsOk second ->
  (forall holeIndex : HoleIndex,
     holeKind first holeIndex = holeKind second holeIndex) ->
  first = second.
Proof.
  intros firstOk secondOk sameKinds.
  destruct first as [firstEmpty firstFilled firstPlugged],
    second as [secondEmpty secondFilled secondPlugged].
  (* At each index, the empty sets and the two maps agree. *)
  assert (sameAt :
    forall holeIndex : HoleIndex,
      NatSet.member holeIndex firstEmpty = NatSet.member holeIndex secondEmpty
      /\ NatMap.lookup holeIndex firstFilled
         = NatMap.lookup holeIndex secondFilled
      /\ NatMap.lookup holeIndex firstPlugged
         = NatMap.lookup holeIndex secondPlugged).
  { intros holeIndex.
    specialize (sameKinds holeIndex).
    destruct (firstOk holeIndex) as [firstEmptyOnly firstFilledOnly].
    destruct (secondOk holeIndex) as [secondEmptyOnly secondFilledOnly].
    unfold IsEmpty, IsFilled, IsPlugged, holeKind, caseHole in *.
    cbn [emptyHolesHP filledHolesHP pluggedHolesHP] in *.
    rewrite !NatMap.member_lookup in *.
    destruct (NatSet.member holeIndex firstEmpty),
      (NatSet.member holeIndex secondEmpty),
      (NatMap.lookup holeIndex firstFilled),
      (NatMap.lookup holeIndex secondFilled),
      (NatMap.lookup holeIndex firstPlugged),
      (NatMap.lookup holeIndex secondPlugged);
      try discriminate;
      try (injection sameKinds as sameFilling; subst);
      firstorder congruence. }
  f_equal;
    [apply NatSet.extensionality | apply NatMap.extensionality
    | apply NatMap.extensionality];
    intros holeIndex; apply sameAt.
Qed.

(** Emptying again holes of a public expression gives a public
    expression: each step is an [update]. *)
Lemma emptyHolesAgain_reachable (holes : list HoleIndex) :
  forall expression expEmptied : HExp Text Filling,
  Reachable Filling expression ->
  emptyHolesAgain expression holes = Some expEmptied ->
  Reachable Filling expEmptied.
Proof.
  induction holes as [| hole laterHoles laterReachable];
    intros expression expEmptied reachable emptiedIs; cbn [emptyHolesAgain]
    in emptiedIs.
  - injection emptiedIs as expressionIs. subst expEmptied. exact reachable.
  - destruct (update expression hole None) as [expHoleEmptied |]
      eqn:updateIs; [| discriminate emptiedIs].
    apply (laterReachable expHoleEmptied); [| exact emptiedIs].
    exact (R_update _ _ _ _ _ reachable updateIs).
Qed.

(** ** The views agree *)

(** Every hole of the prefix view has the same kind in the schema
    view. *)
Definition ViewsAgree (views : HExp Text Filling * HExp Text Filling)
  : Prop :=
  forall holeIndex : HoleIndex,
    In holeIndex (allHoles (snd views)) ->
    holeKind (props (fst views)) holeIndex
    = holeKind (props (snd views)) holeIndex.

(** Views agree when the prefix view's props give each index no kind, or
    the kind the schema view's props give it. *)
Lemma viewsAgree_of (schemaStructure prefixStructure : IHExp Text)
    (schemaProps prefixProps : HoleProps Filling) :
  (forall holeIndex : HoleIndex,
     holeKind prefixProps holeIndex = NUndef holeIndex
     \/ holeKind prefixProps holeIndex = holeKind schemaProps holeIndex) ->
  ViewsAgree (MkHExp schemaStructure schemaProps,
              MkHExp prefixStructure prefixProps).
Proof.
  intros kindsAgree holeIndex listed. cbn [fst snd props] in *.
  apply allHoles_isDefined, holeKind_defined in listed.
  cbn [props] in listed.
  destruct (kindsAgree holeIndex) as [undefined | sameKind];
    [contradiction | symmetry; exact sameKind].
Qed.

(** Both claims hold of every view pair at a state a match reaches, on
    any schema. *)
Lemma viewPair_kinds (expSchema : HExp Text Filling)
    (state : MatchState Text Filling)
    (views : HExp Text Filling * HExp Text Filling) :
  ReachableState expSchema state ->
  ViewPair (structure expSchema) state views ->
  SchemaViewFilled expSchema (fst views) /\ ViewsAgree views.
Proof.
  intros reached pairOf.
  destruct (kindInvariant_reachable _ _ reached)
    as [schemaFilled agreeing].
  (* The props reached give each index no kind, or the schema props'. *)
  assert (agreeWhereDefined :
    forall holeIndex : HoleIndex,
      holeKind (statePrefixProps state) holeIndex = NUndef holeIndex
      \/ holeKind (statePrefixProps state) holeIndex
         = holeKind (stateSchemaProps state) holeIndex)
    by (intros holeIndex;
        destruct (agreeing holeIndex) as [undefined | [sameKind _]];
        [left | right]; assumption).
  destruct pairOf as
    [matchedNodes prefixProps schemaProps rest seen
    | matchedNodes prefixProps schemaProps nodePrefix holeRun doneHoles
      hole laterHoles rest
    | matchedNodes prefixProps schemaProps nodePrefix holeRun doneHoles
      hole laterHoles rest reading emptyThere
    | matchedNodes prefixProps schemaProps];
    cbn [statePrefixProps stateSchemaProps] in *.
  - (* At a node. *)
    unfold chunkView.
    split; [apply schemaViewFilled_of, schemaFilled
           | apply viewsAgree_of, agreeWhereDefined].
  - (* At a hole of a run, before it is matched. *)
    unfold runView. cbv beta zeta.
    split; [apply schemaViewFilled_of, schemaFilled
           | apply viewsAgree_of, agreeWhereDefined].
  - (* At an empty hole while its fold reads. *)
    pose proof (caseHole_emptyBranch _ _ emptyThere) as isEmpty.
    unfold tentativeViews, runView.
    destruct reading as [filling |]; cbv beta zeta iota; split.
    + (* A filling read so far: filled with it in both views. *)
      apply schemaViewFilled_of. cbn [filledWith snd].
      exact (schemaPropsFilled_emptyHole2Filled _ _ _ _ schemaFilled
               isEmpty).
    + apply viewsAgree_of. intros holeIndex.
      destruct (reachedKindsAgree_filledWith hole prefixProps schemaProps
                  filling agreeing holeIndex)
        as [undefined | [sameKind _]]; [left | right]; assumption.
    + (* No filling yet: empty in both views. *)
      apply schemaViewFilled_of. cbn [stillEmpty snd]. exact schemaFilled.
    + apply viewsAgree_of. intros holeIndex.
      cbn [snd]. rewrite holeKind_stillEmpty.
      destruct (N.eqb_spec holeIndex hole) as [atHole | _];
        [| apply agreeWhereDefined].
      subst holeIndex. right. symmetry. apply holeKind_empty, isEmpty.
  - (* Past the schema: one expression is both views. *)
    split; [apply schemaViewFilled_of, schemaFilled |].
    intros holeIndex _. reflexivity.
Qed.

End StateKinds.

(** ** The views of a match *)

Section MatchViews.
Context {Text Filling Character : Type} `{TextMonoid Text}
  `{CharacterEq Character} `{TextLike Text Character}
  `{HoleFilling Text Filling}.

(** The schema matched, any schema. *)
Context (expSchema : HExp Text Filling).
(** The fold of each hole, any fold. *)
Context (holeFold : HoleIndex -> FillingFold Character Filling).

(** The schema view is the schema with holes filled: after any first
    input and any further pieces, emptying again, in the schema view, the
    schema's empty holes that it has filled gives the schema's structure,
    and at every index the schema's kind. *)
Theorem matchIncrementalWith_schemaViewFilled (inputText : list Character) :
  EveryView (fun views => SchemaViewFilled expSchema (fst views))
    (matchIncrementalWith expSchema holeFold inputText).
Proof.
  intros further.
  destruct (matchIncrementalWith_views expSchema holeFold inputText further)
    as [state [reached pairOf]].
  exact (proj1 (viewPair_kinds _ _ _ reached pairOf)).
Qed.

(** The schema view agrees with the prefix view: after any first input
    and any further pieces, every hole of the prefix view has the same
    kind in the schema view. *)
Theorem matchIncrementalWith_viewsAgree (inputText : list Character) :
  EveryView ViewsAgree (matchIncrementalWith expSchema holeFold inputText).
Proof.
  intros further.
  destruct (matchIncrementalWith_views expSchema holeFold inputText further)
    as [state [reached pairOf]].
  exact (proj2 (viewPair_kinds _ _ _ reached pairOf)).
Qed.

(** On a public schema, part 1 gives back the schema itself: after any
    first input and any further pieces, emptying again, in the schema
    view, the schema's empty holes that it has filled gives [expSchema].
    The schema must be public: if its hole 1 is empty and also filled
    with [h], the match overwrites [h], and emptying again leaves hole 1
    with no filling. *)
Corollary matchIncrementalWith_emptiedAgainIsSchema
    (inputText : list Character) :
  Reachable Filling expSchema ->
  EveryView (fun views =>
               emptyHolesAgain (fst views)
                 (filledByMatch expSchema (fst views))
               = Some expSchema)
    (matchIncrementalWith expSchema holeFold inputText).
Proof.
  intros reachable further.
  destruct (matchIncrementalWith_schemaViewFilled inputText further)
    as [expEmptied [emptiedIs [sameStructure sameKinds]]].
  destruct (matchIncrementalWith_reachable expSchema holeFold inputText
              reachable further)
    as [viewReachable _].
  rewrite emptiedIs. f_equal.
  (* Both expressions are public, so their props are consistent. *)
  destruct (reachable_wellFormed _ _
              (emptyHolesAgain_reachable _ _ _ viewReachable emptiedIs))
    as [_ [emptiedOk _]].
  destruct (reachable_wellFormed _ _ reachable) as [_ [schemaOk _]].
  pose proof (hPropsOk_kinds_equal _ _ emptiedOk schemaOk sameKinds)
    as sameProps.
  destruct expEmptied as [emptiedStructure emptiedProps].
  cbn [structure props] in sameStructure, sameProps.
  subst emptiedStructure emptiedProps.
  destruct expSchema; reflexivity.
Qed.

End MatchViews.
