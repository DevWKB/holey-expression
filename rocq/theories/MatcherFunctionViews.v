(** * The matcher function shows only the model's views

    Every pair of views that a result of the matcher function
    ([HoleyExp.MatcherFunction]) shows, from any first input and after
    any further pieces, is a pair that a state of the relational model
    ([HoleyExp.Matcher]) reachable on the schema shows. So every view of
    the matcher is in the model's views, and on a public schema it is a
    public expression, so well formed.

    The proof follows the matcher's clauses: each one either shows a
    view of [ViewPair] at the state it stands for, or passes on to a
    state that a step of [MatcherStep] reaches.

    How each builder of results ([failedResult], [doneResult],
    [literalFrom], [scanFrom]) behaves under further pieces is proved
    once, for any two results compared by their views and their outcomes
    ([ResultsRelate]). [EveryView] is one instance; other properties of
    the matcher are others.

    Type parameters: [Text] is the type of the text between holes,
    [Filling] the type of the fillings, and [Character] the type of the
    characters of the input. *)

From Stdlib Require Import NArith List Bool.
From HoleyExp Require NatMap NatSet.
From HoleyExp Require Import HExp Reachable Matcher PublicExpressions Folds
  MatcherFunction.
Import ListNotations.

(** ** Related results *)

Section RelatedResults.
Context {Text Filling Character : Type} `{CharacterEq Character}.

(** How the views of two results are compared. *)
Variable viewsRelate : HExp Text Filling * HExp Text Filling
                       -> HExp Text Filling * HExp Text Filling -> Prop.
(** How the outcomes of two results are compared. *)
Variable outcomesRelate : Outcome Character -> Outcome Character -> Prop.

(** After any further pieces, [viewsRelate] holds between the views of
    [resultFirst] and [resultSecond], and [outcomesRelate] between their
    outcomes. Like [SameResult], a plain [forall] over the further
    pieces, so proofs go by induction. Each property of two results that
    compares their views and their outcomes is an instance. *)
Definition ResultsRelate
    (resultFirst resultSecond : IncResult Text Filling Character) : Prop :=
  forall further : list (list Character),
    viewsRelate (resultViews (feedPieces resultFirst further))
      (resultViews (feedPieces resultSecond further))
    /\ outcomesRelate (resultOutcome (feedPieces resultFirst further))
         (resultOutcome (feedPieces resultSecond further)).

(** Failed results relate when their views and their outcomes do: more
    input changes neither. Each hypothesis is needed: with no further
    pieces, the conclusion is the hypotheses. *)
Lemma resultsRelate_failed
    (viewsFirst viewsSecond : HExp Text Filling * HExp Text Filling)
    (unreadFirst unreadSecond : list Character)
    (messageFirst messageSecond : FailureMessage Character) :
  viewsRelate viewsFirst viewsSecond ->
  outcomesRelate (Failed unreadFirst messageFirst)
    (Failed unreadSecond messageSecond) ->
  ResultsRelate (failedResult viewsFirst unreadFirst messageFirst)
    (failedResult viewsSecond unreadSecond messageSecond).
Proof.
  intros viewsRelated outcomesRelated further.
  rewrite !feedPieces_failed. split; assumption.
Qed.

(** Done results relate when the views of their matched schemas do, and
    done outcomes with the same leftover do: more input only adds to the
    leftover, the same on both sides. Each hypothesis is needed: with no
    further pieces, the conclusion is the hypotheses. *)
Lemma resultsRelate_done (expFirst expSecond : HExp Text Filling)
    (leftover : list Character) :
  viewsRelate (expFirst, expFirst) (expSecond, expSecond) ->
  (forall leftoverNow : list Character,
     outcomesRelate (Done leftoverNow) (Done leftoverNow)) ->
  ResultsRelate
    (doneResult (Text := Text) (Filling := Filling) expFirst leftover)
    (doneResult expSecond leftover).
Proof.
  intros viewsRelated doneRelated further. revert leftover.
  induction further as [| piece laterPieces laterRelated];
    intros leftover; [split; [exact viewsRelated | exact (doneRelated _)] |].
  exact (laterRelated (leftover ++ piece)).
Qed.

(** Two literals read from the same progress on the same input relate,
    when their views relate for every text read, their continuations
    relate on every input, and the outcomes a literal shows relate to
    themselves: partial, and its two failures. Each hypothesis is needed,
    since each case shows: a literal not yet read is partial, with the
    views of what it has read; an input that breaks it fails expecting
    the rest; the end of input inside it fails at the end; and an input
    that starts with it goes on with the continuation. *)
Lemma resultsRelate_literalFrom
    (view viewSecond : list Character
                       -> HExp Text Filling * HExp Text Filling)
    (onRest onRestSecond : list Character
                           -> IncResult Text Filling Character) :
  (forall seen : list Character, viewsRelate (view seen) (viewSecond seen))
  -> outcomesRelate Partial Partial
  -> (forall unread wanted : list Character,
        outcomesRelate (Failed unread (ExpectedLiteral wanted))
          (Failed unread (ExpectedLiteral wanted)))
  -> (forall wanted : list Character,
        outcomesRelate (Failed [] (EndBeforeLiteral wanted))
          (Failed [] (EndBeforeLiteral wanted)))
  -> (forall restInput : list Character,
        ResultsRelate (onRest restInput) (onRestSecond restInput))
  -> forall (progress : LiteralProgress Character)
            (inputText : list Character),
     ResultsRelate (literalFrom view onRest progress inputText)
       (literalFrom viewSecond onRestSecond progress inputText).
Proof.
  intros viewsRelated partialRelated expectedRelated endRelated
    restRelated progress inputText further.
  revert progress inputText.
  induction further as [| piece laterPieces laterRelated];
    intros progress inputText; unfold feedPieces; simpl;
    destruct (stripPrefix (literalWanted progress) inputText)
      as [restInput |].
  - exact (restRelated restInput []).
  - destruct (isPrefixOf inputText (literalWanted progress)); simpl;
      split; auto.
  - exact (restRelated restInput (piece :: laterPieces)).
  - destruct (isPrefixOf inputText (literalWanted progress)); simpl.
    + destruct piece as [| pieceHead pieceRest].
      * exact (resultsRelate_failed _ _ _ _ _ _ (viewsRelated _)
                 (endRelated _) laterPieces).
      * exact (laterRelated _ _).
    + exact (resultsRelate_failed _ _ _ _ _ _ (viewsRelated _)
               (expectedRelated _ _) laterPieces).
Qed.

(** Two scans on the same input, of the holes [holeFirst] and
    [holeSecond], from the folds [foldFirst] and [foldSecond] that agree
    until they end, having read the same text [textRead], relate, when
    their views relate for every reading, their continuations relate on
    every filling and text handed back, partial relates to partial, and
    a rejection of one hole relates to the same rejection of the other.
    The holes may differ: only the messages name them. Each hypothesis is
    needed, since each case shows: a fold that reads on is partial, with
    the views of its reading; a fold that rejects fails with its
    rejection; and a fold that ends goes on with the continuation. The
    counterexamples of [FoldsAgreeOnPieces] show that the folds must
    agree until they end. Equal folds do ([foldsAgreeUntilEnded_refl]). *)
Lemma resultsRelate_scanFrom (holeFirst holeSecond : HoleIndex)
    (viewsOf viewsOfSecond : list Character + Filling
                             -> HExp Text Filling * HExp Text Filling)
    (onFilling onFillingSecond : Filling -> list Character
                                 -> IncResult Text Filling Character) :
  (forall reading : list Character + Filling,
     viewsRelate (viewsOf reading) (viewsOfSecond reading))
  -> outcomesRelate Partial Partial
  -> (forall unread reason : list Character,
        outcomesRelate (Failed unread (HoleRejected holeFirst reason))
          (Failed unread (HoleRejected holeSecond reason)))
  -> (forall (filling : Filling) (handedBack : list Character),
        ResultsRelate (onFilling filling handedBack)
          (onFillingSecond filling handedBack))
  -> forall (foldFirst foldSecond : FillingFold Character Filling)
            (textRead inputText : list Character),
     FoldsAgreeUntilEnded foldFirst foldSecond ->
     ResultsRelate
       (scanFrom holeFirst viewsOf onFilling
          (MkHoleProgress foldFirst textRead) inputText)
       (scanFrom holeSecond viewsOfSecond onFillingSecond
          (MkHoleProgress foldSecond textRead) inputText).
Proof.
  intros viewsRelated partialRelated rejectedRelated fillingRelated
    foldFirst foldSecond textRead inputText foldsAgree further.
  revert foldFirst foldSecond textRead inputText foldsAgree.
  induction further as [| piece laterPieces laterRelated];
    intros foldFirst foldSecond textRead inputText foldsAgree;
    (* The agreement after the input, on any later pieces. *)
    pose proof (fun laterFoldPieces : list (list Character) =>
                  foldsAgree (inputText :: laterFoldPieces)) as agreeNow;
    cbn [FoldsAgreeOnPieces] in agreeNow;
    unfold feedPieces, holeFailure; simpl;
    destruct (fillingRejected (foldMore foldFirst inputText))
      as [reason |] eqn:firstRejected;
    [rewrite (agreeNow []); simpl; split; auto |
    | rewrite (agreeNow []); simpl;
      exact (resultsRelate_failed _ _ _ _ _ _ (viewsRelated _)
               (rejectedRelated _ _) laterPieces) |];
    destruct (fillingEnded (foldMore foldFirst inputText))
      as [[parsed handedBack] |] eqn:firstEnded;
    destruct (agreeNow []) as [agreeOutputs agreeRest];
    [ rewrite agreeOutputs, agreeRest
    | (* Both read on, with the same outputs. *)
      unfold foldOutputs in agreeOutputs;
      injection agreeOutputs as sameSoFar sameRejected sameEnded;
      rewrite sameRejected, sameEnded, firstRejected, firstEnded, sameSoFar
    | rewrite agreeOutputs, agreeRest
    | unfold foldOutputs in agreeOutputs;
      injection agreeOutputs as sameSoFar sameRejected sameEnded;
      rewrite sameRejected, sameEnded, firstRejected, firstEnded, sameSoFar ].
  - exact (fillingRelated parsed handedBack []).
  - simpl. split; auto.
  - exact (fillingRelated parsed handedBack (piece :: laterPieces)).
  - simpl. destruct piece as [| pieceHead pieceRest].
    + destruct (fillingSoFar (foldMore foldFirst inputText))
        as [reason | parsed]; simpl.
      * exact (resultsRelate_failed _ _ _ _ _ _ (viewsRelated _)
                 (rejectedRelated _ _) laterPieces).
      * exact (fillingRelated parsed [] ([] :: laterPieces)).
    + apply laterRelated. intros laterFoldPieces.
      exact (proj2 (agreeNow laterFoldPieces)).
Qed.

End RelatedResults.

(** ** Every view of a result *)

Section EveryView.
Context {Text Filling Character : Type}.

(** Every pair of views that [incResult] shows, after any further
    pieces, satisfies [holds]. Like [SameResult], a plain [forall] over
    the further pieces, so proofs go by induction. *)
Definition EveryView
    (holds : HExp Text Filling * HExp Text Filling -> Prop)
    (incResult : IncResult Text Filling Character) : Prop :=
  forall further : list (list Character),
    holds (resultViews (feedPieces incResult further)).

(** Every view satisfying [holds] is [incResult] related to itself, with
    [holds] on the first views and no check on the outcomes. *)
Lemma everyView_resultsRelate
    (holds : HExp Text Filling * HExp Text Filling -> Prop)
    (incResult : IncResult Text Filling Character) :
  EveryView holds incResult
  <-> ResultsRelate (fun views _ => holds views) (fun _ _ => True)
        incResult incResult.
Proof.
  split; intros viewsHold further;
    [split; [apply viewsHold | exact I] | apply (viewsHold further)].
Qed.

(** A failed result shows only its views. *)
Lemma everyView_failed
    (holds : HExp Text Filling * HExp Text Filling -> Prop)
    (views : HExp Text Filling * HExp Text Filling)
    (unread : list Character) (message : FailureMessage Character) :
  holds views -> EveryView holds (failedResult views unread message).
Proof.
  intros viewsHold. apply everyView_resultsRelate.
  apply resultsRelate_failed; [exact viewsHold | exact I].
Qed.

(** A done result shows only its matched schema, twice. *)
Lemma everyView_done
    (holds : HExp Text Filling * HExp Text Filling -> Prop)
    (expMatched : HExp Text Filling) (leftover : list Character) :
  holds (expMatched, expMatched) ->
  EveryView holds
    (doneResult (Text := Text) (Filling := Filling) expMatched leftover).
Proof.
  intros viewsHold. apply everyView_resultsRelate.
  apply resultsRelate_done; [exact viewsHold | intros; exact I].
Qed.

End EveryView.

(** ** The literal and the scan *)

Section Builders.
Context {Text Filling Character : Type} `{CharacterEq Character}.

(** Which views are allowed. *)
Context (holds : HExp Text Filling * HExp Text Filling -> Prop).

(** [literalFrom] shows only the views [view] gives, and those of the
    match after the literal. *)
Lemma everyView_literalFrom
    (view : list Character -> HExp Text Filling * HExp Text Filling)
    (onRest : list Character -> IncResult Text Filling Character) :
  (forall seen : list Character, holds (view seen)) ->
  (forall restInput : list Character, EveryView holds (onRest restInput))
  -> forall (progress : LiteralProgress Character)
            (inputText : list Character),
     EveryView holds (literalFrom view onRest progress inputText).
Proof.
  intros viewsHold restHold progress inputText.
  apply everyView_resultsRelate.
  apply resultsRelate_literalFrom; try (intros; exact I); [exact viewsHold |].
  intros restInput. apply everyView_resultsRelate, restHold.
Qed.

(** [scanFrom] shows only the views [viewsOf] gives, and those of the
    match after the hole. *)
Lemma everyView_scanFrom (hole : HoleIndex)
    (viewsOf : list Character + Filling
               -> HExp Text Filling * HExp Text Filling)
    (onFilling : Filling -> list Character
                 -> IncResult Text Filling Character) :
  (forall reading : list Character + Filling, holds (viewsOf reading)) ->
  (forall (filling : Filling) (handedBack : list Character),
     EveryView holds (onFilling filling handedBack))
  -> forall (progress : HoleProgress Character Filling)
            (inputText : list Character),
     EveryView holds (scanFrom hole viewsOf onFilling progress inputText).
Proof.
  intros viewsHold fillingHold [foldNow textRead] inputText.
  apply everyView_resultsRelate.
  apply resultsRelate_scanFrom; try (intros; exact I);
    [ exact viewsHold
    | intros filling handedBack; apply everyView_resultsRelate, fillingHold
    | apply foldsAgreeUntilEnded_refl ].
Qed.

End Builders.

(** ** The matcher *)

Section MatcherViews.
Context {Text Filling Character : Type} `{TextMonoid Text}
  `{CharacterEq Character} `{TextLike Text Character}
  `{HoleFilling Text Filling}.

(** [views] is a pair that some state reachable on [expSchema] shows:
    both are in the model's views. *)
Definition IsModelViewPair (expSchema : HExp Text Filling)
    (views : HExp Text Filling * HExp Text Filling) : Prop :=
  exists state : MatchState Text Filling,
    ReachableState expSchema state
    /\ ViewPair (structure expSchema) state views.

(** The schema matched. *)
Context (expSchema : HExp Text Filling).
(** The fold of each hole. *)
Context (holeFold : HoleIndex -> FillingFold Character Filling).

(** From a state reachable on [expSchema] at the node [schemaRest],
    [node] shows only model view pairs. By induction on [schemaRest],
    with an inner induction on the run's holes for the nested
    [holes]. *)
Lemma node_views (schemaRest : IHExp Text) :
  forall (matchedNodes : list (Text * NonEmpty HoleIndex))
         (prefixProps schemaProps : HoleProps Filling),
  ReachableState expSchema
    (MkMatchState matchedNodes prefixProps schemaProps (AtNode schemaRest))
  -> forall inputText : list Character,
     EveryView (IsModelViewPair expSchema)
       (node (structure expSchema) holeFold matchedNodes prefixProps
          schemaProps schemaRest inputText).
Proof.
  induction schemaRest as [chunkText | nodePrefix holeRun afterNode
                           afterViews];
    intros matchedNodes prefixProps schemaProps reached inputText;
    cbn [node]; unfold lit; apply everyView_literalFrom;
    try (intros seen; eexists; split; [exact reached | apply V_chunkView]);
    intros restInput.
  - (* A chunk: the schema is matched. *)
    apply everyView_done. eexists. split; [| apply V_done].
    eapply RS_step; [exact reached | apply S_nodeChunk].
  - (* A composition: its hole run comes next. *)
    match goal with
    | |- EveryView _ (?holesFrom [] _ _ _ _) =>
        enough (holesViews :
          forall (laterHoles doneHoles : list HoleIndex)
                 (runPrefixProps runSchemaProps : HoleProps Filling),
          ReachableState expSchema
            (MkMatchState matchedNodes runPrefixProps runSchemaProps
               (InRun nodePrefix holeRun doneHoles laterHoles afterNode))
          -> forall holesInput : list Character,
             EveryView (IsModelViewPair expSchema)
               (holesFrom doneHoles runPrefixProps runSchemaProps laterHoles
                  holesInput))
    end.
    { apply holesViews.
      eapply RS_step; [exact reached | apply S_nodeCompose]. }
    induction laterHoles as [| hole holesAfter laterViews];
      intros doneHoles runPrefixProps runSchemaProps inRun holesInput;
      cbv beta iota zeta.
    + (* No hole left: the rest of the schema comes next. *)
      apply afterViews.
      eapply RS_step; [exact inRun | apply S_holesDone].
    + (* The views before the hole is matched. *)
      assert (hereViews :
        IsModelViewPair expSchema
          (runView (structure expSchema) matchedNodes nodePrefix doneHoles
             runPrefixProps runSchemaProps))
        by (eexists; split; [exact inRun | apply V_runView]).
      unfold caseHole.
      destruct (NatSet.member hole (emptyHolesHP runSchemaProps))
        eqn:emptyThere.
      * (* An empty hole: ambiguous, or read by its fold. *)
        destruct (delimiter runSchemaProps holesAfter afterNode);
          [| apply everyView_failed, hereViews].
        apply everyView_scanFrom.
        -- intros reading. eexists. split; [exact inRun |].
           apply V_tentativeViews.
           unfold caseHole. rewrite emptyThere. reflexivity.
        -- intros filling handedBack. apply laterViews.
           eapply RS_step; [exact inRun |].
           apply S_holesNext with filling.
           unfold nextProps, caseHole. rewrite emptyThere. reflexivity.
      * destruct (NatMap.lookup hole (filledHolesHP runSchemaProps))
          as [filling |] eqn:filledThere.
        -- (* A filled hole: its filling is read as a literal. *)
           unfold lit.
           apply everyView_literalFrom; [intros _; exact hereViews |].
           intros afterFilling. apply laterViews.
           eapply RS_step; [exact inRun |].
           apply S_holesNext with filling.
           unfold nextProps, caseHole. rewrite emptyThere, filledThere.
           reflexivity.
        -- destruct (NatMap.lookup hole (pluggedHolesHP runSchemaProps))
             as [filling |] eqn:pluggedThere.
           ++ (* A plugged hole: its filling is read as a literal. *)
              unfold lit.
              apply everyView_literalFrom; [intros _; exact hereViews |].
              intros afterFilling. apply laterViews.
              eapply RS_step; [exact inRun |].
              apply S_holesNext with filling.
              unfold nextProps, caseHole.
              rewrite emptyThere, filledThere, pluggedThere. reflexivity.
           ++ (* An undefined hole: the match fails. *)
              apply everyView_failed, hereViews.
Qed.

(** Every pair of views the matcher shows, from any first input and
    after any further pieces, is a model view pair. *)
Theorem matchIncrementalWith_views (inputText : list Character) :
  EveryView (IsModelViewPair expSchema)
    (matchIncrementalWith expSchema holeFold inputText).
Proof.
  apply node_views. apply RS_start.
Qed.

(** On a public schema, every view the matcher shows is public, so it is
    well formed ([reachable_wellFormed]). *)
Corollary matchIncrementalWith_reachable (inputText : list Character) :
  Reachable Filling expSchema ->
  EveryView (fun views : HExp Text Filling * HExp Text Filling =>
               Reachable Filling (fst views)
               /\ Reachable Filling (snd views))
    (matchIncrementalWith expSchema holeFold inputText).
Proof.
  intros reachable further.
  destruct (matchIncrementalWith_views inputText further)
    as [state [reached pairOf]].
  split; apply (R_matcherView _ expSchema _ reachable);
    exists state, (resultViews
                     (feedPieces (matchIncrementalWith expSchema holeFold
                                    inputText) further));
    (split; [exact reached | split; [exact pairOf |]]);
    [left | right]; reflexivity.
Qed.

End MatcherViews.

(** ** The schema must be well formed

    Over [string] text and fillings that are lists of characters. *)

Module ViewExamples.
Import FoldExamples MatcherFunctionExamples Ascii String.
Local Open Scope string_scope.
Local Open Scope N_scope.

(** The schema view of a match on [expSchema], before any input. *)
Definition firstSchemaView (expSchema : HExp string (list ascii))
  : HExp string (list ascii) :=
  fst (resultViews (matchIncrementalWith expSchema dotFold [])).

(** [matcherView_wellFormed] needs a well-formed schema, and each of its
    invariants: before any input, the schema view of a schema that breaks
    one invariant breaks the same one. [expEmptyOnlyInProps]'s props name
    a hole its structure lacks, [expEmptyAndFilled]'s hole 1 has two
    kinds, and [expSplitRuns]'s runs are not maximal. By
    [reachable_wellFormed], this covers
    [matchIncrementalWith_reachable]'s [Reachable] too. *)
Example matcher_views_need_wellFormed_schema :
  ~ PropsAgree (structure (firstSchemaView expEmptyOnlyInProps))
      (props (firstSchemaView expEmptyOnlyInProps))
  /\ ~ HPropsOk (props (firstSchemaView (expEmptyAndFilled (textOf "x"))))
  /\ ~ RunsMaximal (structure (firstSchemaView expSplitRuns)).
Proof.
  split; [| split].
  - intros agree.
    pose proof (proj2 (agree 1) eq_refl) as inStructure.
    vm_compute in inStructure. exact inStructure.
  - intros consistent.
    apply (proj1 (proj1 (consistent 1) eq_refl)). reflexivity.
  - intros maximal. vm_compute in maximal.
    destruct maximal as [notUnit _]. discriminate notUnit.
Qed.

End ViewExamples.
