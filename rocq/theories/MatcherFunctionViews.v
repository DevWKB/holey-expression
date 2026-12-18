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

    Type parameters: [Text] is the type of the text between holes,
    [Filling] the type of the fillings, and [Character] the type of the
    characters of the input. *)

From Stdlib Require Import NArith List Bool.
From HoleyExp Require NatMap NatSet.
From HoleyExp Require Import HExp Matcher PublicExpressions Folds
  MatcherFunction.
Import ListNotations.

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

(** A result whose views satisfy [holds], and whose results after more
    input do so always, does so always. *)
Lemma everyView_intro
    (holds : HExp Text Filling * HExp Text Filling -> Prop)
    (incResult : IncResult Text Filling Character) :
  holds (resultViews incResult) ->
  (forall moreInput : list Character,
     EveryView holds (resultMore incResult moreInput)) ->
  EveryView holds incResult.
Proof.
  intros viewsHold moreHold [| firstPiece laterPieces].
  - exact viewsHold.
  - exact (moreHold firstPiece laterPieces).
Qed.

(** A failed result shows only its views. *)
Lemma everyView_failed
    (holds : HExp Text Filling * HExp Text Filling -> Prop)
    (views : HExp Text Filling * HExp Text Filling)
    (unread : list Character) (message : FailureMessage Character) :
  holds views -> EveryView holds (failedResult views unread message).
Proof.
  intros viewsHold further. rewrite feedPieces_failed. exact viewsHold.
Qed.

(** A done result shows only its matched schema, twice. *)
Lemma everyView_done
    (holds : HExp Text Filling * HExp Text Filling -> Prop)
    (expMatched : HExp Text Filling) (leftover : list Character) :
  holds (expMatched, expMatched) ->
  EveryView holds
    (doneResult (Text := Text) (Filling := Filling) expMatched leftover).
Proof.
  intros viewsHold further. revert leftover.
  induction further as [| piece laterPieces laterHold];
    intros leftover; [exact viewsHold |].
  exact (laterHold (leftover ++ piece)).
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
  intros viewsHold restHold progress inputText further.
  revert progress inputText.
  induction further as [| piece laterPieces laterHold];
    intros progress inputText; unfold feedPieces; simpl;
    destruct (stripPrefix (literalWanted progress) inputText)
      as [restInput |].
  - exact (restHold restInput []).
  - destruct (isPrefixOf inputText (literalWanted progress)); simpl;
      apply viewsHold.
  - exact (restHold restInput (piece :: laterPieces)).
  - destruct (isPrefixOf inputText (literalWanted progress)); simpl.
    + destruct piece as [| pieceHead pieceRest].
      * exact (everyView_failed holds _ _ _ (viewsHold _) laterPieces).
      * exact (laterHold _ _).
    + exact (everyView_failed holds _ _ _ (viewsHold _) laterPieces).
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
  intros viewsHold fillingHold progress inputText further.
  revert progress inputText.
  induction further as [| piece laterPieces laterHold];
    intros progress inputText; unfold feedPieces, holeFailure; simpl;
    destruct (fillingRejected (foldMore (holeFoldNow progress) inputText));
    [simpl; apply viewsHold |
    | simpl;
      exact (everyView_failed holds _ _ _ (viewsHold _) laterPieces) |];
    destruct (fillingEnded (foldMore (holeFoldNow progress) inputText))
      as [[parsed handedBack] |].
  - exact (fillingHold parsed handedBack []).
  - simpl. apply viewsHold.
  - exact (fillingHold parsed handedBack (piece :: laterPieces)).
  - simpl. destruct piece as [| pieceHead pieceRest].
    + destruct (fillingSoFar (foldMore (holeFoldNow progress) inputText))
        as [reason | parsed]; simpl.
      * exact (everyView_failed holds _ _ _ (viewsHold _) laterPieces).
      * exact (fillingHold parsed [] ([] :: laterPieces)).
    + exact (laterHold _ _).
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
