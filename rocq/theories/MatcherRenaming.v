(** * Matching commutes with renaming

    Rename the hole indices of a schema, one to one on its indices, and
    read each renamed hole with a fold that agrees with the original's
    until they end ([FoldsAgreeUntilEnded]). Then the matcher function
    ([HoleyExp.MatcherFunction]) on the renamed schema, from any first
    input and after any further pieces, shows the views of the match on
    the original, renamed, and the original's outcome, with the hole its
    message names renamed.

    The proof walks the matcher's clauses on both schemas at once, as
    [HoleyExp.MatcherFunctionViews] walks them for the views. The two
    results are related by an instance of [ResultsRelate], whose builders
    cover the literals, the scans, the failures and the end of the match.
    The steps that read or write an index are those that
    [HoleyExp.Renaming] proves keep a renaming.

    Type parameters: [Text] is the type of the text between holes,
    [Filling] the type of the fillings, and [Character] the type of the
    characters of the input. *)

From Stdlib Require Import NArith List.
From HoleyExp Require Import HExp Reachable Matcher MatcherInvariants Folds
  MatcherFunction MatcherFunctionViews Renaming.
Import ListNotations.

(** ** Renamed outcomes and results *)

Section RenamedResults.
Context {Text Filling Character : Type} `{TextMonoid Text}.

(** A failure message with the hole it names renamed by [renameIndex];
    a message that names no hole is kept. The tests' [renameMessage]
    does the same to a rendered message. *)
Definition renameMessage (renameIndex : HoleIndex -> HoleIndex)
    (message : FailureMessage Character) : FailureMessage Character :=
  match message with
  | UndefinedHole hole => UndefinedHole (renameIndex hole)
  | AmbiguousHole hole => AmbiguousHole (renameIndex hole)
  | HoleRejected hole reason => HoleRejected (renameIndex hole) reason
  | ExpectedLiteral _ | EndBeforeLiteral _ => message
  end.

(** An outcome with its failure message renamed by [renameIndex];
    partial and done are kept. *)
Definition renameOutcome (renameIndex : HoleIndex -> HoleIndex)
    (outcome : Outcome Character) : Outcome Character :=
  match outcome with
  | Failed unread message => Failed unread (renameMessage renameIndex message)
  | Partial | Done _ => outcome
  end.

(** [outcomeRenamed] is [outcomeOriginal], renamed by [renameIndex]. *)
Definition IsRenamedOutcome (renameIndex : HoleIndex -> HoleIndex)
    (outcomeOriginal outcomeRenamed : Outcome Character) : Prop :=
  outcomeRenamed = renameOutcome renameIndex outcomeOriginal.

(** After any further pieces, the views of the second result are a
    renaming by [renameIndex] of those of the first, and its outcome is
    the first's, renamed. The first result is the original's. *)
Definition RenamedResult (renameIndex : HoleIndex -> HoleIndex)
  : IncResult Text Filling Character -> IncResult Text Filling Character
    -> Prop :=
  ResultsRelate (RenamedViews renameIndex) (IsRenamedOutcome renameIndex).

End RenamedResults.

(** ** The walk *)

Section RenamedWalk.
Context {Text Filling Character : Type} `{TextMonoid Text}
  `{CharacterEq Character} `{TextLike Text Character}
  `{HoleFilling Text Filling}.

(** The structure of the original schema, which every view closes
    over. *)
Variable schema : IHExp Text.
(** The map of indices. *)
Variable renameIndex : HoleIndex -> HoleIndex.
(** The map is one to one on the schema's indices. *)
Hypothesis injective : InjectiveOn renameIndex (holeIndices schema).
(** The fold of each hole of the original schema. *)
Variable holeFold : HoleIndex -> FillingFold Character Filling.
(** The fold of each hole of the renamed schema. *)
Variable holeFoldRenamed : HoleIndex -> FillingFold Character Filling.
(** Each renamed hole is read by a fold that agrees with the original
    hole's until they end. *)
Hypothesis foldsCorrespond :
  forall holeIndex : HoleIndex,
    In holeIndex (holeIndices schema) ->
    FoldsAgreeUntilEnded (holeFold holeIndex)
      (holeFoldRenamed (renameIndex holeIndex)).

(** From the matched nodes [matchedNodes] and the rest [schemaRest],
    whose indices are the schema's, with the props reached and the
    schema props related on the schema's indices, [node] on the original
    schema and on the renamed one give results related by
    [RenamedResult]. The renamed side runs on the renamed structure,
    nodes and rest. By induction on [schemaRest], with an inner induction
    on the run's holes for the nested [holes].

    Each hypothesis is needed. Without injectivity, the counterexample of
    [matchIncrementalWith_renamed]'s examples applies, and without the folds
    that correspond, those of [FoldsAgreeOnPieces]. An index of the rest or
    of a matched node outside the schema is unconstrained by the other
    hypotheses. The prefix view shows the props reached, and the schema
    props pick each hole's case. *)
Lemma node_renamed (schemaRest : IHExp Text) :
  forall (matchedNodes : list (Text * NonEmpty HoleIndex))
         (prefixProps prefixPropsRenamed schemaProps schemaPropsRenamed
          : HoleProps Filling),
  incl (matchedIndices matchedNodes ++ holeIndices schemaRest)
    (holeIndices schema) ->
  RenamedProps renameIndex (holeIndices schema) prefixProps
    prefixPropsRenamed ->
  RenamedProps renameIndex (holeIndices schema) schemaProps
    schemaPropsRenamed ->
  forall inputText : list Character,
  RenamedResult renameIndex
    (node schema holeFold matchedNodes prefixProps schemaProps schemaRest
       inputText)
    (node (renameStructure renameIndex schema) holeFoldRenamed
       (map (renameNode renameIndex) matchedNodes) prefixPropsRenamed
       schemaPropsRenamed (renameStructure renameIndex schemaRest)
       inputText).
Proof.
  unfold RenamedResult.
  induction schemaRest as [chunkText | nodePrefix holeRun afterNode
                           afterRenamed];
    intros matchedNodes prefixProps prefixPropsRenamed schemaProps
      schemaPropsRenamed restIn prefixRelated schemaRelated inputText;
    assert (matchedIn :
              incl (matchedIndices matchedNodes) (holeIndices schema))
      by (intros holeIndex inMatched; apply restIn, in_or_app;
          left; exact inMatched);
    cbn [renameStructure node]; unfold lit;
    apply resultsRelate_literalFrom;
    try (intros; reflexivity);
    try (intros seen; apply chunkView_renamed; assumption);
    intros restInput.
  - (* A chunk: the schema is matched. *)
    apply resultsRelate_done; [| intros; reflexivity].
    split; apply (isRenaming_of_parts renameIndex schema injective);
      first [apply incl_refl | exact schemaRelated].
  - (* A composition: its hole run comes next. *)
    rewrite holeIndices_ICompose in restIn.
    rewrite nonEmptyToList_renameRun.
    match goal with
    | |- ResultsRelate _ _ (?holesOriginal [] _ _ _ _)
           (?holesRenamed [] _ _ _ _) =>
        enough (holesRelated :
          forall (laterHoles doneHoles : list HoleIndex)
                 (runPrefixProps runPrefixPropsRenamed runSchemaProps
                  runSchemaPropsRenamed : HoleProps Filling),
          incl doneHoles (nonEmptyToList holeRun) ->
          incl laterHoles (nonEmptyToList holeRun) ->
          RenamedProps renameIndex (holeIndices schema) runPrefixProps
            runPrefixPropsRenamed ->
          RenamedProps renameIndex (holeIndices schema) runSchemaProps
            runSchemaPropsRenamed ->
          forall holesInput : list Character,
          ResultsRelate (RenamedViews renameIndex)
            (IsRenamedOutcome renameIndex)
            (holesOriginal doneHoles runPrefixProps runSchemaProps
               laterHoles holesInput)
            (holesRenamed (map renameIndex doneHoles) runPrefixPropsRenamed
               runSchemaPropsRenamed (map renameIndex laterHoles)
               holesInput))
    end.
    { exact (holesRelated (nonEmptyToList holeRun) [] _ _ _ _
               (incl_nil_l _) (incl_refl _) prefixRelated schemaRelated
               restInput). }
    induction laterHoles as [| hole holesAfter laterRelated];
      intros doneHoles runPrefixProps runPrefixPropsRenamed runSchemaProps
        runSchemaPropsRenamed doneIn laterIn runPrefixRelated
        runSchemaRelated holesInput;
      cbn [map]; cbv beta iota zeta.
    + (* No hole left: the rest of the schema comes next. *)
      pose proof (afterRenamed (matchedNodes ++ [(nodePrefix, holeRun)])
                    runPrefixProps runPrefixPropsRenamed runSchemaProps
                    runSchemaPropsRenamed) as afterRelated.
      rewrite map_app in afterRelated.
      apply afterRelated; [| exact runPrefixRelated | exact runSchemaRelated].
      unfold matchedIndices. rewrite flat_map_app. cbn [flat_map snd].
      rewrite app_nil_r, <- app_assoc. exact restIn.
    + apply incl_cons_inv in laterIn as [holeInRun afterInRun].
      (* Where the indices met so far are. *)
      assert (runIn : incl (nonEmptyToList holeRun) (holeIndices schema))
        by (intros holeIndex inRun; apply restIn, in_or_app; right;
            apply in_or_app; left; exact inRun).
      assert (holeIn : In hole (holeIndices schema))
        by (apply runIn, holeInRun).
      assert (reachedIn :
                incl (matchedIndices matchedNodes ++ doneHoles)
                  (holeIndices schema))
        by (apply incl_app; [exact matchedIn | exact (incl_tran doneIn runIn)]).
      (* The views before the hole is matched. *)
      assert (hereRelated :
        RenamedViews renameIndex
          (runView schema matchedNodes nodePrefix doneHoles runPrefixProps
             runSchemaProps)
          (runView (renameStructure renameIndex schema)
             (map (renameNode renameIndex) matchedNodes) nodePrefix
             (map renameIndex doneHoles) runPrefixPropsRenamed
             runSchemaPropsRenamed))
        by (apply runView_renamed; assumption).
      (* The holes matched once this one is. *)
      assert (nextDoneIn : incl (hole :: doneHoles) (nonEmptyToList holeRun))
        by (apply incl_cons; [exact holeInRun | exact doneIn]).
      rewrite !caseHole_kind, (runSchemaRelated hole holeIn).
      destruct (holeKind runSchemaProps hole)
        as [emptyIndex | filledIndex filling | pluggedIndex filling
           | undefinedIndex];
        cbn [renameHole].
      * (* An empty hole: ambiguous, or read by its fold. *)
        rewrite (delimiter_renamed renameIndex runSchemaProps
                   runSchemaPropsRenamed afterNode holesAfter)
          by (apply (renamedProps_incl _ _ (holeIndices schema));
              [ apply incl_app; [exact (incl_tran afterInRun runIn) |];
                intros holeIndex inAfter; apply restIn, in_or_app; right;
                apply in_or_app; right; exact inAfter
              | exact runSchemaRelated ]).
        destruct (delimiter runSchemaProps holesAfter afterNode);
          [| apply resultsRelate_failed; [exact hereRelated | reflexivity]].
        apply resultsRelate_scanFrom; try (intros; reflexivity).
        -- intros reading. apply tentativeViews_renamed;
             [ exact injective
             | apply incl_app;
               [exact matchedIn | exact (incl_tran nextDoneIn runIn)]
             | exact runPrefixRelated | exact runSchemaRelated ].
        -- intros filling handedBack.
           apply (laterRelated (hole :: doneHoles));
             [ exact nextDoneIn | exact afterInRun
             | exact (renamedProps_reachedFilled _ _ _ _ _ _ injective
                        holeIn runPrefixRelated)
             | exact (renamedProps_emptyHole2Filled _ _ _ _ _ _ injective
                        holeIn runSchemaRelated) ].
        -- exact (foldsCorrespond hole holeIn).
      * (* A filled hole: its filling is read as a literal. *)
        unfold lit. apply resultsRelate_literalFrom;
          try (intros; reflexivity); [intros _; exact hereRelated |].
        intros afterFilling.
        apply (laterRelated (hole :: doneHoles));
          [ exact nextDoneIn | exact afterInRun
          | exact (renamedProps_reachedFilled _ _ _ _ _ _ injective holeIn
                     runPrefixRelated)
          | exact runSchemaRelated ].
      * (* A plugged hole: its filling is read as a literal. *)
        unfold lit. apply resultsRelate_literalFrom;
          try (intros; reflexivity); [intros _; exact hereRelated |].
        intros afterFilling.
        apply (laterRelated (hole :: doneHoles));
          [ exact nextDoneIn | exact afterInRun
          | exact (renamedProps_reachedPlugged _ _ _ _ _ _ injective holeIn
                     runPrefixRelated)
          | exact runSchemaRelated ].
      * (* An undefined hole: the match fails. *)
        apply resultsRelate_failed; [exact hereRelated | reflexivity].
Qed.

End RenamedWalk.

(** ** The theorem *)

Section MatcherRenamed.
Context {Text Filling Character : Type} `{TextMonoid Text}
  `{CharacterEq Character} `{TextLike Text Character}
  `{HoleFilling Text Filling}.

(** Matching commutes with renaming. Let [expRenamed] be a renaming of the
    schema [expSchema] by [renameIndex], and let each renamed hole be read
    by a fold that agrees with the original's until they end. Then from any
    first input, and after any further pieces, the match on [expRenamed]
    shows the views of the match on [expSchema], renamed, and its outcome,
    renamed. The end of input is one more, empty, piece
    ([finish_feedPieces]), so the finish is covered too. *)
Theorem matchIncrementalWith_renamed (renameIndex : HoleIndex -> HoleIndex)
    (expSchema expRenamed : HExp Text Filling)
    (holeFold holeFoldRenamed : HoleIndex -> FillingFold Character Filling)
  : IsRenaming renameIndex expSchema expRenamed ->
    (forall holeIndex : HoleIndex,
       In holeIndex (holeIndices (structure expSchema)) ->
       FoldsAgreeUntilEnded (holeFold holeIndex)
         (holeFoldRenamed (renameIndex holeIndex))) ->
    forall inputText : list Character,
    RenamedResult renameIndex
      (matchIncrementalWith expSchema holeFold inputText)
      (matchIncrementalWith expRenamed holeFoldRenamed inputText).
Proof.
  intros [injective [structureRenamed propsRelated]] foldsCorrespond
    inputText.
  unfold matchIncrementalWith. rewrite structureRenamed.
  apply (node_renamed (structure expSchema) renameIndex injective holeFold
           holeFoldRenamed foldsCorrespond (structure expSchema) []);
    [ apply incl_refl
    | apply renamedProps_emptyHoleProps
    | exact propsRelated ].
Qed.

End MatcherRenamed.

(** ** Worked examples *)

Module MatcherRenamingExamples.
Import FoldExamples MatcherFunctionExamples RenamingExamples Ascii String.
Local Open Scope string_scope.
Local Open Scope N_scope.

(** [expDashed] with its fillings as lists of characters, as the matcher
    reads it. *)
Definition expDashedRead : HExp string (list ascii) :=
  fmap list_ascii_of_string expDashed.

(** [expDashedRenamed], read the same way. *)
Definition expDashedRenamedRead : HExp string (list ascii) :=
  fmap list_ascii_of_string expDashedRenamed.

(** The tests' delimited fold, up to [-]. Every hole of every schema
    here is read by it, so the folds correspond under any map of
    indices. *)
Definition dashFold : FillingFold ascii (list ascii) :=
  delimitedFold pastDelimiterReason (fun _ => None) (textOf "-").

(** Hole [rejectedHole] read by [rejectedFold] with the reason [no], and
    every other hole by [dashFold]. *)
Definition rejectingFolds (rejectedHole hole : HoleIndex)
  : FillingFold ascii (list ascii) :=
  if N.eqb hole rejectedHole then rejectedFold (textOf "no") else dashFold.

(** On [x-y], finished, both matches are done with nothing left over.
    The original fills holes 1 and 2 with [x] and [y], and the renamed
    fills 5 and 3 with the same. *)
Example dashed_done_renamed :
  let resultOriginal : IncResult string (list ascii) ascii :=
    finish (matchIncrementalWith expDashedRead (fun _ => dashFold)
              (textOf "x-y")) in
  let resultRenamed : IncResult string (list ascii) ascii :=
    finish (matchIncrementalWith expDashedRenamedRead (fun _ => dashFold)
              (textOf "x-y")) in
  (resultOutcome resultOriginal, viewProps (fst (resultViews resultOriginal)),
   resultOutcome resultRenamed, viewProps (fst (resultViews resultRenamed)))
  = (Done [], ([], [(1, "x"); (2, "y")], []),
     Done [], ([], [(3, "y"); (5, "x")], [])).
Proof. reflexivity. Qed.

(** With hole 1, and on the renamed side hole 5, rejected by its fold,
    both matches fail on [x-y] with all of it unread. The original names
    hole 1 and the renamed names hole 5: the renamed outcome is
    [renameOutcome] of the original's, not the other way round. *)
Example dashed_rejected_renamed :
  let outcomeOriginal : Outcome ascii :=
    resultOutcome (matchIncrementalWith expDashedRead (rejectingFolds 1)
                     (textOf "x-y")) in
  let outcomeRenamed : Outcome ascii :=
    resultOutcome (matchIncrementalWith expDashedRenamedRead
                     (rejectingFolds 5) (textOf "x-y")) in
  (outcomeOriginal, outcomeRenamed,
   renameOutcome renameDashed outcomeOriginal)
  = (Failed (textOf "x-y") (HoleRejected 1 (textOf "no")),
     Failed (textOf "x-y") (HoleRejected 5 (textOf "no")),
     Failed (textOf "x-y") (HoleRejected 5 (textOf "no"))).
Proof. reflexivity. Qed.

(** Every index to 1: not one to one on the indices of [expDashed]. *)
Definition renameToOne (_ : HoleIndex) : HoleIndex := 1.

(** [expDashed] with both indices sent to 1, read as the matcher reads
    it. *)
Definition expCollapsedRead : HExp string (list ascii) :=
  fmap list_ascii_of_string (empty 1 +> chunk "-" +> empty 1 : StringExp).

(** [expCollapsedRead] is [expDashedRead] renamed by [renameToOne] in all
    but injectivity: its structure is the renamed structure, and each
    renamed index has the original kind, renamed. *)
Example collapsed_renamed_but_not_injective :
  structure expCollapsedRead
  = renameStructure renameToOne (structure expDashedRead)
  /\ map (fun holeIndex => holeKind (props expCollapsedRead)
                             (renameToOne holeIndex))
       (holeIndices (structure expDashedRead))
     = map (fun holeIndex => renameHole renameToOne
                               (holeKind (props expDashedRead) holeIndex))
         (holeIndices (structure expDashedRead)).
Proof. split; reflexivity. Qed.

(** Without injectivity the claim fails. On [x-y], finished, the
    original is done, but on [expCollapsedRead] the second hole 1 is
    filled with [x] by then, so the match wants [x] and fails with [y]
    unread: not the original's outcome, renamed. The folds correspond,
    so injectivity is the only hypothesis missing. *)
Example collapsed_not_renamed :
  (renameOutcome renameToOne
     (resultOutcome (finish (matchIncrementalWith expDashedRead
                               (fun _ => dashFold) (textOf "x-y")))),
   resultOutcome (finish (matchIncrementalWith expCollapsedRead
                            (fun _ => dashFold) (textOf "x-y"))))
  = (Done [], Failed (textOf "y") (ExpectedLiteral (textOf "x"))).
Proof. reflexivity. Qed.

End MatcherRenamingExamples.
