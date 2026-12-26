(** * The matcher as a function

    A translation of the library's incremental matcher,
    [matchIncrementalWith] in [Data.HoleyExp.HExpInternal], clause for
    clause, with its local functions under the same names: [lit], [node],
    [holes], [scan], and the library's [feedIncremental] and
    [finishIncremental] as [feed] and [finish]. [HoleyExp.Matcher] says
    which views a result can carry; this file says which result an input
    gives. The views are built by [HoleyExp.Matcher]'s functions, so the
    two models share one definition of them.

    The shapes differ from the library's in six places:
    - a result is a coinductive record of its views, its outcome and the
      result after more input, not a sum of three constructors: the
      library's [IncPartial], [IncDone] and [IncFail] are the outcomes
      [Partial], [Done] and [Failed], and [feed] is the record's
      [resultMore] for every outcome, as [feedIncremental] is;
    - a failure message is a constructor with its data, not a string;
    - [TextLike] gives the library's [toText] and [fromString . unpack]
      between the text between holes and the input;
    - the matched nodes are a list, oldest first, not the function
      [context], as in [HoleyExp.Matcher];
    - the text a hole's fold has read is one list, not reversed chunks,
      so each piece appends to it: quadratic over the pieces of one hole,
      where the library is linear. The model is only evaluated on small
      examples;
    - the arguments of [lit]'s and [scan]'s local [go] are records,
      [LiteralProgress] and [HoleProgress], so that no two of them can be
      swapped.

    A result can't be inductive: with a fold that never ends, every piece
    of input gives another partial result, a path no inductive value
    has. And as a primitive record, a result has no eta rule, and a
    cofixpoint unfolds only under a projection, so two results are
    compared by what they show ([SameResult]), not by [=].

    Type parameters: [Text] is the type of the text between holes,
    [Filling] the type of the fillings, and [Character] the type of the
    characters of the input. *)

From Stdlib Require Import NArith List Bool Arith Lia.
From Stdlib Require String Ascii.
From HoleyExp Require NatMap NatSet.
From HoleyExp Require Import HExp Matcher Folds.
Import ListNotations.

(** Text between holes read as input, and input read back as text: the
    library's [toText] of [TextLike], and [fromString . unpack]. No law
    is assumed; a proof that needs one takes it as a hypothesis. *)
Class TextLike (Text Character : Type) := {
  toCharacters : Text -> list Character;
  fromCharacters : list Character -> Text
}.

(** Why a match fails: the library's messages, by name. *)
Inductive FailureMessage (Character : Type) : Type :=
(** "expected", with the part of the literal still wanted. *)
| ExpectedLiteral (literalWanted : list Character)
(** "unexpected end of input, expecting", with the part still wanted. *)
| EndBeforeLiteral (literalWanted : list Character)
(** "undefined hole index". *)
| UndefinedHole (hole : HoleIndex)
(** "ambiguous hole …: followed by another empty hole". *)
| AmbiguousHole (hole : HoleIndex)
(** "hole …:", with the fold's reason. *)
| HoleRejected (hole : HoleIndex) (reason : list Character).
Arguments ExpectedLiteral {Character}.
Arguments EndBeforeLiteral {Character}.
Arguments UndefinedHole {Character}.
Arguments AmbiguousHole {Character}.
Arguments HoleRejected {Character}.

(** Where a result stands. *)
Inductive Outcome (Character : Type) : Type :=
(** More input is needed. *)
| Partial
(** The schema is matched, with the input left over. *)
| Done (leftover : list Character)
(** The match failed, with the input not read and why. *)
| Failed (unread : list Character) (message : FailureMessage Character).
Arguments Partial {Character}.
Arguments Done {Character}.
Arguments Failed {Character}.

(** A result of the matcher: the library's [IncResult]. *)
#[projections(primitive)]
CoInductive IncResult (Text Filling Character : Type) : Type :=
  MkIncResult {
    (** The schema view and the prefix view; for a done result, the
        matched schema twice. *)
    resultViews : HExp Text Filling * HExp Text Filling;
    (** Where the result stands. *)
    resultOutcome : Outcome Character;
    (** The result after more input; the empty input ends the input. *)
    resultMore : list Character -> IncResult Text Filling Character
  }.
Arguments MkIncResult {Text Filling Character}.
Arguments resultViews {Text Filling Character}.
Arguments resultOutcome {Text Filling Character}.
Arguments resultMore {Text Filling Character}.

(** How far a literal is matched: the part read, and the part still
    wanted. A record, so that neither can be passed as the other. *)
Record LiteralProgress (Character : Type) := MkLiteralProgress {
  literalRead : list Character;
  literalWanted : list Character
}.
Arguments MkLiteralProgress {Character}.
Arguments literalRead {Character}.
Arguments literalWanted {Character}.

(** How far an empty hole is read: its fold, and the text the fold has
    read. A record, so that the text read can't be passed as the
    input. *)
Record HoleProgress (Character Filling : Type) := MkHoleProgress {
  holeFoldNow : FillingFold Character Filling;
  holeTextRead : list Character
}.
Arguments MkHoleProgress {Character Filling}.
Arguments holeFoldNow {Character Filling}.
Arguments holeTextRead {Character Filling}.

(** ** Results *)

Section Results.
Context {Text Filling Character : Type}.

(** [incResult] after [moreInput]: the library's [feedIncremental]. *)
Definition feed (incResult : IncResult Text Filling Character)
    (moreInput : list Character) : IncResult Text Filling Character :=
  resultMore incResult moreInput.

(** [incResult] at the end of input: the library's
    [finishIncremental]. *)
Definition finish (incResult : IncResult Text Filling Character)
  : IncResult Text Filling Character :=
  feed incResult [].

(** [incResult] after each of [pieces] in turn. *)
Definition feedPieces (incResult : IncResult Text Filling Character)
    (pieces : list (list Character)) : IncResult Text Filling Character :=
  fold_left feed pieces incResult.

(** A match started by [start] on the first of [pieces], then fed the
    others; started on the empty input if there are none. The tests'
    [feedPieces]. *)
Definition matchPieces
    (start : list Character -> IncResult Text Filling Character)
    (pieces : list (list Character)) : IncResult Text Filling Character :=
  match pieces with
  | [] => start []
  | firstPiece :: laterPieces => feedPieces (start firstPiece) laterPieces
  end.

(** A done result: the matched schema [expMatched], and the input
    [leftover] after it. More input is left over too. *)
CoFixpoint doneResult (expMatched : HExp Text Filling)
    (leftover : list Character) : IncResult Text Filling Character :=
  MkIncResult (expMatched, expMatched) (Done leftover)
    (fun moreInput => doneResult expMatched (leftover ++ moreInput)).

(** A failed result, with the views [views] before the failure, the
    input [unread] and the message [message]. More input changes
    nothing. *)
CoFixpoint failedResult (views : HExp Text Filling * HExp Text Filling)
    (unread : list Character) (message : FailureMessage Character)
  : IncResult Text Filling Character :=
  MkIncResult views (Failed unread message)
    (fun _ => failedResult views unread message).

(** No further input, fed in any pieces, tells [first] and [second]
    apart by their views or their outcome. *)
Definition SameResult (first second : IncResult Text Filling Character)
  : Prop :=
  forall further : list (list Character),
    resultViews (feedPieces first further)
    = resultViews (feedPieces second further)
    /\ resultOutcome (feedPieces first further)
       = resultOutcome (feedPieces second further).

(** Feeding two lists of pieces is feeding the first, then the
    second. *)
Lemma feedPieces_app (incResult : IncResult Text Filling Character)
    (firstPieces secondPieces : list (list Character)) :
  feedPieces incResult (firstPieces ++ secondPieces)
  = feedPieces (feedPieces incResult firstPieces) secondPieces.
Proof. apply fold_left_app. Qed.

(** Feeding pieces is feeding the first, then the others. *)
Lemma feedPieces_cons (incResult : IncResult Text Filling Character)
    (firstPiece : list Character) (laterPieces : list (list Character)) :
  feedPieces incResult (firstPiece :: laterPieces)
  = feedPieces (resultMore incResult firstPiece) laterPieces.
Proof. reflexivity. Qed.

(** Every result is the same as itself. *)
Lemma sameResult_refl (incResult : IncResult Text Filling Character) :
  SameResult incResult incResult.
Proof. intros further. split; reflexivity. Qed.

(** Results the same as each other are the same either way round. *)
Lemma sameResult_sym (first second : IncResult Text Filling Character) :
  SameResult first second -> SameResult second first.
Proof.
  intros same further. destruct (same further) as [sameViews sameOutcome].
  split; symmetry; assumption.
Qed.

(** Results the same as a third are the same as each other. *)
Lemma sameResult_trans (first second third : IncResult Text Filling Character)
  : SameResult first second -> SameResult second third ->
    SameResult first third.
Proof.
  intros firstSame secondSame further.
  destruct (firstSame further) as [firstViews firstOutcome].
  destruct (secondSame further) as [secondViews secondOutcome].
  split; congruence.
Qed.

(** The end of input after pieces is one more, empty, piece. *)
Lemma finish_feedPieces (incResult : IncResult Text Filling Character)
    (pieces : list (list Character)) :
  finish (feedPieces incResult pieces) = feedPieces incResult (pieces ++ [[]]).
Proof.
  unfold finish, feedPieces. rewrite fold_left_app. reflexivity.
Qed.

(** Two results with the same views and outcome, that stay the same
    after any more input, are the same. *)
Lemma sameResult_intro (first second : IncResult Text Filling Character) :
  resultViews first = resultViews second ->
  resultOutcome first = resultOutcome second ->
  (forall moreInput : list Character,
     SameResult (resultMore first moreInput) (resultMore second moreInput))
  -> SameResult first second.
Proof.
  intros sameViews sameOutcome sameMore [| firstPiece laterPieces].
  - split; assumption.
  - exact (sameMore firstPiece laterPieces).
Qed.

(** The same results stay the same after the same pieces. *)
Lemma sameResult_feedPieces (first second : IncResult Text Filling Character)
    (pieces : list (list Character)) :
  SameResult first second ->
  SameResult (feedPieces first pieces) (feedPieces second pieces).
Proof.
  intros same further. rewrite <- !feedPieces_app. apply same.
Qed.

(** The same results stay the same at the end of input. *)
Lemma sameResult_finish (first second : IncResult Text Filling Character) :
  SameResult first second -> SameResult (finish first) (finish second).
Proof.
  intros same.
  change (SameResult (feedPieces first [[]]) (feedPieces second [[]])).
  apply sameResult_feedPieces, same.
Qed.

(** A failed result stays as it is, whatever pieces follow. *)
Lemma feedPieces_failed (views : HExp Text Filling * HExp Text Filling)
    (unread : list Character) (message : FailureMessage Character)
    (pieces : list (list Character)) :
  feedPieces (failedResult views unread message) pieces
  = failedResult views unread message.
Proof.
  induction pieces as [| piece laterPieces laterStay];
    [reflexivity | exact laterStay].
Qed.

End Results.

(** ** The matcher *)

Section MatcherFunction.
Context {Text Filling Character : Type} `{TextMonoid Text}
  `{CharacterEq Character} `{TextLike Text Character}
  `{HoleFilling Text Filling}.

(** The library's [lit] from [progress], on [inputText]: its local [go].
    The literal is matched once all of it is read, and the match goes on
    with [onRest] on the input after it. While the input is a prefix of
    what is still wanted, the result is partial, with the views [view]
    gives for the text read; otherwise it fails. *)
CoFixpoint literalFrom
    (view : list Character -> HExp Text Filling * HExp Text Filling)
    (onRest : list Character -> IncResult Text Filling Character)
    (progress : LiteralProgress Character) (inputText : list Character)
  : IncResult Text Filling Character :=
  match stripPrefix (literalWanted progress) inputText with
  | Some restInput => onRest restInput
  | None =>
      if isPrefixOf inputText (literalWanted progress) then
        (* The progress once the input is read. *)
        let progressNow : LiteralProgress Character :=
          MkLiteralProgress (literalRead progress ++ inputText)
            (skipn (length inputText) (literalWanted progress)) in
        MkIncResult (view (literalRead progressNow)) Partial
          (fun moreInput =>
             match moreInput with
             | [] => failedResult (view (literalRead progressNow)) []
                       (EndBeforeLiteral (literalWanted progressNow))
             | _ :: _ => literalFrom view onRest progressNow moreInput
             end)
      else failedResult (view (literalRead progress)) inputText
             (ExpectedLiteral (literalWanted progress))
  end.

(** The library's [lit]: match [literal], from nothing read. *)
Definition lit (literal : list Character)
    (view : list Character -> HExp Text Filling * HExp Text Filling)
    (onRest : list Character -> IncResult Text Filling Character)
  : list Character -> IncResult Text Filling Character :=
  literalFrom view onRest (MkLiteralProgress [] literal).

(** The failure of the hole [hole] whose fold rejected its filling with
    [reason], having read [textRead]: the library's [scan]'s
    [failure]. *)
Definition holeFailure (hole : HoleIndex)
    (viewsOf : list Character + Filling
               -> HExp Text Filling * HExp Text Filling)
    (reason textRead : list Character) : IncResult Text Filling Character :=
  failedResult (viewsOf (inl reason)) textRead (HoleRejected hole reason).

(** The library's [scan] of the empty hole [hole], from [progress], on
    [inputText]: its local [go]. The fold reads the input; once it ends,
    the match goes on with [onFilling] on the filling and the text it
    handed back. While it reads on, the result is partial, with the views
    [viewsOf] gives for its reading. At the end of input the filling ends
    there, and so does the rest of the match. *)
CoFixpoint scanFrom (hole : HoleIndex)
    (viewsOf : list Character + Filling
               -> HExp Text Filling * HExp Text Filling)
    (onFilling : Filling -> list Character
                 -> IncResult Text Filling Character)
    (progress : HoleProgress Character Filling) (inputText : list Character)
  : IncResult Text Filling Character :=
  (* The progress once the fold has read the input. *)
  let progressNow : HoleProgress Character Filling :=
    MkHoleProgress (foldMore (holeFoldNow progress) inputText)
      (holeTextRead progress ++ inputText) in
  match fillingRejected (holeFoldNow progressNow),
        fillingEnded (holeFoldNow progressNow) with
  | Some reason, _ =>
      holeFailure hole viewsOf reason (holeTextRead progressNow)
  | None, Some (parsed, handedBack) => onFilling parsed handedBack
  | None, None =>
      MkIncResult (viewsOf (fillingSoFar (holeFoldNow progressNow))) Partial
        (fun moreInput =>
           match moreInput with
           | [] =>
               match fillingSoFar (holeFoldNow progressNow) with
               | inl reason =>
                   holeFailure hole viewsOf reason (holeTextRead progressNow)
               | inr parsed => finish (onFilling parsed [])
               end
           | _ :: _ => scanFrom hole viewsOf onFilling progressNow moreInput
           end)
  end.

(** The structure of the schema, which every view closes over, as the
    library's [where] clauses do. *)
Variable schema : IHExp Text.
(** The fold of each hole, by its index. *)
Variable holeFold : HoleIndex -> FillingFold Character Filling.

(** The library's [node]: match [schemaRest], the rest of the schema,
    after the nodes [matchedNodes], with the props reached [prefixProps]
    and the schema props [schemaProps]. Its hole runs are matched by the
    library's [holes], a nested fixpoint over the holes of the run still
    to match. Both recurse on the structure. *)
Fixpoint node (matchedNodes : list (Text * NonEmpty HoleIndex))
    (prefixProps schemaProps : HoleProps Filling) (schemaRest : IHExp Text)
    {struct schemaRest} : list Character -> IncResult Text Filling Character :=
  (* The views while the node's leading text is read. *)
  let view (seen : list Character) : HExp Text Filling * HExp Text Filling :=
    chunkView schema matchedNodes prefixProps schemaProps
      (fromCharacters seen) in
  match schemaRest with
  | IChunk chunkText =>
      lit (toCharacters chunkText) view
        (doneResult (MkHExp schema schemaProps))
  | ICompose nodePrefix holeRun afterNode =>
      (* The holes [laterHoles] of the run still to match, after the
         holes [doneHoles] (latest first), with the props reached
         [runPrefixProps] and the schema props [runSchemaProps]. *)
      let fix holes (doneHoles : list HoleIndex)
          (runPrefixProps runSchemaProps : HoleProps Filling)
          (laterHoles : list HoleIndex) {struct laterHoles}
        : list Character -> IncResult Text Filling Character :=
        match laterHoles with
        | [] =>
            node (matchedNodes ++ [(nodePrefix, holeRun)]) runPrefixProps
              runSchemaProps afterNode
        | hole :: holesAfter =>
            (* The views before the hole is matched. *)
            let here : HExp Text Filling * HExp Text Filling :=
              runView schema matchedNodes nodePrefix doneHoles
                runPrefixProps runSchemaProps in
            (* The match past the hole, with the props it leaves. *)
            let next (nextPrefixProps nextSchemaProps : HoleProps Filling)
              : list Character -> IncResult Text Filling Character :=
              holes (hole :: doneHoles) nextPrefixProps nextSchemaProps
                holesAfter in
            (* The views while the hole's fold reads: the library's
               [tentativeViews], whose [Left] reason is unused. *)
            let viewsOf (reading : list Character + Filling)
              : HExp Text Filling * HExp Text Filling :=
              tentativeViews schema matchedNodes nodePrefix doneHoles hole
                runPrefixProps runSchemaProps
                match reading with
                | inl _ => None
                | inr filling => Some filling
                end in
            (* A filled or plugged hole: its filling is matched as a
               literal, and the props reached become [nextPrefixProps]. *)
            let asLiteral (filling : Filling)
                (nextPrefixProps : HoleProps Filling)
              : list Character -> IncResult Text Filling Character :=
              lit (toCharacters (fillingToText filling)) (fun _ => here)
                (next nextPrefixProps runSchemaProps) in
            caseHole hole runSchemaProps
              (fun inputText =>
                 failedResult here inputText (UndefinedHole hole))
              (fun inputText =>
                 match delimiter runSchemaProps holesAfter afterNode with
                 | None => failedResult here inputText (AmbiguousHole hole)
                 | Some _ =>
                     scanFrom hole viewsOf
                       (fun filling =>
                          next
                            (fst (filledWith hole runPrefixProps
                                    runSchemaProps filling))
                            (snd (filledWith hole runPrefixProps
                                    runSchemaProps filling)))
                       (MkHoleProgress (holeFold hole) []) inputText
                 end)
              (fun filling =>
                 asLiteral filling (reachedFilled hole runPrefixProps filling))
              (fun filling =>
                 asLiteral filling
                   (reachedPlugged hole runPrefixProps filling))
        end in
      lit (toCharacters nodePrefix) view
        (holes [] prefixProps schemaProps (nonEmptyToList holeRun))
  end.

End MatcherFunction.

(** The library's [matchIncrementalWith]: match [expSchema], reading each
    empty hole with its fold [holeFold], from the first input. *)
Definition matchIncrementalWith {Text Filling Character : Type}
    `{TextMonoid Text} `{CharacterEq Character} `{TextLike Text Character}
    `{HoleFilling Text Filling} (expSchema : HExp Text Filling)
    (holeFold : HoleIndex -> FillingFold Character Filling)
  : list Character -> IncResult Text Filling Character :=
  node (structure expSchema) holeFold [] emptyHoleProps (props expSchema)
    (structure expSchema).

(** ** A literal read in pieces *)

Section LiteralPieces.
Context {Text Filling Character : Type} `{CharacterEq Character}.

(** The views of a literal's results, given the text read. *)
Context (view : list Character -> HExp Text Filling * HExp Text Filling).
(** The match after the literal, on the input after it. *)
Context (onRest : list Character -> IncResult Text Filling Character).

(** Where the input starts with what is still wanted, the literal is
    read, and the match goes on with the input after it. *)
Lemma literalFrom_read (readSoFar wanted restInput : list Character) :
  SameResult
    (literalFrom view onRest (MkLiteralProgress readSoFar wanted)
       (wanted ++ restInput))
    (onRest restInput).
Proof.
  assert (stripped : stripPrefix wanted (wanted ++ restInput)
                     = Some restInput)
    by (apply stripPrefix_spec; reflexivity).
  apply sameResult_intro; [| | intros moreInput];
    simpl; rewrite stripped; [reflexivity | reflexivity |].
  apply sameResult_refl.
Qed.

(** Where the input [inputText] is a proper prefix of what is still
    wanted, the result is partial, with the views of the text read; the
    end of input fails, and more input goes on from the progress the
    input leaves. *)
Lemma literalFrom_partial (readSoFar inputText wantedNow : list Character) :
  wantedNow <> [] ->
  let incResult : IncResult Text Filling Character :=
    literalFrom view onRest
      (MkLiteralProgress readSoFar (inputText ++ wantedNow)) inputText in
  resultViews incResult = view (readSoFar ++ inputText)
  /\ resultOutcome incResult = Partial
  /\ resultMore incResult []
     = failedResult (view (readSoFar ++ inputText)) []
         (EndBeforeLiteral wantedNow)
  /\ (forall moreInput : list Character, moreInput <> [] ->
        resultMore incResult moreInput
        = literalFrom view onRest
            (MkLiteralProgress (readSoFar ++ inputText) wantedNow)
            moreInput).
Proof.
  intros wantedNotEmpty incResult.
  assert (notStripped : stripPrefix (inputText ++ wantedNow) inputText
                        = None).
  { apply stripPrefix_none. intros [rest isRest].
    apply (f_equal (@length Character)) in isRest.
    rewrite !length_app in isRest.
    destruct wantedNow as [| wantedHead wantedRest];
      [contradiction wantedNotEmpty; reflexivity |].
    simpl in isRest. lia. }
  assert (startsWanted : isPrefixOf inputText (inputText ++ wantedNow)
                         = true)
    by (apply isPrefixOf_spec; exists wantedNow; reflexivity).
  assert (wantedIs : skipn (length inputText) (inputText ++ wantedNow)
                     = wantedNow)
    by (rewrite skipn_app, skipn_all, Nat.sub_diag; reflexivity).
  subst incResult.
  split; [| split; [| split]];
    [| | | intros [| moreHead moreRest] moreNotEmpty;
           [contradiction moreNotEmpty; reflexivity |]];
    simpl; rewrite notStripped, startsWanted; simpl; rewrite ?wantedIs;
    reflexivity.
Qed.

(** Where the input neither starts with what is still wanted nor is a
    prefix of it, the match fails, with the input unread. *)
Lemma literalFrom_failed (readSoFar wanted inputText : list Character) :
  ~ IsPrefix wanted inputText -> ~ IsPrefix inputText wanted ->
  SameResult
    (literalFrom view onRest (MkLiteralProgress readSoFar wanted) inputText)
    (failedResult (view readSoFar) inputText (ExpectedLiteral wanted)).
Proof.
  intros notStarting notInside.
  assert (notStripped : stripPrefix wanted inputText = None)
    by (apply stripPrefix_none; exact notStarting).
  assert (notPrefix : isPrefixOf inputText wanted = false).
  { destruct (isPrefixOf inputText wanted) eqn:isPrefix; [| reflexivity].
    apply isPrefixOf_spec in isPrefix. contradiction. }
  apply sameResult_intro; [| | intros moreInput];
    simpl; rewrite notStripped, notPrefix; [reflexivity | reflexivity |].
  apply sameResult_refl.
Qed.

(** A text that starts with a non-empty one is not empty. *)
Lemma app_not_nil (first second : list Character) :
  first <> [] -> first ++ second <> [].
Proof.
  intros firstNotEmpty isNil. apply app_eq_nil in isNil as [firstNil _].
  contradiction.
Qed.

(** After a non-empty proper prefix [firstPiece] of what is wanted, the
    next non-empty piece goes on from the progress it leaves. *)
Lemma literalPieces_step (readSoFar firstPiece wantedNow nextPiece
                          : list Character)
    (laterPieces : list (list Character)) :
  wantedNow <> [] -> nextPiece <> [] ->
  matchPieces
    (literalFrom view onRest
       (MkLiteralProgress readSoFar (firstPiece ++ wantedNow)))
    (firstPiece :: nextPiece :: laterPieces)
  = matchPieces
      (literalFrom view onRest
         (MkLiteralProgress (readSoFar ++ firstPiece) wantedNow))
      (nextPiece :: laterPieces).
Proof.
  intros wantedNotEmpty nextNotEmpty.
  destruct (literalFrom_partial readSoFar firstPiece wantedNow
              wantedNotEmpty) as [_ [_ [_ moreIs]]].
  unfold matchPieces, feedPieces. cbn [fold_left]. unfold feed at 2.
  rewrite (moreIs nextPiece nextNotEmpty). reflexivity.
Qed.

(** The literal is read in the piece [piece], after the pieces
    [earlier], from any progress. *)
Lemma literalFrom_pieces_read (earlier : list (list Character)) :
  forall (readSoFar wantedAtPiece piece restInput : list Character)
         (laterPieces : list (list Character)),
  Forall (fun earlierPiece => earlierPiece <> []) earlier ->
  earlier = [] \/ wantedAtPiece <> [] ->
  piece = wantedAtPiece ++ restInput ->
  SameResult
    (matchPieces
       (literalFrom view onRest
          (MkLiteralProgress readSoFar (concat earlier ++ wantedAtPiece)))
       (earlier ++ piece :: laterPieces))
    (feedPieces (onRest restInput) laterPieces).
Proof.
  induction earlier as [| firstPiece laterEarlier laterRead];
    intros readSoFar wantedAtPiece piece restInput laterPieces nonEmpty
      someWanted pieceIs; subst piece.
  - apply sameResult_feedPieces, literalFrom_read.
  - apply Forall_cons_iff in nonEmpty as [firstNotEmpty laterNotEmpty].
    destruct someWanted as [isNil | wantedNotEmpty]; [discriminate |].
    cbn [concat app]. rewrite <- app_assoc.
    destruct laterEarlier as [| nextPiece earlierRest].
    + cbn [concat app]. rewrite literalPieces_step; [| exact wantedNotEmpty |].
      * apply laterRead; [constructor | left; reflexivity | reflexivity].
      * apply app_not_nil, wantedNotEmpty.
    + apply Forall_cons_iff in laterNotEmpty as [nextNotEmpty restNotEmpty].
      cbn [concat app]. rewrite literalPieces_step.
      * apply laterRead;
          [constructor; assumption | right; exact wantedNotEmpty
          | reflexivity].
      * repeat apply app_not_nil. exact nextNotEmpty.
      * exact nextNotEmpty.
Qed.

(** The pieces [pieces] are a proper prefix of what is wanted, from any
    progress: the result is partial, as [literalFrom_partial] says for
    the text they make. *)
Lemma literalFrom_pieces_partial (pieces : list (list Character)) :
  forall readSoFar wanted : list Character,
  Forall (fun piece => piece <> []) pieces -> wanted <> [] ->
  let incResult : IncResult Text Filling Character :=
    matchPieces
      (literalFrom view onRest
         (MkLiteralProgress readSoFar (concat pieces ++ wanted)))
      pieces in
  resultViews incResult = view (readSoFar ++ concat pieces)
  /\ resultOutcome incResult = Partial
  /\ resultMore incResult []
     = failedResult (view (readSoFar ++ concat pieces)) []
         (EndBeforeLiteral wanted)
  /\ (forall moreInput : list Character, moreInput <> [] ->
        resultMore incResult moreInput
        = literalFrom view onRest
            (MkLiteralProgress (readSoFar ++ concat pieces) wanted)
            moreInput).
Proof.
  induction pieces as [| firstPiece laterPieces laterPartial];
    intros readSoFar wanted nonEmpty wantedNotEmpty incResult;
    subst incResult.
  - exact (literalFrom_partial readSoFar [] wanted wantedNotEmpty).
  - apply Forall_cons_iff in nonEmpty as [firstNotEmpty laterNotEmpty].
    destruct laterPieces as [| nextPiece piecesAfter].
    + cbn [concat matchPieces feedPieces fold_left].
      rewrite app_nil_r.
      exact (literalFrom_partial readSoFar firstPiece wanted
               wantedNotEmpty).
    + apply Forall_cons_iff in laterNotEmpty
        as [nextNotEmpty afterNotEmpty].
      cbn [concat]. rewrite <- app_assoc, literalPieces_step.
      * rewrite (app_assoc readSoFar firstPiece).
        apply laterPartial; [constructor; assumption | exact wantedNotEmpty].
      * repeat apply app_not_nil. exact nextNotEmpty.
      * exact nextNotEmpty.
Qed.

(** The piece [piece], after the pieces [earlier], breaks the literal,
    from any progress: the match fails there, with the views of the text
    read before it. *)
Lemma literalFrom_pieces_failed (earlier : list (list Character)) :
  forall (readSoFar wantedAtPiece piece : list Character)
         (laterPieces : list (list Character)),
  Forall (fun earlierPiece => earlierPiece <> []) earlier ->
  ~ IsPrefix wantedAtPiece piece -> ~ IsPrefix piece wantedAtPiece ->
  SameResult
    (matchPieces
       (literalFrom view onRest
          (MkLiteralProgress readSoFar (concat earlier ++ wantedAtPiece)))
       (earlier ++ piece :: laterPieces))
    (failedResult (view (readSoFar ++ concat earlier)) piece
       (ExpectedLiteral wantedAtPiece)).
Proof.
  induction earlier as [| firstPiece laterEarlier laterFailed];
    intros readSoFar wantedAtPiece piece laterPieces nonEmpty notStarting
      notInside.
  - cbn [concat app matchPieces]. rewrite app_nil_r.
    rewrite <- (feedPieces_failed _ _ _ laterPieces).
    apply sameResult_feedPieces, literalFrom_failed; assumption.
  - apply Forall_cons_iff in nonEmpty as [firstNotEmpty laterNotEmpty].
    (* The piece is not empty: the empty text is a prefix of anything. *)
    assert (pieceNotEmpty : piece <> []).
    { intros isNil. subst piece. apply notInside.
      exists wantedAtPiece. reflexivity. }
    cbn [concat app]. rewrite <- !app_assoc.
    destruct laterEarlier as [| nextPiece earlierRest].
    + cbn [concat app]. rewrite app_nil_r.
      rewrite literalPieces_step; [| | exact pieceNotEmpty].
      * pose proof (laterFailed (readSoFar ++ firstPiece) wantedAtPiece
                      piece laterPieces ltac:(constructor) notStarting
                      notInside) as failedThere.
        cbn [concat app] in failedThere. rewrite app_nil_r in failedThere.
        exact failedThere.
      * intros isNil. subst wantedAtPiece. apply notStarting.
        exists piece. reflexivity.
    + apply Forall_cons_iff in laterNotEmpty as [nextNotEmpty restNotEmpty].
      cbn [concat app]. rewrite literalPieces_step; [| | exact nextNotEmpty].
      * rewrite (app_assoc readSoFar firstPiece).
        apply laterFailed; [constructor | |]; assumption.
      * repeat apply app_not_nil. exact nextNotEmpty.
Qed.

(** A literal read in pieces: the input starts with the literal, the
    literal being read in the piece [piece], after the pieces [earlier].
    The match goes on with the input after the literal, and the later
    pieces, as over the whole input. *)
Lemma lit_pieces_read (literal wantedAtPiece piece restInput
                       : list Character)
    (earlier laterPieces : list (list Character)) :
  Forall (fun earlierPiece => earlierPiece <> []) earlier ->
  literal = concat earlier ++ wantedAtPiece ->
  earlier = [] \/ wantedAtPiece <> [] ->
  piece = wantedAtPiece ++ restInput ->
  SameResult (matchPieces (lit literal view onRest)
                (earlier ++ piece :: laterPieces))
    (feedPieces (onRest restInput) laterPieces).
Proof.
  intros nonEmpty literalIs someWanted pieceIs. subst literal.
  exact (literalFrom_pieces_read earlier [] wantedAtPiece piece restInput
           laterPieces nonEmpty someWanted pieceIs).
Qed.

(** A literal read in pieces: the input, [pieces], is a proper prefix of
    the literal. The result is partial, with the views of the input, as
    over the whole input; the end of input fails, wanting the rest of
    the literal. *)
Lemma lit_pieces_partial (literal wanted : list Character)
    (pieces : list (list Character)) :
  Forall (fun piece => piece <> []) pieces ->
  literal = concat pieces ++ wanted -> wanted <> [] ->
  let incResult : IncResult Text Filling Character :=
    matchPieces (lit literal view onRest) pieces in
  resultViews incResult = view (concat pieces)
  /\ resultOutcome incResult = Partial
  /\ finish incResult
     = failedResult (view (concat pieces)) [] (EndBeforeLiteral wanted).
Proof.
  intros nonEmpty literalIs wantedNotEmpty incResult. subst literal.
  destruct (literalFrom_pieces_partial pieces [] wanted nonEmpty
              wantedNotEmpty) as [viewsAre [outcomeIs [finishIs _]]].
  split; [exact viewsAre | split; [exact outcomeIs | exact finishIs]].
Qed.

(** A non-empty literal started on no input waits: fed a non-empty
    piece, it is the literal started on that piece. *)
Lemma feedPieces_lit_nil (literal firstPiece : list Character)
    (laterPieces : list (list Character)) :
  literal <> [] -> firstPiece <> [] ->
  feedPieces (lit literal view onRest []) (firstPiece :: laterPieces)
  = feedPieces (lit literal view onRest firstPiece) laterPieces.
Proof.
  intros literalNotEmpty firstNotEmpty.
  destruct (literalFrom_partial [] [] literal literalNotEmpty)
    as [_ [_ [_ moreIs]]].
  cbn [app] in moreIs.
  unfold feedPieces at 1. cbn [fold_left]. unfold feed at 2.
  unfold lit at 1. rewrite (moreIs firstPiece firstNotEmpty).
  reflexivity.
Qed.

(** A literal read in pieces: the piece [piece], after the pieces
    [earlier], breaks the literal. The match fails at that piece, not at
    the start: with the views of the text read before it, that piece
    unread, and the part of the literal still wanted then. Over the
    whole input, it fails with the views of the empty text, all of the
    input unread, and all of the literal wanted. *)
Lemma lit_pieces_failed (literal wantedAtPiece piece : list Character)
    (earlier laterPieces : list (list Character)) :
  Forall (fun earlierPiece => earlierPiece <> []) earlier ->
  literal = concat earlier ++ wantedAtPiece ->
  ~ IsPrefix wantedAtPiece piece -> ~ IsPrefix piece wantedAtPiece ->
  SameResult (matchPieces (lit literal view onRest)
                (earlier ++ piece :: laterPieces))
    (failedResult (view (concat earlier)) piece
       (ExpectedLiteral wantedAtPiece)).
Proof.
  intros nonEmpty literalIs notStarting notInside. subst literal.
  exact (literalFrom_pieces_failed earlier [] wantedAtPiece piece
           laterPieces nonEmpty notStarting notInside).
Qed.

End LiteralPieces.

(** ** An empty hole read in pieces *)

Section LawfulPieces.
Context {Character Filling : Type}.

(** Whether a fold reads on: it has neither rejected nor ended. *)
Definition ReadsOn (holeFold : FillingFold Character Filling) : Prop :=
  fillingRejected holeFold = None /\ fillingEnded holeFold = None.

(** [holeFold] reads pieces as their text at once: having read any
    pieces in turn, it shows the outputs it shows having read their text
    in one piece. Laws 1 and 2 of [Lawful] give it ([lawful_pieces]); a
    fold that both rejects and ends on every text has it, and is not
    lawful. *)
Definition ReadsPiecesAtOnce (holeFold : FillingFold Character Filling)
  : Prop :=
  forall pieces : list (list Character),
    fillingSoFar (fold_left foldMore pieces holeFold)
    = fillingSoFar (foldMore holeFold (concat pieces))
    /\ fillingRejected (fold_left foldMore pieces holeFold)
       = fillingRejected (foldMore holeFold (concat pieces))
    /\ fillingEnded (fold_left foldMore pieces holeFold)
       = fillingEnded (foldMore holeFold (concat pieces)).

(** A lawful fold reads pieces as their text at once. *)
Lemma lawful_pieces (holeFold : FillingFold Character Filling) :
  Lawful holeFold -> ReadsPiecesAtOnce holeFold.
Proof.
  intros lawful pieces.
  destruct (lawful pieces []) as [chunking [emptyRead _]].
  cbv zeta in chunking, emptyRead.
  rewrite emptyRead, app_nil_r in chunking.
  unfold foldOutputs in chunking. injection chunking as soFarIs rejectedIs
    endedIs.
  split; [exact soFarIs | split; assumption].
Qed.

End LawfulPieces.

Section ScanPieces.
Context {Text Filling Character : Type}.

(** The hole read, the views while its fold reads, and the match after
    its filling, given the filling and the text the fold handed back:
    the library's [scan] arguments. *)
Context (hole : HoleIndex)
  (viewsOf : list Character + Filling
             -> HExp Text Filling * HExp Text Filling)
  (onFilling : Filling -> list Character
               -> IncResult Text Filling Character).

(** A scan whose fold ends on the input is the match after the filling,
    given the text handed back. *)
Lemma scanFrom_ended_same (foldNow : FillingFold Character Filling)
    (textRead inputText : list Character) (filling : Filling)
    (handedBack : list Character) :
  fillingRejected (foldMore foldNow inputText) = None ->
  fillingEnded (foldMore foldNow inputText) = Some (filling, handedBack) ->
  SameResult
    (scanFrom hole viewsOf onFilling (MkHoleProgress foldNow textRead)
       inputText)
    (onFilling filling handedBack).
Proof.
  intros notRejected ended.
  apply sameResult_intro; [| | intros moreInput];
    simpl; rewrite notRejected, ended; [reflexivity | reflexivity |].
  apply sameResult_refl.
Qed.

(** A scan whose fold rejects on the input fails for good, with the views
    of the reason, the text the fold has read, and the hole's
    rejection. *)
Lemma scanFrom_rejected_same (foldNow : FillingFold Character Filling)
    (textRead inputText reason : list Character) :
  fillingRejected (foldMore foldNow inputText) = Some reason ->
  SameResult
    (scanFrom hole viewsOf onFilling (MkHoleProgress foldNow textRead)
       inputText)
    (failedResult (viewsOf (inl reason)) (textRead ++ inputText)
       (HoleRejected hole reason)).
Proof.
  intros rejected.
  apply sameResult_intro; [| | intros moreInput];
    simpl; rewrite rejected; [reflexivity | reflexivity |].
  apply sameResult_refl.
Qed.

(** A scan whose fold reads on after the input is partial, with the views
    of its reading. At the end of input the filling ends there: the match
    goes on as the match after it, given nothing handed back, or fails if
    the fold's reading is a reason. More input goes on from the fold
    having read the input. *)
Lemma scanFrom_reading (foldNow : FillingFold Character Filling)
    (textRead inputText : list Character) :
  ReadsOn (foldMore foldNow inputText) ->
  resultViews (scanFrom hole viewsOf onFilling
                 (MkHoleProgress foldNow textRead) inputText)
  = viewsOf (fillingSoFar (foldMore foldNow inputText))
  /\ resultOutcome (scanFrom hole viewsOf onFilling
                      (MkHoleProgress foldNow textRead) inputText)
     = Partial
  /\ finish (scanFrom hole viewsOf onFilling
               (MkHoleProgress foldNow textRead) inputText)
     = match fillingSoFar (foldMore foldNow inputText) with
       | inl reason =>
           holeFailure hole viewsOf reason (textRead ++ inputText)
       | inr parsed => finish (onFilling parsed [])
       end
  /\ (forall moreInput : list Character, moreInput <> [] ->
        resultMore (scanFrom hole viewsOf onFilling
                      (MkHoleProgress foldNow textRead) inputText)
          moreInput
        = scanFrom hole viewsOf onFilling
            (MkHoleProgress (foldMore foldNow inputText)
               (textRead ++ inputText))
            moreInput).
Proof.
  intros [notRejected notEnded].
  split; [simpl; rewrite notRejected, notEnded; reflexivity |].
  split; [simpl; rewrite notRejected, notEnded; reflexivity |].
  split; [unfold finish, feed; simpl; rewrite notRejected, notEnded;
          reflexivity |].
  intros [| moreHead moreRest] moreNotEmpty;
    [contradiction moreNotEmpty; reflexivity |].
  simpl. rewrite notRejected, notEnded. reflexivity.
Qed.

(** The scan from [foldNow], having read [textRead], on [inputText] and
    then the non-empty [pieces]: when its fold reads on after the input
    and each piece but the last, and ends after the last, the result is
    the match after the filling. *)
Lemma scanFrom_pieces_ended (pieces : list (list Character)) :
  forall (foldNow : FillingFold Character Filling)
         (textRead inputText : list Character) (filling : Filling)
         (handedBack : list Character),
  Forall (fun piece => piece <> []) pieces ->
  (forall count : nat, count < length pieces ->
     ReadsOn (fold_left foldMore (inputText :: firstn count pieces)
                foldNow)) ->
  fillingRejected (fold_left foldMore (inputText :: pieces) foldNow) = None ->
  fillingEnded (fold_left foldMore (inputText :: pieces) foldNow)
    = Some (filling, handedBack) ->
  SameResult
    (feedPieces (scanFrom hole viewsOf onFilling
                   (MkHoleProgress foldNow textRead) inputText) pieces)
    (onFilling filling handedBack).
Proof.
  induction pieces as [| nextPiece laterPieces laterSame];
    intros foldNow textRead inputText filling handedBack nonEmpty readsOn
      notRejected ended.
  - exact (scanFrom_ended_same foldNow textRead inputText filling
             handedBack notRejected ended).
  - apply Forall_cons_iff in nonEmpty as [nextNotEmpty laterNotEmpty].
    pose proof (readsOn 0 ltac:(simpl; lia)) as firstReadsOn.
    destruct (scanFrom_reading foldNow textRead inputText firstReadsOn)
      as [_ [_ [_ moreIs]]].
    unfold feedPieces. cbn [fold_left]. unfold feed at 2.
    rewrite (moreIs nextPiece nextNotEmpty).
    apply laterSame; [exact laterNotEmpty | | exact notRejected
                     | exact ended].
    intros count countLess.
    exact (readsOn (S count) ltac:(simpl; lia)).
Qed.

(** The scan from [foldNow], having read [textRead], on [inputText] and
    then the non-empty [pieces]: when its fold reads on after the input
    and each piece but the last, and rejects after the last, the match
    fails for good, with the views of the reason, all the text the fold
    has read, and the hole's rejection. *)
Lemma scanFrom_pieces_rejected (pieces : list (list Character)) :
  forall (foldNow : FillingFold Character Filling)
         (textRead inputText reason : list Character),
  Forall (fun piece => piece <> []) pieces ->
  (forall count : nat, count < length pieces ->
     ReadsOn (fold_left foldMore (inputText :: firstn count pieces)
                foldNow)) ->
  fillingRejected (fold_left foldMore (inputText :: pieces) foldNow)
    = Some reason ->
  SameResult
    (feedPieces (scanFrom hole viewsOf onFilling
                   (MkHoleProgress foldNow textRead) inputText) pieces)
    (failedResult (viewsOf (inl reason))
       (textRead ++ concat (inputText :: pieces))
       (HoleRejected hole reason)).
Proof.
  induction pieces as [| nextPiece laterPieces laterSame];
    intros foldNow textRead inputText reason nonEmpty readsOn rejected.
  - cbn [concat]. rewrite app_nil_r.
    exact (scanFrom_rejected_same foldNow textRead inputText reason
             rejected).
  - apply Forall_cons_iff in nonEmpty as [nextNotEmpty laterNotEmpty].
    pose proof (readsOn 0 ltac:(simpl; lia)) as firstReadsOn.
    destruct (scanFrom_reading foldNow textRead inputText firstReadsOn)
      as [_ [_ [_ moreIs]]].
    unfold feedPieces. cbn [fold_left]. unfold feed at 2.
    rewrite (moreIs nextPiece nextNotEmpty).
    replace (textRead ++ concat (inputText :: nextPiece :: laterPieces))
      with ((textRead ++ inputText) ++ concat (nextPiece :: laterPieces))
      by (cbn [concat]; rewrite !app_assoc; reflexivity).
    apply laterSame; [exact laterNotEmpty | | exact rejected].
    intros count countLess.
    exact (readsOn (S count) ltac:(simpl; lia)).
Qed.

(** The scan from [foldNow], having read [textRead], on [inputText] and
    then the non-empty [pieces]: when its fold reads on after the input
    and every piece, the result is partial, with the views of the fold's
    reading. At the end of input the filling ends there: the match goes
    on as the match after it, given nothing handed back, or fails if the
    fold's reading is a reason. *)
Lemma scanFrom_pieces_reading (pieces : list (list Character)) :
  forall (foldNow : FillingFold Character Filling)
         (textRead inputText : list Character),
  Forall (fun piece => piece <> []) pieces ->
  (forall count : nat, count <= length pieces ->
     ReadsOn (fold_left foldMore (inputText :: firstn count pieces)
                foldNow)) ->
  resultViews (feedPieces (scanFrom hole viewsOf onFilling
                             (MkHoleProgress foldNow textRead) inputText)
                 pieces)
  = viewsOf (fillingSoFar (fold_left foldMore (inputText :: pieces) foldNow))
  /\ resultOutcome (feedPieces (scanFrom hole viewsOf onFilling
                                  (MkHoleProgress foldNow textRead)
                                  inputText)
                      pieces)
     = Partial
  /\ finish (feedPieces (scanFrom hole viewsOf onFilling
                           (MkHoleProgress foldNow textRead) inputText)
               pieces)
     = match fillingSoFar (fold_left foldMore (inputText :: pieces)
                             foldNow) with
       | inl reason =>
           holeFailure hole viewsOf reason
             (textRead ++ concat (inputText :: pieces))
       | inr parsed => finish (onFilling parsed [])
       end.
Proof.
  induction pieces as [| nextPiece laterPieces laterReading];
    intros foldNow textRead inputText nonEmpty readsOn.
  - pose proof (readsOn 0 ltac:(simpl; lia)) as firstReadsOn.
    cbn [concat]. rewrite app_nil_r.
    destruct (scanFrom_reading foldNow textRead inputText firstReadsOn)
      as [viewsAre [outcomeIs [finishIs _]]].
    exact (conj viewsAre (conj outcomeIs finishIs)).
  - apply Forall_cons_iff in nonEmpty as [nextNotEmpty laterNotEmpty].
    pose proof (readsOn 0 ltac:(simpl; lia)) as firstReadsOn.
    destruct (scanFrom_reading foldNow textRead inputText firstReadsOn)
      as [_ [_ [_ moreIs]]].
    unfold feedPieces. cbn [fold_left]. unfold feed at 2 4 6.
    rewrite (moreIs nextPiece nextNotEmpty).
    replace (textRead ++ concat (inputText :: nextPiece :: laterPieces))
      with ((textRead ++ inputText) ++ concat (nextPiece :: laterPieces))
      by (cbn [concat]; rewrite !app_assoc; reflexivity).
    apply laterReading; [exact laterNotEmpty |].
    intros count countLe.
    exact (readsOn (S count) ltac:(simpl; lia)).
Qed.

(** An empty hole read in pieces, its fold ending: the fold [holeFold],
    which reads pieces as their text at once, reads on after [firstText]
    and each of the first pieces of [pieces] but the last, and ends after
    the last, with [filling], handing back [handedBack], and without
    rejecting. The match goes on with the match after the filling, and
    the later pieces. Not rejecting is needed: a fold that rejects and
    ends on every text reads pieces as at once, and the scan, which looks
    at the rejection first, fails. *)
Lemma scan_pieces_ended (holeFold : FillingFold Character Filling)
    (firstText : list Character) (pieces laterPieces : list (list Character))
    (filling : Filling) (handedBack : list Character) :
  ReadsPiecesAtOnce holeFold ->
  Forall (fun piece => piece <> []) pieces ->
  (forall count : nat, count < length pieces ->
     ReadsOn (foldMore holeFold (firstText ++ concat (firstn count pieces))))
  -> fillingRejected (foldMore holeFold (firstText ++ concat pieces)) = None
  -> fillingEnded (foldMore holeFold (firstText ++ concat pieces))
     = Some (filling, handedBack)
  -> SameResult
       (feedPieces (scanFrom hole viewsOf onFilling
                      (MkHoleProgress holeFold []) firstText)
          (pieces ++ laterPieces))
       (feedPieces (onFilling filling handedBack) laterPieces).
Proof.
  intros readsAtOnce nonEmpty readsOn notRejected ended.
  rewrite feedPieces_app. apply sameResult_feedPieces.
  destruct (readsAtOnce (firstText :: pieces)) as [_ [rejectedIs endedIs]].
  apply scanFrom_pieces_ended; [exact nonEmpty | | | ].
  - intros count countLess.
    destruct (readsAtOnce (firstText :: firstn count pieces))
      as [_ [rejectedThen endedThen]].
    destruct (readsOn count countLess) as [notRejectedThen notEndedThen].
    split; [rewrite rejectedThen | rewrite endedThen]; assumption.
  - rewrite rejectedIs. exact notRejected.
  - rewrite endedIs. exact ended.
Qed.

(** An empty hole read in pieces, its fold rejecting: the fold
    [holeFold], which reads pieces as their text at once, reads on after
    [firstText] and each of the first pieces of [pieces] but the last,
    and rejects after the last with [reason]. The match fails for good,
    with the views of the reason, all the text the fold has read, and the
    hole's rejection. *)
Lemma scan_pieces_rejected (holeFold : FillingFold Character Filling)
    (firstText reason : list Character)
    (pieces laterPieces : list (list Character)) :
  ReadsPiecesAtOnce holeFold ->
  Forall (fun piece => piece <> []) pieces ->
  (forall count : nat, count < length pieces ->
     ReadsOn (foldMore holeFold (firstText ++ concat (firstn count pieces))))
  -> fillingRejected (foldMore holeFold (firstText ++ concat pieces))
     = Some reason
  -> SameResult
       (feedPieces (scanFrom hole viewsOf onFilling
                      (MkHoleProgress holeFold []) firstText)
          (pieces ++ laterPieces))
       (failedResult (viewsOf (inl reason)) (firstText ++ concat pieces)
          (HoleRejected hole reason)).
Proof.
  intros readsAtOnce nonEmpty readsOn rejected.
  rewrite feedPieces_app,
    <- (feedPieces_failed (viewsOf (inl reason)) _ _ laterPieces).
  apply sameResult_feedPieces.
  destruct (readsAtOnce (firstText :: pieces)) as [_ [rejectedIs _]].
  apply (scanFrom_pieces_rejected pieces holeFold [] firstText reason);
    [exact nonEmpty | | rewrite rejectedIs; exact rejected].
  intros count countLess.
  destruct (readsAtOnce (firstText :: firstn count pieces))
    as [_ [rejectedThen endedThen]].
  destruct (readsOn count countLess) as [notRejectedThen notEndedThen].
  split; [rewrite rejectedThen | rewrite endedThen]; assumption.
Qed.

(** An empty hole read in pieces, its fold reading on: the fold
    [holeFold], which reads pieces as their text at once, reads on after
    [firstText] and every piece of [pieces]. The result is partial, with
    the views of the fold's reading of all the text. At the end of input
    the filling ends there: the match goes on as the match after it,
    given nothing handed back, or fails if the fold's reading is a
    reason. *)
Lemma scan_pieces_reading (holeFold : FillingFold Character Filling)
    (firstText : list Character) (pieces : list (list Character)) :
  ReadsPiecesAtOnce holeFold ->
  Forall (fun piece => piece <> []) pieces ->
  (forall count : nat, count <= length pieces ->
     ReadsOn (foldMore holeFold (firstText ++ concat (firstn count pieces))))
  -> let incResult : IncResult Text Filling Character :=
       feedPieces (scanFrom hole viewsOf onFilling
                     (MkHoleProgress holeFold []) firstText) pieces in
     resultViews incResult
     = viewsOf (fillingSoFar (foldMore holeFold (firstText ++ concat pieces)))
     /\ resultOutcome incResult = Partial
     /\ finish incResult
        = match fillingSoFar (foldMore holeFold
                                (firstText ++ concat pieces)) with
          | inl reason =>
              holeFailure hole viewsOf reason (firstText ++ concat pieces)
          | inr parsed => finish (onFilling parsed [])
          end.
Proof.
  intros readsAtOnce nonEmpty readsOn incResult.
  destruct (readsAtOnce (firstText :: pieces)) as [soFarIs [_ _]].
  destruct (scanFrom_pieces_reading pieces holeFold [] firstText nonEmpty)
    as [viewsAre [outcomeIs finishIs]].
  - intros count countLe.
    destruct (readsAtOnce (firstText :: firstn count pieces))
      as [_ [rejectedThen endedThen]].
    destruct (readsOn count countLe) as [notRejectedThen notEndedThen].
    split; [rewrite rejectedThen | rewrite endedThen]; assumption.
  - rewrite soFarIs in viewsAre, finishIs.
    exact (conj viewsAre (conj outcomeIs finishIs)).
Qed.

End ScanPieces.

(** ** Worked examples

    Over [ascii] characters and [string] text, with fillings as lists of
    characters, the fillings of the tests' delimited fold. Each is also
    evaluated against the Haskell library, with the same expected
    value. *)

Module MatcherFunctionExamples.
Import FoldExamples Ascii String.
Local Open Scope string_scope.
Local Open Scope N_scope.

(** Strings read as input, and input read back as strings. *)
#[export] Instance stringTextLike : TextLike string ascii := {
  toCharacters := list_ascii_of_string;
  fromCharacters := string_of_list_ascii
}.

(** Fillings as lists of characters, which stand as the string they
    make. *)
#[export] Instance asciiListHoleFilling : HoleFilling string (list ascii) := {
  fillingToText := string_of_list_ascii
}.

(** [HoleyExp.Matcher]'s schema: [ab], an empty hole 1, [.], and hole 2
    filled with [y]. *)
Definition exampleSchema : HExp string (list ascii) :=
  chunk "ab" +> empty 1 +> chunk "." +> filled 2 (textOf "y").

(** Every hole's fold: the tests' delimited fold, ending at [.]. *)
Definition dotFold (hole : HoleIndex) : FillingFold ascii (list ascii) :=
  delimitedFold pastDelimiterReason (fun _ => None) (textOf ".").

(** The match on [exampleSchema], from the first input. *)
Definition exampleMatch : list ascii -> IncResult string (list ascii) ascii :=
  matchIncrementalWith exampleSchema dotFold.

(** The props of a view, with the fillings as strings. *)
Definition viewProps (view : HExp string (list ascii))
  : list HoleIndex * list (HoleIndex * string)
    * list (HoleIndex * string) :=
  propsView (fmap string_of_list_ascii view).

(** [abx.y] matches the schema, with hole 1 filled with [x]. *)
Example whole_input_done :
  (resultOutcome (exampleMatch (textOf "abx.y")),
   viewProps (fst (resultViews (exampleMatch (textOf "abx.y")))))
  = (Done [], ([], [(1, "x"); (2, "y")], [])).
Proof. reflexivity. Qed.

(** The same input in the pieces [a], [bx] and [.y] gives the same
    result. *)
Example pieces_done :
  resultOutcome
    (feedPieces (exampleMatch (textOf "a")) [textOf "bx"; textOf ".y"])
  = Done [].
Proof. reflexivity. Qed.

(** While hole 1 reads [x], it is filled with [x] in the prefix view. *)
Example partial_in_a_hole :
  (resultOutcome (exampleMatch (textOf "abx")),
   viewProps (snd (resultViews (exampleMatch (textOf "abx")))))
  = (Partial, ([], [(1, "x")], [])).
Proof. reflexivity. Qed.

(** [ax] whole fails at the start: all of it unread, all of [ab]
    wanted. *)
Example whole_input_fails :
  resultOutcome (exampleMatch (textOf "ax"))
  = Failed (textOf "ax") (ExpectedLiteral (textOf "ab")).
Proof. reflexivity. Qed.

(** [ax] in the pieces [a] and [x] fails at [x]: only [x] unread, only
    [b] wanted, and the prefix view is the [a] read. *)
Example pieces_fail_later :
  (resultOutcome (feed (exampleMatch (textOf "a")) (textOf "x")),
   structure (snd (resultViews (feed (exampleMatch (textOf "a"))
                                  (textOf "x")))))
  = (Failed (textOf "x") (ExpectedLiteral (textOf "b")), IChunk "a").
Proof. reflexivity. Qed.

(** An empty hole read in pieces, its fold ending inside a piece: after
    [ab], the piece [x.y] ends hole 1 at the [.], handing back [.y],
    and the match is done. *)
Example hole_ends_inside_a_piece :
  resultOutcome (feedPieces (exampleMatch (textOf "ab")) [textOf "x.y"])
  = Done [].
Proof. reflexivity. Qed.

(** Every hole's fold: the tests' delimited fold, ending at [.] and
    rejecting [z]. *)
Definition dotFoldNoZ (hole : HoleIndex) : FillingFold ascii (list ascii) :=
  delimitedFold pastDelimiterReason (forbiddenRejection (textOf "z"))
    (textOf ".").

(** An empty hole read in pieces, its fold rejecting in a later piece:
    after [abx], the piece [yz] brings a [z]. The match fails with all
    the text the fold has read, [xyz], and the hole's rejection. *)
Example hole_rejects_in_a_later_piece :
  resultOutcome
    (feedPieces (matchIncrementalWith exampleSchema dotFoldNoZ (textOf "abx"))
       [textOf "yz"])
  = Failed (textOf "xyz") (HoleRejected 1 (textOf "z")).
Proof. reflexivity. Qed.

(** An empty hole read in pieces, its fold still reading at the end of
    input: the filling ends there, with [x], and the match goes on with
    nothing, so the literal [.] after the hole fails at the end of
    input. *)
Example hole_reading_at_the_end :
  resultOutcome (finish (exampleMatch (textOf "abx")))
  = Failed [] (EndBeforeLiteral (textOf ".")).
Proof. reflexivity. Qed.

End MatcherFunctionExamples.
