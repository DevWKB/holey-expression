(** * Every fed text is a suffix of a piece: the steps

    The matcher feeds a hole's fold the rest of the text the fold starts
    on, then each later piece of input whole. When every empty hole is
    read by the tests' delimited fold of its first delimiter, every text
    a fold is fed is empty or a suffix of one piece. A guarded fold
    ([guardedFold]), which rejects any other text, makes the claim one
    about results: the match with guarded folds agrees with the match
    with the plain ones.

    This file proves the steps the walk over a schema is made of:
    - the delimited fold, once it ends, hands back its delimiter, then a
      suffix of the chunk that completed it ([delimitedFold_hands_back]);
    - a literal, on an input that is a suffix of a piece or the delimiter
      still pending followed by one, hands its continuation such an input,
      with what is left of the delimiter pending ([lit_agrees]);
    - a hole whose fold hands back as the delimited fold does gives the
      same results guarded and plain, when it starts on a suffix of a
      piece and its continuations agree ([scanFrom_agrees]).

    Agreement is the same views and the same outcome after any further
    pieces that are each empty or a suffix of a piece ([AgreeOnPieces]).
    It is weaker than [SameResult], which also compares two results under
    further texts that are suffixes of no piece; there a guard rejects
    and the plain fold reads on.

    Type parameters: [Text] is the type of the text between holes,
    [Filling] the type of the fillings, and [Character] the type of the
    characters of the input. *)

From Stdlib Require Import List Arith Lia.
From HoleyExp Require Import HExp Folds MatcherFunction.
Import ListNotations.

(** ** The delimited fold's hand-back *)

Section HandBack.
Context {Character : Type} `{CharacterEq Character}.

(** Every fold [holeFold] reaches without ending, fed a chunk on which it
    ends, hands back [delimiterText], then a suffix of that chunk. The
    tests' delimited fold does so with its own delimiter; a fold that
    hands back text it read in earlier chunks does not. [Filling] is the
    type of the fillings. *)
Definition HandsBackAfter {Filling : Type} (delimiterText : list Character)
    (holeFold : FillingFold Character Filling) : Prop :=
  forall (earlier : list (list Character)) (chunk : list Character)
         (filling : Filling) (handedBack : list Character),
  fillingEnded (fold_left foldMore earlier holeFold) = None ->
  fillingEnded (foldMore (fold_left foldMore earlier holeFold) chunk)
    = Some (filling, handedBack) ->
  exists afterDelimiter : list Character,
    handedBack = delimiterText ++ afterDelimiter
    /\ IsSuffix afterDelimiter chunk.

(** A fold that hands back so still does after reading more. *)
Lemma handsBackAfter_more {Filling : Type} (delimiterText : list Character)
    (holeFold : FillingFold Character Filling) (fedText : list Character) :
  HandsBackAfter delimiterText holeFold ->
  HandsBackAfter delimiterText (foldMore holeFold fedText).
Proof.
  intros handsBack earlier. exact (handsBack (fedText :: earlier)).
Qed.

(** The delimiter is read in [textSoFar ++ chunk] but not in
    [textSoFar]: what follows the text before the delimiter is the
    delimiter, then a suffix of [chunk]. The delimiter can't end in
    [textSoFar], since it would have been read there. *)
Lemma delimiterSplit_hands_back (delimiterText textSoFar chunk
                                 : list Character) :
  delimiterRead delimiterText textSoFar = false ->
  delimiterRead delimiterText (textSoFar ++ chunk) = true ->
  exists afterDelimiter : list Character,
    snd (delimiterSplit delimiterText (textSoFar ++ chunk))
    = delimiterText ++ afterDelimiter
    /\ IsSuffix afterDelimiter chunk.
Proof.
  unfold delimiterRead, delimiterSplit.
  destruct delimiterText as [| delimiterHead delimiterRest];
    [discriminate |].
  intros notReadBefore readNow.
  destruct (snd (breakOn (delimiterHead :: delimiterRest) textSoFar))
    as [| fromHead fromRest] eqn:fromBefore; [| discriminate].
  pose proof (breakOn_from (delimiterHead :: delimiterRest)
                (textSoFar ++ chunk)) as fromNow.
  pose proof (breakOn_join (delimiterHead :: delimiterRest)
                (textSoFar ++ chunk)) as joinNow.
  destruct (snd (breakOn (delimiterHead :: delimiterRest)
                   (textSoFar ++ chunk)))
    as [| nowHead nowRest]; [discriminate |].
  destruct fromNow as [isNil | [afterDelimiter fromIs]]; [discriminate |].
  exists afterDelimiter. split; [exact fromIs |].
  rewrite fromIs in joinNow.
  remember (fst (breakOn (delimiterHead :: delimiterRest)
                   (textSoFar ++ chunk))) as beforeDelimiter.
  (* With no delimiter read in it, [textSoFar] is all text before one. *)
  pose proof (breakOn_join (delimiterHead :: delimiterRest) textSoFar)
    as joinBefore.
  rewrite fromBefore, app_nil_r in joinBefore.
  destruct (Nat.le_gt_cases
              (length (beforeDelimiter ++ delimiterHead :: delimiterRest))
              (length textSoFar)) as [endsBefore | endsAfter].
  - (* The delimiter would occur whole in [textSoFar]. *)
    exfalso.
    assert (inText : IsPrefix (beforeDelimiter ++ delimiterHead
                                 :: delimiterRest) textSoFar).
    { apply (isPrefix_by_length _ _ (textSoFar ++ chunk));
        [| exists chunk; reflexivity | exact endsBefore].
      exists afterDelimiter. rewrite joinNow, app_assoc. reflexivity. }
    destruct inText as [afterInText textIs].
    assert (starts : isPrefixOf (delimiterHead :: delimiterRest)
                       ((delimiterHead :: delimiterRest) ++ afterInText)
                     = true)
      by (apply isPrefixOf_spec; exists afterInText; reflexivity).
    rewrite (breakOn_first (delimiterHead :: delimiterRest) textSoFar
               beforeDelimiter) in starts; [discriminate | |].
    + rewrite textIs, <- app_assoc. reflexivity.
    + rewrite <- joinBefore, textIs, !length_app. simpl. lia.
  - (* The delimiter ends in [chunk], so what follows it is in [chunk]. *)
    assert (textFirst : IsPrefix textSoFar
                          (beforeDelimiter ++ delimiterHead :: delimiterRest)).
    { apply (isPrefix_by_length _ _ (textSoFar ++ chunk));
        [exists chunk; reflexivity | | lia].
      exists afterDelimiter. rewrite joinNow, app_assoc. reflexivity. }
    destruct textFirst as [chunkStart startIs].
    exists chunkStart.
    rewrite app_assoc, startIs, <- app_assoc in joinNow.
    exact (app_inv_head _ _ _ joinNow).
Qed.

(** The delimited fold, having read [textSoFar], hands back its
    delimiter, then a suffix of the chunk that completed it, with any
    rejection and any reason for its whole reading. *)
Lemma readFrom_hands_back (pastDelimiter : list Character)
    (rejection : list Character -> option (list Character))
    (delimiterText textSoFar : list Character) :
  HandsBackAfter delimiterText
    (readFrom pastDelimiter rejection delimiterText textSoFar).
Proof.
  intros earlier. revert textSoFar.
  induction earlier as [| earlierChunk laterChunks laterHandsBack];
    intros textSoFar chunk filling handedBack; cbn [fold_left];
    intros notEnded ended.
  - pose proof (readFrom_outputs pastDelimiter rejection delimiterText
                  textSoFar) as outputsBefore.
    pose proof (readFrom_outputs pastDelimiter rejection delimiterText
                  (textSoFar ++ chunk)) as outputsNow.
    unfold foldOutputs in outputsBefore, outputsNow.
    rewrite readFrom_more in ended.
    destruct (rejection (certainText delimiterText textSoFar))
      as [reason |]; [discriminate ended |].
    destruct (delimiterRead delimiterText textSoFar) eqn:readBefore.
    + apply (f_equal snd) in outputsBefore. cbn [snd] in outputsBefore.
      rewrite notEnded in outputsBefore. discriminate.
    + rewrite ended in outputsNow.
      destruct (rejection (certainText delimiterText (textSoFar ++ chunk)));
        [discriminate outputsNow |].
      destruct (delimiterRead delimiterText (textSoFar ++ chunk))
        eqn:readNow; [| discriminate outputsNow].
      apply (f_equal snd) in outputsNow. cbn [snd] in outputsNow.
      injection outputsNow as _ handedIs. subst handedBack.
      exact (delimiterSplit_hands_back delimiterText textSoFar chunk
               readBefore readNow).
  - revert notEnded ended. rewrite readFrom_more.
    destruct (rejection (certainText delimiterText textSoFar))
      as [reason |].
    + unfold rejectedFold. rewrite rejectedWith_reached.
      intros _ ended. discriminate ended.
    + destruct (delimiterRead delimiterText textSoFar).
      * rewrite endedFold_reached. intros notEnded _. discriminate notEnded.
      * exact (laterHandsBack (textSoFar ++ earlierChunk) chunk filling
                 handedBack).
Qed.

(** The tests' delimited fold hands back its delimiter, then a suffix of
    the chunk that completed it. *)
Lemma delimitedFold_hands_back (pastDelimiter : list Character)
    (rejection : list Character -> option (list Character))
    (delimiterText : list Character) :
  HandsBackAfter delimiterText
    (delimitedFold pastDelimiter rejection delimiterText).
Proof. apply readFrom_hands_back. Qed.

End HandBack.

(** ** Agreement on pieces *)

Section FedSuffixes.
Context {Text Filling Character : Type} `{CharacterEq Character}.

(** The input's pieces. *)
Variable inputPieces : list (list Character).

(** [text] is empty, or a suffix of one of the input's pieces. *)
Definition IsPieceSuffix (text : list Character) : Prop :=
  text = [] \/ exists piece : list Character,
                 In piece inputPieces /\ IsSuffix text piece.

(** A suffix of a piece's suffix is one too. *)
Lemma isPieceSuffix_suffix (shorter longer : list Character) :
  IsSuffix shorter longer -> IsPieceSuffix longer -> IsPieceSuffix shorter.
Proof.
  intros [before longerIs] [longerNil | [piece [pieceIn [pieceBefore
                                                          pieceIs]]]].
  - left. rewrite longerNil in longerIs. symmetry in longerIs.
    apply app_eq_nil in longerIs as [_ shorterNil]. exact shorterNil.
  - right. exists piece. split; [exact pieceIn |].
    exists (pieceBefore ++ before). rewrite pieceIs, longerIs, app_assoc.
    reflexivity.
Qed.

(** The input [inputText], given while [pendingDelimiter] is still to be
    read: empty or a suffix of a piece, or the delimiter followed by one.
    A hole's fold hands on the second, and the empty text at the end of
    input. *)
Definition PendingInput (pendingDelimiter inputText : list Character)
  : Prop :=
  IsPieceSuffix inputText
  \/ exists afterDelimiter : list Character,
       inputText = pendingDelimiter ++ afterDelimiter
       /\ IsPieceSuffix afterDelimiter.

(** With no pending delimiter, an input is pending when it is empty or a
    suffix of a piece. *)
Lemma pendingInput_nil (inputText : list Character) :
  PendingInput [] inputText <-> IsPieceSuffix inputText.
Proof.
  split; [| intros isSuffix; left; exact isSuffix].
  intros [isSuffix | [afterDelimiter [inputIs afterSuffix]]];
    [exact isSuffix | subst inputText; exact afterSuffix].
Qed.

(** An input that is empty or a suffix of a piece is pending after any
    delimiter. *)
Lemma pendingInput_of_pieceSuffix (pendingDelimiter inputText
                                   : list Character) :
  IsPieceSuffix inputText -> PendingInput pendingDelimiter inputText.
Proof. intros isSuffix. left. exact isSuffix. Qed.

(** The end of input is pending after any delimiter. *)
Lemma pendingInput_no_input (pendingDelimiter : list Character) :
  PendingInput pendingDelimiter [].
Proof. left. left. reflexivity. Qed.

(** The results [resultGuarded] and [resultPlain] agree after any further
    pieces that are each empty or a suffix of a piece: the same views and
    the same outcome. *)
Definition AgreeOnPieces
    (resultGuarded resultPlain : IncResult Text Filling Character) : Prop :=
  forall further : list (list Character),
    Forall IsPieceSuffix further ->
    resultViews (feedPieces resultGuarded further)
    = resultViews (feedPieces resultPlain further)
    /\ resultOutcome (feedPieces resultGuarded further)
       = resultOutcome (feedPieces resultPlain further).

(** Every result agrees with itself. *)
Lemma agreeOnPieces_refl (incResult : IncResult Text Filling Character) :
  AgreeOnPieces incResult incResult.
Proof. intros further _. split; reflexivity. Qed.

(** Results the same as two that agree agree too. *)
Lemma sameResult_agree
    (resultGuarded guardedSame resultPlain plainSame
     : IncResult Text Filling Character) :
  SameResult resultGuarded guardedSame -> SameResult resultPlain plainSame ->
  AgreeOnPieces guardedSame plainSame ->
  AgreeOnPieces resultGuarded resultPlain.
Proof.
  intros guardedIs plainIs agree further fedSuffixes.
  destruct (guardedIs further) as [guardedViews guardedOutcome].
  destruct (plainIs further) as [plainViews plainOutcome].
  destruct (agree further fedSuffixes) as [sameViews sameOutcome].
  split; congruence.
Qed.

(** ** A literal *)

(** A literal from [progress], on [inputText], before two continuations
    that agree on every input [allowedRest] allows. If the literal is
    read whole in [inputText], the input after it is allowed; and every
    input that is empty or a suffix of a piece is allowed, for the literal
    read in a later piece. Then the two literals agree. Without the first
    hypothesis, the continuations can be given an input on which they
    differ. *)
Lemma literalFrom_agrees (allowedRest : list Character -> Prop)
    (view : list Character -> HExp Text Filling * HExp Text Filling)
    (onRestGuarded onRestPlain
     : list Character -> IncResult Text Filling Character) :
  (forall text : list Character, IsPieceSuffix text -> allowedRest text) ->
  (forall restInput : list Character, allowedRest restInput ->
     AgreeOnPieces (onRestGuarded restInput) (onRestPlain restInput)) ->
  forall (progress : LiteralProgress Character) (inputText : list Character),
  (forall restInput : list Character,
     inputText = literalWanted progress ++ restInput ->
     allowedRest restInput) ->
  AgreeOnPieces (literalFrom view onRestGuarded progress inputText)
    (literalFrom view onRestPlain progress inputText).
Proof.
  intros suffixAllowed restsAgree progress inputText restAllowed further
    fedSuffixes.
  revert progress inputText restAllowed fedSuffixes.
  induction further as [| nextPiece laterPieces laterAgree];
    intros [readSoFar wanted] inputText restAllowed fedSuffixes;
    cbn [literalWanted] in restAllowed;
    destruct (isPrefixOf wanted inputText) eqn:starts.
  1, 3:
    (* The literal is read whole in the input. *)
    apply isPrefixOf_spec in starts as [restInput inputIs];
    subst inputText;
    refine (sameResult_agree _ _ _ _
              (literalFrom_read view onRestGuarded readSoFar wanted
                 restInput)
              (literalFrom_read view onRestPlain readSoFar wanted restInput)
              _ _ fedSuffixes);
    apply restsAgree, restAllowed; reflexivity.
  all: destruct (isPrefixOf inputText wanted) eqn:inside.
  2, 4:
    (* The input breaks the literal. *)
    assert (notStarting : ~ IsPrefix wanted inputText)
      by (rewrite <- isPrefixOf_spec, starts; discriminate);
    assert (notInside : ~ IsPrefix inputText wanted)
      by (rewrite <- isPrefixOf_spec, inside; discriminate);
    exact (sameResult_agree _ _ _ _
             (literalFrom_failed view onRestGuarded readSoFar wanted
                inputText notStarting notInside)
             (literalFrom_failed view onRestPlain readSoFar wanted
                inputText notStarting notInside)
             (agreeOnPieces_refl _) _ fedSuffixes).
  all:
    (* The input is a proper prefix of what is wanted. *)
    apply isPrefixOf_spec in inside as [wantedNow wantedIs];
    subst wanted;
    assert (wantedNotEmpty : wantedNow <> [])
      by (intros wantedNil; subst wantedNow; rewrite app_nil_r in starts;
          rewrite (proj2 (isPrefixOf_spec inputText inputText)
                     (ex_intro _ [] (eq_sym (app_nil_r inputText))))
            in starts;
          discriminate);
    destruct (literalFrom_partial view onRestGuarded readSoFar inputText
                wantedNow wantedNotEmpty)
      as [guardedViews [guardedOutcome [guardedEnd guardedMore]]];
    destruct (literalFrom_partial view onRestPlain readSoFar inputText
                wantedNow wantedNotEmpty)
      as [plainViews [plainOutcome [plainEnd plainMore]]].
  - cbn [feedPieces fold_left]. split; congruence.
  - rewrite !feedPieces_cons.
    destruct nextPiece as [| nextHead nextRest].
    + rewrite guardedEnd, plainEnd, !feedPieces_failed. split; reflexivity.
    + rewrite guardedMore, plainMore by discriminate.
      apply Forall_cons_iff in fedSuffixes as [nextSuffix laterSuffixes].
      apply laterAgree; [| exact laterSuffixes].
      cbn [literalWanted]. intros restInput nextIs.
      apply suffixAllowed, (isPieceSuffix_suffix restInput
                              (nextHead :: nextRest));
        [exists wantedNow; exact nextIs | exact nextSuffix].
Qed.

(** A literal [literal], on an input pending [pendingDelimiter], before
    two continuations that agree on every input pending what is left of
    the delimiter once the literal is read. Then the two literals agree,
    whatever the literal: on the delimiter followed by a suffix of a
    piece, a literal that starts the delimiter leaves the rest of it
    pending, one that the delimiter starts leaves nothing pending, and
    any other fails at once. *)
Lemma lit_agrees (literal pendingDelimiter : list Character)
    (view : list Character -> HExp Text Filling * HExp Text Filling)
    (onRestGuarded onRestPlain
     : list Character -> IncResult Text Filling Character) :
  (forall restInput : list Character,
     PendingInput (skipn (length literal) pendingDelimiter) restInput ->
     AgreeOnPieces (onRestGuarded restInput) (onRestPlain restInput)) ->
  forall inputText : list Character,
  PendingInput pendingDelimiter inputText ->
  AgreeOnPieces (lit literal view onRestGuarded inputText)
    (lit literal view onRestPlain inputText).
Proof.
  intros restsAgree inputText pending.
  apply (literalFrom_agrees
           (PendingInput (skipn (length literal) pendingDelimiter)));
    [intros text; apply pendingInput_of_pieceSuffix | exact restsAgree |].
  cbn [literalWanted]. intros restInput inputIs.
  destruct pending
    as [inputSuffix | [afterDelimiter [inputDelimited afterSuffix]]].
  - (* What follows the literal in a piece's suffix is one too. *)
    apply pendingInput_of_pieceSuffix.
    apply (isPieceSuffix_suffix restInput inputText);
      [exists literal; exact inputIs | exact inputSuffix].
  - destruct (Nat.le_gt_cases (length literal) (length pendingDelimiter))
      as [literalShorter | literalLonger].
    + (* The literal starts the delimiter: the rest of it stays
         pending. *)
      destruct (isPrefix_by_length literal pendingDelimiter inputText
                  (ex_intro _ restInput inputIs)
                  (ex_intro _ afterDelimiter inputDelimited) literalShorter)
        as [pendingAfter pendingIs].
      subst pendingDelimiter.
      rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn].
      right. exists afterDelimiter. split; [| exact afterSuffix].
      rewrite inputIs, <- app_assoc in inputDelimited.
      exact (app_inv_head _ _ _ inputDelimited).
    + (* The delimiter starts the literal: what follows the literal
         follows the delimiter. *)
      destruct (isPrefix_by_length pendingDelimiter literal inputText
                  (ex_intro _ afterDelimiter inputDelimited)
                  (ex_intro _ restInput inputIs) ltac:(lia))
        as [literalAfter literalIs].
      rewrite skipn_all2 by lia.
      apply (proj2 (pendingInput_nil restInput)).
      apply (isPieceSuffix_suffix restInput afterDelimiter);
        [| exact afterSuffix].
      exists literalAfter. subst literal.
      rewrite inputDelimited, <- app_assoc in inputIs.
      exact (app_inv_head _ _ _ inputIs).
Qed.

(** ** A hole *)

(** The scan of the hole [hole], guarded and plain, from the fold
    [foldNow] having read [textRead], on [inputText]. Hypotheses:
    - every input that is empty or a suffix of a piece is allowed by the
      guard. Otherwise the guard rejects the first input;
    - the continuations agree on every hand-back pending
      [delimiterText]. Otherwise they can differ on the hand-back;
    - [foldNow] has not ended. Otherwise it hands back what it held
      before [inputText]: an ended fold holding [b], with the empty
      delimiter, hands back [b] and the input;
    - [foldNow] hands back as the delimited fold of [delimiterText] does.
      Otherwise a fold that hands back all it was fed, in the pieces [ab]
      and [cd], hands back [bcd];
    - [inputText] is empty or a suffix of a piece.
    Then the guarded scan and the plain one agree. *)
Lemma scanFrom_agrees (hole : HoleIndex)
    (viewsOf : list Character + Filling
               -> HExp Text Filling * HExp Text Filling)
    (onFillingGuarded onFillingPlain
     : Filling -> list Character -> IncResult Text Filling Character)
    (isAllowedText : list Character -> bool)
    (guardReason delimiterText : list Character) :
  (forall text : list Character, IsPieceSuffix text ->
     isAllowedText text = true) ->
  (forall (filling : Filling) (handedBack : list Character),
     PendingInput delimiterText handedBack ->
     AgreeOnPieces (onFillingGuarded filling handedBack)
       (onFillingPlain filling handedBack)) ->
  forall (foldNow : FillingFold Character Filling)
         (textRead inputText : list Character),
  fillingEnded foldNow = None -> HandsBackAfter delimiterText foldNow ->
  IsPieceSuffix inputText ->
  AgreeOnPieces
    (scanFrom hole viewsOf onFillingGuarded
       (MkHoleProgress (guardedFold isAllowedText guardReason foldNow)
          textRead)
       inputText)
    (scanFrom hole viewsOf onFillingPlain (MkHoleProgress foldNow textRead)
       inputText).
Proof.
  intros suffixAllowed fillingsAgree foldNow textRead inputText notEnded
    handsBack inputSuffix further fedSuffixes.
  revert foldNow textRead inputText notEnded handsBack inputSuffix
    fedSuffixes.
  induction further as [| nextPiece laterPieces laterAgree];
    intros foldNow textRead inputText notEnded handsBack inputSuffix
      fedSuffixes;
    pose proof (guardedFold_allowed isAllowedText guardReason foldNow
                  inputText (suffixAllowed inputText inputSuffix))
      as guardedIs;
    destruct (fillingRejected (foldMore foldNow inputText))
      as [reason |] eqn:rejected.
  1, 3:
    (* The fold rejects the input, guarded or not. *)
    refine (sameResult_agree _ _ _ _
              (scanFrom_rejected_same hole viewsOf onFillingGuarded _
                 textRead inputText reason _)
              (scanFrom_rejected_same hole viewsOf onFillingPlain foldNow
                 textRead inputText reason rejected)
              (agreeOnPieces_refl _) _ fedSuffixes);
    rewrite guardedIs; exact rejected.
  all: destruct (fillingEnded (foldMore foldNow inputText))
         as [[filling handedBack] |] eqn:ended.
  1, 3:
    (* The fold ends on the input, handing back the delimiter, then a
       suffix of the input. *)
    destruct (handsBack [] inputText filling handedBack notEnded ended)
      as [afterDelimiter [handedIs afterSuffix]];
    refine (sameResult_agree _ _ _ _
              (scanFrom_ended_same hole viewsOf onFillingGuarded _
                 textRead inputText filling handedBack _ _)
              (scanFrom_ended_same hole viewsOf onFillingPlain foldNow
                 textRead inputText filling handedBack rejected ended)
              _ _ fedSuffixes);
    [rewrite guardedIs; exact rejected | rewrite guardedIs; exact ended |];
    apply fillingsAgree; right; exists afterDelimiter;
    split; [exact handedIs |];
    exact (isPieceSuffix_suffix afterDelimiter inputText afterSuffix
             inputSuffix).
  all:
    (* The fold reads on. *)
    assert (plainReadsOn : ReadsOn (foldMore foldNow inputText))
      by (split; assumption);
    assert (guardedReadsOn :
      ReadsOn (foldMore (guardedFold isAllowedText guardReason foldNow)
                 inputText))
      by (rewrite guardedIs; split; assumption);
    assert (sameSoFar :
      fillingSoFar (foldMore (guardedFold isAllowedText guardReason foldNow)
                      inputText)
      = fillingSoFar (foldMore foldNow inputText))
      by (rewrite guardedIs; reflexivity);
    destruct (scanFrom_reading hole viewsOf onFillingGuarded _ textRead
                inputText guardedReadsOn)
      as [guardedViews [guardedOutcome [guardedEnd guardedMore]]];
    destruct (scanFrom_reading hole viewsOf onFillingPlain foldNow textRead
                inputText plainReadsOn)
      as [plainViews [plainOutcome [plainEnd plainMore]]];
    rewrite sameSoFar in guardedViews, guardedEnd;
    rewrite guardedIs in guardedMore.
  - cbn [feedPieces fold_left]. split; congruence.
  - rewrite !feedPieces_cons.
    destruct nextPiece as [| nextHead nextRest].
    + (* The end of input ends the filling there. *)
      unfold finish, feed in guardedEnd, plainEnd.
      rewrite guardedEnd, plainEnd.
      destruct (fillingSoFar (foldMore foldNow inputText))
        as [reason | parsed]; [split; reflexivity |].
      rewrite <- !feedPieces_cons.
      apply fillingsAgree; [apply pendingInput_no_input | exact fedSuffixes].
    + rewrite guardedMore, plainMore by discriminate.
      apply Forall_cons_iff in fedSuffixes as [nextSuffix laterSuffixes].
      apply laterAgree;
        [exact ended | apply handsBackAfter_more, handsBack | exact nextSuffix
        | exact laterSuffixes].
Qed.

End FedSuffixes.
