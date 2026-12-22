(** * Input text and filling folds

    The text the matcher reads, and the folds that read a hole's filling
    from it: a translation of the library's [FillingFold], [runFold] and
    the builders [rejectedWith], [rejectedFold] and [endedFold], of
    [Data.HoleyExp.HExpInternal], and of the tests' [guardedFold] and
    [delimitedFold] ([Test.Helpers]), with the fold laws of the
    library's documentation as a predicate. The delimited fold keeps the
    laws when its rejection keeps its reason as the text grows.

    The input text is a list of characters, by the axiom that the
    library's [Data.Text] is a sequence of characters. The shapes differ
    from the library's in three places:
    - a fold is a coinductive record, since a fold can read more text
      forever;
    - the characters are abstract, with decidable equality, so the
      delimited fold takes the reason its whole reading gives once it has
      ended ("read past the delimiter" in the tests) as an argument;
    - the delimited fold's local definitions ([readFrom], the split at
      the delimiter, [certain] and [heldBack]) are at the top level, for
      proofs to use, and [heldBack]'s search over the candidate lengths
      is a recursion from the longest down.

    Type parameters: [Character] is the type of the characters, and
    [Filling] the type of the fillings. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require Ascii String.
Import ListNotations.

(** Characters with decidable equality: what the input text is made
    of. *)
Class CharacterEq (Character : Type) :=
  characterEqDec : forall first second : Character,
    {first = second} + {first <> second}.

(** ** Input text *)

Section InputText.
Context {Character : Type} `{CharacterEq Character}.

(** [shorter] starts [longer]. *)
Definition IsPrefix (shorter longer : list Character) : Prop :=
  exists rest : list Character, longer = shorter ++ rest.

(** [shorter] ends [longer]. *)
Definition IsSuffix (shorter longer : list Character) : Prop :=
  exists before : list Character, longer = before ++ shorter.

(** Whether [prefix] starts [text]: the library's [isPrefixOf]. *)
Fixpoint isPrefixOf (prefix text : list Character) : bool :=
  match prefix, text with
  | [], _ => true
  | _ :: _, [] => false
  | prefixHead :: prefixRest, textHead :: textRest =>
      if characterEqDec prefixHead textHead
      then isPrefixOf prefixRest textRest
      else false
  end.

(** [text] without [prefix], if [prefix] starts it: the library's
    [stripPrefix]. *)
Fixpoint stripPrefix (prefix text : list Character)
  : option (list Character) :=
  match prefix, text with
  | [], _ => Some text
  | _ :: _, [] => None
  | prefixHead :: prefixRest, textHead :: textRest =>
      if characterEqDec prefixHead textHead
      then stripPrefix prefixRest textRest
      else None
  end.

(** The text before the first occurrence of [needle] in [text], and the
    rest, from that occurrence on; all of [text] and the empty text if
    [needle] doesn't occur. The library's [breakOn], for a non-empty
    [needle]. *)
Fixpoint breakOn (needle text : list Character)
  : list Character * list Character :=
  if isPrefixOf needle text then ([], text)
  else
    match text with
    | [] => ([], [])
    | textHead :: textRest =>
        let (beforeNeedle, fromNeedle) := breakOn needle textRest in
        (textHead :: beforeNeedle, fromNeedle)
    end.

(** The last [count] characters of [text]: the library's [takeEnd]. *)
Definition takeEnd (count : nat) (text : list Character) : list Character :=
  skipn (length text - count) text.

(** [text] without its last [count] characters: the library's
    [dropEnd]. *)
Definition dropEnd (count : nat) (text : list Character) : list Character :=
  firstn (length text - count) text.

End InputText.

(** ** Folds *)

(** Reads a hole's filling a chunk at a time: the library's
    [FillingFold]. A reason is input text, as the library's are [Text]. *)
#[projections(primitive)]
CoInductive FillingFold (Character Filling : Type) : Type :=
  MkFillingFold {
    (** The filling the text read so far makes, or why it makes none
        yet. *)
    fillingSoFar : list Character + Filling;
    (** Why no further text can make a filling, once that is so. *)
    fillingRejected : option (list Character);
    (** The filling, once the fold has ended, and the text it read past
        its end. *)
    fillingEnded : option (Filling * list Character);
    (** Read more text. *)
    foldMore : list Character -> FillingFold Character Filling
  }.
Arguments MkFillingFold {Character Filling}.
Arguments fillingSoFar {Character Filling}.
Arguments fillingRejected {Character Filling}.
Arguments fillingEnded {Character Filling}.
Arguments foldMore {Character Filling}.

(** Chunks given latest first, joined in reading order: the library's
    [concatReversed]. [Element] is the type of the chunks' elements. *)
Definition concatReversed {Element : Type} (chunks : list (list Element))
  : list Element :=
  concat (rev chunks).

Section Folds.
Context {Character Filling : Type}.

(** The three outputs of [holeFold], which the laws compare. *)
Definition foldOutputs (holeFold : FillingFold Character Filling)
  : (list Character + Filling) * option (list Character)
    * option (Filling * list Character) :=
  (fillingSoFar holeFold, fillingRejected holeFold, fillingEnded holeFold).

(** What [holeFold] makes of [text]: the library's [runFold]. *)
Definition runFold (holeFold : FillingFold Character Filling)
    (text : list Character) : list Character + Filling :=
  fillingSoFar (foldMore holeFold text).

(** The fold laws of the library's documentation, at every fold that
    [holeFold] reaches by reading [pieces], whose text is [readText], and
    for the text [more] after them: chunking doesn't matter; reading the
    empty text changes nothing; a rejection is final; an end is final; a
    fold is never both rejected and ended; and an ended fold's filling is
    what the text before its end makes. *)
Definition Lawful (holeFold : FillingFold Character Filling) : Prop :=
  forall (pieces : list (list Character)) (more : list Character),
    let readText : list Character := concat pieces in
    let reached : FillingFold Character Filling :=
      fold_left foldMore pieces holeFold in
    foldOutputs (foldMore reached more)
      = foldOutputs (foldMore holeFold (readText ++ more))
    /\ foldOutputs (foldMore reached []) = foldOutputs reached
    /\ (fillingRejected reached <> None ->
          (exists reason : list Character,
             fillingSoFar reached = inl reason)
          /\ fillingRejected (foldMore reached more) <> None)
    /\ (forall (value : Filling) (back : list Character),
          fillingEnded reached = Some (value, back) ->
          fillingEnded (foldMore reached more) = Some (value, back ++ more)
          /\ fillingRejected (foldMore reached more) = None)
    /\ (fillingRejected reached = None \/ fillingEnded reached = None)
    /\ (forall (value : Filling) (back : list Character),
          fillingEnded reached = Some (value, back) ->
          exists beforeEnd : list Character,
            readText = beforeEnd ++ back
            /\ runFold holeFold beforeEnd = inr value).

(** A fold that has rejected its filling for good with [reason], whose
    whole reading is [wholeReading]: the library's [rejectedWith]. *)
CoFixpoint rejectedWith (wholeReading : list Character + Filling)
    (reason : list Character) : FillingFold Character Filling :=
  MkFillingFold wholeReading (Some reason) None
    (fun _ => rejectedWith wholeReading reason).

(** A fold that has rejected its filling for good with [reason]: the
    library's [rejectedFold]. *)
Definition rejectedFold (reason : list Character)
  : FillingFold Character Filling :=
  rejectedWith (inl reason) reason.

(** The fold [innerFold], as long as every text it is fed satisfies
    [isAllowedText]; fed any other text, it rejects for good with
    [guardReason]: the tests' [guardedFold]. A window on the texts a
    matcher feeds a fold, which no result shows. *)
CoFixpoint guardedFold (isAllowedText : list Character -> bool)
    (guardReason : list Character)
    (innerFold : FillingFold Character Filling)
  : FillingFold Character Filling :=
  MkFillingFold (fillingSoFar innerFold) (fillingRejected innerFold)
    (fillingEnded innerFold)
    (fun fedText =>
       if isAllowedText fedText
       then guardedFold isAllowedText guardReason (foldMore innerFold fedText)
       else rejectedFold guardReason).

(** Fed an allowed text, a guarded fold is the guarded fold of what its
    inner fold becomes. *)
Lemma guardedFold_allowed (isAllowedText : list Character -> bool)
    (guardReason : list Character)
    (innerFold : FillingFold Character Filling) (fedText : list Character) :
  isAllowedText fedText = true ->
  foldMore (guardedFold isAllowedText guardReason innerFold) fedText
  = guardedFold isAllowedText guardReason (foldMore innerFold fedText).
Proof. intros allowed. simpl. rewrite allowed. reflexivity. Qed.

(** A fold that has ended with [value], whose whole reading is
    [wholeReading], having read [handedBack] past its end, latest chunk
    first: the library's [endedFold]. *)
CoFixpoint endedFold (value : Filling)
    (wholeReading : list Character + Filling)
    (handedBack : list (list Character)) : FillingFold Character Filling :=
  MkFillingFold wholeReading None (Some (value, concatReversed handedBack))
    (fun chunk => endedFold value wholeReading (chunk :: handedBack)).

End Folds.

(** ** The tests' delimited fold

    Any text up to the first occurrence of the delimiter, where the fold
    ends, handing back the delimiter and what follows it; with the empty
    delimiter, any text. It rejects as soon as the text known to be
    filling (not a possible start of the delimiter) has a rejection. *)

Section DelimitedFold.
Context {Character : Type} `{CharacterEq Character}.

(** The reason an ended fold's whole reading gives. *)
Context (pastDelimiter : list Character).
(** Why a text known to be filling is rejected, if it is. *)
Context (rejection : list Character -> option (list Character)).
(** The delimiter. *)
Context (delimiterText : list Character).

(** [textSoFar] split at the first occurrence of the delimiter: the text
    before it, and the rest; with the empty delimiter, all of the text
    and the empty text. *)
Definition delimiterSplit (textSoFar : list Character)
  : list Character * list Character :=
  match delimiterText with
  | [] => (textSoFar, [])
  | _ :: _ => breakOn delimiterText textSoFar
  end.

(** The longest of the last [candidate], [candidate - 1], …, 1
    characters of [textSoFar] that start the delimiter, or 0: the
    library's [find] over those lengths. *)
Fixpoint heldBackFrom (textSoFar : list Character) (candidate : nat)
  : nat :=
  match candidate with
  | 0 => 0
  | S shorter =>
      if isPrefixOf (takeEnd (S shorter) textSoFar) delimiterText
      then S shorter
      else heldBackFrom textSoFar shorter
  end.

(** How many characters at the end of [textSoFar] may start the
    delimiter, and so are held back: at most one fewer than the
    delimiter has. *)
Definition heldBack (textSoFar : list Character) : nat :=
  heldBackFrom textSoFar
    (Nat.min (length delimiterText - 1) (length textSoFar)).

(** The text of [textSoFar] known to be filling: the text before the
    delimiter, or the text read but its held-back end. *)
Definition certainText (textSoFar : list Character) : list Character :=
  match snd (delimiterSplit textSoFar) with
  | _ :: _ => fst (delimiterSplit textSoFar)
  | [] => dropEnd (heldBack textSoFar) textSoFar
  end.

(** Whether the fold has read the whole delimiter in [textSoFar]. *)
Definition delimiterRead (textSoFar : list Character) : bool :=
  match delimiterText, snd (delimiterSplit textSoFar) with
  | _ :: _, _ :: _ => true
  | _, _ => false
  end.

(** The fold, having read [textSoFar]. *)
CoFixpoint readFrom (textSoFar : list Character)
  : FillingFold Character (list Character) :=
  match rejection (certainText textSoFar) with
  | Some reason => rejectedFold reason
  | None =>
      if delimiterRead textSoFar
      then endedFold (fst (delimiterSplit textSoFar)) (inl pastDelimiter)
             [snd (delimiterSplit textSoFar)]
      else MkFillingFold (inr textSoFar) None None
             (fun chunk => readFrom (textSoFar ++ chunk))
  end.

(** The delimited fold: the tests' [delimitedFold]. *)
Definition delimitedFold : FillingFold Character (list Character) :=
  readFrom [].

End DelimitedFold.

(** ** Lemmas on input text *)

Section TextLemmas.
Context {Character : Type} `{CharacterEq Character}.

(** [isPrefixOf] tests [IsPrefix]. *)
Lemma isPrefixOf_spec (prefix text : list Character) :
  isPrefixOf prefix text = true <-> IsPrefix prefix text.
Proof.
  revert text.
  induction prefix as [| prefixHead prefixRest restSpec];
    intros text; simpl.
  - split; [intros _; exists text; reflexivity | reflexivity].
  - destruct text as [| textHead textRest].
    + split; [discriminate | intros [rest isNil]; discriminate].
    + destruct (characterEqDec prefixHead textHead) as [same | different].
      * subst textHead. rewrite restSpec.
        split; intros [rest isRest]; exists rest.
        -- rewrite isRest. reflexivity.
        -- injection isRest as restIs. exact restIs.
      * split; [discriminate |].
        intros [rest isRest]. injection isRest as headIs _.
        contradiction (different (eq_sym headIs)).
Qed.

(** A delimiter, split at itself, has nothing before it. *)
Lemma delimiterSplit_self (delimiterText : list Character) :
  delimiterSplit delimiterText delimiterText = ([], delimiterText).
Proof.
  unfold delimiterSplit.
  destruct delimiterText as [| delimiterHead delimiterRest];
    [reflexivity |].
  cbn [breakOn].
  assert (selfPrefix : isPrefixOf (delimiterHead :: delimiterRest)
                         (delimiterHead :: delimiterRest) = true)
    by (apply isPrefixOf_spec; exists []; rewrite app_nil_r; reflexivity).
  rewrite selfPrefix. reflexivity.
Qed.

(** [stripPrefix] gives what follows [prefix] in [text], when [prefix]
    starts [text]. *)
Lemma stripPrefix_spec (prefix text rest : list Character) :
  stripPrefix prefix text = Some rest <-> text = prefix ++ rest.
Proof.
  revert text.
  induction prefix as [| prefixHead prefixRest restSpec];
    intros text; simpl.
  - split; [intros isRest; injection isRest as restIs; congruence |].
    intros textIs. rewrite textIs. reflexivity.
  - destruct text as [| textHead textRest]; [split; discriminate |].
    destruct (characterEqDec prefixHead textHead) as [same | different].
    + subst textHead. rewrite restSpec.
      split; [intros textIs; rewrite textIs; reflexivity |].
      intros textIs. injection textIs as restIs. exact restIs.
    + split; [discriminate |].
      intros textIs. injection textIs as headIs _.
      contradiction (different (eq_sym headIs)).
Qed.

(** [stripPrefix] finds nothing when [prefix] doesn't start [text]. *)
Lemma stripPrefix_none (prefix text : list Character) :
  ~ IsPrefix prefix text -> stripPrefix prefix text = None.
Proof.
  intros notPrefix.
  destruct (stripPrefix prefix text) as [rest |] eqn:stripped;
    [| reflexivity].
  apply stripPrefix_spec in stripped.
  contradiction (notPrefix (ex_intro _ rest stripped)).
Qed.

(** A prefix of a text is a prefix of the text with more after it. *)
Lemma isPrefix_app (shorter longer more : list Character) :
  IsPrefix shorter longer -> IsPrefix shorter (longer ++ more).
Proof.
  intros [rest isRest]. exists (rest ++ more). subst longer.
  symmetry. apply app_assoc.
Qed.

(** Of two prefixes of one text, the shorter is a prefix of the
    longer. *)
Lemma isPrefix_by_length (shorter longer text : list Character) :
  IsPrefix shorter text -> IsPrefix longer text ->
  length shorter <= length longer -> IsPrefix shorter longer.
Proof.
  intros [shorterRest shorterIn] [longerRest longerIn] shorterLength.
  rewrite shorterIn in longerIn.
  apply app_eq_app in longerIn
    as [middle [[shorterIs _] | [longerIs _]]].
  - subst shorter. rewrite length_app in shorterLength.
    destruct middle as [| middleHead middleRest].
    + exists []. rewrite !app_nil_r. reflexivity.
    + simpl in shorterLength. lia.
  - exists middle. exact longerIs.
Qed.

(** If [needle] starts [text ++ more] but not [text], then [text] is a
    proper prefix of [needle]. *)
Lemma isPrefix_app_cases (needle text more : list Character) :
  IsPrefix needle (text ++ more) -> isPrefixOf needle text = false ->
  exists rest : list Character, needle = text ++ rest /\ rest <> [].
Proof.
  intros [after isAfter] notInText.
  apply app_eq_app in isAfter as [middle [[textIs _] | [needleIs _]]].
  - assert (inText : isPrefixOf needle text = true)
      by (apply isPrefixOf_spec; exists middle; exact textIs).
    rewrite inText in notInText. discriminate.
  - exists middle. split; [exact needleIs |].
    intros isNil. subst middle. rewrite app_nil_r in needleIs.
    subst needle.
    assert (inText : isPrefixOf text text = true)
      by (apply isPrefixOf_spec; exists []; symmetry; apply app_nil_r).
    rewrite inText in notInText. discriminate.
Qed.

(** A proper prefix of [wanted ++ more] is a proper prefix of [wanted],
    or [wanted] followed by a proper prefix of [more]. *)
Lemma properPrefix_app (shorter wanted more : list Character) :
  IsPrefix shorter (wanted ++ more) ->
  length shorter < length (wanted ++ more) ->
  (IsPrefix shorter wanted /\ length shorter < length wanted)
  \/ (exists moreRead : list Character,
        shorter = wanted ++ moreRead /\ IsPrefix moreRead more
        /\ length moreRead < length more).
Proof.
  intros [after isAfter] shorterLength.
  rewrite length_app in shorterLength.
  apply app_eq_app in isAfter
    as [middle [[wantedIs afterIs] | [shorterIs moreIs]]].
  - (* [shorter] ends inside [wanted], or at its end. *)
    destruct middle as [| middleHead middleTail].
    + right. exists []. rewrite app_nil_r in wantedIs. subst wanted.
      split; [symmetry; apply app_nil_r |].
      split; [exists more; reflexivity | simpl; lia].
    + left. split; [exists (middleHead :: middleTail); exact wantedIs |].
      rewrite wantedIs, length_app. simpl. lia.
  - (* [shorter] runs on into [more]. *)
    right. exists middle.
    split; [exact shorterIs |].
    split; [exists after; exact moreIs |].
    rewrite shorterIs, length_app in shorterLength. lia.
Qed.

(** The two parts of [breakOn] join to the text. *)
Lemma breakOn_join (needle text : list Character) :
  text = fst (breakOn needle text) ++ snd (breakOn needle text).
Proof.
  induction text as [| textHead textRest restJoin]; simpl;
    destruct (isPrefixOf needle _); try reflexivity.
  destruct (breakOn needle textRest) as [beforeNeedle fromNeedle].
  simpl in *. rewrite restJoin at 1. reflexivity.
Qed.

(** The second part of [breakOn] is empty, or starts with the needle. *)
Lemma breakOn_from (needle text : list Character) :
  snd (breakOn needle text) = []
  \/ IsPrefix needle (snd (breakOn needle text)).
Proof.
  induction text as [| textHead textRest restFrom]; simpl.
  - destruct (isPrefixOf needle []) eqn:starts; simpl.
    + right. apply isPrefixOf_spec, starts.
    + left. reflexivity.
  - destruct (isPrefixOf needle (textHead :: textRest)) eqn:starts.
    + right. apply isPrefixOf_spec, starts.
    + destruct (breakOn needle textRest) as [beforeNeedle fromNeedle].
      exact restFrom.
Qed.

(** No occurrence of the needle starts inside the first part of
    [breakOn]. *)
Lemma breakOn_first (needle text prefix rest : list Character) :
  text = prefix ++ rest ->
  length prefix < length (fst (breakOn needle text)) ->
  isPrefixOf needle rest = false.
Proof.
  revert prefix.
  induction text as [| textHead textRest restFirst];
    intros prefix textIs shorter.
  - simpl in shorter. destruct (isPrefixOf needle []); simpl in shorter; lia.
  - simpl in shorter.
    destruct (isPrefixOf needle (textHead :: textRest)) eqn:starts;
      [simpl in shorter; lia |].
    destruct (breakOn needle textRest) as [beforeNeedle fromNeedle]
      eqn:splitRest.
    simpl in shorter.
    destruct prefix as [| prefixHead prefixRest].
    + simpl in textIs. subst rest. exact starts.
    + injection textIs as _ restIs.
      apply (restFirst prefixRest restIs).
      simpl in *. lia.
Qed.

(** Reading past an occurrence of the needle moves neither part's
    start. *)
Lemma breakOn_extend (needle text more : list Character) :
  snd (breakOn needle text) <> [] ->
  breakOn needle (text ++ more)
  = (fst (breakOn needle text), snd (breakOn needle text) ++ more).
Proof.
  induction text as [| textHead textRest restExtend].
  - simpl. destruct (isPrefixOf needle []) eqn:starts;
      simpl; [| contradiction].
    intros _. apply isPrefixOf_spec in starts.
    apply (isPrefix_app _ _ more), isPrefixOf_spec in starts.
    simpl in starts. destruct more; simpl in *; rewrite starts;
      reflexivity.
  - simpl. destruct (isPrefixOf needle (textHead :: textRest)) eqn:starts.
    + intros _. simpl.
      apply isPrefixOf_spec in starts.
      apply (isPrefix_app _ _ more), isPrefixOf_spec in starts.
      simpl in starts. rewrite starts. reflexivity.
    + destruct (breakOn needle textRest) as [beforeNeedle fromNeedle]
        eqn:splitRest.
      simpl. intros fromNotNil.
      (* The needle can't start here once more is read: it would be
         longer than this text, yet it starts the rest's second part. *)
      destruct (isPrefixOf needle (textHead :: textRest ++ more))
        eqn:startsMore.
      * exfalso.
        apply isPrefixOf_spec in startsMore.
        destruct (isPrefix_app_cases needle (textHead :: textRest) more
                    startsMore starts)
          as [needleRest [needleIs needleRestNotNil]].
        destruct (breakOn_from needle textRest) as [isNil | fromStarts];
          rewrite splitRest in *; simpl in *; [contradiction |].
        destruct fromStarts as [afterNeedle fromIs].
        pose proof (breakOn_join needle textRest) as restJoin.
        rewrite splitRest in restJoin. simpl in restJoin.
        apply (f_equal (@length Character)) in restJoin, fromIs, needleIs.
        rewrite !length_app in restJoin, fromIs.
        simpl in needleIs. rewrite length_app in needleIs.
        destruct needleRest; [contradiction | simpl in *; lia].
      * rewrite restExtend; [reflexivity | exact fromNotNil].
Qed.

(** The first part of [breakOn] holds no occurrence of a non-empty
    needle. *)
Lemma breakOn_before (needle text : list Character) :
  needle <> [] ->
  breakOn needle (fst (breakOn needle text))
  = (fst (breakOn needle text), []).
Proof.
  intros needleNotNil.
  induction text as [| textHead textRest restBefore]; simpl.
  - destruct (isPrefixOf needle []) eqn:starts; simpl; rewrite starts;
      reflexivity.
  - destruct (isPrefixOf needle (textHead :: textRest)) eqn:starts.
    + simpl. destruct needle as [| needleHead needleRest];
        [contradiction | reflexivity].
    + destruct (breakOn needle textRest) as [beforeNeedle fromNeedle]
        eqn:splitRest.
      simpl in *.
      (* The needle doesn't start this text, so it doesn't start the
         shorter first part either. *)
      destruct (isPrefixOf needle (textHead :: beforeNeedle))
        eqn:startsBefore.
      * exfalso.
        pose proof (breakOn_join needle textRest) as restJoin.
        rewrite splitRest in restJoin. simpl in restJoin.
        apply isPrefixOf_spec in startsBefore.
        apply (isPrefix_app _ _ fromNeedle) in startsBefore.
        simpl in startsBefore. rewrite <- restJoin in startsBefore.
        apply isPrefixOf_spec in startsBefore.
        rewrite startsBefore in starts. discriminate.
      * rewrite restBefore. reflexivity.
Qed.

End TextLemmas.

(** ** Lemmas on the held-back text *)

Section HeldBackLemmas.
Context {Character : Type} `{CharacterEq Character}.

(** At most the candidate is held back. *)
Lemma heldBackFrom_le (delimiterText textSoFar : list Character)
    (candidate : nat) :
  heldBackFrom delimiterText textSoFar candidate <= candidate.
Proof.
  induction candidate as [| shorter shorterLe]; simpl; [lia |].
  destruct (isPrefixOf _ _); lia.
Qed.

(** What is held back starts the delimiter. *)
Lemma heldBackFrom_prefix (delimiterText textSoFar : list Character)
    (candidate : nat) :
  isPrefixOf (takeEnd (heldBackFrom delimiterText textSoFar candidate)
                textSoFar) delimiterText = true.
Proof.
  induction candidate as [| shorter shorterPrefix]; simpl.
  - unfold takeEnd. rewrite Nat.sub_0_r, skipn_all. reflexivity.
  - destruct (isPrefixOf (takeEnd (S shorter) textSoFar) delimiterText)
      eqn:starts; [exact starts | exact shorterPrefix].
Qed.

(** The longest end, up to the candidate, that starts the delimiter is
    held back. *)
Lemma heldBackFrom_max (delimiterText textSoFar : list Character)
    (candidate count : nat) :
  count <= candidate ->
  isPrefixOf (takeEnd count textSoFar) delimiterText = true ->
  count <= heldBackFrom delimiterText textSoFar candidate.
Proof.
  induction candidate as [| shorter shorterMax]; intros countLe starts;
    simpl; [lia |].
  destruct (isPrefixOf (takeEnd (S shorter) textSoFar) delimiterText)
    eqn:longestStarts; [lia |].
  destruct (Nat.eq_dec count (S shorter)) as [isLongest | notLongest].
  - subst count. rewrite starts in longestStarts. discriminate.
  - apply shorterMax; [lia | exact starts].
Qed.

(** The text known to be filling starts the text read. *)
Lemma certainText_prefix (delimiterText textSoFar : list Character) :
  IsPrefix (certainText delimiterText textSoFar) textSoFar.
Proof.
  unfold certainText, delimiterSplit.
  destruct delimiterText as [| delimiterHead delimiterRest].
  - simpl. unfold dropEnd.
    exists (skipn (length textSoFar - heldBack [] textSoFar) textSoFar).
    symmetry. apply firstn_skipn.
  - pose proof (breakOn_join (delimiterHead :: delimiterRest) textSoFar)
      as textJoin.
    destruct (snd (breakOn (delimiterHead :: delimiterRest) textSoFar))
      as [| fromHead fromRest] eqn:fromIs.
    + unfold dropEnd.
      exists (skipn (length textSoFar
                     - heldBack (delimiterHead :: delimiterRest) textSoFar)
                textSoFar).
      symmetry. apply firstn_skipn.
    + exists (fromHead :: fromRest). exact textJoin.
Qed.

(** The text known to be filling only grows as more text is read. *)
Lemma certainText_extends (delimiterText textSoFar more : list Character) :
  IsPrefix (certainText delimiterText textSoFar)
    (certainText delimiterText (textSoFar ++ more)).
Proof.
  apply (isPrefix_by_length _ _ (textSoFar ++ more));
    [apply isPrefix_app, certainText_prefix | apply certainText_prefix |].
  unfold certainText, delimiterSplit.
  destruct delimiterText as [| delimiterHead delimiterRest].
  - (* With the empty delimiter, nothing is held back. *)
    unfold dropEnd, heldBack. simpl.
    rewrite !length_firstn, length_app. lia.
  - set (delimiterFull := delimiterHead :: delimiterRest).
    pose proof (breakOn_join delimiterFull textSoFar) as textJoin.
    destruct (breakOn delimiterFull textSoFar)
      as [beforeDelimiter fromDelimiter] eqn:splitText.
    simpl in textJoin |- *.
    destruct fromDelimiter as [| fromHead fromRest].
    + (* No occurrence in the text read: its held-back end goes. *)
      rewrite app_nil_r in textJoin. subst beforeDelimiter.
      unfold dropEnd at 1. rewrite length_firstn.
      set (heldShorter := heldBack delimiterFull textSoFar).
      pose proof (breakOn_join delimiterFull (textSoFar ++ more))
        as longerJoin.
      destruct (breakOn delimiterFull (textSoFar ++ more))
        as [longerBefore longerFrom] eqn:splitLonger.
      simpl in longerJoin |- *.
      destruct longerFrom as [| longerFromHead longerFromRest].
      * (* No occurrence after more either: what is held back after
           more doesn't reach further into the text read. *)
        unfold dropEnd. rewrite length_firstn, length_app.
        set (heldLonger := heldBack delimiterFull (textSoFar ++ more)).
        pose proof (heldBackFrom_le delimiterFull (textSoFar ++ more)
                      (Nat.min (length delimiterFull - 1)
                         (length (textSoFar ++ more)))) as longerLe.
        fold (heldBack delimiterFull (textSoFar ++ more)) in longerLe.
        fold heldLonger in longerLe.
        rewrite length_app in longerLe.
        pose proof (heldBackFrom_prefix delimiterFull (textSoFar ++ more)
                      (Nat.min (length delimiterFull - 1)
                         (length (textSoFar ++ more)))) as longerStarts.
        fold (heldBack delimiterFull (textSoFar ++ more)) in longerStarts.
        fold heldLonger in longerStarts.
        destruct (Nat.le_gt_cases heldLonger (heldShorter + length more))
          as [notFurther | further]; [lia | exfalso].
        (* The held-back end after more, without more, is an end of the
           text read that starts the delimiter, and is longer than what
           was held back. *)
        assert (shorterEnd : takeEnd heldLonger (textSoFar ++ more)
                             = takeEnd (heldLonger - length more) textSoFar
                               ++ more).
        { unfold takeEnd. rewrite length_app, skipn_app.
          replace (length textSoFar + length more - heldLonger
                   - length textSoFar) with 0 by lia.
          replace (length textSoFar + length more - heldLonger)
            with (length textSoFar - (heldLonger - length more)) by lia.
          reflexivity. }
        rewrite shorterEnd in longerStarts.
        apply isPrefixOf_spec in longerStarts.
        assert (endStarts : isPrefixOf
                              (takeEnd (heldLonger - length more) textSoFar)
                              delimiterFull = true).
        { apply isPrefixOf_spec.
          destruct longerStarts as [afterEnd isAfter].
          exists (more ++ afterEnd). rewrite isAfter, app_assoc.
          reflexivity. }
        apply (heldBackFrom_max delimiterFull textSoFar
                 (Nat.min (length delimiterFull - 1) (length textSoFar)))
          in endStarts.
        -- fold (heldBack delimiterFull textSoFar) in endStarts.
           fold heldShorter in endStarts. lia.
        -- apply Nat.min_glb; [| lia].
           pose proof (Nat.le_min_l (length delimiterFull - 1)
                         (length textSoFar + length more)).
           lia.
      * (* The delimiter occurs after more: it starts no earlier than
           what was held back. *)
        destruct (Nat.le_gt_cases (length textSoFar)
                    (length longerBefore)) as [atOrAfter | inside].
        { etransitivity; [apply Nat.le_min_r | exact atOrAfter]. }
        (* The text read from where the delimiter starts. *)
        assert (fromIs : longerFromHead :: longerFromRest
                         = skipn (length longerBefore) textSoFar ++ more).
        { assert (dropBefore : skipn (length longerBefore)
                                 (longerBefore
                                  ++ longerFromHead :: longerFromRest)
                               = longerFromHead :: longerFromRest).
          { rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
          rewrite <- longerJoin, skipn_app in dropBefore.
          replace (length longerBefore - length textSoFar) with 0
            in dropBefore by lia.
          rewrite <- dropBefore. reflexivity. }
        (* The delimiter starts there once more is read, but not in the
           text read alone. *)
        assert (startsThere : IsPrefix delimiterFull
                                (skipn (length longerBefore) textSoFar
                                 ++ more)).
        { rewrite <- fromIs.
          destruct (breakOn_from delimiterFull (textSoFar ++ more))
            as [isNil | starts];
            rewrite splitLonger in *; simpl in *;
            [discriminate | exact starts]. }
        assert (notThere : isPrefixOf delimiterFull
                             (skipn (length longerBefore) textSoFar)
                           = false).
        { apply (breakOn_first delimiterFull textSoFar
                   (firstn (length longerBefore) textSoFar));
            [symmetry; apply firstn_skipn |].
          rewrite splitText. simpl. rewrite length_firstn. lia. }
        destruct (isPrefix_app_cases _ _ _ startsThere notThere)
          as [delimiterAfter [delimiterIs afterNotNil]].
        pose proof (length_skipn (length longerBefore) textSoFar)
          as endLength.
        assert (endStarts :
                  isPrefixOf
                    (takeEnd (length (skipn (length longerBefore)
                                        textSoFar)) textSoFar)
                    delimiterFull = true).
        { apply isPrefixOf_spec. unfold takeEnd. rewrite endLength.
          replace (length textSoFar
                   - (length textSoFar - length longerBefore))
            with (length longerBefore) by lia.
          exists delimiterAfter. exact delimiterIs. }
        apply (heldBackFrom_max delimiterFull textSoFar
                 (Nat.min (length delimiterFull - 1) (length textSoFar)))
          in endStarts.
        -- fold (heldBack delimiterFull textSoFar) in endStarts.
           fold heldShorter in endStarts. rewrite endLength in endStarts.
           lia.
        -- apply (f_equal (@length Character)) in delimiterIs.
           rewrite length_app in delimiterIs.
           destruct delimiterAfter as [| afterHead afterRest];
             [contradiction |].
           unfold delimiterFull in *. simpl in *.
           apply Nat.min_glb; lia.
    + (* The delimiter occurs in the text read: more moves nothing. *)
      rewrite breakOn_extend; rewrite splitText; [| discriminate].
      simpl. lia.
Qed.

End HeldBackLemmas.

(** ** The delimited fold is lawful *)

(** A rejection that keeps its reason as the text grows. *)
Definition KeepsReason {Character : Type}
    (rejection : list Character -> option (list Character)) : Prop :=
  forall text more reason : list Character,
    rejection text = Some reason -> rejection (text ++ more) = Some reason.

Section DelimitedFoldLaws.
Context {Character : Type} `{CharacterEq Character}.

(** A rejected fold stays the same, whatever it reads. *)
Lemma rejectedWith_reached {Filling : Type}
    (wholeReading : list Character + Filling) (reason : list Character)
    (pieces : list (list Character)) :
  fold_left foldMore pieces (rejectedWith wholeReading reason)
  = rejectedWith wholeReading reason.
Proof.
  induction pieces as [| piece later laterReached]; [reflexivity |].
  exact laterReached.
Qed.

(** An ended fold keeps what it reads as handed back. *)
Lemma endedFold_reached {Filling : Type} (value : Filling)
    (wholeReading : list Character + Filling)
    (pieces handedBack : list (list Character)) :
  fold_left foldMore pieces (endedFold value wholeReading handedBack)
  = endedFold value wholeReading (rev pieces ++ handedBack).
Proof.
  revert handedBack.
  induction pieces as [| piece later laterReached]; intros handedBack;
    [reflexivity |].
  simpl rev. rewrite <- app_assoc. exact (laterReached (piece :: handedBack)).
Qed.

(** The public [rejectedFold] is lawful. *)
Lemma rejectedFold_lawful {Filling : Type} (reason : list Character) :
  Lawful (rejectedFold (Filling := Filling) reason).
Proof.
  unfold Lawful, rejectedFold. intros pieces more. cbv zeta.
  rewrite rejectedWith_reached.
  split; [reflexivity |]. split; [reflexivity |].
  split; [intros _; split; [exists reason; reflexivity | discriminate] |].
  split; [intros value back isEnded; discriminate |].
  split; [right; reflexivity |].
  intros value back isEnded. discriminate.
Qed.

(** The delimited fold's arguments: the reason an ended fold's whole
    reading gives, its rejection and its delimiter. *)
Context (pastDelimiter : list Character)
  (rejection : list Character -> option (list Character))
  (delimiterText : list Character).

(** The outputs of the delimited fold, having read [textSoFar]. *)
Lemma readFrom_outputs (textSoFar : list Character) :
  foldOutputs (readFrom pastDelimiter rejection delimiterText textSoFar)
  = match rejection (certainText delimiterText textSoFar) with
    | Some reason => (inl reason, Some reason, None)
    | None =>
        if delimiterRead delimiterText textSoFar
        then (inl pastDelimiter, None,
              Some (fst (delimiterSplit delimiterText textSoFar),
                    snd (delimiterSplit delimiterText textSoFar)))
        else (inr textSoFar, None, None)
    end.
Proof.
  unfold foldOutputs. simpl.
  destruct (rejection (certainText delimiterText textSoFar));
    [reflexivity |].
  destruct (delimiterRead delimiterText textSoFar); [| reflexivity].
  simpl. unfold concatReversed. simpl. rewrite app_nil_r. reflexivity.
Qed.

(** The delimited fold, having read [textSoFar], then [chunk]. *)
Lemma readFrom_more (textSoFar chunk : list Character) :
  foldMore (readFrom pastDelimiter rejection delimiterText textSoFar) chunk
  = match rejection (certainText delimiterText textSoFar) with
    | Some reason => rejectedFold reason
    | None =>
        if delimiterRead delimiterText textSoFar
        then endedFold (fst (delimiterSplit delimiterText textSoFar))
               (inl pastDelimiter)
               [chunk; snd (delimiterSplit delimiterText textSoFar)]
        else readFrom pastDelimiter rejection delimiterText
               (textSoFar ++ chunk)
    end.
Proof.
  simpl.
  destruct (rejection (certainText delimiterText textSoFar));
    [reflexivity |].
  destruct (delimiterRead delimiterText textSoFar); reflexivity.
Qed.

(** Once the delimiter is read, more text moves neither the text known to
    be filling nor where the delimiter starts. *)
Lemma delimiterRead_extends (textSoFar more : list Character) :
  delimiterRead delimiterText textSoFar = true ->
  certainText delimiterText (textSoFar ++ more)
    = certainText delimiterText textSoFar
  /\ delimiterRead delimiterText (textSoFar ++ more) = true
  /\ delimiterSplit delimiterText (textSoFar ++ more)
     = (fst (delimiterSplit delimiterText textSoFar),
        snd (delimiterSplit delimiterText textSoFar) ++ more).
Proof.
  unfold delimiterRead, certainText, delimiterSplit.
  destruct delimiterText as [| delimiterHead delimiterRest];
    [discriminate |].
  destruct (snd (breakOn (delimiterHead :: delimiterRest) textSoFar))
    as [| fromHead fromRest] eqn:fromIs; [discriminate |].
  intros _. rewrite breakOn_extend; rewrite fromIs; [| discriminate].
  simpl. auto.
Qed.

(** From here on, the rejection keeps its reason. *)
Context (keepsReason : KeepsReason rejection).

(** A rejection, once given, holds after more text. *)
Lemma rejection_extends (textSoFar more reason : list Character) :
  rejection (certainText delimiterText textSoFar) = Some reason ->
  rejection (certainText delimiterText (textSoFar ++ more)) = Some reason.
Proof.
  intros rejected.
  destruct (certainText_extends delimiterText textSoFar more)
    as [extra extendsIs].
  rewrite extendsIs. apply keepsReason, rejected.
Qed.

(** Reading pieces one at a time gives the outputs of reading their text
    at once. *)
Lemma readFrom_reached (pieces : list (list Character))
    (textSoFar : list Character) :
  foldOutputs (fold_left foldMore pieces
                 (readFrom pastDelimiter rejection delimiterText textSoFar))
  = foldOutputs (readFrom pastDelimiter rejection delimiterText
                   (textSoFar ++ concat pieces)).
Proof.
  revert textSoFar.
  induction pieces as [| piece later laterReached]; intros textSoFar.
  - simpl. rewrite app_nil_r. reflexivity.
  - cbn [fold_left]. rewrite readFrom_more, (readFrom_outputs (_ ++ _)).
    destruct (rejection (certainText delimiterText textSoFar))
      as [reason |] eqn:rejected.
    + unfold rejectedFold. rewrite rejectedWith_reached.
      rewrite (rejection_extends _ _ _ rejected). reflexivity.
    + destruct (delimiterRead delimiterText textSoFar) eqn:read.
      * rewrite endedFold_reached.
        destruct (delimiterRead_extends textSoFar (concat (piece :: later))
                    read) as [sameCertain [stillRead splitIs]].
        rewrite sameCertain, rejected, stillRead, splitIs.
        unfold foldOutputs. simpl. unfold concatReversed.
        rewrite rev_app_distr, rev_involutive. reflexivity.
      * rewrite laterReached, <- app_assoc, readFrom_outputs. reflexivity.
Qed.

(** Once the delimiter is read, the text read joins the text before the
    delimiter and the rest; the text before it holds no delimiter, and is
    the text known to be filling. *)
Lemma delimiterRead_before (textSoFar : list Character) :
  delimiterRead delimiterText textSoFar = true ->
  textSoFar = fst (delimiterSplit delimiterText textSoFar)
              ++ snd (delimiterSplit delimiterText textSoFar)
  /\ delimiterRead delimiterText (fst (delimiterSplit delimiterText textSoFar))
     = false
  /\ certainText delimiterText textSoFar
     = fst (delimiterSplit delimiterText textSoFar).
Proof.
  unfold delimiterRead, certainText, delimiterSplit.
  destruct delimiterText as [| delimiterHead delimiterRest];
    [discriminate |].
  pose proof (breakOn_join (delimiterHead :: delimiterRest) textSoFar)
    as joinIs.
  destruct (snd (breakOn (delimiterHead :: delimiterRest) textSoFar))
    as [| fromHead fromRest] eqn:fromIs; [discriminate |].
  intros _. rewrite breakOn_before by discriminate.
  split; [exact joinIs | split; reflexivity].
Qed.

(** The delimited fold, having read [pieces], has the outputs of having
    read their text at once. *)
Lemma delimitedFold_reached (pieces : list (list Character)) :
  foldOutputs (fold_left foldMore pieces
                 (delimitedFold pastDelimiter rejection delimiterText))
  = foldOutputs (readFrom pastDelimiter rejection delimiterText
                   (concat pieces)).
Proof.
  unfold delimitedFold. rewrite readFrom_reached. reflexivity.
Qed.

(** The delimited fold, having read [text] in one chunk, has the outputs
    of having read it. *)
Lemma delimitedFold_whole (text : list Character) :
  foldOutputs (foldMore (delimitedFold pastDelimiter rejection delimiterText)
                 text)
  = foldOutputs (readFrom pastDelimiter rejection delimiterText text).
Proof.
  pose proof (delimitedFold_reached [text]) as wholeIs.
  cbn [fold_left concat] in wholeIs. rewrite app_nil_r in wholeIs.
  exact wholeIs.
Qed.

(** The tests' delimited fold is lawful, for every delimiter, when its
    rejection keeps its reason. *)
Theorem delimitedFold_lawful :
  Lawful (delimitedFold pastDelimiter rejection delimiterText).
Proof.
  unfold Lawful. intros pieces more. cbv zeta.
  pose proof (delimitedFold_reached pieces) as reachedIs.
  assert (moreOf : forall extra : list Character,
    foldOutputs
      (foldMore (fold_left foldMore pieces
                   (delimitedFold pastDelimiter rejection delimiterText))
         extra)
    = foldOutputs (readFrom pastDelimiter rejection delimiterText
                     (concat pieces ++ extra))).
  { intros extra. pose proof (delimitedFold_reached (pieces ++ [extra]))
      as extraIs.
    rewrite fold_left_app, concat_app in extraIs.
    cbn [fold_left concat] in extraIs. rewrite app_nil_r in extraIs.
    exact extraIs. }
  split; [rewrite moreOf, delimitedFold_whole; reflexivity |].
  split; [rewrite moreOf, app_nil_r; symmetry; exact reachedIs |].
  pose proof (moreOf more) as moreIs.
  rewrite readFrom_outputs in reachedIs, moreIs.
  unfold foldOutputs in reachedIs, moreIs.
  destruct (rejection (certainText delimiterText (concat pieces)))
    as [reason |] eqn:rejected.
  - (* Rejected: the reason is kept, and nothing ends. *)
    rewrite (rejection_extends _ _ _ rejected) in moreIs.
    injection reachedIs as soFarIs rejectedIs endedIs.
    injection moreIs as moreSoFar moreRejected moreEnded.
    rewrite soFarIs, rejectedIs, endedIs, moreRejected.
    split; [intros _; split; [exists reason; reflexivity | discriminate] |].
    split; [intros value back isEnded; discriminate |].
    split; [right; reflexivity |].
    intros value back isEnded. discriminate.
  - destruct (delimiterRead delimiterText (concat pieces)) eqn:read.
    + (* Ended: more text is handed back, and the filling is the text
         before the delimiter. *)
      destruct (delimiterRead_extends _ more read)
        as [sameCertain [stillRead splitIs]].
      rewrite sameCertain, rejected, stillRead, splitIs in moreIs.
      injection reachedIs as soFarIs rejectedIs endedIs.
      injection moreIs as moreSoFar moreRejected moreEnded.
      rewrite rejectedIs, endedIs, moreRejected, moreEnded.
      split; [intros notRejected; contradiction notRejected; reflexivity |].
      split.
      { intros value back isEnded. injection isEnded as valueIs backIs.
        subst value back. split; reflexivity. }
      split; [left; reflexivity |].
      intros value back isEnded. injection isEnded as valueIs backIs.
      subst value back.
      destruct (delimiterRead_before _ read)
        as [joinIs [beforeNotRead certainIs]].
      exists (fst (delimiterSplit delimiterText (concat pieces))).
      split; [exact joinIs |].
      assert (beforeAccepted :
        rejection (certainText delimiterText
          (fst (delimiterSplit delimiterText (concat pieces)))) = None).
      { destruct (rejection (certainText delimiterText
          (fst (delimiterSplit delimiterText (concat pieces)))))
          as [beforeReason |] eqn:beforeRejected; [| reflexivity].
        destruct (certainText_prefix delimiterText
          (fst (delimiterSplit delimiterText (concat pieces))))
          as [heldRest heldRestIs].
        apply (keepsReason _ heldRest) in beforeRejected.
        rewrite <- heldRestIs, <- certainIs, rejected in beforeRejected.
        discriminate. }
      pose proof (delimitedFold_whole
        (fst (delimiterSplit delimiterText (concat pieces)))) as beforeIs.
      rewrite readFrom_outputs, beforeAccepted, beforeNotRead in beforeIs.
      unfold foldOutputs in beforeIs.
      injection beforeIs as beforeSoFar _ _.
      exact beforeSoFar.
    + (* Still reading: neither rejected nor ended. *)
      injection reachedIs as soFarIs rejectedIs endedIs.
      rewrite rejectedIs, endedIs.
      split; [intros notRejected; contradiction notRejected; reflexivity |].
      split; [intros value back isEnded; discriminate |].
      split; [left; reflexivity |].
      intros value back isEnded. discriminate.
Qed.

End DelimitedFoldLaws.

(** ** Rejecting forbidden characters *)

(** What [find] finds in a list, it finds in every longer list that starts
    with it. *)
Lemma find_app_found {Item : Type} (test : Item -> bool)
    (items more : list Item) (found : Item) :
  find test items = Some found -> find test (items ++ more) = Some found.
Proof.
  induction items as [| head tail tailFound]; simpl; [discriminate |].
  destruct (test head); [intros same; exact same | exact tailFound].
Qed.

(** Where no item of [items] passes the test, [find] in [items] then
    [more] finds what it finds in [more]. *)
Lemma find_app_none {Item : Type} (test : Item -> bool)
    (items more : list Item) :
  (forall item : Item, In item items -> test item = false) ->
  find test (items ++ more) = find test more.
Proof.
  induction items as [| head tail tailSkips]; intros noneFound;
    [reflexivity |].
  simpl. rewrite (noneFound head (or_introl eq_refl)).
  apply tailSkips. intros item inTail. apply noneFound. right. exact inTail.
Qed.

Section ForbiddenRejection.
Context {Character : Type} `{CharacterEq Character}.

(** Whether [character] is one of [characters]. *)
Definition memberOf (characters : list Character) (character : Character)
  : bool :=
  existsb (fun candidate => if characterEqDec candidate character
                            then true else false) characters.

(** The rejection of a text holding one of [forbidden]: its first such
    character, as the reason. The tests' [ForbiddenCharacters]. *)
Definition forbiddenRejection (forbidden text : list Character)
  : option (list Character) :=
  option_map (fun character => [character]) (find (memberOf forbidden) text).

(** A forbidden-character rejection keeps its reason. *)
Lemma forbiddenRejection_keepsReason (forbidden : list Character) :
  KeepsReason (forbiddenRejection forbidden).
Proof.
  intros text more reason. unfold forbiddenRejection.
  destruct (find (memberOf forbidden) text) as [found |] eqn:foundIs;
    [| discriminate].
  rewrite (find_app_found _ _ more _ foundIs). exact (fun same => same).
Qed.

(** The tests' delimited fold is lawful, for every delimiter and every set
    of forbidden characters. *)
Theorem forbiddenDelimitedFold_lawful (pastDelimiter forbidden
    delimiterText : list Character) :
  Lawful (delimitedFold pastDelimiter (forbiddenRejection forbidden)
            delimiterText).
Proof.
  apply delimitedFold_lawful. apply forbiddenRejection_keepsReason.
Qed.

End ForbiddenRejection.

(** ** Worked examples

    Over [ascii] characters. Each is also evaluated against the tests'
    [delimitedFold], with the same expected value. *)

Module FoldExamples.
Import Ascii String.
Local Open Scope char_scope.

(** [ascii] characters, compared by [ascii_dec]. *)
#[export] Instance asciiCharacterEq : CharacterEq ascii := ascii_dec.

(** A string literal as input text. *)
Definition textOf (literal : string) : list ascii :=
  list_ascii_of_string literal.

(** The reason the tests give once a fold has read past its delimiter. *)
Definition pastDelimiterReason : list ascii :=
  textOf "read past the delimiter".

(** The delimiter can arrive split across two chunks. *)
Example delimiter_read_across_chunks :
  let abFold :=
    delimitedFold pastDelimiterReason (fun _ => None) (textOf "ab") in
  (fillingEnded (foldMore abFold (textOf "xa")),
   fillingEnded (foldMore (foldMore abFold (textOf "xa")) (textOf "bc")))
  = (None, Some (textOf "x", textOf "abc")).
Proof. reflexivity. Qed.

(** A z that may start the delimiter is held back; once it can't, the
    fold rejects. *)
Example z_held_back_then_rejected :
  let zzFold :=
    delimitedFold pastDelimiterReason (forbiddenRejection ["z"]) (textOf "zz")
  in
  (fillingRejected (foldMore zzFold (textOf "az")),
   fillingRejected (foldMore (foldMore zzFold (textOf "az")) (textOf "b")))
  = (None, Some (textOf "z")).
Proof. reflexivity. Qed.

(** With b and z forbidden, the b of the delimiter is never filling, and
    the first forbidden character of the filling is the reason. *)
Example first_forbidden_is_the_reason :
  let abFold :=
    delimitedFold pastDelimiterReason (forbiddenRejection ["b"; "z"])
      (textOf "ab") in
  (fillingEnded (foldMore abFold (textOf "xab")),
   fillingRejected (foldMore abFold (textOf "xbz")))
  = (Some (textOf "x", textOf "ab"), Some (textOf "b")).
Proof. reflexivity. Qed.

(** With the empty delimiter, the fold reads any text and never ends. *)
Example empty_delimiter_never_ends :
  let anyFold := delimitedFold pastDelimiterReason (fun _ => None) [] in
  (fillingEnded (foldMore anyFold (textOf "abab")),
   fillingSoFar (foldMore anyFold (textOf "abab")))
  = (None, inr (textOf "abab")).
Proof. reflexivity. Qed.

End FoldExamples.
