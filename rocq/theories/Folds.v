(** * Input text and filling folds

    The text the matcher reads, and the folds that read a hole's filling
    from it: a translation of the library's [FillingFold], [runFold], its
    [fmap] (as [mapFold]) and the builders [rejectedWith], [rejectedFold]
    and [endedFold], of [Data.HoleyExp.HExpInternal], and of the tests'
    [guardedFold], [delimitedFold] and [firstPrefixFold]
    ([Test.Helpers]), with the fold laws of the library's documentation,
    and keeping its fillings, as predicates. The delimited fold keeps the
    laws when its rejection keeps its reason as the text grows; the
    prefix fold keeps them for every test. Mapping over a fold's
    fillings keeps the laws and keeping its fillings, and a one-to-one
    map reflects the laws. [ShowsMapped] says that a fold shows what the
    map of another does: the form of the claims that a combinator
    commutes with mapping.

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
      is a recursion from the longest down. The prefix fold's [readOn]
      is at the top level too, as [prefixReadOn], with its [readMore]
      written inline.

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

(** A chunk put first is the last one in reading order. *)
Lemma concatReversed_cons {Element : Type} (chunk : list Element)
    (chunks : list (list Element)) :
  concatReversed (chunk :: chunks) = concatReversed chunks ++ chunk.
Proof.
  unfold concatReversed. cbn [rev]. rewrite concat_app. cbn [concat].
  rewrite app_nil_r. reflexivity.
Qed.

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

(** A lawful fold shows the same read in pieces as read whole:
    [lawful_pieces], with the three outputs together. *)
Lemma lawful_outputs (holeFold : FillingFold Character Filling)
    (pieces : list (list Character)) :
  Lawful holeFold ->
  foldOutputs (fold_left foldMore pieces holeFold)
  = foldOutputs (foldMore holeFold (concat pieces)).
Proof.
  intros lawful.
  destruct (lawful_pieces holeFold lawful pieces)
    as (soFarIs & rejectedIs & endedIs).
  unfold foldOutputs. rewrite soFarIs, rejectedIs, endedIs. reflexivity.
Qed.

(** [holeFold] keeps its fillings: once it shows a filling for a text,
    reading on from it never rejects, and an end hands back only text
    read after that one. *)
Definition KeepsFillings (holeFold : FillingFold Character Filling)
  : Prop :=
  forall text more : list Character,
    (exists value : Filling, runFold holeFold text = inr value) ->
    fillingRejected (foldMore holeFold (text ++ more)) = None
    /\ (forall (value : Filling) (back : list Character),
          fillingEnded (foldMore holeFold (text ++ more))
          = Some (value, back) ->
          IsSuffix back more).

(** [holeFold] holds its fillings: it keeps them, and once it shows a
    filling for a text, reading on from it gives a fold that has ended or
    shows a filling. *)
Definition HoldsFillings (holeFold : FillingFold Character Filling)
  : Prop :=
  KeepsFillings holeFold
  /\ forall text more : list Character,
       (exists value : Filling, runFold holeFold text = inr value) ->
       fillingEnded (foldMore holeFold (text ++ more)) <> None
       \/ exists value : Filling,
             runFold holeFold (text ++ more) = inr value.

(** [holeFold] reads by [oracle], the filling of a text if it has one, and
    [completable], whether a text can still be completed. For every text:
    its whole reading is a filling exactly when the oracle gives one, and
    that one; it has neither rejected nor ended while the text can be
    completed; and otherwise it has ended at the longest prefix the oracle
    reads, handing back the rest, or has rejected when there is none. *)
Definition ReadsBy (holeFold : FillingFold Character Filling)
    (oracle : list Character -> option Filling)
    (completable : list Character -> bool) : Prop :=
  forall text : list Character,
    (forall value : Filling,
       runFold holeFold text = inr value <-> oracle text = Some value)
    /\ (completable text = true ->
          fillingRejected (foldMore holeFold text) = None
          /\ fillingEnded (foldMore holeFold text) = None)
    /\ (completable text = false ->
          (exists (value : Filling) (endLength : nat),
             endLength <= length text
             /\ oracle (firstn endLength text) = Some value
             /\ (forall longer : nat,
                   endLength < longer -> longer <= length text ->
                   oracle (firstn longer text) = None)
             /\ fillingRejected (foldMore holeFold text) = None
             /\ fillingEnded (foldMore holeFold text)
                = Some (value, skipn endLength text))
          \/ ((forall count : nat, oracle (firstn count text) = None)
              /\ fillingRejected (foldMore holeFold text) <> None
              /\ fillingEnded (foldMore holeFold text) = None)).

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

(** [change] applied to the filling of [wholeReading], a reason left as
    it is: the library's [fmap] on [Either]. [Mapped] is the type of the
    mapped fillings. *)
Definition mapFilling {Mapped : Type} (change : Filling -> Mapped)
    (wholeReading : list Character + Filling) : list Character + Mapped :=
  match wholeReading with
  | inl reason => inl reason
  | inr value => inr (change value)
  end.

(** [change] applied to the filling of the end [ended], the text handed
    back left as it is: the library's [first]. [Mapped] is the type of
    the mapped fillings. *)
Definition mapEnded {Mapped : Type} (change : Filling -> Mapped)
    (ended : Filling * list Character) : Mapped * list Character :=
  (change (fst ended), snd ended).

(** [change] applied to the fillings in a fold's three [outputs]. The
    reason in a rejection, and the text an end hands back, are left as
    they are. [Mapped] is the type of the mapped fillings. *)
Definition mapOutputs {Mapped : Type} (change : Filling -> Mapped)
    (outputs : (list Character + Filling) * option (list Character)
               * option (Filling * list Character))
  : (list Character + Mapped) * option (list Character)
    * option (Mapped * list Character) :=
  match outputs with
  | (soFar, rejected, ended) =>
      (mapFilling change soFar, rejected, option_map (mapEnded change) ended)
  end.

(** [holeFold] with [change] mapped over its fillings: the library's
    [fmap] on [FillingFold]. It is not called [fmap], since the model of
    expressions has an [fmap] of its own, and modules import both.
    [Mapped] is the type of the mapped fillings. *)
CoFixpoint mapFold {Mapped : Type} (change : Filling -> Mapped)
    (holeFold : FillingFold Character Filling)
  : FillingFold Character Mapped :=
  MkFillingFold (mapFilling change (fillingSoFar holeFold))
    (fillingRejected holeFold)
    (option_map (mapEnded change) (fillingEnded holeFold))
    (fun chunk => mapFold change (foldMore holeFold chunk)).

(** [foldFirst] and [foldSecond], each fed [pieces] in turn, show what a
    matcher's scan reads after each piece, until they end. It matches on
    the first fold's rejection and end, as the scan does: a rejection is
    shared; an end is shared, with no rejection; and while the first
    reads on, so does the second, with the same outputs, and the two go
    on with the next piece. Nothing is compared before the first piece,
    past a rejection or past an end.

    Each part is needed. On [empty 1 +> "-" +> empty 2], with hole 2
    read by the delimited fold up to [-] and two folds for hole 1, the
    two matches differ when the folds differ in one part only:
    - the rejection: [rejectedFold] with the reasons [a] and [b] fail
      naming hole 1, with [a] and with [b];
    - the end: the delimited fold up to [-] against a fold that ends at
      once with the empty filling, handing back all it reads. On [x-y],
      finished, the first is done, and the second fails expecting [-]
      with [x-y] unread;
    - the outputs while reading: the delimited fold up to [-] against
      the same fold with every filling mapped to [z]. After the piece
      [x], the prefix views fill hole 1 with [x] and with [z];
    - the later pieces: the delimited fold up to [-] against the same
      fold guarded to reject every piece but [x]. On the pieces [x] and
      [-y], the first is done and the second fails at hole 1. *)
Fixpoint FoldsAgreeOnPieces
    (foldFirst foldSecond : FillingFold Character Filling)
    (pieces : list (list Character)) : Prop :=
  match pieces with
  | [] => True
  | piece :: laterPieces =>
      match fillingRejected (foldMore foldFirst piece),
            fillingEnded (foldMore foldFirst piece) with
      | Some reason, _ =>
          fillingRejected (foldMore foldSecond piece) = Some reason
      | None, Some ended =>
          fillingRejected (foldMore foldSecond piece) = None
          /\ fillingEnded (foldMore foldSecond piece) = Some ended
      | None, None =>
          foldOutputs (foldMore foldSecond piece)
            = foldOutputs (foldMore foldFirst piece)
          /\ FoldsAgreeOnPieces (foldMore foldFirst piece)
               (foldMore foldSecond piece) laterPieces
      end
  end.

(** [foldFirst] and [foldSecond] agree until they end, on any pieces fed
    in turn. Like [Lawful], a plain [forall] over the pieces, so proofs
    go by induction. *)
Definition FoldsAgreeUntilEnded
    (foldFirst foldSecond : FillingFold Character Filling) : Prop :=
  forall pieces : list (list Character),
    FoldsAgreeOnPieces foldFirst foldSecond pieces.

(** Every fold agrees with itself until it ends. *)
Lemma foldsAgreeUntilEnded_refl (holeFold : FillingFold Character Filling) :
  FoldsAgreeUntilEnded holeFold holeFold.
Proof.
  intros pieces. revert holeFold.
  induction pieces as [| piece laterPieces laterAgree];
    intros holeFold; simpl; [exact I |].
  destruct (fillingRejected (foldMore holeFold piece)) as [reason |];
    [reflexivity |].
  destruct (fillingEnded (foldMore holeFold piece)) as [ended |];
    [split; reflexivity |].
  split; [reflexivity | apply laterAgree].
Qed.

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

(** ** The tests' prefix fold

    A fold that ends at the shortest prefix of the text read that a test
    accepts, the empty prefix included, with that prefix as its filling,
    handing back the rest. Until then it reads on, its filling the text
    read so far; it never rejects. It can end at a piece's end too, so
    with nothing handed back. *)

Section PrefixFold.
Context {Character : Type}.

(** The test: whether the fold ends at a prefix of the text read. *)
Context (endsHere : list Character -> bool).

(** The fold having read [textSoFar], no prefix of which the test
    accepts: its filling so far is the text read, and it has neither
    rejected nor ended. Fed [moreText], it tests each new prefix once,
    the shortest first, and ends at the first one accepted, handing back
    the rest of [moreText]; or it reads on. The tests' [readOn], with
    [readMore] as its [foldMore]. *)
CoFixpoint prefixReadOn (textSoFar : list Character)
  : FillingFold Character (list Character) :=
  MkFillingFold (inr textSoFar) None None
    (fun moreText =>
       match find (fun count => endsHere (textSoFar ++ firstn count moreText))
                  (seq 1 (length moreText)) with
       | Some count =>
           endedFold (textSoFar ++ firstn count moreText)
             (inr (textSoFar ++ firstn count moreText))
             [skipn count moreText]
       | None => prefixReadOn (textSoFar ++ moreText)
       end).

(** The prefix fold: the tests' [firstPrefixFold]. *)
Definition firstPrefixFold : FillingFold Character (list Character) :=
  if endsHere [] then endedFold [] (inr []) [] else prefixReadOn [].

End PrefixFold.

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

(** Every text starts itself. *)
Lemma isPrefixOf_self (text : list Character) :
  isPrefixOf text text = true.
Proof.
  apply isPrefixOf_spec. exists []. symmetry. apply app_nil_r.
Qed.

(** A delimiter, split at itself, has nothing before it. *)
Lemma delimiterSplit_self (delimiterText : list Character) :
  delimiterSplit delimiterText delimiterText = ([], delimiterText).
Proof.
  unfold delimiterSplit.
  destruct delimiterText as [| delimiterHead delimiterRest];
    [reflexivity |].
  cbn [breakOn].
  rewrite isPrefixOf_self. reflexivity.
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

(** Of two suffixes of one text, the shorter is a suffix of the
    longer. *)
Lemma isSuffix_by_length (shorter longer text : list Character) :
  IsSuffix shorter text -> IsSuffix longer text ->
  length shorter <= length longer -> IsSuffix shorter longer.
Proof.
  intros [beforeShorter shorterIn] [beforeLonger longerIn] shorterLength.
  (* The text before the longer one starts the text before the shorter. *)
  destruct (isPrefix_by_length beforeLonger beforeShorter text)
    as [between betweenIs].
  - exists longer. exact longerIn.
  - exists shorter. exact shorterIn.
  - pose proof (f_equal (@length Character) shorterIn) as shorterLengths.
    rewrite longerIn, !length_app in shorterLengths. lia.
  - exists between. apply (app_inv_head beforeLonger).
    rewrite app_assoc, <- betweenIs, <- shorterIn. symmetry. exact longerIn.
Qed.

(** The text before the end [back] is the same when more is read and
    handed back. *)
Lemma dropEnd_app (back text more : list Character) :
  dropEnd (length (back ++ more)) (text ++ more)
  = dropEnd (length back) text.
Proof.
  unfold dropEnd. rewrite !length_app.
  replace (length text + length more - (length back + length more))
    with (length text - length back) by lia.
  rewrite firstn_app.
  replace (length text - length back - length text) with 0 by lia.
  apply app_nil_r.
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
    rewrite isPrefixOf_self in notInText. discriminate.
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

(** A text that doesn't hold [character] moves the first occurrence in
    the text after it by its own length. It needs a needle of one
    character: a longer one can start in the first text and end in the
    second. *)
Lemma breakOn_character_app (character : Character)
    (text more : list Character) :
  snd (breakOn [character] text) = [] ->
  breakOn [character] (text ++ more)
  = (text ++ fst (breakOn [character] more),
     snd (breakOn [character] more)).
Proof.
  induction text as [| textHead textRest restMoves]; cbn [app].
  - intros _. destruct (breakOn [character] more); reflexivity.
  - cbn [breakOn isPrefixOf].
    destruct (characterEqDec character textHead); [discriminate |].
    destruct (breakOn [character] textRest) as [beforeNeedle fromNeedle].
    cbn [fst snd] in *. intros isNil. rewrite restMoves by exact isNil.
    reflexivity.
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

(** A text cut before the first occurrence of the delimiter in the text
    followed by the delimiter, as the tests' [genEndingBefore] cuts it,
    is a prefix of the text, and the delimiter first occurs right after
    it: split at the delimiter, the cut followed by the delimiter is the
    cut and the delimiter. For any delimiter, the empty one included,
    which cuts nothing. *)
Lemma delimiterSplit_cut (delimiterText text cutText : list Character) :
  cutText = fst (delimiterSplit delimiterText (text ++ delimiterText)) ->
  IsPrefix cutText text
  /\ delimiterSplit delimiterText (cutText ++ delimiterText)
     = (cutText, delimiterText).
Proof.
  intros cutIs. unfold delimiterSplit in *.
  destruct delimiterText as [| delimiterHead delimiterRest].
  - simpl in cutIs. rewrite app_nil_r in cutIs. subst cutText.
    rewrite app_nil_r.
    split; [exists []; symmetry; apply app_nil_r | reflexivity].
  - remember (delimiterHead :: delimiterRest) as delimiterWhole
      eqn:delimiterIs.
    assert (delimiterNotNil : delimiterWhole <> [])
      by (subst delimiterWhole; discriminate).
    pose proof (breakOn_join delimiterWhole (text ++ delimiterWhole))
      as wholeJoin.
    destruct (breakOn delimiterWhole (text ++ delimiterWhole))
      as [beforeDelimiter fromDelimiter] eqn:wholeSplit.
    simpl in cutIs, wholeJoin. subst beforeDelimiter.
    (* The delimiter starts where the text ends, so the cut is no longer
       than the text. *)
    assert (cutShorter : length cutText <= length text).
    { destruct (Nat.le_gt_cases (length cutText) (length text))
        as [shorter | longer]; [exact shorter | exfalso].
      pose proof (breakOn_first delimiterWhole (text ++ delimiterWhole)
                    text delimiterWhole eq_refl) as notStarts.
      rewrite wholeSplit, isPrefixOf_self in notStarts.
      discriminate (notStarts longer). }
    assert (cutPrefix : IsPrefix cutText text).
    { apply (isPrefix_by_length _ _ (text ++ delimiterWhole));
        [exists fromDelimiter; exact wholeJoin
        | exists delimiterWhole; reflexivity
        | exact cutShorter]. }
    split; [exact cutPrefix |].
    (* What follows the cut is not empty, so it starts with the
       delimiter. *)
    assert (fromNotNil : fromDelimiter <> []).
    { intros isNil. subst fromDelimiter.
      apply (f_equal (@length Character)) in wholeJoin.
      rewrite !length_app in wholeJoin. simpl in wholeJoin.
      destruct delimiterWhole; [contradiction | simpl in *; lia]. }
    destruct (breakOn_from delimiterWhole (text ++ delimiterWhole))
      as [isNil | [afterDelimiter fromIs]];
      rewrite wholeSplit in *; simpl in *; [contradiction |].
    (* The delimiter is found in the cut followed by it, since it starts
       right after the cut; so reading on past it moves neither part. *)
    pose proof (breakOn_join delimiterWhole (cutText ++ delimiterWhole))
      as cutJoin.
    assert (foundIn :
              snd (breakOn delimiterWhole (cutText ++ delimiterWhole))
              <> []).
    { intros isNil. rewrite isNil, app_nil_r in cutJoin.
      pose proof (breakOn_first delimiterWhole (cutText ++ delimiterWhole)
                    cutText delimiterWhole eq_refl) as notStarts.
      rewrite <- cutJoin, isPrefixOf_self, length_app in notStarts.
      destruct delimiterWhole as [| firstCharacter laterCharacters];
        [contradiction | simpl in notStarts].
      discriminate (notStarts ltac:(lia)). }
    pose proof (breakOn_extend delimiterWhole (cutText ++ delimiterWhole)
                  afterDelimiter foundIn) as extended.
    rewrite <- app_assoc, <- fromIs, <- wholeJoin, wholeSplit in extended.
    destruct (breakOn delimiterWhole (cutText ++ delimiterWhole))
      as [cutBefore cutFrom].
    simpl in extended. injection extended as beforeIs fromIsDelimiter.
    rewrite fromIs in fromIsDelimiter.
    apply app_inv_tail in fromIsDelimiter. subst. reflexivity.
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

(** The public [rejectedFold] keeps its fillings: it never shows one. *)
Lemma rejectedFold_keepsFillings {Filling : Type} (reason : list Character) :
  KeepsFillings (rejectedFold (Filling := Filling) reason).
Proof.
  unfold KeepsFillings, runFold, rejectedFold.
  intros text more [value runIs].
  cbn in runIs. discriminate runIs.
Qed.

(** The public [rejectedFold] holds its fillings: it never shows one. *)
Lemma rejectedFold_holdsFillings {Filling : Type} (reason : list Character) :
  HoldsFillings (rejectedFold (Filling := Filling) reason).
Proof.
  split; [apply rejectedFold_keepsFillings |].
  unfold runFold, rejectedFold.
  intros text more [value runIs].
  cbn in runIs. discriminate runIs.
Qed.

(** ** Mapping over a fold's fillings *)

(** Reading a chunk commutes with mapping over the fillings. *)
Lemma foldMore_mapFold {Filling Mapped : Type} (change : Filling -> Mapped)
    (holeFold : FillingFold Character Filling) (chunk : list Character) :
  foldMore (mapFold change holeFold) chunk
  = mapFold change (foldMore holeFold chunk).
Proof. reflexivity. Qed.

(** Reading pieces commutes with mapping over the fillings: the mapped
    fold reaches the map of the fold that [holeFold] reaches. *)
Lemma mapFold_reached {Filling Mapped : Type} (change : Filling -> Mapped)
    (holeFold : FillingFold Character Filling)
    (pieces : list (list Character)) :
  fold_left foldMore pieces (mapFold change holeFold)
  = mapFold change (fold_left foldMore pieces holeFold).
Proof.
  revert holeFold.
  induction pieces as [| piece later laterReached]; intros holeFold;
    [reflexivity |].
  exact (laterReached (foldMore holeFold piece)).
Qed.

(** The mapped fold's outputs are those of [holeFold], mapped. *)
Lemma foldOutputs_mapFold {Filling Mapped : Type}
    (change : Filling -> Mapped) (holeFold : FillingFold Character Filling) :
  foldOutputs (mapFold change holeFold)
  = mapOutputs change (foldOutputs holeFold).
Proof. reflexivity. Qed.

(** What the mapped fold makes of [text] is what [holeFold] makes of it,
    mapped. *)
Lemma runFold_mapFold {Filling Mapped : Type} (change : Filling -> Mapped)
    (holeFold : FillingFold Character Filling) (text : list Character) :
  runFold (mapFold change holeFold) text
  = mapFilling change (runFold holeFold text).
Proof. reflexivity. Qed.

(** A one-to-one [change] maps different outputs to different outputs. *)
Lemma mapOutputs_injective {Filling Mapped : Type}
    (change : Filling -> Mapped) :
  (forall first second : Filling,
     change first = change second -> first = second) ->
  forall outputs others
    : (list Character + Filling) * option (list Character)
      * option (Filling * list Character),
  mapOutputs change outputs = mapOutputs change others -> outputs = others.
Proof.
  intros oneToOne [[soFar rejected] ended]
    [[otherSoFar otherRejected] otherEnded] sameMapped.
  pose proof (f_equal (fun outputs => fst (fst outputs)) sameMapped)
    as sameSoFar.
  pose proof (f_equal (fun outputs => snd (fst outputs)) sameMapped)
    as sameRejected.
  pose proof (f_equal snd sameMapped) as sameEnded.
  cbn in sameSoFar, sameRejected, sameEnded.
  (* The fillings so far are equal, since [change] is one-to-one. *)
  assert (equalSoFar : soFar = otherSoFar).
  { destruct soFar as [reason | value],
      otherSoFar as [otherReason | otherValue];
      cbn in sameSoFar; try discriminate;
      injection sameSoFar as sameValue.
    - rewrite sameValue. reflexivity.
    - rewrite (oneToOne value otherValue sameValue). reflexivity. }
  (* The ends are equal, since [change] is one-to-one. *)
  assert (equalEnded : ended = otherEnded).
  { destruct ended as [[value back] |],
      otherEnded as [[otherValue otherBack] |];
      cbn in sameEnded; try discriminate; [| reflexivity].
    injection sameEnded as sameValue sameBack.
    rewrite (oneToOne value otherValue sameValue), sameBack. reflexivity. }
  rewrite equalSoFar, sameRejected, equalEnded. reflexivity.
Qed.

(** Mapping over the fillings of a lawful fold gives a lawful fold, for
    any [change]. *)
Lemma mapFold_lawful {Filling Mapped : Type} (change : Filling -> Mapped)
    (holeFold : FillingFold Character Filling) :
  Lawful holeFold -> Lawful (mapFold change holeFold).
Proof.
  intros lawful pieces more. cbv zeta.
  pose proof (lawful pieces more) as laws. cbv zeta in laws.
  destruct laws as (chunking & emptyRead & rejectionFinal & endFinal
                    & neverBoth & whereEnded).
  rewrite mapFold_reached, !foldMore_mapFold, !foldOutputs_mapFold.
  split; [rewrite chunking; reflexivity |].
  split; [rewrite emptyRead; reflexivity |].
  split.
  { intros rejected.
    destruct (rejectionFinal rejected) as [[reason soFarIs] stillRejected].
    split; [exists reason; cbn; rewrite soFarIs; reflexivity |].
    exact stillRejected. }
  split.
  { intros value back mappedEnded. cbn in mappedEnded |- *.
    destruct (fillingEnded (fold_left foldMore pieces holeFold))
      as [[original originalBack] |] eqn:endedIs; [| discriminate].
    injection mappedEnded as valueIs backIs. subst value back.
    destruct (endFinal original originalBack eq_refl)
      as [endedOn notRejected].
    rewrite endedOn. split; [reflexivity | exact notRejected]. }
  split.
  { destruct neverBoth as [notRejected | notEnded];
      [left; exact notRejected | right].
    cbn. rewrite notEnded. reflexivity. }
  intros value back mappedEnded. cbn in mappedEnded.
  destruct (fillingEnded (fold_left foldMore pieces holeFold))
    as [[original originalBack] |] eqn:endedIs; [| discriminate].
  injection mappedEnded as valueIs backIs. subst value back.
  destruct (whereEnded original originalBack eq_refl)
    as (beforeEnd & textIs & runIs).
  exists beforeEnd. split; [exact textIs |].
  rewrite runFold_mapFold, runIs. reflexivity.
Qed.

(** A fold whose fillings mapped by a one-to-one [change] give a lawful
    fold is lawful. One-to-one is needed: a fold over the truth values
    may break only the law on where it ends, which a constant map
    hides. *)
Lemma mapFold_lawful_reflected {Filling Mapped : Type}
    (change : Filling -> Mapped) (holeFold : FillingFold Character Filling) :
  (forall first second : Filling,
     change first = change second -> first = second) ->
  Lawful (mapFold change holeFold) -> Lawful holeFold.
Proof.
  intros oneToOne mappedLawful pieces more. cbv zeta.
  pose proof (mappedLawful pieces more) as laws. cbv zeta in laws.
  rewrite mapFold_reached, !foldMore_mapFold, !foldOutputs_mapFold in laws.
  destruct laws as (chunking & emptyRead & rejectionFinal & endFinal
                    & neverBoth & whereEnded).
  (* The fold reached by the pieces, mapped, ended as the original one. *)
  assert (mappedEnded :
    forall (value : Filling) (back : list Character),
      fillingEnded (fold_left foldMore pieces holeFold)
      = Some (value, back) ->
      fillingEnded (mapFold change (fold_left foldMore pieces holeFold))
      = Some (change value, back)).
  { intros value back endedIs. cbn. rewrite endedIs. reflexivity. }
  split; [exact (mapOutputs_injective change oneToOne _ _ chunking) |].
  split; [exact (mapOutputs_injective change oneToOne _ _ emptyRead) |].
  split.
  { intros rejected.
    destruct (rejectionFinal rejected) as [[reason soFarIs] stillRejected].
    split; [| exact stillRejected].
    cbn in soFarIs.
    destruct (fillingSoFar (fold_left foldMore pieces holeFold))
      as [originalReason | value];
      [exists originalReason; reflexivity | discriminate]. }
  split.
  { intros value back endedIs.
    destruct (endFinal (change value) back (mappedEnded value back endedIs))
      as [endedOn notRejected].
    cbn in endedOn.
    destruct (fillingEnded
                (foldMore (fold_left foldMore pieces holeFold) more))
      as [[other otherBack] |] eqn:originalEndedOn; [| discriminate].
    injection endedOn as sameValue sameBack.
    rewrite (oneToOne other value sameValue), sameBack.
    split; [reflexivity | exact notRejected]. }
  split.
  { destruct neverBoth as [notRejected | notEnded];
      [left; exact notRejected | right].
    cbn in notEnded.
    destruct (fillingEnded (fold_left foldMore pieces holeFold));
      [discriminate | reflexivity]. }
  intros value back endedIs.
  destruct (whereEnded (change value) back (mappedEnded value back endedIs))
    as (beforeEnd & textIs & runIs).
  exists beforeEnd. split; [exact textIs |].
  rewrite runFold_mapFold in runIs.
  destruct (runFold holeFold beforeEnd) as [reason | other];
    cbn in runIs; [discriminate |].
  injection runIs as sameValue.
  rewrite (oneToOne other value sameValue). reflexivity.
Qed.

(** Mapping over a fold's fillings keeps and reflects keeping its
    fillings, for any [change]. *)
Lemma mapFold_keepsFillings {Filling Mapped : Type}
    (change : Filling -> Mapped) (holeFold : FillingFold Character Filling) :
  KeepsFillings (mapFold change holeFold) <-> KeepsFillings holeFold.
Proof.
  unfold KeepsFillings. split.
  - intros mappedKeeps text more [value runIs].
    (* The mapped fold shows the mapped filling for [text]. *)
    assert (mappedRun : exists mappedValue : Mapped,
               runFold (mapFold change holeFold) text = inr mappedValue).
    { exists (change value). rewrite runFold_mapFold, runIs. reflexivity. }
    destruct (mappedKeeps text more mappedRun) as [notRejected endsLater].
    split; [exact notRejected |].
    intros endValue back endedIs.
    apply (endsLater (change endValue) back).
    cbn. rewrite endedIs. reflexivity.
  - intros keeps text more [mappedValue mappedRunIs].
    rewrite runFold_mapFold in mappedRunIs.
    destruct (runFold holeFold text) as [reason | value] eqn:runIs;
      cbn in mappedRunIs; [discriminate |].
    destruct (keeps text more (ex_intro _ value runIs))
      as [notRejected endsLater].
    split; [exact notRejected |].
    intros endValue back mappedEnded. cbn in mappedEnded.
    destruct (fillingEnded (foldMore holeFold (text ++ more)))
      as [[other otherBack] |] eqn:endedIs; [| discriminate].
    injection mappedEnded as _ sameBack.
    rewrite <- sameBack. exact (endsLater other otherBack eq_refl).
Qed.

(** Mapping over a fold's fillings keeps and reflects holding its
    fillings, for any [change]. *)
Lemma mapFold_holdsFillings {Filling Mapped : Type}
    (change : Filling -> Mapped) (holeFold : FillingFold Character Filling) :
  HoldsFillings (mapFold change holeFold) <-> HoldsFillings holeFold.
Proof.
  pose proof (mapFold_keepsFillings change holeFold) as keepsIff.
  unfold HoldsFillings. split.
  - intros [mappedKeeps mappedReadsOn].
    split; [exact (proj1 keepsIff mappedKeeps) |].
    intros text more [value runIs].
    (* The mapped fold shows the mapped filling for [text]. *)
    assert (mappedRun : exists mappedValue : Mapped,
               runFold (mapFold change holeFold) text = inr mappedValue).
    { exists (change value). rewrite runFold_mapFold, runIs. reflexivity. }
    destruct (mappedReadsOn text more mappedRun)
      as [mappedEnded | [mappedValue mappedRunIs]].
    + left. intro originalNotEnded. apply mappedEnded.
      rewrite foldMore_mapFold. cbn. rewrite originalNotEnded. reflexivity.
    + right. rewrite runFold_mapFold in mappedRunIs.
      destruct (runFold holeFold (text ++ more)) as [reason | laterValue];
        cbn in mappedRunIs; [discriminate |].
      exists laterValue. reflexivity.
  - intros [keeps readsOn].
    split; [exact (proj2 keepsIff keeps) |].
    intros text more [mappedValue mappedRunIs].
    rewrite runFold_mapFold in mappedRunIs.
    destruct (runFold holeFold text) as [reason | value] eqn:runIs;
      cbn in mappedRunIs; [discriminate |].
    destruct (readsOn text more (ex_intro _ value runIs))
      as [originalEnded | [laterValue laterRunIs]].
    + left. intro mappedNotEnded. apply originalEnded.
      rewrite foldMore_mapFold in mappedNotEnded. cbn in mappedNotEnded.
      destruct (fillingEnded (foldMore holeFold (text ++ more)));
        [discriminate | reflexivity].
    + right. exists (change laterValue).
      rewrite runFold_mapFold, laterRunIs. reflexivity.
Qed.

(** [mappedFold] shows the map of [holeFold]: before any text, and after
    each of any pieces read in turn, its outputs are those of [holeFold]
    with [change] applied to the fillings. [mapFold change holeFold] does
    so, and so does any fold that shows what it shows. *)
Definition ShowsMapped {Filling Mapped : Type} (change : Filling -> Mapped)
    (holeFold : FillingFold Character Filling)
    (mappedFold : FillingFold Character Mapped) : Prop :=
  forall pieces : list (list Character),
    foldOutputs (fold_left foldMore pieces mappedFold)
    = mapOutputs change (foldOutputs (fold_left foldMore pieces holeFold)).

(** The mapped fold shows the map. *)
Lemma showsMapped_mapFold {Filling Mapped : Type}
    (change : Filling -> Mapped) (holeFold : FillingFold Character Filling) :
  ShowsMapped change holeFold (mapFold change holeFold).
Proof. intros pieces. rewrite mapFold_reached. reflexivity. Qed.

(** A fold that shows the map of another still does once both have read
    the same chunk. *)
Lemma showsMapped_more {Filling Mapped : Type} (change : Filling -> Mapped)
    (holeFold : FillingFold Character Filling)
    (mappedFold : FillingFold Character Mapped) (chunk : list Character) :
  ShowsMapped change holeFold mappedFold ->
  ShowsMapped change (foldMore holeFold chunk) (foldMore mappedFold chunk).
Proof. intros showsMapped pieces. exact (showsMapped (chunk :: pieces)). Qed.

(** What a fold that shows the map of another shows now, output by
    output. *)
Lemma showsMapped_outputs {Filling Mapped : Type}
    (change : Filling -> Mapped) (holeFold : FillingFold Character Filling)
    (mappedFold : FillingFold Character Mapped) :
  ShowsMapped change holeFold mappedFold ->
  fillingSoFar mappedFold = mapFilling change (fillingSoFar holeFold)
  /\ fillingRejected mappedFold = fillingRejected holeFold
  /\ fillingEnded mappedFold
     = option_map (mapEnded change) (fillingEnded holeFold).
Proof.
  intros showsMapped. pose proof (showsMapped []) as shownNow.
  injection shownNow as soFarIs rejectedIs endedIs. auto.
Qed.

(** Showing the map carries through a further map on each side, [outer]
    and [mappedOuter], when these commute with the maps. *)
Lemma showsMapped_through {Filling Mapped Outer MappedOuter : Type}
    (change : Filling -> Mapped) (outer : Filling -> Outer)
    (mappedOuter : Mapped -> MappedOuter)
    (changeOuter : Outer -> MappedOuter)
    (holeFold : FillingFold Character Filling)
    (mappedFold : FillingFold Character Mapped) :
  (forall value : Filling,
     mappedOuter (change value) = changeOuter (outer value)) ->
  ShowsMapped change holeFold mappedFold ->
  ShowsMapped changeOuter (mapFold outer holeFold)
    (mapFold mappedOuter mappedFold).
Proof.
  intros commutes showsMapped pieces.
  rewrite !mapFold_reached, !foldOutputs_mapFold, (showsMapped pieces).
  destruct (foldOutputs (fold_left foldMore pieces holeFold))
    as [[[reason | value] rejected] [[endValue handedBack] |]];
    unfold mapOutputs, mapFilling, option_map, mapEnded; cbn [fst snd];
    rewrite ?commutes; reflexivity.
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
    rejection keeps its reason. Without that, chunking can matter
    ([FoldExamples.delimitedFold_needs_keepsReason]). *)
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

(** ** The delimited fold with two reasons *)

Section DelimitedFoldReasons.
Context {Character : Type} `{CharacterEq Character}.

(** The delimited fold with any two reasons for an ended fold's whole
    reading, [pastDelimiter] and [pastDelimiterSecond], having read the
    same text [textSoFar], agrees with itself until it ends: a reason
    shows only in the whole reading of an ended fold. The rejection
    [rejection], the delimiter [delimiterText] and the text read are
    shared, since with any of them different the two differ before they
    end: forbidding a character rejects a filling the other accepts,
    another delimiter ends elsewhere, and another text read is another
    reading. *)
Lemma readFrom_agreeUntilEnded
    (pastDelimiter pastDelimiterSecond : list Character)
    (rejection : list Character -> option (list Character))
    (delimiterText textSoFar : list Character) :
  FoldsAgreeUntilEnded
    (readFrom pastDelimiter rejection delimiterText textSoFar)
    (readFrom pastDelimiterSecond rejection delimiterText textSoFar).
Proof.
  intros pieces. revert textSoFar.
  induction pieces as [| piece laterPieces laterAgree];
    intros textSoFar; [exact I |].
  cbn [FoldsAgreeOnPieces]. rewrite !readFrom_more.
  destruct (rejection (certainText delimiterText textSoFar)) as [reason |];
    [reflexivity |].
  destruct (delimiterRead delimiterText textSoFar); [split; reflexivity |].
  (* Both read on, from the text read with the piece. *)
  pose proof (readFrom_outputs pastDelimiter rejection delimiterText
                (textSoFar ++ piece)) as firstOutputs.
  pose proof (readFrom_outputs pastDelimiterSecond rejection delimiterText
                (textSoFar ++ piece)) as secondOutputs.
  pose proof (f_equal (fun outputs => snd (fst outputs)) firstOutputs)
    as firstRejected.
  pose proof (f_equal (fun outputs => snd (fst outputs)) secondOutputs)
    as secondRejected.
  pose proof (f_equal snd firstOutputs) as firstEnded.
  pose proof (f_equal snd secondOutputs) as secondEnded.
  cbn [fst snd foldOutputs] in firstRejected, secondRejected, firstEnded,
    secondEnded.
  rewrite firstRejected, secondRejected, firstEnded, secondEnded.
  destruct (rejection (certainText delimiterText (textSoFar ++ piece)))
    as [reasonNow |]; [reflexivity |].
  destruct (delimiterRead delimiterText (textSoFar ++ piece));
    [split; reflexivity |].
  split; [rewrite firstOutputs, secondOutputs; reflexivity | apply laterAgree].
Qed.

End DelimitedFoldReasons.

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

(** Two tests that agree on every item of [items] find the same item in
    it. *)
Lemma find_ext_in {Item : Type} (test sameTest : Item -> bool)
    (items : list Item) :
  (forall item : Item, In item items -> test item = sameTest item) ->
  find test items = find sameTest items.
Proof.
  induction items as [| head tail tailSame]; intros agree; [reflexivity |].
  simpl. rewrite (agree head (or_introl eq_refl)).
  rewrite tailSame; [reflexivity |].
  intros item inTail. apply agree. right. exact inTail.
Qed.

(** Searching the numbers from [offset + start] on is searching those
    from [start] on with the test shifted by [offset], then shifting what
    is found. *)
Lemma find_seq_shift (test : nat -> bool) (offset start count : nat) :
  find test (seq (offset + start) count)
  = option_map (Nat.add offset)
      (find (fun number => test (offset + number)) (seq start count)).
Proof.
  revert start.
  induction count as [| shorter shorterShift]; intros start;
    [reflexivity |].
  simpl. destruct (test (offset + start)); [reflexivity |].
  rewrite <- shorterShift. rewrite Nat.add_succ_r. reflexivity.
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

(** ** The prefix fold is lawful *)

Section PrefixFoldLaws.
Context {Character : Type}.

(** The test of the prefix fold. *)
Context (endsHere : list Character -> bool).

(** The length of the shortest prefix of [text] that the test accepts,
    the empty one included, if there is one. *)
Definition shortestAccepted (text : list Character) : option nat :=
  find (fun count => endsHere (firstn count text)) (seq 0 (S (length text))).

(** The outputs of the prefix fold, having read [text]: ended at the
    shortest prefix the test accepts, with that prefix as its filling so
    far, handing back the rest; or reading on, its filling the text. *)
Definition prefixOutputs (text : list Character)
  : (list Character + list Character) * option (list Character)
    * option (list Character * list Character) :=
  match shortestAccepted text with
  | Some count =>
      (inr (firstn count text), None,
       Some (firstn count text, skipn count text))
  | None => (inr text, None, None)
  end.

(** The shortest prefix accepted is a prefix of the text, and accepted. *)
Lemma shortestAccepted_found (text : list Character) (count : nat) :
  shortestAccepted text = Some count ->
  count <= length text /\ endsHere (firstn count text) = true.
Proof.
  unfold shortestAccepted. intros foundIs.
  destruct (find_some _ _ foundIs) as [inSeq accepted].
  apply in_seq in inSeq. split; [lia | exact accepted].
Qed.

(** With no prefix of [text] accepted, the test refuses every prefix of
    it, the empty one and [text] itself included. *)
Lemma shortestAccepted_none (text : list Character) (count : nat) :
  shortestAccepted text = None -> count <= length text ->
  endsHere (firstn count text) = false.
Proof.
  unfold shortestAccepted. intros noneIs countBound.
  apply (find_none _ _ noneIs). apply in_seq. lia.
Qed.

(** The numbers up to the length of [text ++ more] are those up to the
    length of [text], then the rest; on the first ones, the prefixes of
    [text ++ more] are those of [text]. *)
Lemma shortestAccepted_split (text more : list Character) :
  shortestAccepted (text ++ more)
  = find (fun count => endsHere (firstn count (text ++ more)))
      (seq 0 (S (length text))
       ++ seq (S (length text)) (length more))
  /\ find (fun count => endsHere (firstn count (text ++ more)))
       (seq 0 (S (length text)))
     = shortestAccepted text.
Proof.
  split.
  - unfold shortestAccepted. rewrite length_app.
    rewrite <- (seq_app (S (length text))). reflexivity.
  - apply find_ext_in. intros count inSeq. apply in_seq in inSeq.
    rewrite firstn_app.
    replace (count - length text) with 0 by lia.
    rewrite app_nil_r. reflexivity.
Qed.

(** Once a prefix is accepted, it stays the shortest accepted as more
    text is read. *)
Lemma shortestAccepted_extends (text more : list Character) (count : nat) :
  shortestAccepted text = Some count ->
  shortestAccepted (text ++ more) = Some count.
Proof.
  intros foundIs.
  destruct (shortestAccepted_split text more) as [wholeIs firstIs].
  rewrite wholeIs. apply find_app_found. rewrite firstIs. exact foundIs.
Qed.

(** With no prefix of [text] accepted, the shortest accepted prefix of
    [text ++ more] is the first new one, [text] then the first
    characters of [more], the shortest first. *)
Lemma shortestAccepted_after_none (text more : list Character) :
  shortestAccepted text = None ->
  shortestAccepted (text ++ more)
  = option_map (Nat.add (length text))
      (find (fun count => endsHere (text ++ firstn count more))
         (seq 1 (length more))).
Proof.
  intros noneIs.
  destruct (shortestAccepted_split text more) as [wholeIs firstIs].
  rewrite wholeIs, find_app_none.
  - replace (S (length text)) with (length text + 1) by lia.
    rewrite find_seq_shift. f_equal.
    apply find_ext_in. intros count inSeq. apply in_seq in inSeq.
    rewrite firstn_app, firstn_all2 by lia.
    replace (length text + count - length text) with count by lia.
    reflexivity.
  - apply find_none. rewrite firstIs. exact noneIs.
Qed.

(** On the prefixes of [firstn count text], the test is the test on the
    prefixes of [text]: the search in the first [count] characters of
    [text] is the search of [text]'s prefixes up to [count] long. *)
Lemma shortestAccepted_firstn (text : list Character) (count : nat) :
  count <= length text ->
  shortestAccepted (firstn count text)
  = find (fun shorter => endsHere (firstn shorter text)) (seq 0 (S count)).
Proof.
  intros countBound.
  unfold shortestAccepted. rewrite firstn_length_le by exact countBound.
  apply find_ext_in. intros shorter inSeq. apply in_seq in inSeq.
  rewrite firstn_firstn. replace (Nat.min shorter count) with shorter
    by lia.
  reflexivity.
Qed.

(** The shortest accepted prefix of a text is its own shortest accepted
    prefix. *)
Lemma shortestAccepted_self (text : list Character) (count : nat) :
  shortestAccepted text = Some count ->
  shortestAccepted (firstn count text) = Some count.
Proof.
  intros foundIs.
  destruct (shortestAccepted_found text count foundIs) as [countBound _].
  rewrite (shortestAccepted_firstn text count countBound).
  unfold shortestAccepted in foundIs.
  replace (S (length text)) with (S count + (length text - count))
    in foundIs by lia.
  rewrite seq_app in foundIs.
  destruct (find (fun shorter => endsHere (firstn shorter text))
              (seq 0 (S count))) as [earlier |] eqn:earlierIs.
  - rewrite (find_app_found _ _ _ _ earlierIs) in foundIs. exact foundIs.
  - (* None up to [count] would put [count] past itself. *)
    rewrite find_app_none in foundIs by (apply find_none; exact earlierIs).
    destruct (find_some _ _ foundIs) as [inLater _].
    apply in_seq in inLater. lia.
Qed.

(** No prefix shorter than the shortest accepted one has an accepted
    prefix of its own. *)
Lemma shortestAccepted_before (text : list Character) (count shorter : nat) :
  shortestAccepted text = Some count -> shorter < count ->
  shortestAccepted (firstn shorter text) = None.
Proof.
  intros foundIs shorterBound.
  destruct (shortestAccepted_found text count foundIs) as [countBound _].
  rewrite (shortestAccepted_firstn text shorter) by lia.
  destruct (find (fun prefixLength => endsHere (firstn prefixLength text))
              (seq 0 (S shorter))) as [earlier |] eqn:earlierIs;
    [| reflexivity].
  (* One found up to [shorter] would be the shortest, before [count]. *)
  unfold shortestAccepted in foundIs.
  replace (S (length text)) with (S shorter + (length text - shorter))
    in foundIs by lia.
  rewrite seq_app, (find_app_found _ _ _ _ earlierIs) in foundIs.
  injection foundIs as earlierIsCount.
  destruct (find_some _ _ earlierIs) as [inSeq _].
  apply in_seq in inSeq. lia.
Qed.

(** The prefix fold, having read [textSoFar], no prefix of which the
    test accepts, then [pieces], has the outputs of having read their
    text at once. *)
Lemma prefixReadOn_reached (pieces : list (list Character))
    (textSoFar : list Character) :
  shortestAccepted textSoFar = None ->
  foldOutputs (fold_left foldMore pieces (prefixReadOn endsHere textSoFar))
  = prefixOutputs (textSoFar ++ concat pieces).
Proof.
  revert textSoFar.
  induction pieces as [| piece later laterReached];
    intros textSoFar noneIs.
  - unfold prefixOutputs. rewrite app_nil_r, noneIs. reflexivity.
  - cbn [fold_left concat].
    pose proof (shortestAccepted_after_none textSoFar piece noneIs)
      as afterIs.
    change (foldMore (prefixReadOn endsHere textSoFar) piece)
      with (match find (fun count =>
                          endsHere (textSoFar ++ firstn count piece))
                    (seq 1 (length piece)) with
            | Some count =>
                endedFold (textSoFar ++ firstn count piece)
                  (inr (textSoFar ++ firstn count piece))
                  [skipn count piece]
            | None => prefixReadOn endsHere (textSoFar ++ piece)
            end).
    destruct (find (fun count => endsHere (textSoFar ++ firstn count piece))
                (seq 1 (length piece))) as [count |] eqn:foundIs.
    + (* Ended in this piece: the rest of it and the later pieces are
         handed back. *)
      destruct (find_some _ _ foundIs) as [inSeq _].
      apply in_seq in inSeq.
      pose proof (shortestAccepted_extends _ (concat later) _ afterIs)
        as laterIs.
      rewrite <- app_assoc in laterIs.
      rewrite endedFold_reached. unfold prefixOutputs. rewrite laterIs.
      unfold foldOutputs. cbn [fillingSoFar fillingRejected fillingEnded
        endedFold].
      unfold concatReversed. rewrite rev_app_distr, rev_involutive.
      cbn [rev app concat].
      rewrite firstn_app, skipn_app.
      rewrite (firstn_all2 (n := length textSoFar + count) textSoFar),
        (skipn_all2 (n := length textSoFar + count) textSoFar) by lia.
      replace (length textSoFar + count - length textSoFar) with count
        by lia.
      rewrite firstn_app, skipn_app.
      replace (count - length piece) with 0 by lia.
      rewrite app_nil_r. reflexivity.
    + (* Reading on, with still no prefix accepted. *)
      rewrite laterReached by exact afterIs.
      rewrite app_assoc. reflexivity.
Qed.

(** The prefix fold, having read [pieces], has the outputs of having
    read their text at once. *)
Lemma firstPrefixFold_reached (pieces : list (list Character)) :
  foldOutputs (fold_left foldMore pieces (firstPrefixFold endsHere))
  = prefixOutputs (concat pieces).
Proof.
  unfold firstPrefixFold.
  destruct (endsHere []) eqn:acceptsEmpty.
  - (* Ended before reading: everything read is handed back. *)
    rewrite endedFold_reached. unfold prefixOutputs, shortestAccepted.
    cbn [seq find firstn]. rewrite acceptsEmpty.
    unfold foldOutputs. cbn [fillingSoFar fillingRejected fillingEnded
      endedFold skipn].
    unfold concatReversed. rewrite app_nil_r, rev_involutive. reflexivity.
  - apply prefixReadOn_reached. unfold shortestAccepted.
    cbn [seq find firstn length]. rewrite acceptsEmpty. reflexivity.
Qed.

(** The tests' prefix fold is lawful, for every test. *)
Theorem firstPrefixFold_lawful : Lawful (firstPrefixFold endsHere).
Proof.
  unfold Lawful. intros pieces more. cbv zeta.
  pose proof (firstPrefixFold_reached pieces) as reachedIs.
  assert (wholeOf : forall text : list Character,
    foldOutputs (foldMore (firstPrefixFold endsHere) text)
    = prefixOutputs text).
  { intros text. pose proof (firstPrefixFold_reached [text]) as textIs.
    cbn [fold_left concat] in textIs. rewrite app_nil_r in textIs.
    exact textIs. }
  assert (moreOf : forall extra : list Character,
    foldOutputs
      (foldMore (fold_left foldMore pieces (firstPrefixFold endsHere))
         extra)
    = prefixOutputs (concat pieces ++ extra)).
  { intros extra.
    pose proof (firstPrefixFold_reached (pieces ++ [extra])) as extraIs.
    rewrite fold_left_app, concat_app in extraIs.
    cbn [fold_left concat] in extraIs. rewrite app_nil_r in extraIs.
    exact extraIs. }
  split; [rewrite moreOf, wholeOf; reflexivity |].
  split; [rewrite moreOf, app_nil_r; symmetry; exact reachedIs |].
  pose proof (moreOf more) as moreIs.
  unfold prefixOutputs, foldOutputs in reachedIs, moreIs.
  destruct (shortestAccepted (concat pieces)) as [count |] eqn:acceptedIs.
  - (* Ended: more text is handed back, and the filling is the shortest
       accepted prefix. *)
    destruct (shortestAccepted_found _ _ acceptedIs) as [countBound _].
    rewrite (shortestAccepted_extends _ more _ acceptedIs) in moreIs.
    injection reachedIs as soFarIs rejectedIs endedIs.
    injection moreIs as moreSoFar moreRejected moreEnded.
    rewrite rejectedIs, endedIs, moreRejected, moreEnded.
    split; [intros notRejected; contradiction notRejected; reflexivity |].
    split.
    { intros value back isEnded. injection isEnded as valueIs backIs.
      subst value back. split; [| reflexivity].
      rewrite firstn_app, skipn_app.
      replace (count - length (concat pieces)) with 0 by lia.
      rewrite app_nil_r. reflexivity. }
    split; [left; reflexivity |].
    intros value back isEnded. injection isEnded as valueIs backIs.
    subst value back.
    exists (firstn count (concat pieces)).
    split; [symmetry; apply firstn_skipn |].
    pose proof (wholeOf (firstn count (concat pieces))) as beforeIs.
    unfold prefixOutputs in beforeIs.
    rewrite (shortestAccepted_self _ _ acceptedIs), firstn_firstn,
      Nat.min_id in beforeIs.
    unfold foldOutputs in beforeIs. injection beforeIs as beforeSoFar _ _.
    exact beforeSoFar.
  - (* Reading on: neither rejected nor ended. *)
    injection reachedIs as soFarIs rejectedIs endedIs.
    rewrite rejectedIs, endedIs.
    split; [intros notRejected; contradiction notRejected; reflexivity |].
    split; [intros value back isEnded; discriminate |].
    split; [left; reflexivity |].
    intros value back isEnded. discriminate.
Qed.

End PrefixFoldLaws.

(** ** Folds that read by an oracle keep their fillings *)

Section ReadsByLaws.
Context {Character Filling : Type}.

(** A fold that reads by an oracle keeps its fillings: past a text the
    oracle reads, the fold ends at that text or later, if it stops at all.
    A fold that reads by none need not: the library's [validateFold] over
    [naturalFold], accepting at most 100, is lawful, and shows the filling
    10 at the text 10, but rejects at 1000 and a comma, where [naturalFold]
    ends with 1000. *)
Theorem readsBy_keepsFillings (holeFold : FillingFold Character Filling)
    (oracle : list Character -> option Filling)
    (completable : list Character -> bool) :
  ReadsBy holeFold oracle completable -> KeepsFillings holeFold.
Proof.
  intros readsBy text more [value runIs].
  apply (proj1 (readsBy text)) in runIs.
  destruct (readsBy (text ++ more)) as (_ & readsOn & stops).
  destruct (completable (text ++ more)).
  - destruct (readsOn eq_refl) as [notRejected notEnded].
    split; [exact notRejected |].
    intros endValue handedBack endedThere. congruence.
  - (* The oracle reads a prefix, the text, so the fold has ended. *)
    assert (textIn : oracle (firstn (length text) (text ++ more))
                     = Some value)
      by (rewrite firstn_app, Nat.sub_diag, firstn_all, firstn_O, app_nil_r;
          exact runIs).
    destruct (stops eq_refl)
      as [(endValue & endLength & endBound & _ & noLonger & notRejected
           & endedIs) | (noneRead & _)];
      [| rewrite noneRead in textIn; discriminate textIn].
    split; [exact notRejected |].
    intros shownValue handedBack endedThere.
    rewrite endedIs in endedThere. injection endedThere as _ <-.
    destruct (Nat.le_gt_cases (length text) endLength) as [after | before].
    + exists (firstn (endLength - length text) more).
      rewrite skipn_app, skipn_all2 by exact after.
      symmetry. apply firstn_skipn.
    + rewrite noLonger in textIn; [discriminate textIn | exact before |].
      rewrite length_app. lia.
Qed.

(** A fold that reads by an oracle holds its fillings exactly when, past a
    text the oracle reads, the oracle reads every text that can still be
    completed. *)
Theorem readsBy_holdsFillings (holeFold : FillingFold Character Filling)
    (oracle : list Character -> option Filling)
    (completable : list Character -> bool) :
  ReadsBy holeFold oracle completable ->
  HoldsFillings holeFold
  <-> forall text more : list Character,
        oracle text <> None -> completable (text ++ more) = true ->
        oracle (text ++ more) <> None.
Proof.
  intros readsBy. split.
  - intros [_ holds] text more textRead canComplete.
    destruct (oracle text) as [value |] eqn:valueIs;
      [| contradiction textRead; reflexivity].
    apply (proj1 (readsBy text)) in valueIs.
    destruct (readsBy (text ++ more)) as (readingIs & readsOn & _).
    destruct (holds text more (ex_intro _ value valueIs))
      as [hasEnded | [longerValue longerIs]].
    + contradiction hasEnded. exact (proj2 (readsOn canComplete)).
    + apply readingIs in longerIs. rewrite longerIs. discriminate.
  - intros oracleHolds.
    split; [exact (readsBy_keepsFillings _ _ _ readsBy) |].
    intros text more [value runIs].
    apply (proj1 (readsBy text)) in runIs.
    specialize (oracleHolds text more). rewrite runIs in oracleHolds.
    destruct (readsBy (text ++ more)) as (readingIs & _ & stops).
    destruct (completable (text ++ more)).
    + right. specialize (oracleHolds ltac:(discriminate) eq_refl).
      destruct (oracle (text ++ more)) as [longerValue |];
        [| contradiction oracleHolds; reflexivity].
      exists longerValue. apply readingIs. reflexivity.
    + left.
      destruct (stops eq_refl)
        as [(endValue & endLength & _ & _ & _ & _ & endedIs)
            | (noneRead & _)]; [rewrite endedIs; discriminate |].
      specialize (noneRead (length text)).
      rewrite firstn_app, Nat.sub_diag, firstn_all, firstn_O, app_nil_r,
        runIs in noneRead.
      discriminate noneRead.
Qed.

End ReadsByLaws.

(** Two tests that agree on every text find the same shortest accepted
    prefix of any text. [Character] is the type of the characters. *)
Lemma shortestAccepted_ext {Character : Type}
    (endsHere sameEndsHere : list Character -> bool) :
  (forall text : list Character, endsHere text = sameEndsHere text) ->
  forall text : list Character,
    shortestAccepted endsHere text = shortestAccepted sameEndsHere text.
Proof.
  intros agree text. unfold shortestAccepted.
  apply find_ext_in. intros count _. apply agree.
Qed.

(** ** Worked examples

    Over [ascii] characters. Each but the last is also evaluated against
    the tests' [delimitedFold] or [firstPrefixFold], with the same
    expected value. The last, [delimitedFold_needs_keepsReason], has a
    rejection the tests' fold can't take. *)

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

(** A test that accepts every text ends the prefix fold at the empty
    prefix, before it reads anything; what it reads is handed back. *)
Example empty_prefix_ends_at_once :
  let everyFold := firstPrefixFold (fun _ : list ascii => true) in
  (fillingEnded everyFold, fillingEnded (foldMore everyFold (textOf "ab")))
  = (Some ([], []), Some ([], textOf "ab")).
Proof. reflexivity. Qed.

(** A test that accepts the texts of two characters: after a, the prefix
    fold reads on, its filling a; reading bc, it ends at ab and hands
    back c. *)
Example two_character_prefix :
  let twoFold :=
    firstPrefixFold (fun prefix : list ascii => Nat.eqb (List.length prefix) 2)
  in
  (fillingSoFar (foldMore twoFold (textOf "a")),
   fillingEnded (foldMore twoFold (textOf "a")),
   fillingEnded (foldMore (foldMore twoFold (textOf "a")) (textOf "bc")))
  = (inr (textOf "a"), None, Some (textOf "ab", textOf "c")).
Proof. reflexivity. Qed.

(** A test that accepts only ab, fed a and then b: the prefix fold ends
    at the end of a piece, handing back nothing. *)
Example prefix_ends_at_piece_end :
  let abFold :=
    firstPrefixFold (fun prefix : list ascii =>
      if list_eq_dec ascii_dec prefix (textOf "ab") then true else false) in
  (fillingEnded (foldMore abFold (textOf "a")),
   fillingEnded (foldMore (foldMore abFold (textOf "a")) (textOf "b")))
  = (None, Some (textOf "ab", [])).
Proof. reflexivity. Qed.

(** The rejection of a text that ends in [a], with [a] as the reason. It
    doesn't keep its reason: [a] is rejected, and [ab] is not. *)
Definition rejectTrailingA (text : list ascii) : option (list ascii) :=
  match rev text with
  | "a" :: _ => Some ["a"]
  | _ => None
  end.

(** The delimited fold up to a dot that rejects a text ending in [a]. It
    is not lawful ([delimitedFold_needs_keepsReason]). It has no twin in
    the tests: their delimited fold takes only forbidden characters, whose
    rejection always keeps its reason ([forbiddenRejection_keepsReason]). *)
Definition rejectsTrailingA : FillingFold ascii (list ascii) :=
  delimitedFold pastDelimiterReason rejectTrailingA (textOf ".").

(** [delimitedFold_lawful] needs its rejection to keep its reason. With
    [rejectTrailingA], reading [a] then [b] rejects, while reading [ab] at
    once doesn't, so chunking matters. *)
Example delimitedFold_needs_keepsReason : ~ Lawful rejectsTrailingA.
Proof.
  intros lawful.
  destruct (lawful [["a"]] ["b"]) as [chunking _].
  vm_compute in chunking. discriminate chunking.
Qed.

End FoldExamples.
