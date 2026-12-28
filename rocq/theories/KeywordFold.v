(** * The keyword fold
    The library's [keywordFold]: exactly one of a list of words, as its
    value. The words are put in a trie, and the fold is the fold of a
    machine that walks it ([foldFilling]). It reads what it should and
    stops at once ([keywordFold_readsBy]): it reads the words, each as the
    value of its first pair in the list, and a text can be completed while
    some word starts with it. This holds for every list of words, the empty
    list, repeated words and the empty word included. So it keeps its
    fillings ([keywordFold_keepsFillings]), and holds them exactly when
    every text between two words is a word ([keywordFold_holdsFillings]).
    The library's [enumFold], the [keywordFold] of the names of a type's
    values, holds its fillings at [Ordering] and at [Bool]
    ([orderingFold_holdsFillings], [boolFold_holdsFillings]).
    The translation follows the library's code. The shapes differ from the
    library's in four places:
    - a text is a list of characters, as in [HoleyExp.Folds];
    - the [Map] of a trie's children is a list of pairs, looked up from the
      front, so that a new entry hides an older one of the same character.
      The order of a [Map]'s keys shows only in the messages;
    - the messages are arguments, any functions of the trie reached and the
      character read, where the library builds them from the trie's next
      characters;
    - [enumFold] takes the values and their names, where the library has
      them from the type's instances.
    Type parameters: [Character] is the type of the characters, [Value] the
    type of the words' values, and [Key] and [Entry] the types of the keys
    and of the entries of a list of pairs. *)

From Stdlib Require Import List Bool Arith.
From Stdlib Require Ascii String.
From HoleyExp Require Import Folds MachineFolds.
Import ListNotations.

(** The entry of the first pair with the key: Prelude's [lookup], and the
    library's [Map.lookup] in a trie's children. *)
Fixpoint lookupKey {Key Entry : Type}
    (keyEqDec : forall first second : Key,
       {first = second} + {first <> second})
    (key : Key) (entries : list (Key * Entry)) : option Entry :=
  match entries with
  | [] => None
  | (entryKey, entry) :: laterEntries =>
      if keyEqDec key entryKey then Some entry
      else lookupKey keyEqDec key laterEntries
  end.

Section KeywordFold.
Context {Character : Type} `{CharacterEq Character} {Value : Type}.

(** ** The trie of the words *)

(* Rocq warns that it can't make a full induction scheme for a type nested
   in pairs, and no proof here needs one: they go by the word or text. *)
#[local] Unset Elimination Schemes.

(** The words still possible after the text read so far: the value of the
    word that ends here, if one does, and the words that go on, by their
    next character. The library's [KeywordTrie]. *)
Inductive KeywordTrie : Type :=
  | KeywordNode (ending : option Value)
      (children : list (Character * KeywordTrie)).

#[local] Set Elimination Schemes.

(** A trie of no words: the library's [emptyTrie]. *)
Definition emptyTrie : KeywordTrie := KeywordNode None [].

(** Add a word to a trie; a word already there gets the new value. The
    library's [insertKeyword], whose [Map.alter] is a lookup and a new
    entry. *)
Fixpoint insertKeyword (word : list Character) (value : Value)
    (trie : KeywordTrie) : KeywordTrie :=
  let (ending, children) := trie in
  match word with
  | [] => KeywordNode (Some value) children
  | character :: wordRest =>
      let child :=
        match lookupKey characterEqDec character children with
        | Some found => found
        | None => emptyTrie
        end in
      KeywordNode ending
        ((character, insertKeyword wordRest value child) :: children)
  end.

(** The trie of a list of words: the library's [trie] in [keywordFold]. The
    first pair is added last, so the first value of a word counts. *)
Definition trieOf (keywords : list (list Character * Value))
  : KeywordTrie :=
  fold_right (fun keyword => insertKeyword (fst keyword) (snd keyword))
    emptyTrie keywords.

(** ** The fold *)

(** Where a keyword filling has got to: the library's
    [KeywordReading]. *)
Inductive KeywordReading : Type :=
  (** The words still possible. *)
  | KeywordAt (possible : KeywordTrie)
  (** No word is possible, for this reason. *)
  | KeywordRejected (reason : list Character).

(** The first state: at the trie, or rejected with [noWords] when it holds
    no word. The library's [start], where [noWords] is
    ["no words to read"]. *)
Definition keywordStart (noWords : list Character) (trie : KeywordTrie)
  : KeywordReading :=
  match trie with
  | KeywordNode None [] => KeywordRejected noWords
  | _ => KeywordAt trie
  end.

(** The step on a character: to the child it leads to, or rejected, with
    the reason [unexpected] gives for the trie and the character. The
    library's [readCharacter] in [keywordFold]. *)
Definition keywordStep
    (unexpected : KeywordTrie -> Character -> list Character)
    (state : KeywordReading) (character : Character) : KeywordReading :=
  match state with
  | KeywordAt (KeywordNode _ children as possible) =>
      match lookupKey characterEqDec character children with
      | Some next => KeywordAt next
      | None => KeywordRejected (unexpected possible character)
      end
  | KeywordRejected reason => KeywordRejected reason
  end.

(** The filling a state makes: the value of the word that ends there, or
    the reason [missing] gives for the trie, or why it is rejected. The
    library's [result] in [keywordFold]. *)
Definition keywordResult (missing : KeywordTrie -> list Character)
    (state : KeywordReading) : list Character + Value :=
  match state with
  | KeywordAt (KeywordNode (Some value) _) => inr value
  | KeywordAt possible => inl (missing possible)
  | KeywordRejected reason => inl reason
  end.

(** Why a state is rejected, if it is: the library's [rejection] in
    [keywordFold]. *)
Definition keywordRejection (state : KeywordReading)
  : option (list Character) :=
  match state with
  | KeywordAt _ => None
  | KeywordRejected reason => Some reason
  end.

(** The library's [keywordFold]: exactly one of the words, as its value,
    the first one when a word occurs twice. *)
Definition keywordFold (noWords : list Character)
    (missing : KeywordTrie -> list Character)
    (unexpected : KeywordTrie -> Character -> list Character)
    (keywords : list (list Character * Value))
  : FillingFold Character Value :=
  foldFilling (keywordStep unexpected) (keywordResult missing)
    keywordRejection (keywordStart noWords (trieOf keywords)).

(** What [keywordFold] reads: a word, as the value of its first pair. The
    tests' [lookup] of the text in the words. *)
Definition expectedKeyword (keywords : list (list Character * Value))
    (text : list Character) : option Value :=
  lookupKey (list_eq_dec characterEqDec) text keywords.

(** Whether some word starts with the text: the tests'
    [startsAKeyword]. *)
Definition startsAKeyword (keywordTexts : list (list Character))
    (text : list Character) : bool :=
  existsb (isPrefixOf text) keywordTexts.

(** ** What a trie holds *)

(** The trie reached from [trie] by a text, if the text leads to one. *)
Fixpoint trieAfter (trie : KeywordTrie) (text : list Character)
  : option KeywordTrie :=
  match text with
  | [] => Some trie
  | character :: textRest =>
      let (_, children) := trie in
      match lookupKey characterEqDec character children with
      | Some child => trieAfter child textRest
      | None => None
      end
  end.

(** The value of the word that ends at the trie reached, if one does. *)
Definition valueAt (reached : option KeywordTrie) : option Value :=
  match reached with
  | Some (KeywordNode ending _) => ending
  | None => None
  end.

(** After a word is added, the word leads to the new value and every other
    text to the value it led to; and a text leads to a trie exactly when it
    starts the word or did before. *)
Lemma insertKeyword_after (word text : list Character) (value : Value)
    (trie : KeywordTrie) :
  valueAt (trieAfter (insertKeyword word value trie) text)
  = (if list_eq_dec characterEqDec text word then Some value
     else valueAt (trieAfter trie text))
  /\ (trieAfter (insertKeyword word value trie) text <> None
      <-> isPrefixOf text word = true \/ trieAfter trie text <> None).
Proof.
  induction word as [| wordHead wordRest restAfter] in text, trie |- *;
    destruct trie as [ending children];
    destruct text as [| textHead textRest];
    try (split; [reflexivity | cbn; intuition discriminate]).
  cbn [insertKeyword trieAfter lookupKey isPrefixOf].
  destruct (characterEqDec textHead wordHead) as [-> | headsDiffer].
  - (* The text goes on into the child the word is added to, which is an
       empty trie when there was none. *)
    destruct (restAfter textRest
      (match lookupKey characterEqDec wordHead children with
       | Some found => found
       | None => emptyTrie
       end)) as [valueIs reachedIff].
    rewrite valueIs, reachedIff. split.
    + destruct (list_eq_dec characterEqDec textRest wordRest)
        as [-> | restsDiffer];
        destruct (list_eq_dec _ (_ :: _) _) as [same | differ];
        [reflexivity | contradiction differ; reflexivity
         | injection same as same; contradiction |].
      destruct (lookupKey _ _ children); [reflexivity |].
      destruct textRest; reflexivity.
    + destruct (lookupKey _ _ children); [reflexivity |].
      destruct textRest; cbn; intuition discriminate.
  - destruct (list_eq_dec _ _ _) as [same | _];
      [injection same as same _; contradiction |].
    split; [reflexivity | intuition discriminate].
Qed.

(** In the trie of a list of words, a text leads to the value of its first
    pair; and, when there is a word, it leads to a trie exactly when some
    word starts with it. With no word, the empty text leads to the empty
    trie, and yet starts no word. *)
Lemma trieOf_after (keywords : list (list Character * Value))
    (text : list Character) :
  valueAt (trieAfter (trieOf keywords) text) = expectedKeyword keywords text
  /\ (keywords <> [] ->
      trieAfter (trieOf keywords) text <> None
      <-> startsAKeyword (map fst keywords) text = true).
Proof.
  induction keywords as [| [word value] laterKeywords
                           [laterValue laterReached]].
  - split; [destruct text; reflexivity |].
    intros nonEmpty. contradiction nonEmpty. reflexivity.
  - cbn [trieOf fold_right fst snd]. fold (trieOf laterKeywords).
    destruct (insertKeyword_after word text value (trieOf laterKeywords))
      as [valueIs reachedIff].
    split; [rewrite valueIs, laterValue; reflexivity |].
    intros _. rewrite reachedIff. cbn [map fst startsAKeyword existsb].
    rewrite orb_true_iff.
    destruct laterKeywords as [| laterKeyword evenLater].
    + destruct text; cbn; intuition discriminate.
    + rewrite laterReached by discriminate. reflexivity.
Qed.

(** ** What the fold reads *)

(** With a word to read, the fold starts at the words' trie. *)
Lemma keywordStart_nonEmpty (noWords : list Character)
    (keywords : list (list Character * Value)) :
  keywords <> [] ->
  keywordStart noWords (trieOf keywords) = KeywordAt (trieOf keywords).
Proof.
  destruct keywords as [| [[| wordHead wordRest] value] laterKeywords];
    intros nonEmpty; [contradiction nonEmpty; reflexivity | |];
    cbn [trieOf fold_right fst snd insertKeyword];
    destruct (fold_right _ _ _) as [[ending |] children]; reflexivity.
Qed.

(** The state after a text, from a trie: at the trie the text leads to, or
    rejected when it leads to none. *)
Lemma keywordState_after
    (unexpected : KeywordTrie -> Character -> list Character)
    (trie : KeywordTrie) (text : list Character) :
  match stateAfter (readByCharacters (keywordStep unexpected)
                      keywordRejection) (KeywordAt trie) text with
  | KeywordAt reached => trieAfter trie text = Some reached
  | KeywordRejected _ => trieAfter trie text = None
  end.
Proof.
  rewrite stateAfter_machine.
  induction text as [| character laterCharacters laterAfter]
    in trie |- *; [reflexivity |].
  destruct trie as [ending children].
  cbn [fold_left trieAfter]. unfold readUnlessRejected at 2.
  cbn [keywordRejection keywordStep].
  destruct (lookupKey _ _ children) as [next |]; [apply laterAfter |].
  fold (readByCharacters (keywordStep unexpected) keywordRejection
    (KeywordRejected (unexpected (KeywordNode ending children) character))
    laterCharacters).
  rewrite readByCharacters_rejected by discriminate. reflexivity.
Qed.

(** Only a text that some word starts with is a word. *)
Lemma expectedKeyword_starts (keywords : list (list Character * Value))
    (text : list Character) :
  startsAKeyword (map fst keywords) text = false ->
  expectedKeyword keywords text = None.
Proof.
  induction keywords as [| [word value] laterKeywords laterNone];
    [reflexivity |].
  cbn. intros noneStarts. apply orb_false_iff in noneStarts
    as [notThis noLater].
  destruct (list_eq_dec _ _ _) as [-> | _]; [| exact (laterNone noLater)].
  rewrite isPrefixOf_self in notThis. discriminate notThis.
Qed.

(** The state [keywordFold] reaches on a text: at a trie whose ending is the
    text's value, when some word starts with the text; and rejected when
    none does. *)
Lemma keywordFold_state (noWords : list Character)
    (unexpected : KeywordTrie -> Character -> list Character)
    (keywords : list (list Character * Value)) (text : list Character) :
  match stateAfter (readByCharacters (keywordStep unexpected)
                      keywordRejection)
          (keywordStart noWords (trieOf keywords)) text with
  | KeywordAt (KeywordNode ending _) =>
      expectedKeyword keywords text = ending
      /\ startsAKeyword (map fst keywords) text = true
  | KeywordRejected _ => startsAKeyword (map fst keywords) text = false
  end.
Proof.
  destruct keywords as [| keyword laterKeywords].
  - (* No words: the first state is rejected, and stays. *)
    rewrite stateAfter_machine.
    pose proof (readByCharacters_rejected (keywordStep unexpected)
      keywordRejection (KeywordRejected noWords) text
      ltac:(discriminate)) as stays.
    unfold readByCharacters in stays.
    cbn [trieOf fold_right keywordStart emptyTrie].
    rewrite stays. reflexivity.
  - rewrite keywordStart_nonEmpty by discriminate.
    pose proof (keywordState_after unexpected
      (trieOf (keyword :: laterKeywords)) text) as reachedIs.
    destruct (trieOf_after (keyword :: laterKeywords) text)
      as [valueIs reachedIff].
    specialize (reachedIff ltac:(discriminate)).
    destruct (stateAfter _ _ text) as [[ending children] | reason];
      rewrite reachedIs in valueIs, reachedIff.
    + split; [symmetry; exact valueIs |].
      apply reachedIff. discriminate.
    + apply not_true_iff_false. rewrite <- reachedIff.
      intros isReached. contradiction isReached. reflexivity.
Qed.

(** [keywordFold] reads what it should and stops at once, for every list of
    words and any reasons: it reads the words, and a text can be completed
    while some word starts with it. With no words, no text can be, and the
    fold is rejected from the start. *)
Theorem keywordFold_readsBy (noWords : list Character)
    (missing : KeywordTrie -> list Character)
    (unexpected : KeywordTrie -> Character -> list Character)
    (keywords : list (list Character * Value)) :
  ReadsBy (keywordFold noWords missing unexpected keywords)
    (expectedKeyword keywords) (startsAKeyword (map fst keywords)).
Proof.
  apply foldChunks_readsBy;
    [apply foldFilling_readsInTurn | apply foldFilling_rejectionStays | | |].
  - intros text value. unfold readingAfter.
    pose proof (keywordFold_state noWords unexpected keywords text)
      as stateIs.
    destruct (stateAfter _ _ text) as [[[ending |] children] | reason];
      cbn [keywordResult].
    + rewrite (proj1 stateIs).
      split; intros same; injection same as <-; reflexivity.
    + rewrite (proj1 stateIs). split; discriminate.
    + rewrite expectedKeyword_starts by exact stateIs. split; discriminate.
  - intros text. unfold isRejected.
    pose proof (keywordFold_state noWords unexpected keywords text)
      as stateIs.
    destruct (stateAfter _ _ text) as [[ending children] | reason];
      cbn [keywordRejection];
      [rewrite (proj2 stateIs) | rewrite stateIs]; reflexivity.
  - exact (expectedKeyword_starts keywords).
Qed.

(** ** Which fillings it keeps and holds *)

(** The oracle reads a text exactly when it is a word. *)
Lemma expectedKeyword_word (keywords : list (list Character * Value))
    (text : list Character) :
  expectedKeyword keywords text <> None <-> In text (map fst keywords).
Proof.
  induction keywords as [| [word value] laterKeywords laterWord];
    [split; [intros isRead; contradiction isRead; reflexivity
             | intros []] |].
  cbn. destruct (list_eq_dec _ _ _) as [-> | differs].
  - split; [left; reflexivity | discriminate].
  - rewrite <- laterWord. split; [right; assumption |].
    intros [same | isRead]; [| exact isRead].
    contradiction differs. symmetry. exact same.
Qed.

(** [keywordFold] keeps its fillings, for every list of words and any
    reasons. *)
Theorem keywordFold_keepsFillings (noWords : list Character)
    (missing : KeywordTrie -> list Character)
    (unexpected : KeywordTrie -> Character -> list Character)
    (keywords : list (list Character * Value)) :
  KeepsFillings (keywordFold noWords missing unexpected keywords).
Proof.
  exact (readsBy_keepsFillings _ _ _
           (keywordFold_readsBy noWords missing unexpected keywords)).
Qed.

(** [keywordFold] holds its fillings, for any reasons, exactly when every
    text that starts with a word, and that some word starts with, is a word.
    The words a and abc don't meet this, as ab is no word: the fold shows a
    filling at a, and a reason at ab, still reading. *)
Theorem keywordFold_holdsFillings (noWords : list Character)
    (missing : KeywordTrie -> list Character)
    (unexpected : KeywordTrie -> Character -> list Character)
    (keywords : list (list Character * Value)) :
  HoldsFillings (keywordFold noWords missing unexpected keywords)
  <-> forall word more : list Character,
        In word (map fst keywords) ->
        startsAKeyword (map fst keywords) (word ++ more) = true ->
        In (word ++ more) (map fst keywords).
Proof.
  rewrite (readsBy_holdsFillings _ _ _
             (keywordFold_readsBy noWords missing unexpected keywords)).
  split; intros holds word more; specialize (holds word more);
    rewrite !expectedKeyword_word in *; exact holds.
Qed.

(** [keywordFold] holds its fillings, for any reasons, when no word starts
    another one. That is enough, not needed: with the words a and ab, one
    starts the other, and the fold holds its fillings all the same. *)
Theorem keywordFold_holdsFillings_wordsApart (noWords : list Character)
    (missing : KeywordTrie -> list Character)
    (unexpected : KeywordTrie -> Character -> list Character)
    (keywords : list (list Character * Value)) :
  (forall word longer : list Character,
     In word (map fst keywords) -> In longer (map fst keywords) ->
     isPrefixOf word longer = true -> word = longer) ->
  HoldsFillings (keywordFold noWords missing unexpected keywords).
Proof.
  intros wordsApart. apply keywordFold_holdsFillings.
  intros word more isWord startsSome. unfold startsAKeyword in startsSome.
  apply existsb_exists in startsSome as (longer & isLonger & startsLonger).
  apply isPrefixOf_spec in startsLonger as [rest longerIs].
  assert (wordStarts : isPrefixOf word longer = true)
    by (apply isPrefixOf_spec; exists (more ++ rest);
        rewrite longerIs, app_assoc; reflexivity).
  pose proof (wordsApart word longer isWord isLonger wordStarts) as same.
  (* The longer word is the word itself, so nothing follows it. *)
  subst longer. rewrite <- app_assoc in same.
  rewrite <- (app_nil_r word) in same at 1. apply app_inv_head in same.
  symmetry in same. apply app_eq_nil in same as [-> _].
  rewrite app_nil_r. exact isWord.
Qed.

(** The library's [enumFold]: the [keywordFold] with a word for each of the
    values, what [shown] gives for it. *)
Definition enumFold (noWords : list Character)
    (missing : KeywordTrie -> list Character)
    (unexpected : KeywordTrie -> Character -> list Character)
    (shown : Value -> list Character) (values : list Value)
  : FillingFold Character Value :=
  keywordFold noWords missing unexpected
    (map (fun value => (shown value, value)) values).

End KeywordFold.

(** ** The names of [Ordering] and [Bool]

    No name of either type starts another one, so [enumFold] holds its
    fillings there. The names are those that [show] prints, which the
    experiment [machine-fold-examples] lists. *)

Module EnumFolds.
Import Ascii String.
Import FoldExamples.

(** The name of an [Ordering]: what the library's [show] prints for it. *)
Definition shownOrdering (value : comparison) : list ascii :=
  match value with
  | Lt => textOf "LT"
  | Eq => textOf "EQ"
  | Gt => textOf "GT"
  end.

(** The name of a [Bool]: what the library's [show] prints for it. *)
Definition shownBool (value : bool) : list ascii :=
  if value then textOf "True" else textOf "False".

(** [enumFold] at [Ordering] holds its fillings, for any reasons. *)
Theorem orderingFold_holdsFillings (noWords : list ascii)
    (missing : KeywordTrie -> list ascii)
    (unexpected : KeywordTrie -> ascii -> list ascii) :
  HoldsFillings
    (enumFold noWords missing unexpected shownOrdering [Lt; Eq; Gt]).
Proof.
  apply keywordFold_holdsFillings_wordsApart. cbn [map fst].
  intros word longer [<- | [<- | [<- | []]]] [<- | [<- | [<- | []]]]
    wordStarts; reflexivity || discriminate wordStarts.
Qed.

(** [enumFold] at [Bool] holds its fillings, for any reasons. *)
Theorem boolFold_holdsFillings (noWords : list ascii)
    (missing : KeywordTrie -> list ascii)
    (unexpected : KeywordTrie -> ascii -> list ascii) :
  HoldsFillings
    (enumFold noWords missing unexpected shownBool [false; true]).
Proof.
  apply keywordFold_holdsFillings_wordsApart. cbn [map fst].
  intros word longer [<- | [<- | []]] [<- | [<- | []]] wordStarts;
    reflexivity || discriminate wordStarts.
Qed.

End EnumFolds.

(** ** A worked example

    The experiment [machine-fold-examples] evaluates the library's
    [keywordFold] on the same words and pieces, with the same results. *)

Module KeywordFoldExamples.
Import Ascii String.
Import FoldExamples SpanFoldExamples.

(** Two words, one a prefix of the other, and the shorter one again with
    another value. *)
Definition dayWords : list (list ascii * nat) :=
  [(textOf "day", 1); (textOf "days", 2); (textOf "day", 3)].

(** The [keywordFold] of the words, with the library's messages at the two
    tries where the example shows one: after [da], and after [day]. *)
Definition dayFold (keywords : list (list ascii * nat))
  : FillingFold ascii nat :=
  keywordFold (textOf "no words to read")
    (fun _ => textOf "expecting 'y'")
    (fun _ => unexpectedCharacter (textOf "'s' or the end")) keywords.

(** A text that starts a word reads on; a character no word goes on with
    ends the fold at the last word read, with the value of its first pair,
    and is handed back, with what follows it; and with no words the fold is
    rejected before it reads anything. *)
Example keyword_cut :
  (foldOutputs (foldMore (dayFold dayWords) (textOf "da")),
   foldOutputs
     (foldMore (foldMore (dayFold dayWords) (textOf "da")) (textOf "yz")),
   foldOutputs (dayFold []))
  = ((inl (textOf "expecting 'y'"), None, None),
     (inl (textOf "unexpected 'z', expecting 's' or the end"), None,
      Some (1, textOf "z")),
     (inl (textOf "no words to read"), Some (textOf "no words to read"),
      None)).
Proof. reflexivity. Qed.

End KeywordFoldExamples.
