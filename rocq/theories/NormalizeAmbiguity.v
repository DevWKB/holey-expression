(** * [normalize] adds no ambiguous hole

    The ambiguous holes of [normalize expression] are a subsequence of
    those of [expression] ([normalize_ambiguousHoles]), for every
    expression, public or not. The subsequence can be strict:
    [normalize] removes the holes that are ambiguous only because an
    empty hole comes right after them in their run.

    A kept hole's delimiter is found by the same scan as before, minus
    the empty holes [normalize] dropped. Each of those comes right after
    an empty hole that was kept, in the same run. So a scan that finds no
    delimiter after [normalize] finds none before either: it stops at the
    dropped hole, when that comes right after the hole the scan starts
    from, and otherwise at the empty hole kept before it
    ([delimiter_normalized_none]).

    It works over the structural form of [ambiguousHoles]
    ([ambiguousInRun], [ambiguousFrom], [ambiguousHoles_from]) of
    [HoleyExp.MatcherRoundTrip].

    Type parameters: [Text] is the type of the text between holes,
    [Filling] the type of the fillings, and [Element] the type of a
    list's elements. *)

From Stdlib Require Import NArith List Bool String.
From HoleyExp Require NatMap NatSet.
From HoleyExp Require Import HExp Normalize MatcherRoundTrip.
Import ListNotations.

(** [smaller] is a subsequence of [larger]: [larger] with some elements
    left out, in the same order. The library's tests use [Data.List]'s
    [isSubsequenceOf]. *)
Inductive Subsequence {Element : Type}
  : list Element -> list Element -> Prop :=
(** The empty list is a subsequence of itself. *)
| Subsequence_nil : Subsequence [] []
(** An element kept on both sides. *)
| Subsequence_keep (element : Element) (smaller larger : list Element) :
    Subsequence smaller larger ->
    Subsequence (element :: smaller) (element :: larger)
(** An element of the larger list left out. *)
| Subsequence_skip (element : Element) (smaller larger : list Element) :
    Subsequence smaller larger -> Subsequence smaller (element :: larger).

Section NormalizeAmbiguity.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}
  `{HoleFilling Text Filling}.

(** [propsNormalized] gives each index of [indices] the kind [hprops]
    gives it. *)
Definition AgreeOn (hprops propsNormalized : HoleProps Filling)
    (indices : list HoleIndex) : Prop :=
  forall holeIndex : HoleIndex,
    In holeIndex indices ->
    holeKind propsNormalized holeIndex = holeKind hprops holeIndex.

(** Agreement on a list holds on its tail. *)
Lemma agreeOn_tail (hprops propsNormalized : HoleProps Filling)
    (firstIndex : HoleIndex) (laterIndices : list HoleIndex) :
  AgreeOn hprops propsNormalized (firstIndex :: laterIndices) ->
  AgreeOn hprops propsNormalized laterIndices.
Proof.
  intros agree holeIndex inLater. apply agree. right. exact inLater.
Qed.

(** The scan for a delimiter stops with none at an empty hole. *)
Lemma delimiter_at_empty (hprops : HoleProps Filling) (hole : HoleIndex)
    (afterHole : list HoleIndex) (rest : IHExp Text) :
  isEmptyHole hprops hole = true ->
  delimiter hprops (hole :: afterHole) rest = None.
Proof.
  intros holeEmpty. rewrite delimiter_cons.
  unfold isEmptyHole in holeEmpty. unfold caseHole. rewrite holeEmpty.
  reflexivity.
Qed.

(** One step of the scan at a hole whose kind is the same in both props:
    if the scan after [normalize] finds no delimiter there, neither does
    the original, provided the same holds for the rest of the scan. *)
Lemma delimiter_step_none (hprops propsNormalized : HoleProps Filling)
    (hole : HoleIndex) (afterNormalized afterHole : list HoleIndex)
    (restNormalized rest : IHExp Text) :
  holeKind propsNormalized hole = holeKind hprops hole ->
  (delimiter propsNormalized afterNormalized restNormalized = None ->
   delimiter hprops afterHole rest = None) ->
  delimiter propsNormalized (hole :: afterNormalized) restNormalized = None ->
  delimiter hprops (hole :: afterHole) rest = None.
Proof.
  intros sameKind laterNone.
  rewrite !delimiter_cons, !caseHole_kind, sameKind.
  destruct (holeKind hprops hole) as
    [emptyHole | filledHole filling | pluggedHole filling | undefHole];
    try (intros _; reflexivity);
    destruct (isUnit (fillingToText filling));
    try exact laterNone; intros found; discriminate found.
Qed.

(** If the scan after a kept hole finds no delimiter after [normalize],
    it finds none in the original. *)
Lemma delimiter_normalized_none (hprops propsNormalized : HoleProps Filling)
  : forall (rest : IHExp Text) (laterHoles : list HoleIndex)
           (keptIndex : HoleIndex),
  AgreeOn hprops propsNormalized
    (keepAfter hprops keptIndex laterHoles
     ++ holeIndices (mergeFrom hprops rest)) ->
  delimiter propsNormalized (keepAfter hprops keptIndex laterHoles)
    (mergeFrom hprops rest) = None ->
  delimiter hprops laterHoles rest = None.
Proof.
  intros rest.
  induction rest as [chunkText | prefix holeRun afterNode afterNone];
    intros laterHoles;
    induction laterHoles as [| hole afterHole laterNone];
    intros keptIndex agree noneNormalized.
  - (* At the end of the expression, the last chunk is the delimiter. *)
    discriminate noneNormalized.
  - cbn [keepAfter] in agree, noneNormalized.
    destruct (isEmptyHole hprops keptIndex && isEmptyHole hprops hole)
      eqn:bothEmpty.
    + (* A dropped hole is empty, so the original scan stops there. *)
      apply andb_prop in bothEmpty as [_ holeEmpty].
      exact (delimiter_at_empty hprops hole afterHole _ holeEmpty).
    + apply (delimiter_step_none hprops propsNormalized hole
               (keepAfter hprops hole afterHole) afterHole
               (mergeFrom hprops (IChunk chunkText))).
      * apply agree. left. reflexivity.
      * apply laterNone. exact (agreeOn_tail _ _ _ _ agree).
      * exact noneNormalized.
  - (* At the end of a run: the next node's run, merged, is its head
       followed by [keepAfter] of its tail. *)
    destruct holeRun as [firstIndex laterIndices].
    cbn [keepAfter mergeFrom] in noneNormalized.
    rewrite delimiter_nil_compose in noneNormalized |- *.
    destruct (isUnit prefix); [| discriminate noneNormalized].
    assert (agreeNode :
              AgreeOn hprops propsNormalized
                (firstIndex :: keepAfter hprops firstIndex laterIndices
                 ++ holeIndices (mergeFrom hprops afterNode)))
      by exact agree.
    apply (delimiter_step_none hprops propsNormalized firstIndex
             (keepAfter hprops firstIndex laterIndices) laterIndices
             (mergeFrom hprops afterNode)).
    + apply agreeNode. left. reflexivity.
    + apply afterNone. exact (agreeOn_tail _ _ _ _ agreeNode).
    + exact noneNormalized.
  - cbn [keepAfter] in agree, noneNormalized.
    destruct (isEmptyHole hprops keptIndex && isEmptyHole hprops hole)
      eqn:bothEmpty.
    + apply andb_prop in bothEmpty as [_ holeEmpty].
      exact (delimiter_at_empty hprops hole afterHole _ holeEmpty).
    + apply (delimiter_step_none hprops propsNormalized hole
               (keepAfter hprops hole afterHole) afterHole
               (mergeFrom hprops (ICompose prefix holeRun afterNode))).
      * apply agree. left. reflexivity.
      * apply laterNone. exact (agreeOn_tail _ _ _ _ agree).
      * exact noneNormalized.
Qed.

(** A kept hole that is ambiguous after [normalize] was ambiguous
    before. *)
Lemma isAmbiguousAt_normalized (hprops propsNormalized : HoleProps Filling)
    (hole : HoleIndex) (afterHole : list HoleIndex) (rest : IHExp Text) :
  AgreeOn hprops propsNormalized
    (hole :: keepAfter hprops hole afterHole
     ++ holeIndices (mergeFrom hprops rest)) ->
  isAmbiguousAt propsNormalized hole (keepAfter hprops hole afterHole)
    (mergeFrom hprops rest) = true ->
  isAmbiguousAt hprops hole afterHole rest = true.
Proof.
  intros agree. unfold isAmbiguousAt. rewrite !caseHole_kind.
  rewrite (agree hole (or_introl eq_refl)).
  destruct (holeKind hprops hole); cbn [andb]; try (intros found; exact found).
  destruct (delimiter propsNormalized (keepAfter hprops hole afterHole)
              (mergeFrom hprops rest)) eqn:foundNormalized;
    [intros found; discriminate found |].
  rewrite (delimiter_normalized_none hprops propsNormalized rest afterHole
             hole (agreeOn_tail _ _ _ _ agree) foundNormalized).
  intros _. reflexivity.
Qed.

(** One step at a hole kept on both sides: listed after [normalize] only
    if listed before. *)
Lemma subsequence_step (hprops propsNormalized : HoleProps Filling)
    (hole : HoleIndex) (afterNormalized afterHole : list HoleIndex)
    (restNormalized rest : IHExp Text)
    (laterNormalized laterOriginal : list HoleIndex) :
  (isAmbiguousAt propsNormalized hole afterNormalized restNormalized = true
   -> isAmbiguousAt hprops hole afterHole rest = true) ->
  Subsequence
    (ambiguousInRun propsNormalized afterNormalized restNormalized
     ++ laterNormalized)
    (ambiguousInRun hprops afterHole rest ++ laterOriginal) ->
  Subsequence
    (ambiguousInRun propsNormalized (hole :: afterNormalized) restNormalized
     ++ laterNormalized)
    (ambiguousInRun hprops (hole :: afterHole) rest ++ laterOriginal).
Proof.
  intros ambiguousBefore laterSubsequence. cbn [ambiguousInRun].
  destruct (isAmbiguousAt propsNormalized hole afterNormalized restNormalized)
    eqn:ambiguousNow.
  - rewrite (ambiguousBefore eq_refl).
    apply Subsequence_keep. exact laterSubsequence.
  - destruct (isAmbiguousAt hprops hole afterHole rest);
      [apply Subsequence_skip |]; exact laterSubsequence.
Qed.

(** The ambiguous holes from a kept hole on, after [normalize], are a
    subsequence of those before. *)
Lemma ambiguous_normalized_subsequence
    (hprops propsNormalized : HoleProps Filling)
  : forall (rest : IHExp Text) (laterHoles : list HoleIndex)
           (keptIndex : HoleIndex),
  AgreeOn hprops propsNormalized
    (keepAfter hprops keptIndex laterHoles
     ++ holeIndices (mergeFrom hprops rest)) ->
  Subsequence
    (ambiguousInRun propsNormalized (keepAfter hprops keptIndex laterHoles)
       (mergeFrom hprops rest)
     ++ ambiguousFrom propsNormalized (mergeFrom hprops rest))
    (ambiguousInRun hprops laterHoles rest ++ ambiguousFrom hprops rest).
Proof.
  intros rest.
  induction rest as [chunkText | prefix holeRun afterNode afterSubsequence];
    intros laterHoles;
    induction laterHoles as [| hole afterHole laterSubsequence];
    intros keptIndex agree.
  - exact Subsequence_nil.
  - cbn [keepAfter] in agree |- *.
    destruct (isEmptyHole hprops keptIndex && isEmptyHole hprops hole).
    + (* A dropped hole: skip it on the original side, if listed. *)
      cbn [ambiguousInRun].
      destruct (isAmbiguousAt hprops hole afterHole (IChunk chunkText));
        [apply Subsequence_skip |];
        exact (laterSubsequence keptIndex agree).
    + apply subsequence_step.
      * exact (isAmbiguousAt_normalized hprops propsNormalized hole afterHole
                 (IChunk chunkText) agree).
      * exact (laterSubsequence hole (agreeOn_tail _ _ _ _ agree)).
  - (* At the end of a run, the next node: its head is kept. *)
    destruct holeRun as [firstIndex laterIndices].
    assert (agreeNode :
              AgreeOn hprops propsNormalized
                (firstIndex :: keepAfter hprops firstIndex laterIndices
                 ++ holeIndices (mergeFrom hprops afterNode)))
      by exact agree.
    cbn [keepAfter mergeFrom ambiguousFrom app].
    apply subsequence_step.
    + exact (isAmbiguousAt_normalized hprops propsNormalized firstIndex
               laterIndices afterNode agreeNode).
    + exact (afterSubsequence laterIndices firstIndex
               (agreeOn_tail _ _ _ _ agreeNode)).
  - cbn [keepAfter] in agree |- *.
    destruct (isEmptyHole hprops keptIndex && isEmptyHole hprops hole).
    + cbn [ambiguousInRun].
      destruct (isAmbiguousAt hprops hole afterHole
                  (ICompose prefix holeRun afterNode));
        [apply Subsequence_skip |];
        exact (laterSubsequence keptIndex agree).
    + apply subsequence_step.
      * exact (isAmbiguousAt_normalized hprops propsNormalized hole afterHole
                 (ICompose prefix holeRun afterNode) agree).
      * exact (laterSubsequence hole (agreeOn_tail _ _ _ _ agree)).
Qed.

(** [normalize] adds no ambiguous hole: the ambiguous holes of
    [normalize expression] are a subsequence of those of [expression],
    for every expression, public or not. *)
Theorem normalize_ambiguousHoles (expression : HExp Text Filling) :
  Subsequence (ambiguousHoles (normalize expression))
    (ambiguousHoles expression).
Proof.
  rewrite !ambiguousHoles_from.
  change (structure (normalize expression))
    with (mergeFrom (props expression) (structure expression)).
  (* From the start: an empty run tail before the whole structure. *)
  exact (ambiguous_normalized_subsequence (props expression)
           (props (normalize expression)) (structure expression) [] 0%N
           (fun holeIndex occurs =>
              normalize_kinds expression holeIndex occurs)).
Qed.

End NormalizeAmbiguity.

Local Open Scope N_scope.

Example normalize_resolves_an_ambiguous_hole :
  (ambiguousHoles (empty 1 +> empty 2 : StringExp),
   ambiguousHoles (normalize (empty 1 +> empty 2 : StringExp)))
  = ([1], []).
Proof. reflexivity. Qed.
