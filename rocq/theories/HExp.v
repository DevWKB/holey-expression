(** * Holey expressions: structure, composition and normal form

    A translation of the library's [Data.HoleyExp.HExpInternal]: the same
    names and the same clauses, over the map and set models of
    [HoleyExp.NatMap] and [HoleyExp.NatSet]. It differs in shape only
    where Rocq needs it to:
    - a [NonEmpty] list is its head and its tail;
    - [merge] recurses structurally, and [merge_emptyEmpty],
      [merge_otherwise] and [merge_nil] prove the library's equations for
      it;
    - a map's size is a [nat];
    - [caseHole] spells out the tests that the library's view patterns
      stand for.

    Type parameters: [Text] is the type of the text between holes, and
    [Filling] the type of the fillings. *)

From Stdlib Require Import NArith List Bool String.
From HoleyExp Require NatMap NatSet.
Import ListNotations.

Definition HoleIndex : Type := N.

(** What the structure needs of its text type [Text]: an append, a unit,
    and a test for the unit. No law is assumed; a proof that needs one
    takes it as a hypothesis. *)
Class TextMonoid (Text : Type) := {
  textAppend : Text -> Text -> Text;
  textUnit : Text;
  isUnit : Text -> bool
}.

(** ** Non-empty lists: a head and a tail, of type [Element] *)

Definition NonEmpty (Element : Type) : Type := (Element * list Element)%type.

Definition nonEmptyToList {Element : Type} (nonEmpty : NonEmpty Element)
  : list Element :=
  fst nonEmpty :: snd nonEmpty.

Definition nonEmptyAppend {Element : Type}
    (first second : NonEmpty Element) : NonEmpty Element :=
  (fst first, snd first ++ nonEmptyToList second).

(** ** Hole properties *)

(** The empty holes, and the filled and the plugged holes with their
    fillings. *)
Record HoleProps (Filling : Type) := MkHProps {
  emptyHolesHP : NatSet.NatSet;
  filledHolesHP : NatMap.NatMap Filling;
  pluggedHolesHP : NatMap.NatMap Filling
}.
Arguments MkHProps {Filling}.
Arguments emptyHolesHP {Filling}.
Arguments filledHolesHP {Filling}.
Arguments pluggedHolesHP {Filling}.

Section Props.
Context {Filling : Type}.

Definition emptyHoleProps : HoleProps Filling :=
  MkHProps NatSet.empty NatMap.empty NatMap.empty.

(** Keep only the holes whose index satisfies [keep]. *)
Definition restrictHP (keep : HoleIndex -> bool) (hprops : HoleProps Filling)
  : HoleProps Filling :=
  MkHProps (NatSet.filter keep (emptyHolesHP hprops))
    (NatMap.filterKeys keep (filledHolesHP hprops))
    (NatMap.filterKeys keep (pluggedHolesHP hprops)).

(** A hole index defined in the second props wins, in kind and filling. *)
Definition union (hprops1 hprops2 : HoleProps Filling) : HoleProps Filling :=
  let inRight (holeIndex : HoleIndex) : bool :=
    NatSet.member holeIndex (emptyHolesHP hprops2)
    || NatMap.member holeIndex (filledHolesHP hprops2)
    || NatMap.member holeIndex (pluggedHolesHP hprops2) in
  let leftOnly : HoleProps Filling :=
    restrictHP (fun holeIndex => negb (inRight holeIndex)) hprops1 in
  MkHProps (NatSet.union (emptyHolesHP hprops2) (emptyHolesHP leftOnly))
    (NatMap.union (filledHolesHP hprops2) (filledHolesHP leftOnly))
    (NatMap.union (pluggedHolesHP hprops2) (pluggedHolesHP leftOnly)).

(** Case split over a hole: empty, else filled, else plugged, else
    undefined. [Result] is the type of the result. *)
Definition caseHole {Result : Type} (holeIndex : HoleIndex)
    (hprops : HoleProps Filling) (onUndef onEmpty : Result)
    (onFilled onPlugged : Filling -> Result) : Result :=
  if NatSet.member holeIndex (emptyHolesHP hprops) then onEmpty
  else match NatMap.lookup holeIndex (filledHolesHP hprops) with
       | Some filling => onFilled filling
       | None =>
           match NatMap.lookup holeIndex (pluggedHolesHP hprops) with
           | Some filling => onPlugged filling
           | None => onUndef
           end
       end.

End Props.

(** ** Expressions *)

(** A chunk, or a chunk followed by a run of holes and the rest. *)
Inductive IHExp (Text : Type) : Type :=
| IChunk (chunk : Text)
| ICompose (prefix : Text) (holeRun : NonEmpty HoleIndex) (rest : IHExp Text).
Arguments IChunk {Text}.
Arguments ICompose {Text}.

Record HExp (Text Filling : Type) := MkHExp {
  structure : IHExp Text;
  props : HoleProps Filling
}.
Arguments MkHExp {Text Filling}.
Arguments structure {Text Filling}.
Arguments props {Text Filling}.

Section Structure.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}.

(** Composition of structures: a run whose prefix is the unit joins the
    run before it. *)
Fixpoint composeStructure (left right : IHExp Text) : IHExp Text :=
  match left, right with
  | IChunk leftChunk, IChunk rightChunk =>
      IChunk (textAppend leftChunk rightChunk)
  | IChunk leftChunk, ICompose prefix holeRun rest =>
      ICompose (textAppend leftChunk prefix) holeRun rest
  | ICompose prefix holeRun rest, _ =>
      match composeStructure rest right with
      | ICompose nextPrefix nextRun nextRest =>
          if isUnit nextPrefix
          then ICompose prefix (nonEmptyAppend holeRun nextRun) nextRest
          else ICompose prefix holeRun (ICompose nextPrefix nextRun nextRest)
      | composed => ICompose prefix holeRun composed
      end
  end.

(** Composition of expressions: the right one decides a shared index. *)
Definition compose (left right : HExp Text Filling) : HExp Text Filling :=
  MkHExp (composeStructure (structure left) (structure right))
    (union (props left) (props right)).

Definition chunk (text : Text) : HExp Text Filling :=
  MkHExp (IChunk text) emptyHoleProps.

Definition emptyExp : HExp Text Filling := chunk textUnit.

(** The structure of a single hole. *)
Definition singleHole (holeIndex : HoleIndex) : IHExp Text :=
  ICompose textUnit (holeIndex, []) (IChunk textUnit).

Definition empty (holeIndex : HoleIndex) : HExp Text Filling :=
  MkHExp (singleHole holeIndex)
    (MkHProps (NatSet.insert holeIndex NatSet.empty) NatMap.empty
       NatMap.empty).

Definition filled (holeIndex : HoleIndex) (filling : Filling)
  : HExp Text Filling :=
  MkHExp (singleHole holeIndex)
    (MkHProps NatSet.empty (NatMap.insert holeIndex filling NatMap.empty)
       NatMap.empty).

Definition plugged (holeIndex : HoleIndex) (filling : Filling)
  : HExp Text Filling :=
  MkHExp (singleHole holeIndex)
    (MkHProps NatSet.empty NatMap.empty
       (NatMap.insert holeIndex filling NatMap.empty)).

Fixpoint holeRuns (subStructure : IHExp Text) : list (NonEmpty HoleIndex) :=
  match subStructure with
  | IChunk _ => []
  | ICompose _ holeRun rest => holeRun :: holeRuns rest
  end.

Definition holeIndices (subStructure : IHExp Text) : list HoleIndex :=
  flat_map nonEmptyToList (holeRuns subStructure).

(** The top-level composition; the rest keeps only the holes it uses. *)
Definition decompose (expression : HExp Text Filling)
  : option (Text * NonEmpty HoleIndex * HExp Text Filling) :=
  match structure expression with
  | ICompose prefix holeRun rest =>
      let restHoles : NatSet.NatSet := NatSet.fromList (holeIndices rest) in
      Some (prefix, holeRun,
            MkHExp rest
              (restrictHP (fun holeIndex => NatSet.member holeIndex restHoles)
                 (props expression)))
  | IChunk _ => None
  end.

End Structure.

(* Haskell declares no fixity for these, so they are left-associative,
   as Haskell's default is. *)
Infix ">+>" := composeStructure (at level 50, left associativity).
Infix "+>" := compose (at level 50, left associativity).

(** Map [change] over the fillings, into fillings of type [Result]. *)
Definition fmap {Text Filling Result : Type} (change : Filling -> Result)
    (expression : HExp Text Filling) : HExp Text Result :=
  MkHExp (structure expression)
    (MkHProps (emptyHolesHP (props expression))
       (NatMap.map change (filledHolesHP (props expression)))
       (NatMap.map change (pluggedHolesHP (props expression)))).

(** ** Normal form *)

(** A hole as equality sees it. *)
Inductive NHole (Filling : Type) : Type :=
| NEmpty (holeIndex : HoleIndex)
| NFilled (holeIndex : HoleIndex) (filling : Filling)
| NPlugged (holeIndex : HoleIndex) (filling : Filling)
| NUndef (holeIndex : HoleIndex).
Arguments NEmpty {Filling}.
Arguments NFilled {Filling}.
Arguments NPlugged {Filling}.
Arguments NUndef {Filling}.

(** An expression as equality sees it. *)
Inductive NExp (Text Filling : Type) : Type :=
| NChunk (chunk : Text)
| NCompose (prefix : Text) (holes : list (NHole Filling))
    (rest : NExp Text Filling).
Arguments NChunk {Text Filling}.
Arguments NCompose {Text Filling}.

Section NormalForm.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}.

(** Drops an empty hole that directly follows a kept empty hole;
    [afterEmpty] says whether the last kept hole was empty. *)
Fixpoint mergeAfter (afterEmpty : bool) (holes : list (NHole Filling))
  : list (NHole Filling) :=
  match holes with
  | [] => []
  | NEmpty holeIndex :: later =>
      if afterEmpty then mergeAfter true later
      else NEmpty holeIndex :: mergeAfter true later
  | other :: later => other :: mergeAfter false later
  end.

(** Merges consecutive empty holes into the first of them. *)
Definition merge (holes : list (NHole Filling)) : list (NHole Filling) :=
  mergeAfter false holes.

Lemma merge_nil : merge [] = [].
Proof. reflexivity. Qed.

Lemma merge_emptyEmpty (first second : HoleIndex)
    (later : list (NHole Filling)) :
  merge (NEmpty first :: NEmpty second :: later)
  = merge (NEmpty first :: later).
Proof. reflexivity. Qed.

(** Whether the library's first [merge] equation does not apply. *)
Definition notBothEmpty (hole : NHole Filling) (later : list (NHole Filling))
  : Prop :=
  match hole, later with
  | NEmpty _, NEmpty _ :: _ => False
  | _, _ => True
  end.

Lemma merge_otherwise (hole : NHole Filling) (later : list (NHole Filling)) :
  notBothEmpty hole later -> merge (hole :: later) = hole :: merge later.
Proof.
  unfold merge. intros notBoth.
  destruct hole as [holeIndex | holeIndex filling | holeIndex filling
                   | holeIndex]; try reflexivity.
  destruct later as [| [laterIndex | laterIndex laterFilling
                        | laterIndex laterFilling | laterIndex] laterRest];
    simpl in *; try reflexivity; contradiction.
Qed.

Definition holeIndexOf (hole : NHole Filling) : HoleIndex :=
  match hole with
  | NEmpty holeIndex => holeIndex
  | NFilled holeIndex _ => holeIndex
  | NPlugged holeIndex _ => holeIndex
  | NUndef holeIndex => holeIndex
  end.

(** Consecutive empty holes in a run are merged, and indices are
    renumbered by first occurrence. *)
Definition normalForm (expression : HExp Text Filling) : NExp Text Filling :=
  let hprops : HoleProps Filling := props expression in
  let kind (holeIndex : HoleIndex) : NHole Filling :=
    caseHole holeIndex hprops (NUndef holeIndex) (NEmpty holeIndex)
      (NFilled holeIndex) (NPlugged holeIndex) in
  let run (holeRun : NonEmpty HoleIndex) : list (NHole Filling) :=
    merge (List.map kind (nonEmptyToList holeRun)) in
  let add (labels : NatMap.NatMap HoleIndex) (holeIndex : HoleIndex)
    : NatMap.NatMap HoleIndex :=
    if NatMap.member holeIndex labels then labels
    else NatMap.insert holeIndex (N.of_nat (NatMap.size labels)) labels in
  let table : NatMap.NatMap HoleIndex :=
    fold_left add
      (flat_map (fun holeRun => List.map holeIndexOf (run holeRun))
         (holeRuns (structure expression)))
      NatMap.empty in
  let new (holeIndex : HoleIndex) : HoleIndex :=
    match NatMap.lookup holeIndex table with
    | Some label => label
    | None => holeIndex
    end in
  let relabel (hole : NHole Filling) : NHole Filling :=
    match hole with
    | NEmpty holeIndex => NEmpty (new holeIndex)
    | NFilled holeIndex filling => NFilled (new holeIndex) filling
    | NPlugged holeIndex filling => NPlugged (new holeIndex) filling
    | NUndef holeIndex => NUndef (new holeIndex)
    end in
  let fix go (subStructure : IHExp Text) : NExp Text Filling :=
    match subStructure with
    | IChunk chunkText => NChunk chunkText
    | ICompose prefix holeRun rest =>
        NCompose prefix (List.map relabel (run holeRun)) (go rest)
    end in
  go (structure expression).

End NormalForm.

(** ** Worked examples

    Each one is also evaluated against the Haskell library, with the same
    expected value, to catch a misreading of it. *)

Local Open Scope string_scope.
Local Open Scope N_scope.

#[local] Instance stringTextMonoid : TextMonoid string := {
  textAppend := String.append;
  textUnit := "";
  isUnit := fun text => String.eqb text ""
}.

Definition StringExp : Type := HExp string string.

Example runs_join_across_a_unit_prefix :
  holeRuns (structure (empty 1 +> empty 2 : StringExp)) = [(1, [2])].
Proof. reflexivity. Qed.

Example empty_holes_merge :
  normalForm (empty 1 +> empty 2 : StringExp)
  = NCompose "" [NEmpty 0] (NChunk "").
Proof. reflexivity. Qed.

Example right_side_decides :
  normalForm (filled 1 "a" +> empty 1 : StringExp)
  = NCompose "" [NEmpty 0] (NChunk "").
Proof. reflexivity. Qed.

Example decompose_keeps_rest_holes :
  match decompose
          (chunk "a" +> filled 1 "x" +> chunk "b" +> empty 2 : StringExp)
  with
  | Some (_, _, rest) =>
      (NatMap.keys (filledHolesHP (props rest)),
       NatSet.toAscList (emptyHolesHP (props rest)))
  | None => ([], [])
  end
  = ([], [2]).
Proof. reflexivity. Qed.

Example relabel_by_first_occurrence :
  normalForm ((empty 5 +> chunk "x") +> filled 3 "a" : StringExp)
  = NCompose "" [NEmpty 0] (NCompose "x" [NFilled 1 "a"] (NChunk "")).
Proof. reflexivity. Qed.
