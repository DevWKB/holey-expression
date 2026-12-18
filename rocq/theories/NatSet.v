(** * Finite sets of indices

    The model of the library's [Data.NatSet]: a map to [unit]. Every
    operation is the map's, and every lemma follows from the map's
    specification. *)

From Stdlib Require Import NArith List Sorted Bool.
From HoleyExp Require NatMap.
Import ListNotations.

Definition NatSet : Type := NatMap.NatMap unit.

Definition empty : NatSet := NatMap.empty.

Definition insert (index : N) (natSet : NatSet) : NatSet :=
  NatMap.insert index tt natSet.

Definition delete (index : N) (natSet : NatSet) : NatSet :=
  NatMap.delete index natSet.

Definition member (index : N) (natSet : NatSet) : bool :=
  NatMap.member index natSet.

Definition union (left right : NatSet) : NatSet := NatMap.union left right.

Definition filter (keep : N -> bool) (natSet : NatSet) : NatSet :=
  NatMap.filterKeys keep natSet.

Definition toAscList (natSet : NatSet) : list N := NatMap.keys natSet.

Definition size (natSet : NatSet) : nat := NatMap.size natSet.

Definition null (natSet : NatSet) : bool := NatMap.null natSet.

Definition fromList (indices : list N) : NatSet :=
  fold_right insert empty indices.

(** A set's lookups are determined by its members, since the only value
    is [tt]. *)
Lemma lookup_member (index : N) (natSet : NatSet) :
  NatMap.lookup index natSet = if member index natSet then Some tt else None.
Proof.
  unfold member, NatMap.member.
  destruct (NatMap.lookup index natSet) as [[] |]; reflexivity.
Qed.

(** ** The specification: each operation, seen through [member] *)

Lemma member_empty (index : N) : member index empty = false.
Proof. reflexivity. Qed.

Lemma member_insert (index inserted : N) (natSet : NatSet) :
  member index (insert inserted natSet)
  = if N.eqb index inserted then true else member index natSet.
Proof.
  unfold member, insert. rewrite !NatMap.member_lookup, NatMap.lookup_insert.
  destruct (N.eqb index inserted); reflexivity.
Qed.

Lemma member_delete (index deleted : N) (natSet : NatSet) :
  member index (delete deleted natSet)
  = if N.eqb index deleted then false else member index natSet.
Proof.
  unfold member, delete. rewrite !NatMap.member_lookup, NatMap.lookup_delete.
  destruct (N.eqb index deleted); reflexivity.
Qed.

Lemma member_union (index : N) (left right : NatSet) :
  member index (union left right) = member index left || member index right.
Proof.
  unfold member, union. rewrite !NatMap.member_lookup, NatMap.lookup_union.
  destruct (NatMap.lookup index left); reflexivity.
Qed.

Lemma member_filter (index : N) (keep : N -> bool) (natSet : NatSet) :
  member index (filter keep natSet) = keep index && member index natSet.
Proof.
  unfold member, filter.
  rewrite !NatMap.member_lookup, NatMap.lookup_filterKeys.
  destruct (keep index); reflexivity.
Qed.

Lemma member_fromList (index : N) (indices : list N) :
  member index (fromList indices) = true <-> In index indices.
Proof.
  induction indices as [| firstIndex laterIndices laterMember]; simpl.
  - split; [discriminate | contradiction].
  - rewrite member_insert.
    destruct (N.eqb_spec index firstIndex) as [isFirst | notFirst].
    + split; [intros _; left; symmetry; exact isFirst | reflexivity].
    + rewrite laterMember.
      split; [intros inLater; right; exact inLater |].
      intros [firstIsIndex | inLater]; [congruence | exact inLater].
Qed.

Lemma toAscList_member (index : N) (natSet : NatSet) :
  In index (toAscList natSet) <-> member index natSet = true.
Proof. apply NatMap.keys_member. Qed.

Lemma toAscList_ascend (natSet : NatSet) : Sorted N.lt (toAscList natSet).
Proof. apply NatMap.keys_ascend. Qed.

(** The members of a set, listed, have no repeats. *)
Lemma toAscList_noDup (natSet : NatSet) : NoDup (toAscList natSet).
Proof. apply NatMap.keys_noDup. Qed.

Lemma size_toAscList (natSet : NatSet) :
  size natSet = length (toAscList natSet).
Proof. apply NatMap.size_keys. Qed.

Lemma null_empty (natSet : NatSet) : null natSet = true <-> natSet = empty.
Proof. apply NatMap.null_empty. Qed.

Theorem extensionality (first second : NatSet) :
  (forall index, member index first = member index second) -> first = second.
Proof.
  intros sameMembers. apply NatMap.extensionality.
  intros index. rewrite !lookup_member, sameMembers. reflexivity.
Qed.

(** Putting back a member, after deleting it, gives back the set. *)
Lemma insert_delete (index : N) (natSet : NatSet) :
  member index natSet = true -> insert index (delete index natSet) = natSet.
Proof.
  intros isMember. apply extensionality. intros someIndex.
  rewrite member_insert, member_delete.
  destruct (N.eqb someIndex index) eqn:sameIndex; [| reflexivity].
  apply N.eqb_eq in sameIndex. subst someIndex. symmetry. exact isMember.
Qed.

(** Deleting an index just inserted into a set that lacked it gives back
    the set. *)
Lemma delete_insert (index : N) (natSet : NatSet) :
  member index natSet = false -> delete index (insert index natSet) = natSet.
Proof.
  intros notMember. apply extensionality. intros someIndex.
  rewrite member_delete, member_insert.
  destruct (N.eqb someIndex index) eqn:sameIndex; [| reflexivity].
  apply N.eqb_eq in sameIndex. subst someIndex. symmetry. exact notMember.
Qed.
