module

public import FictionetLayerIp
public import Endpoints.Ipv4Id
import CoreProofs.Lemmas.Copies
import Table
import all Aeneas.Std.Core.Core
import all FictionetLayerIp.Groups.id4_BUCKETS
import all FictionetLayerIp.Groups.id4_Identifications
import all FictionetLayerIp.Groups.id4_Identifications_bucket
import all FictionetLayerIp.Groups.id4_Identifications_left
import all FictionetLayerIp.Groups.id4_Identifications_new
import all FictionetLayerIp.Groups.id4_Identifications_take

/-! # The IPv4 Identification counters

The one file that reads `id4::Identifications::{new, bucket, take, left, clone}`.
`counters table b` is counter `b`'s pair (until, next): the time from which
every Identification it gave has outlived its lifetime, reckoned from the
draw, and the Identification it gives next. `leftUntil table` is the time from
which every ICMP message that left the queue has outlived its own. A tuple
draws from the counter `bucketOf` names: the keyed Rust hash of its source,
destination and protocol, modulo the 64 counters. -/

public section

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerId4

/-- Counter `b`'s until time and next Identification; `(0, 0)` past the 64 counters. -/
@[expose] def counters (table : id4.Identifications) (b : Nat) : Nat × Nat :=
  ((table.until.val.getD b 0#u64).val, (table.next.val.getD b 0#u16).val)

/-- The time from which every ICMP message that left the queue has outlived its lifetime. -/
@[expose] def leftUntil (table : id4.Identifications) : Nat := table.left_until.val

/-- The counter `tuple` draws from. -/
@[expose] noncomputable def bucketOf (table : id4.Identifications) (tuple : id4.Tuple) : Nat :=
  EndpointsProofs.ipv4IdCounter table.key 64 tuple.source.bv tuple.destination.bv
    tuple.protocol.val

theorem bucket_spec (table : id4.Identifications) (tuple : id4.Tuple) :
    ∃ «at», id4.Identifications.bucket table tuple = ok «at» ∧ «at».val = bucketOf table tuple ∧
      «at».val < 64 := by
  have hb : id4.BUCKETS = 64#usize := by rw [id4.BUCKETS]
  unfold id4.Identifications.bucket
  rw [EndpointsProofs.ipv4_id_bucket_eq, bind_ok, hb]
  obtain ⟨r, hr, hrv⟩ := TableProofs.ok_of_spec (Usize.rem_spec
    (UScalar.cast .Usize (EndpointsProofs.ipv4IdBucket table.key tuple.source tuple.destination
      tuple.protocol)) (y := 64#usize) (by simp))
  have hcast : (UScalar.cast .Usize (EndpointsProofs.ipv4IdBucket table.key tuple.source
      tuple.destination tuple.protocol)).val = (EndpointsProofs.ipv4IdBucket table.key tuple.source
      tuple.destination tuple.protocol).val := by
    scalar_tac
  have hp : (⟨BitVec.ofNat 8 tuple.protocol.val⟩ : U8) = tuple.protocol := by
    cases tuple.protocol
    simp [UScalar.val]
  refine ⟨r, by simp only [lift, bind_ok, hr], ?_, ?_⟩
  · rw [hrv, hcast]
    unfold bucketOf EndpointsProofs.ipv4IdCounter
    rw [hp]
    simp
  · rw [hrv]
    exact Nat.mod_lt _ (by simp)

private theorem getD_set {α : Type} (a : Std.Array α 64#usize) (j : Usize) (hj : j.val < 64)
    (x d : α) (b : Nat) :
    (Std.Array.set a j x).val.getD b d = if b = j.val then x else a.val.getD b d := by
  have hl : j.val < a.val.length := by
    have h := a.property
    simp only [h]
    scalar_tac
  simp only [Std.Array.set_val_eq, List.getD_eq_getElem?_getD]
  by_cases h : b = j.val
  · subst h
    simp [hj]
  · simp [h, Ne.symm h]

private theorem getD_at {α : Type} (a : Std.Array α 64#usize) (j : Usize) (hj : j.val < a.length)
    (d : α) : a.val.getD j.val d = a.val[j.val]'(by simpa using hj) := by
  have hl : j.val < a.val.length := by simpa using hj
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]

/-- `id` is the Identification `tuple` draws at `now`, `before` the counters
then and `after` those after it. A counter that was used gives its next one
while an ICMP message is `waiting` in the queue, or one it gave or one that
left the queue may still be alive. It then gives the one after `id`, held at
least for `life` more. The key and every other counter stay. -/
structure Issue (before after : id4.Identifications) (tuple : id4.Tuple) (now life : U64)
    (waiting : Bool) (id : U16) : Prop where
  key : after.key = before.key
  left : leftUntil after = leftUntil before
  given : (counters before (bucketOf before tuple)).1 ≠ 0 →
    (waiting = true ∨ now.val < (counters before (bucketOf before tuple)).1 ∨ now.val < leftUntil before) →
    id.val = (counters before (bucketOf before tuple)).2
  written : (counters after (bucketOf before tuple)).2 = (id.val + 1) % 65536
  held : (counters after (bucketOf before tuple)).1 =
    max (counters before (bucketOf before tuple)).1 (min (now.val + life.val) U64.max)
  other : ∀ b, b ≠ bucketOf before tuple → counters after b = counters before b

private theorem saturating_add_val (now life : U64) :
    (core.num.U64.saturating_add now life).val = min (now.val + life.val) U64.max := by
  rw [core.num.U64.saturating_add_val_eq, UScalar.max_UScalarTy_U64_eq, Nat.min_comm]

/-- `take` always answers, with one draw. -/
theorem take_issue (table : id4.Identifications) (tuple : id4.Tuple) (now life : U64) (waiting : Bool) :
    ∃ id after, id4.Identifications.take table tuple now life waiting = ok (id, after) ∧
      Issue table after tuple now life waiting id := by
  obtain ⟨j, hj, hjv, hjlt⟩ := bucket_spec table tuple
  have hlu : j.val < table.until.length := by simp [hjlt]
  have hln : j.val < table.next.length := by simp [hjlt]
  obtain ⟨u, hu, rfl⟩ := TableProofs.ok_of_spec (Array.index_usize_spec table.until j hlu)
  obtain ⟨n, hn, rfl⟩ := TableProofs.ok_of_spec (Array.index_usize_spec table.next j hln)
  obtain ⟨s, hs⟩ := EndpointsProofs.ipv4_id_start_total table.key (UScalar.cast .U32 j) now
  have hm : Array.index_mut_usize table.next j =
      ok (table.next.val[j.val], Std.Array.set table.next j) := by
    simp only [Array.index_mut_usize, hn, bind_tc_ok]
  have he := saturating_add_val now life
  have hut := getD_at table.until j hlu 0#u64
  have hnt := getD_at table.next j hln 0#u16
  obtain ⟨id, hid, given⟩ : ∃ id : U16,
      (if (table.until.val[j.val] = 0#u64) || (((¬ waiting) && (now >= table.until.val[j.val])) &&
          (now >= table.left_until)) then ok s else ok table.next.val[j.val]) = ok id ∧
      ((counters table j.val).1 ≠ 0 →
        (waiting = true ∨ now.val < (counters table j.val).1 ∨ now.val < leftUntil table) →
        id.val = (counters table j.val).2) := by
    split
    · rename_i anew
      refine ⟨s, rfl, fun used held => ?_⟩
      simp only [counters, hut, leftUntil] at used held
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at anew
      rcases anew with none_ | ⟨⟨idle, until_⟩, left⟩
      · simp [none_] at used
      · have until_ : (table.until.val[j.val]).val ≤ now.val := until_
        have left : table.left_until.val ≤ now.val := left
        rcases held with waits | held | held
        · exact absurd waits idle
        · omega
        · omega
    · exact ⟨_, rfl, fun _ _ => by simp only [counters, hnt]⟩
  unfold id4.Identifications.take
  simp only [hj, hu, hm, hs, hn, lift, bind_ok, hid]
  have next_ : ∀ until_ left, (counters ⟨table.key, Std.Array.set table.next j (core.num.U16.wrapping_add id 1#u16),
      until_, left⟩ j.val).2 = (id.val + 1) % 65536 := fun _ _ => by
    simp only [counters, getD_set _ _ hjlt, ↓reduceIte, core.num.U16.wrapping_add_val_eq]
    simp [U16.size, U16.numBits]
  by_cases hend : core.num.U64.saturating_add now life > table.until.val[j.val]
  · have hend' : (table.until.val[j.val]).val < (core.num.U64.saturating_add now life).val := hend
    obtain ⟨a, ha, rfl⟩ := TableProofs.ok_of_spec
      (Array.update_spec table.until j (core.num.U64.saturating_add now life) hlu)
    simp only [hend, ha, ↓reduceIte, bind_ok]
    refine ⟨_, _, rfl, rfl, rfl, hjv ▸ given, hjv ▸ next_ _ _, ?_, fun b hb => ?_⟩
    · simp only [← hjv, counters, getD_set _ _ hjlt, ↓reduceIte, hut]
      omega
    · simp only [counters, getD_set _ _ hjlt, hjv, hb, ↓reduceIte]
  · have hend' : ¬ (table.until.val[j.val]).val < (core.num.U64.saturating_add now life).val := hend
    simp only [hend, ↓reduceIte]
    refine ⟨_, _, rfl, rfl, rfl, hjv ▸ given, hjv ▸ next_ _ _, ?_, fun b hb => ?_⟩
    · simp only [← hjv, counters, hut]
      omega
    · simp only [counters, getD_set _ _ hjlt, hjv, hb, ↓reduceIte]

/-- An ICMP message left the queue at `now`, alive for `life`: no counter that was
used starts anew before then. The key and the counters stay. -/
structure Left (before after : id4.Identifications) (now life : U64) : Prop where
  key : after.key = before.key
  counters : counters after = counters before
  until_ : leftUntil after = max (leftUntil before) (min (now.val + life.val) U64.max)

/-- `left` always answers. -/
theorem left_spec (table : id4.Identifications) (now life : U64) :
    ∃ after, id4.Identifications.left table now life = ok after ∧ Left table after now life := by
  have he := saturating_add_val now life
  unfold id4.Identifications.left
  simp only [lift, bind_ok]
  split
  · rename_i later
    have later : table.left_until.val < (core.num.U64.saturating_add now life).val := later
    exact ⟨_, rfl, rfl, rfl, by simp only [leftUntil]; omega⟩
  · rename_i early
    have early : ¬ table.left_until.val < (core.num.U64.saturating_add now life).val := early
    exact ⟨_, rfl, rfl, rfl, by simp only [leftUntil]; omega⟩

theorem new_spec (key : U64 × U64) :
    id4.Identifications.new key =
      ok ⟨key, Array.repeat 64#usize 0#u16, Array.repeat 64#usize 0#u64, 0#u64⟩ := by
  unfold id4.Identifications.new
  rfl

theorem counters_new (key : U64 × U64) (b : Nat) :
    counters ⟨key, Array.repeat 64#usize 0#u16, Array.repeat 64#usize 0#u64, 0#u64⟩ b = (0, 0) := by
  unfold counters
  simp only [Std.Array.repeat_val, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> simp

theorem clone_spec (t : id4.Identifications) :
    id4.Identifications.Insts.CoreCloneClone.clone t = ok t := by
  have hn : core.array.CloneArray.clone core.clone.CloneU16 t.next = ok t.next :=
    Machines.Storage.copies_array (c := core.clone.CloneU16) (fun _ => rfl) 64#usize t.next
  have hu : core.array.CloneArray.clone core.clone.CloneU64 t.until = ok t.until :=
    Machines.Storage.copies_array (c := core.clone.CloneU64) (fun _ => rfl) 64#usize t.until
  unfold id4.Identifications.Insts.CoreCloneClone.clone
  simp only [BuiltinClone, bind_ok, hn, hu, lift, core.clone.impls.CloneU64.clone]

end IpLayerId4
