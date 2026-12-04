import FictionetLayerTcp
import Pool
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.Runs.Mem.ArriveNoteUrgentExactSpec
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Data.Runs.Mem.ArriveHoldEarlyBytesSpec.Count
import TcpLayer.Lemmas.Data.Runs.Mem.ArriveHoldEarlyBytesSpec.Post

/-! # TcpLayerTopDataRunsMem: the end of `hold_early` with runs held

With early runs held, `hold_early` writes the uncovered text into the ring, adds
its run (evicting the highest run first when the add finds no room), and, when the
add reports where the run went, records it as the latest SACK block. This file
proves that end, from the row the write and the eviction leave and the runs after
the add. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser TcpLayerTopDataArriveText

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRunsMem

open TcpLayerArrive (ok_inj)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerSackInv (boardOf RunsInv)

/-- The octets the runs `r1` hold after the uncovered write `c1` of the text `s`:
each is the ring's old octet when the runs held it before, else the text's. -/
theorem arrive_hold_early_bytes_spec_ring_reads {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c c1 : conn.Conn B E) (at_ : Usize) (bytes : Slice U8) (position : U64) (lo hi : Nat)
    (cnt : U64) (s : Slice U8) (r1 : assemble.Runs E)
    (lowNext : c.recv.next.val ≤ lo)
    (windowRoom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (sliceLen : s.length = cnt.val)
    (sliceRead : ∀ j, j < cnt.val → s.val.getD j 0#u8 = bytes.val.getD (at_.val + j) 0#u8)
    (written : ∀ k, k < (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val →
      let p := c.recv.next.val + k
      ringByteAt lwB c1.recv_buffer (c.recv_buffer.len.val + k) =
        if position.val ≤ p ∧ p < position.val + s.length ∧
            ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) p then
          UInt8.ofNat (s.val.getD (p - position.val) 0#u8).val
        else
          ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + k))
    (runs : RunsInv lwE r1 lo hi) (high : hi = c.recv.edge.val)
    (within : ∀ p, inBoard (boardOf (lwE.view r1.rows) r1.len) p →
      inBoard (boardOf (lwE.view c.early.rows) c.early.len) p ∨
        (position.val ≤ p ∧ p < position.val + cnt.val)) :
    ∀ p, inBoard (boardOf (lwE.view r1.rows) r1.len) p →
      let k := c.recv_buffer.len.val + (p - c.recv.next.val)
      ringByteAt lwB c1.recv_buffer k =
        if inBoard (boardOf (lwE.view c.early.rows) c.early.len) p
        then ringByteAt lwB c.recv_buffer k
        else UInt8.ofNat (bytes.val.getD (at_.val + (p - position.val)) 0#u8).val := by
  intro p held
  obtain ⟨run0, member, atLeast, below⟩ := held
  have bounds := runs.within run0 member
  have inRoom : p - c.recv.next.val < (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
    rw [high] at bounds
    omega
  have read := written (p - c.recv.next.val) inRoom
  dsimp only at read
  have back : c.recv.next.val + (p - c.recv.next.val) = p := by omega
  rw [back] at read
  dsimp only
  rw [read]
  by_cases old : inBoard (boardOf (lwE.view c.early.rows) c.early.len) p
  · have notWritten : ¬ (position.val ≤ p ∧ p < position.val + s.length ∧
        ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) p) := fun w => w.2.2 old
    rw [ite_eq_left_of_eq_true _ _ (eq_true old), ite_eq_right_of_eq_false _ _ (eq_false notWritten)]
  · rcases within p ⟨run0, member, atLeast, below⟩ with stored | ⟨from_, upTo⟩
    · exact absurd stored old
    · have isWritten : position.val ≤ p ∧ p < position.val + s.length ∧
          ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) p :=
        ⟨from_, by rw [sliceLen]; exact upTo, old⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false old), ite_eq_left_of_eq_true _ _ (eq_true isWritten),
        sliceRead (p - position.val) (by omega)]

/-- The end of `hold_early` with runs held: from the row `base` that the uncovered
write `c1` (and an eviction, if any) leaves, with runs `r1` after the add and the
add's result `added`, the returned row meets `arrive_hold_early_bytes_spec_Post`. -/
theorem arrive_hold_early_bytes_spec_finish {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c c1 : conn.Conn B E) (at_ text : Usize) (bytes : Slice U8) (position : U64) (lo hi : Nat)
    (offset cnt : U64) (s : Slice U8)
    (count : arrive_hold_early_bytes_spec_Count c (lwB.view c.recv_buffer.storage).length
      at_ text bytes position offset cnt)
    (ahead : c.recv.next.val ≤ position.val)
    (lowNext : c.recv.next.val ≤ lo)
    (windowRoom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (ringWf : RingWf lwB c.recv_buffer)
    (runs : RunsInv lwE c.early lo hi) (high : hi = c.recv.edge.val)
    (sliceLen : s.length = cnt.val)
    (sliceRead : ∀ j, j < cnt.val → s.val.getD j 0#u8 = bytes.val.getD (at_.val + j) 0#u8)
    (write : arrive.Conn.write_uncovered bR bM eR eM
      { c with incarnation := { c.incarnation with ack_owed := true } } position s = ok c1)
    (base : conn.Conn B E) (r1 : assemble.Runs E) (added : Option Usize)
    (baseFrame : base = { c1 with early := base.early, incarnation.recv_cold := base.recv_cold })
    (baseCold : base.recv_cold = { c1.recv_cold with early_fin := base.recv_cold.early_fin })
    (marker : base.recv_cold.early_fin = c.recv_cold.early_fin ∨ base.recv_cold.early_fin = seq.FAR)
    (runs1 : RunsInv lwE r1 lo hi)
    (length1 : (lwE.view r1.rows).length = (lwE.view c.early.rows).length)
    (index1 : ∀ idx, added = some idx → idx.val < r1.len.val)
    (within : ∀ p, inBoard (boardOf (lwE.view r1.rows) r1.len) p →
      inBoard (boardOf (lwE.view c.early.rows) c.early.len) p ∨
        (position.val ≤ p ∧ p < position.val + cnt.val))
    (backing : ∀ held ∈ boardOf (lwE.view c.early.rows) c.early.len, held.2 = c.recv_cold.early_fin.val →
      base.recv_cold.early_fin ≠ seq.FAR → ∀ p, held.1 ≤ p → p < held.2 →
        inBoard (boardOf (lwE.view r1.rows) r1.len) p) :
    ∃ c',
      (match added with
       | none => ok { base with early := r1 }
       | some idx => do
         let s1 ← eR.as_ref r1.rows
         let run ← Slice.index_usize s1 idx
         let self1 ← arrive.Conn.record_sack_recent bR bM eR eM
           { base with early := r1, incarnation.recv_cold := { base.recv_cold with early_last := idx } }
           run.start run.«end»
         conn.Conn.refresh_cold_mask bR bM eR eM self1) = ok c' ∧
      arrive_hold_early_bytes_spec_Post lwB lwE c c' at_ text bytes position lo hi := by
  unfold arrive_hold_early_bytes_spec_Post
  obtain ⟨c1', write', writeEq, wf1, cap1, start1, len1, bytes1, -, written⟩ :=
    arrive_write_uncovered_bytes_spec lwB lwE { c with incarnation.ack_owed := true } position s lo hi
      ringWf runs ahead
      (by
        change (position.val - c.recv.next.val) + s.length ≤
          (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val
        rw [sliceLen, ← count.offset_val]
        exact count.room)
      (by rw [sliceLen]; exact count.end_u64)
  obtain rfl := ok_inj (write'.symm.trans write)
  have sameRing : base.recv_buffer = c1'.recv_buffer := by rw [baseFrame]
  have inWindow (p : Nat) (held : inBoard (boardOf (lwE.view r1.rows) r1.len) p) :
      inBoard (boardOf (lwE.view c.early.rows) c.early.len) p ∨
        (position.val ≤ p ∧ p < position.val + min text.val (c.recv.edge.val - position.val) ∧
        (c.recv.next.val ≤ c.recv_cold.early_fin.val → p < c.recv_cold.early_fin.val)) :=
    (within p held).imp_right (fun stored =>
      ⟨stored.1, Nat.lt_of_lt_of_le stored.2 (Nat.add_le_add_left count.window _),
        fun kept => Nat.lt_of_lt_of_le stored.2 (count.fin kept)⟩)
  have reads := arrive_hold_early_bytes_spec_ring_reads lwB lwE c c1' at_ bytes position lo hi
    cnt s r1 lowNext windowRoom sliceLen sliceRead written runs1 high within
  cases added with
  | none =>
    refine ⟨{ base with early := r1 }, rfl, ?_, marker, backing, ?_, ?_, ?_, ?_, ?_,
      runs1, length1, inWindow, ?_⟩
    · rw [baseFrame, baseCold, writeEq]
    · rw [sameRing]; exact wf1
    · rw [sameRing]; exact cap1
    · rw [sameRing]; exact start1
    · rw [sameRing]; exact len1
    · rw [sameRing]; exact bytes1
    · intro p held
      change ringByteAt lwB base.recv_buffer _ = _
      rw [sameRing]
      exact reads p held
  | some idx =>
    have inRows : idx.val < (lwE.view r1.rows).length :=
      Nat.lt_of_lt_of_le (index1 idx rfl) runs1.len_le
    obtain ⟨run, runRead, -⟩ := ok_of_spec (Slice.index_usize_spec (lwE.view r1.rows) idx inRows)
    set c2 := { base with
      early := r1
      incarnation.recv_cold := { base.recv_cold with early_last := idx } }
    obtain ⟨c3, recorded, recordedEq⟩ := arrive_record_sack_recent_spec bR bM eR eM c2 run.start run.«end»
    obtain ⟨c', refreshed, refreshedEq, -⟩ := refresh_cold_mask_spec bR bM eR eM c3
    dsimp only [c2] at recorded
    simp only [lwE.as_ref, runRead, recorded, refreshed, bind_ok]
    refine ⟨c', rfl, by
        rw [refreshedEq, recordedEq]
        dsimp only [c2]
        rw [baseFrame, baseCold, writeEq],
      by rw [refreshedEq, recordedEq]; exact marker, by rw [refreshedEq, recordedEq]; exact backing,
      by rw [refreshedEq, recordedEq]; dsimp only [c2]; rw [sameRing]; exact wf1,
      by rw [refreshedEq, recordedEq]; dsimp only [c2]; rw [sameRing]; exact cap1,
      by rw [refreshedEq, recordedEq]; dsimp only [c2]; rw [sameRing]; exact start1,
      by rw [refreshedEq, recordedEq]; dsimp only [c2]; rw [sameRing]; exact len1,
      by rw [refreshedEq, recordedEq]; dsimp only [c2]; rw [sameRing]; exact bytes1,
      by rw [refreshedEq, recordedEq]; exact runs1,
      by rw [refreshedEq, recordedEq]; exact length1, ?_, ?_⟩
    · intro p held; rw [refreshedEq, recordedEq] at held; exact inWindow p held
    · intro p held
      rw [refreshedEq, recordedEq] at held ⊢
      dsimp only [c2]
      rw [sameRing]
      exact reads p held

end TcpLayerTopDataRunsMem
