import FictionetLayerTcp
import Pool
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.Runs.Mem.RunsAddAtMemSpec
import TcpLayer.Lemmas.Data.Runs.RunsInvDropLen
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Data.Runs.Mem.ArriveHoldEarlyBytesSpec.Count
import TcpLayer.Lemmas.Data.Runs.Mem.ArriveHoldEarlyBytesSpec.Post
import TcpLayer.Effect.Arrive.HoldEarly

/-! # TcpLayerTopDataRunsMem: `hold_early` with no runs held

With no early runs, `hold_early` adds the text's run and, when the add reports
where the run went, records it as the latest SACK block and writes the text into
the ring at its offset. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser TcpLayerTopDataArriveText TcpLayerTopDataRuns

set_option autoImplicit false

namespace TcpLayerTopDataRunsMem

open TcpLayerArrive (ok_inj)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerSackInv (boardOf RunsInv)

/-- `hold_early` past the count when no early run is held: the case of
`arrive_hold_early_bytes_spec` with `c.early.len = 0`. -/
theorem arrive_hold_early_bytes_spec_empty {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (at_ text : Usize) (bytes : Slice U8) (position : U64) (lo hi : Nat)
    (offset lim cnt i2 : U64) (stop : Usize) (s : Slice U8)
    (hlim : TcpEffect.HoldLimit bR bM eR eM c position offset lim)
    (hinside : ¬ offset ≥ lim)
    (hcnt : TcpEffect.HoldCount text offset lim cnt)
    (count : arrive_hold_early_bytes_spec_Count c (lwB.view c.recv_buffer.storage).length
      at_ text bytes position offset cnt)
    (ahead : c.recv.next.val ≤ position.val)
    (ringWf : RingWf lwB c.recv_buffer)
    (runs : RunsInv lwE c.early lo hi) (low : lo ≤ position.val) (high : hi = c.recv.edge.val)
    (sum : position + cnt = ok i2) (sumVal : i2.val = position.val + cnt.val)
    (stopRun : at_ + UScalar.cast .Usize cnt = ok stop)
    (slice : core.slice.index.SliceIndexRangeUsizeSlice.index { start := at_, «end» := stop } bytes = ok s)
    (sliceLen : s.length = cnt.val)
    (sliceRead : ∀ j, j < cnt.val → s.val.getD j 0#u8 = bytes.val.getD (at_.val + j) 0#u8)
    (empty : c.early.len = 0#usize) :
    ∃ c', arrive.Conn.hold_early bR bM eR eM c at_ text bytes position = ok c' ∧
      arrive_hold_early_bytes_spec_Post lwB lwE c c' at_ text bytes position lo hi := by
  classical
  unfold arrive_hold_early_bytes_spec_Post
  have noneHeld : boardOf (lwE.view c.early.rows) c.early.len = [] := by
    rw [empty]; exact boardOf_zero
  have stopHigh : i2.val ≤ hi := by rw [sumVal, high]; exact count.edge
  obtain ⟨o, r, add, runs', length', unchanged, added⟩ :=
    runs_add_at_mem_spec lwE c.early position i2 lo hi runs low stopHigh
  obtain ⟨o', r'', add', -, -, index, -⟩ :=
    runs_add_at_idx_spec lwE c.early position i2 lo hi runs low stopHigh
  rw [add'] at add
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj add)
  cases o' with
  | none =>
    refine ⟨{ TcpEffect.owing c with early := r'' },
      (TcpEffect.hold_early_effect bR bM eR eM c at_ text bytes position _).mpr
        (.firstUnplaced hlim hinside hcnt empty sum add'),
      rfl, Or.inl rfl,
      (fun held member => by simp [boardOf, empty] at member),
      ringWf, rfl, rfl, rfl, rfl, runs', length',
      fun p held => Or.inl (by dsimp only at held; rwa [unchanged rfl] at held),
      fun p held => ?_⟩
    dsimp only at held ⊢
    rw [unchanged rfl] at held
    rw [ite_eq_left_of_eq_true _ _ (eq_true held)]
  | some idx =>
    have inRows : idx.val < (lwE.view r''.rows).length :=
      Nat.lt_of_lt_of_le (index idx rfl) runs'.len_le
    obtain ⟨run, runRead, -⟩ := ok_of_spec (Slice.index_usize_spec (lwE.view r''.rows) idx inRows)
    set c0 := { c with
      incarnation.ack_owed := true
      early := r''
      incarnation.recv_cold := { c.recv_cold with early_last := idx } }
    obtain ⟨c1, recorded, recordedEq⟩ :=
      arrive_record_sack_recent_spec bR bM eR eM c0 run.start run.«end»
    have sameRing : c1.recv_buffer = c.recv_buffer := by rw [recordedEq]
    have fits : (UScalar.cast .Usize offset).val + s.length ≤
        (lwB.view c1.recv_buffer.storage).length - c1.recv_buffer.len.val := by
      rw [sameRing, sliceLen, count.offset_usize]
      exact count.room
    obtain ⟨r1, written, writtenWf, writtenCap, writtenStart, writtenLen, writtenBytes, -, writtenAt, -⟩ :=
      ringByteAt_write_at_spec lwB c1.recv_buffer (UScalar.cast .Usize offset) s
        (by rw [sameRing]; exact ringWf) fits
    set c2 := { c1 with recv_buffer := r1 }
    obtain ⟨c', refreshed, refreshedEq, -⟩ := refresh_cold_mask_spec bR bM eR eM c2
    dsimp only [c2] at refreshed
    dsimp only [c0] at recorded
    have hslice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes
        { start := at_, «end» := stop } = ok s := by
      simpa only [Slice.index_SliceIndexRangeUsizeSliceInst] using slice
    have addedRead := added idx rfl
    have sameEarly : c1.early = r'' := by rw [recordedEq]
    refine ⟨c',
      (TcpEffect.hold_early_effect bR bM eR eM c at_ text bytes position c').mpr
        (.first hlim hinside hcnt empty sum add' (lwE.as_ref r''.rows) runRead recorded stopRun
          hslice written refreshed),
      by rw [refreshedEq]; dsimp only [c2]; rw [recordedEq],
      Or.inl (by rw [refreshedEq]; change c1.recv_cold.early_fin = _; rw [recordedEq]),
      (fun held member => by simp [boardOf, empty] at member),
      by rw [refreshedEq]; exact writtenWf, by rw [refreshedEq]; rw [writtenCap, sameRing],
      by rw [refreshedEq]; rw [writtenStart, sameRing], by rw [refreshedEq]; rw [writtenLen, sameRing],
      by rw [refreshedEq]; rw [writtenBytes, sameRing],
      by rw [refreshedEq]; dsimp only [c2]; rw [sameEarly]; exact runs',
      by rw [refreshedEq]; dsimp only [c2]; rw [sameEarly]; exact length', ?_, ?_⟩
    · intro p held
      rw [refreshedEq] at held; dsimp only [c2] at held; rw [sameEarly] at held
      rw [addedRead p, sumVal] at held
      exact held.imp_right (fun stored =>
        ⟨stored.1, Nat.lt_of_lt_of_le stored.2 (Nat.add_le_add_left count.window _),
          fun kept => Nat.lt_of_lt_of_le stored.2 (count.fin kept)⟩)
    · intro p held
      rw [refreshedEq] at held ⊢; dsimp only [c2] at held ⊢; rw [sameEarly] at held
      rw [addedRead p, noneHeld] at held
      rcases held with old | ⟨atLeast, below⟩
      · exact False.elim (inBoard_nil p old)
      · have notOld : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) p := by
          rw [noneHeld]; exact inBoard_nil p
        rw [ite_eq_right_of_eq_false _ _ (eq_false notOld)]
        have inText : p - position.val < s.length := by rw [sliceLen]; omega
        have slot : c.recv_buffer.len.val + (p - c.recv.next.val) =
            c1.recv_buffer.len.val + (UScalar.cast .Usize offset).val + (p - position.val) := by
          rw [sameRing, count.offset_usize, count.offset_val]; omega
        rw [slot, writtenAt (p - position.val) inText, sliceRead (p - position.val) (by omega)]

end TcpLayerTopDataRunsMem
