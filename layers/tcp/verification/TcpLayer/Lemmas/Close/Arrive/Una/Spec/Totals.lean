import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld

/-! # Phase 3 (close): total 2H Aeneas `*_spec` lemmas for `advance_una_inner`, `duplicate`, and `arrive_ack_with`

Total, named-projection Aeneas `*_spec` lemmas for the synchronized non-`TimeWait`
ACK-processing pipeline:
1. `ring_consume_spec` (totality, `RingWf`, and `ringByteAt` shift)
2. `runs_prune_below_total`, `runs_lost_edge_total`, `runs_pipe_total`, `runs_first_hole_total`
3. `sack_recovery_total_spec`, `recovery_acked_total_spec`, `recovery_ack_total_spec`
4. `advance_una_cubic_total_spec`, `advance_una_cold_total_spec`, `advance_una_inner_total_spec`
5. `duplicate_total_spec`
6. `arrive_ack_with_sync_total_spec` (full `arrive.Conn.arrive_ack_with` on
   `Established`, `FinWait1`, `FinWait2`, `CloseWait`, `Closing`, `LastAck`)
-/

/-! The parts, each its own module:

- `TcpLayerTopCloseArriveUnaSpecTotals`: machine-integer, slice and set_retransmit totality helpers
- `TcpLayerTopCloseArriveUnaSpecRing`: ring.Ring.consume totality, RingWf and the ringByteAt shift
- `TcpLayerTopCloseArriveUnaSpecScoreboard`: SACK scoreboard total specs (prune_below, lost_edge, pipe, first_hole, begin_data)
- `TcpLayerTopCloseArriveUnaSpecRecovery`: SACK recovery, recovery_acked and recovery_ack total specs
- `TcpLayerTopCloseArriveUnaSpecCold`: advance_una_cubic, advance_una_cold and the Karn sample
- `TcpLayerTopCloseArriveUnaSpecColdMask`: ColdMaskSound and coldRx from the row fields
- `TcpLayerTopCloseArriveUnaSpecInner`: advance_una_inner: total spec with timers and its timer, Karn and SYN corollaries
- `TcpLayerTopCloseArriveUnaSpecDupCaps`: duplicate's parts: successive-loss cap, entering SACK recovery, limited transmit
- `TcpLayerTopCloseArriveUnaSpecDuplicate`: duplicate_total_spec
-/

/-! # TcpLayerTopCloseArriveUnaSpec: machine-integer, slice and set_retransmit totality helpers -/

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open TcpProtoSpec

open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec

open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec


open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveUnaSpec

section Helpers

theorem u64_max_eq : UScalar.max UScalarTy.U64 = 2 ^ 64 - 1 := by
  rw [UScalar.max_def]; simp [UScalarTy.numBits]

theorem usize_max_ge_slice_len {α : Type} (s : Slice α) :
    s.length ≤ UScalar.max UScalarTy.Usize := by
  have hb := s.len.hBounds
  rw [UScalar.max_def]
  simp only [Slice.len_val, Slice.length] at hb ⊢
  omega

theorem slice_index_total {α : Type} (s : Slice α) (i : Usize) (hi : i.val < s.length) :
    ∃ x, Slice.index_usize s i = ok x ∧ x = s.val[i.val] := by
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec s i hi)
  exact ⟨x, hx, hxv⟩

private theorem slice_update_total {α : Type} (s : Slice α) (i : Usize) (v : α) (hi : i.val < s.length) :
    ∃ s', Slice.update s i v = ok s' ∧ s'.length = s.length := by
  obtain ⟨s', hs', heq⟩ := ok_of_spec (Slice.update_spec s i v hi)
  exact ⟨s', hs', by rw [heq]; simp [Slice.length]⟩

theorem slice_index_mut_total {α : Type} (s : Slice α) (i : Usize) (hi : i.val < s.length) :
    ∃ x back, Slice.index_mut_usize s i = ok (x, back) ∧ ∀ v, (back v).length = s.length := by
  obtain ⟨x, hx, _⟩ := ok_of_spec (Slice.index_usize_spec s i hi)
  refine ⟨x, Slice.set s i, ?_, fun _ => by simp [Slice.length]⟩
  unfold Slice.index_mut_usize
  simp only [hx, bind_tc_ok]

theorem seq_min64_total (a b : U64) : ∃ v, seq.min64 a b = ok v ∧ v.val = min a.val b.val :=
  seq_min64_spec a b

theorem seq_max64_total (a b : U64) : ∃ v, seq.max64 a b = ok v ∧ v.val = max a.val b.val :=
  seq_max64_spec a b

theorem rto_ms_total {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ rto : U64, conn.Conn.rto_ms iR iM eR eM c = ok rto :=
  conn_rto_ms_spec iR iM eR eM c

theorem set_retransmit_total {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (at_ : U64) :
    ∃ tm : conn.Timers, conn.Conn.set_retransmit iR iM eR eM c at_ = ok { c with incarnation.timers := tm } ∧
      tm.retransmit = at_ ∧ tm.ack = c.incarnation.timers.ack ∧ tm.time_wait = c.incarnation.timers.time_wait ∧
      tm.persist = c.incarnation.timers.persist ∧ tm.idle = c.incarnation.timers.idle ∧
      tm.wake.val = min at_.val
        (min c.incarnation.timers.ack.val (min c.incarnation.timers.time_wait.val (min c.incarnation.timers.persist.val c.incarnation.timers.idle.val))) := by
  unfold conn.Conn.set_retransmit
  obtain ⟨w, hw, hwv⟩ := TcpLayerTopCloseArriveAckSpec.timers_settle_spec { c.incarnation.timers with retransmit := at_ }
  refine ⟨{ c.incarnation.timers with retransmit := at_, wake := w }, by simp only [hw, bind_ok],
    rfl, rfl, rfl, rfl, rfl, hwv⟩

theorem remove_loop_total (len count : Usize) (hcount : 0 < count.val) :
    ∀ fuel (rows : Slice assemble.Run) (k : Usize),
      len.val - (k.val + count.val) ≤ fuel → len.val ≤ rows.length →
      k.val + count.val ≤ len.val →
      ∃ rows', assemble.remove_loop rows len count k = ok rows' ∧ rows'.length = rows.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro rows k hfuel hlen hk
    rw [assemble.remove_loop]
    have hmax := usize_max_ge_slice_len rows
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := k) (y := count) (by omega))
    have hnot : ¬ (i < len) := by intro h; have : i.val < len.val := h; omega
    exact ⟨rows, by simp only [hi, bind_ok, hnot, ↓reduceIte], rfl⟩
  | succ fuel' ih =>
    intro rows k hfuel hlen hk
    rw [assemble.remove_loop]
    have hmax := usize_max_ge_slice_len rows
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := k) (y := count) (by omega))
    by_cases hlt : i < len
    · have hltv : i.val < len.val := hlt
      obtain ⟨r, hr, _⟩ := slice_index_total rows i (by omega)
      obtain ⟨s, hs, hslen⟩ := slice_update_total rows k r (by omega)
      have h1 : (1#usize).val = 1 := rfl
      obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (UScalar.add_spec (x := k) (y := 1#usize) (by omega))
      obtain ⟨rows', hrec, hrlen⟩ := ih s k1 (by omega) (by omega) (by omega)
      exact ⟨rows', by simp only [hi, bind_ok, hlt, ↓reduceIte, hr, hs, hk1, hrec], hrlen.trans hslen⟩
    · exact ⟨rows, by simp only [hi, bind_ok, hlt, ↓reduceIte], rfl⟩

end Helpers

end TcpLayerTopCloseArriveUnaSpec
