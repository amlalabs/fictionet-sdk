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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveSyncSpec

section AeneasSpecs

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Total spec for `arrive.Conn.arrive_text` when `takes_text = false` (`CloseWait`,
`Closing`, `LastAck`, `TimeWait`) and `c.incarnation.recv.fin = true`. -/
theorem arrive_text_no_data_spec (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.incarnation.state = conn.State.CloseWait ∨ c.incarnation.state = conn.State.Closing ∨
              c.incarnation.state = conn.State.LastAck ∨ c.incarnation.state = conn.State.TimeWait)
    (hrfin : c.incarnation.recv.fin = true)
    (hrx_lim : c.incarnation.recv.next.val < seq.LIMIT.val) :
    ∃ c', arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c' ∧
      (((seg.flags &&& arrive.FIN) != 0#u8) = false → c' = c) ∧
      (((seg.flags &&& arrive.FIN) != 0#u8) = true →
        (c.incarnation.state = conn.State.TimeWait →
          ∃ tm : conn.Timers,
            c' = { c with
              incarnation.state := conn.State.TimeWait, changed := true, incarnation.ack_owed := true, incarnation.timers := tm,
              incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
              incarnation.tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
            tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
            tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
            tm.wake = tm.time_wait) ∧
        (c.incarnation.state ≠ conn.State.TimeWait → c' = { c with incarnation.ack_owed := true })) := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  obtain ⟨pos, hpos, hpos_v⟩ := ok_of_spec (lift_seq_spec c.incarnation.recv.next seg.seq (by omega))
  have hpos_le : pos.val ≤ c.incarnation.recv.next.val + 2147483648 := by
    rw [hpos_v]; unfold TcpLayerAcceptable.lifted
    have hdist_lt : TcpLayerAcceptable.dist c.incarnation.recv.next.val seg.seq.val < 4294967296 := by
      unfold TcpLayerAcceptable.dist; exact Nat.mod_lt _ (by decide)
    split <;> omega
  have hfrom_le : (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8)).val ≤ 1 := by
    cases ((seg.flags &&& arrive.SYN) != 0#u8) <;> decide
  have hmax64 : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  obtain ⟨tp, htp, _⟩ := ok_of_spec
    (UScalar.add_spec (x := pos)
      (y := core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8)) (by omega))
  have hnot_lim : ¬ (c.incarnation.recv.next >= seq.LIMIT) := by
    intro h; have : c.incarnation.recv.next.val ≥ seq.LIMIT.val := h; omega
  have heta : { c with incarnation.state := c.incarnation.state } = c := rfl
  have hcase : ∀ (b_fin : Bool), ((seg.flags &&& arrive.FIN) != 0#u8) = b_fin →
      arrive.Conn.arrive_text iR iM eR eM c seg bytes =
        if b_fin then
          (do let self1 ← arrive.Conn.arrive_fin iR iM eR eM c
              if self1.recv.next >= seq.LIMIT then arrive.Conn.reset iR iM eR eM self1 else ok self1)
        else ok c := by
    intro b_fin hfin
    unfold arrive.Conn.arrive_text
    rcases hstate with hst | hst | hst | hst <;> (
      rw [hst]
      simp only [bind_ok, uncurry_apply_pair, lift, hpos, TcpLayerHas.has_eq, htp, hfin,
        Bool.and_false, Bool.false_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
      have statePreserved (st : conn.State) (eq : c.incarnation.state = st) :
          ({ c with incarnation.state := st } : conn.Conn B E) = c := by
        exact congrArg (fun st => { c with incarnation.state := st }) eq.symm
      cases b_fin
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hnot_lim, statePreserved _ hst]
      · simp only [↓reduceIte, hrfin, Bool.true_or, statePreserved _ hst])
  cases hfin : ((seg.flags &&& arrive.FIN) != 0#u8)
  · refine ⟨c, by rw [hcase false hfin]; rfl, fun _ => rfl, fun h => by cases h⟩
  · obtain ⟨c', haf, hrf_t, _⟩ := arrive_fin_spec iR iM eR eM c hrx_lim
    have hspec_rf := hrf_t hrfin
    have hnot_lim' : ¬ (c'.incarnation.recv.next >= seq.LIMIT) := by
      by_cases htw : c.incarnation.state = conn.State.TimeWait
      · obtain ⟨tm, hc', _⟩ := hspec_rf.1 htw; rw [hc']; exact hnot_lim
      · rw [hspec_rf.2 htw]; exact hnot_lim
    refine ⟨c', ?_, (fun h => by cases h), fun _ => hspec_rf⟩
    rw [hcase true hfin]
    simp only [↓reduceIte, haf, bind_ok, hnot_lim']

/-- Total spec for `arrive.Conn.arrive_ack_with` in `TimeWait`. An in-range
ACK raises MAX.SND.WND and notes the window field; when SND.UNA = ISS and the
ACK advances SND.UNA it also takes the window from the segment (RFC 9293
section 3.10.7.4). -/
theorem arrive_ack_with_tw_spec (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (hstate : c.incarnation.state = conn.State.TimeWait)
    (huna_lim : c.incarnation.send.una.val < seq.LIMIT.val) (hrx_lim : c.incarnation.recv.next.val < seq.LIMIT.val)
    (hsh : c.incarnation.agreed.send_shift.val ≤ 14) :
    ∃ ack : U64, seq.lift_seq c.incarnation.send.una seg.ack = ok ack ∧
      ∃ step c', arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c') ∧
        let bad := ack.val < c.incarnation.send.una.val - c.incarnation.send.max_window.val ∨ ack.val > c.incarnation.send.max.val
        (bad → step = arrive.Step.Drop ∧ c' = { c with incarnation.ack_owed := true }) ∧
        (¬ bad → step = arrive.Step.Go ∧
          ∃ maxw' : U64,
            maxw'.val = max (seg.window.val * 2 ^ c.incarnation.agreed.send_shift.val) c.incarnation.send.max_window.val ∧
            (¬ (c.incarnation.send.una = c.incarnation.send.iss ∧ c.incarnation.send.una.val < ack.val) →
              c' = { c with
                incarnation.has_rx_ack_window := true,
                incarnation.last_rx_ack_window := seg.window,
                incarnation.send := { c.incarnation.send with max_window := maxw' }, recovery_exit := none }) ∧
            (c.incarnation.send.una = c.incarnation.send.iss ∧ c.incarnation.send.una.val < ack.val →
              ∃ (wnd pos : U64) (cm : U8),
                seq.lift_seq c.incarnation.recv.next seg.seq = ok pos ∧
                wnd.val = seg.window.val * 2 ^ c.incarnation.agreed.send_shift.val ∧
                c' = { c with
                  incarnation.has_rx_ack_window := true,
                  incarnation.last_rx_ack_window := seg.window,
                  incarnation.cold_mask := cm, incarnation.send := { c.incarnation.send with window := wnd, wl1 := pos, wl2 := ack, max_window := maxw' }, recovery_exit := none })) := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  obtain ⟨ack, hack, _⟩ := ok_of_spec (lift_seq_spec c.incarnation.send.una seg.ack (by omega))
  obtain ⟨low, hlow, hlowv⟩ := seq_sub0_spec c.incarnation.send.una c.incarnation.send.max_window
  by_cases hbad : (ack < low) || (ack > c.incarnation.send.max)
  · have hbadp : ack.val < c.incarnation.send.una.val - c.incarnation.send.max_window.val ∨ ack.val > c.incarnation.send.max.val := by
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hbad
      rcases hbad with h1 | h2
      · left; have : ack.val < low.val := h1; omega
      · right; exact h2
    refine ⟨ack, hack, arrive.Step.Drop, { c with incarnation.ack_owed := true }, ?_,
      fun _ => ⟨rfl, rfl⟩, fun hnot => absurd hbadp hnot⟩
    unfold arrive.Conn.arrive_ack_with
    rw [hack, bind_ok, hlow, bind_ok]
    simp only [hbad, ↓reduceIte]
  · have hgoodp : ¬ (ack.val < c.incarnation.send.una.val - c.incarnation.send.max_window.val ∨ ack.val > c.incarnation.send.max.val) := by
      intro h; apply hbad
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      rcases h with h1 | h2
      · left; change ack.val < low.val; omega
      · right; exact h2
    have hin : ((ack < low) || (ack > c.incarnation.send.max)) = false := Bool.eq_false_iff.mpr hbad
    have hns : c.incarnation.state ≠ conn.State.SynReceived := by rw [hstate]; intro h; cases h
    obtain ⟨offered, hoff, hoff_val⟩ :=
      TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec seg.window c.incarnation.agreed.send_shift hsh
    obtain ⟨hnt_run, ht_run⟩ :=
      TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec iR iM eR eM c seg sack sack_len
        ack low hack hlow hin hns
    by_cases ht : c.incarnation.send.una = c.incarnation.send.iss ∧ c.incarnation.send.una.val < ack.val
    · obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.incarnation.recv.next seg.seq (by omega))
      obtain ⟨cm, -, -, -, hrun⟩ := ht_run ht offered pos hpos hoff
      set mw : U64 := if offered > c.incarnation.send.max_window then offered else c.incarnation.send.max_window with hmw
      have hmwv : mw.val = max c.incarnation.send.max_window.val offered.val :=
        TcpLayerTopCloseArriveAckOfSynSpec.max_if_val offered c.incarnation.send.max_window
      have hacc := accept_ack_tw_spec iR iM eR eM
        { c with incarnation.cold_mask := cm, incarnation.send := { c.incarnation.send with window := offered, wl1 := pos, wl2 := ack, max_window := mw } }
        seg sack sack_len ack offered hstate hoff
      refine ⟨ack, hack, arrive.Step.Go, _, hrun.trans hacc, fun h => absurd h hgoodp,
        fun _ => ⟨rfl, if offered > mw then offered else mw, ?_, fun hn => absurd ht hn,
          fun _ => ⟨offered, pos, cm, hpos, hoff_val, rfl⟩⟩⟩
      by_cases hgt : offered > mw
      · simp only [hgt, ↓reduceIte]; have : mw.val < offered.val := hgt; omega
      · simp only [hgt, ↓reduceIte]; have : ¬ (mw.val < offered.val) := hgt; omega
    · have hacc := accept_ack_tw_spec iR iM eR eM c seg sack sack_len ack offered hstate hoff
      refine ⟨ack, hack, arrive.Step.Go, _, (hnt_run ht).trans hacc, fun h => absurd h hgoodp,
        fun _ => ⟨rfl, if offered > c.incarnation.send.max_window then offered else c.incarnation.send.max_window, ?_,
          fun _ => rfl, fun h => absurd h ht⟩⟩
      by_cases hgt : offered > c.incarnation.send.max_window
      · simp only [hgt, ↓reduceIte]; have : c.incarnation.send.max_window.val < offered.val := hgt; omega
      · simp only [hgt, ↓reduceIte]; have : ¬ (c.incarnation.send.max_window.val < offered.val) := hgt; omega

end AeneasSpecs

#print axioms TcpLayerTopCloseArriveSyncSpec.arrive_text_no_data_spec
#print axioms TcpLayerTopCloseArriveSyncSpec.arrive_ack_with_tw_spec
end TcpLayerTopCloseArriveSyncSpec
