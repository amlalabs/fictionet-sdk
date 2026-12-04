import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdTimerEnd
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersTickRow

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersEmitSent

/-! # Phase 4 `output.Conn.sent` sub-helper specifications (`TcpLayerTopTimersEmitSent`)

Exact totality and field-level specifications for all seven 2H-invariant
sub-helpers called inside `output.Conn.sent`:
* `output.Conn.resent`
* `alive.Conn.idle_sent`
* `output.Conn.after_fin_sent`
* `output.Conn.sent_karn`
* `output.Conn.sent_zwp` and `output.Conn.sent_cold`
* `arrive.Conn.offered`
-/

private theorem bind_eq_of_ok {α β : Type _} {m : Result α} {f : α → Result β}
    (v : α) (hm : m = ok v) : (do let x ← m; f x) = f v := by
  rw [hm, bind_ok]

/-- A native idle restart reports whether it lowered cwnd, with the
same slow-start threshold and maximum segment size. -/
theorem restart_after_idle_frame {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row next : conn.Conn B E) (now : U64) (reduced : Bool)
    (mssBound : row.incarnation.congestion.mss.val ≤ 65535)
    (run : output.Conn.restart_after_idle bR bM eR eM row now = ok (reduced, next)) :
    ∃ congestionState cc,
      next = { row with incarnation.congestion := congestionState, incarnation.cc := cc } ∧
      reduced = decide (congestionState.cwnd < row.incarnation.congestion.cwnd) ∧
      congestionState.ssthresh = row.incarnation.congestion.ssthresh ∧
      congestionState.mss = row.incarnation.congestion.mss := by
  unfold output.Conn.restart_after_idle at run
  obtain ⟨idle, _, run⟩ := bind_ok_inv run
  obtain ⟨rto, _, run⟩ := bind_ok_inv run
  obtain ⟨⟨window, cc⟩, update, run⟩ := bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj run)
  refine ⟨window, cc, rfl, rfl, ?_⟩
  cases algorithm : row.settings.algorithm with
  | Reno =>
    obtain ⟨_, read, _, threshold, mss, _⟩ :=
      idle_restart_spec row.incarnation.congestion idle rto mssBound
    rw [algorithm, read, bind_ok] at update
    rw [← (Prod.mk.inj (ok_inj update)).1]
    exact ⟨threshold, mss⟩
  | Cubic =>
    obtain ⟨_, _, read, _, threshold, mss, _⟩ :=
      cubic_idle_restart_spec row.incarnation.congestion row.incarnation.cc.cubic idle rto mssBound
    rw [algorithm, read, bind_ok, uncurry_apply_pair] at update
    rw [← (Prod.mk.inj (ok_inj update)).1]
    exact ⟨threshold, mss⟩

/-- The initial-only cold callback counts exactly one newly extended text
segment, with the separate Limited Transmit update. The counter saturates natively. -/
theorem sent_cold_initial_count {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64)
    (initial : row.incarnation.cold_mask &&& conn.COLD_IW ≠ 0#u8)
    (quiet : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8)
    (run : output.Conn.sent_cold bR bM eR eM row plan prevMax endSeq now = ok row') :
    row' = { row with incarnation.send_cold :=
      { scLimited row plan prevMax with iw_sent := (scIW row plan prevMax endSeq).iw_sent } } ∧
    row'.incarnation.send_cold.iw_sent.val =
      if 0 < plan.text.val ∧ prevMax.val < endSeq.val
      then min (row.incarnation.send_cold.iw_sent.val + 1) U64.max
      else row.incarnation.send_cold.iw_sent.val := by
  rw [sent_cold_eq] at run
  rw [ite_eq_left (bne_iff_ne.mpr initial), ite_eq_left quiet] at run
  obtain rfl := ok_inj run
  refine ⟨rfl, ?_⟩
  unfold scIW
  simp only [Bool.and_eq_true, decide_eq_true_eq, uscalar_gt_iff]
  split
  · rw [ite_eq_left (by assumption), core.num.U64.saturating_add_val_eq, Nat.min_comm]
    simp [U64.max]
  · rw [ite_eq_right (by assumption)]

#print axioms sent_cold_initial_count

#print axioms restart_after_idle_frame
end TcpLayerTopTimersEmitSent
