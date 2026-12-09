import RttProofs
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceHoldSource
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Effect.Arrive.UpdateWindow
import TcpLayer.Effect.Conn.RtoMs

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveAckSpec

section AeneasSpecs

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem update_window_spec (c : conn.Conn B E) (position ack : U64) (field : U16)
    (hsh : c.incarnation.agreed.send_shift.val ≤ 14) :
    ∃ (window : U64) (c' : conn.Conn B E),
      arrive.Conn.update_window iR iM eR eM c position ack field = ok c' ∧
      window.val = field.val * 2 ^ c.incarnation.agreed.send_shift.val ∧
      (let p32 := UInt32.ofNat position.val
       let wl1_32 := UInt32.ofNat c.incarnation.send.wl1.val
       let isNewer : Bool :=
         TcpProtoSpec.lt32 wl1_32 p32 ||
         (decide (wl1_32 = p32) &&
           TcpProtoSpec.le32 (UInt32.ofNat c.incarnation.send.wl2.val) (UInt32.ofNat ack.val))
       c' = if isNewer then { c with
              incarnation.send := { c.incarnation.send with window := window, wl1 := position, wl2 := ack },
              owes := if window > c.incarnation.send.window then
                  (if c.flight.retry_end != 0#u64 then true else c.owes)
                else c.owes }
            else c) := by
  have hw_lt : field.val < 65536 := by
    have hb := field.hBounds; simp [UScalarTy.numBits] at hb; omega
  have hcast : (UScalar.cast .U64 field).val = field.val := by
    rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
  obtain ⟨wnd, hwnd, hwndv, -⟩ := ok_of_spec
    (UScalar.ShiftLeft_spec (x := UScalar.cast .U64 field)
      (y := c.incarnation.agreed.send_shift) (UScalar.size .U64) (by simp [UScalarTy.numBits]; omega) rfl)
  have hwnd_val : wnd.val = field.val * 2 ^ c.incarnation.agreed.send_shift.val := by
    rw [hwndv, hcast, Nat.shiftLeft_eq]
    have hpow : 2 ^ c.incarnation.agreed.send_shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hsh
    have hprod : field.val * 2 ^ c.incarnation.agreed.send_shift.val < 2 ^ 64 := by
      have : field.val * 2 ^ c.incarnation.agreed.send_shift.val ≤ 65535 * 2 ^ 14 :=
        Nat.mul_le_mul (by omega) hpow
      omega
    exact Nat.mod_eq_of_lt (by simpa [UScalar.size_def, UScalarTy.numBits] using hprod)
  obtain ⟨c', hc', hspec⟩ := update_window_scaled_spec iR iM eR eM c position ack wnd
  exact ⟨wnd, c', (TcpEffect.update_window_effect iR iM eR eM c position ack field c').mpr (.update hwnd hc'),
    hwnd_val, hspec⟩

theorem handle_ece_total_spec (c : conn.Conn B E) (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic) :
    ∃ (cm : U8) (tm : conn.Timers) (cg : congestion.Congestion)
      (ecn' : conn.EcnState) (cb : congestion.Cubic),
      let c' : conn.Conn B E :=
        { c with
          incarnation.cold_mask := cm, incarnation.timers := tm, incarnation.congestion := cg,
          incarnation.ecn := ecn', incarnation.cc := { c.incarnation.cc with cubic := cb } }
      arrive.Conn.handle_ece iR iM eR eM c = ok c' ∧
      CongestionWf cg cb ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (ColdMaskSound c → ColdMaskSound c') ∧
      tm.ack = c.incarnation.timers.ack ∧ tm.time_wait = c.incarnation.timers.time_wait ∧
      tm.persist = c.incarnation.timers.persist ∧ tm.idle = c.incarnation.timers.idle ∧
      (tm.retransmit = c.incarnation.timers.retransmit ∨
       tm.retransmit = core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)) ∧
      (tm.wake.val = min tm.retransmit.val
        (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨
       tm = c.incarnation.timers) ∧
      ecn'.enabled = c.incarnation.ecn.enabled ∧ ecn'.ece_owed = c.incarnation.ecn.ece_owed ∧
      (c.incarnation.timers.retransmit ≠ seq.FAR →
        c.incarnation.timers.retransmit.val ≤ tm.retransmit.val) := by
  obtain ⟨cm, tm, cg, ecn', cb, hrun, hwf', hdef, hmask, hack, htw, hpersist,
    hidle, hrt, hwake, he1, he2, hdeadline, _⟩ := handle_ece_total_frame_spec iR iM eR eM c hwf
  exact ⟨cm, tm, cg, ecn', cb, hrun, hwf', hdef, hmask, hack, htw, hpersist,
    hidle, hrt, hwake, he1, he2, fun finite => hdeadline (Or.inl finite)⟩

end AeneasSpecs

#print axioms TcpLayerTopCloseArriveAckSpec.update_window_spec
#print axioms TcpLayerTopCloseArriveAckSpec.handle_ece_total_spec

end TcpLayerTopCloseArriveAckSpec
