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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Effect.Conn.Constants

/-! # Phase 4 (`TcpLayerTopTimersTickCalmMask`): `refresh_cold_mask` makes the mask sound

`refresh_cold_mask_sound`: the row `Conn::refresh_cold_mask` returns satisfies
`ColdMaskSound` (its `COLD_TX` bit is set whenever `coldTx` holds and its `COLD_RX`
bit whenever `coldRx` holds), and it differs from its input only in `cold_mask`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

namespace TcpLayerTopTimersTickCalmMask

private theorem bit0_set (a b : Nat) : (((1 ||| a) ||| b) &&& 1) ≠ 0 := by
  intro h
  have h0 := congrArg (fun x => Nat.testBit x 0) h
  have h1 : Nat.testBit 1 0 = true := by decide
  simp only [Nat.testBit_and, Nat.testBit_or, h1, Bool.true_or, Bool.true_and,
    Nat.zero_testBit] at h0
  exact Bool.noConfusion h0

private theorem bit1_set (a b : Nat) : (((a ||| 2) ||| b) &&& 2) ≠ 0 := by
  intro h
  have h0 := congrArg (fun x => Nat.testBit x 1) h
  have h1 : Nat.testBit 2 1 = true := by decide
  simp only [Nat.testBit_and, Nat.testBit_or, h1, Bool.or_true, Bool.true_or, Bool.and_true,
    Nat.zero_testBit] at h0
  exact Bool.noConfusion h0

/-- The row `refresh_cold_mask` returns is its input with a new `cold_mask`, and that
mask is sound. -/
theorem refresh_cold_mask_sound {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask bR bM eR eM c = ok c') :
    c' = { c with incarnation.cold_mask := c'.cold_mask } ∧ ColdMaskSound c' := by
  obtain ⟨rx, shift, run, _, _⟩ :=
    TcpLayerTopTimersTickRow.refresh_cold_mask_eval bR bM eR eM c
  rw [run] at h
  obtain rfl := ok_inj h
  refine ⟨rfl, ?_, ?_⟩
  · intro tx
    change coldTx c = true at tx
    have one : (UScalar.cast_fromBool .U8 true).val = 1 := by decide
    have txBit : conn.COLD_TX.val = 1 := conn.COLD_TX_val
    simp only [conn.Conn.cold_mask, tx, UScalar.val_or, UScalar.val_and]
    rw [one, txBit]
    exact bit0_set _ _
  · intro rxTrue
    change coldRx c = true at rxTrue
    rw [rxTrue] at shift
    have rxTwo : rx.val = 2 := by
      obtain ⟨out, runShift, outVal, _⟩ := ok_of_spec
        (UScalar.ShiftLeft_IScalar_spec (UScalar.cast_fromBool .U8 true) 1#i32
          (UScalar.size .U8) (by decide) (by decide) rfl)
      rw [ok_inj (shift.symm.trans runShift)]
      have shifted : out.val = ((UScalar.cast_fromBool .U8 true).val <<< 1) % 2 ^ 8 := by
        simpa [U8.size, UScalar.size, U8.numBits, UScalarTy.numBits] using outVal
      have one : (UScalar.cast_fromBool .U8 true).val = 1 := by decide
      rw [shifted, one]
      decide
    have rxBit : conn.COLD_RX.val = 2 := conn.COLD_RX_val
    simp only [conn.Conn.cold_mask, UScalar.val_or, UScalar.val_and, rxTwo, rxBit]
    exact bit1_set _ _


#print axioms refresh_cold_mask_sound

end TcpLayerTopTimersTickCalmMask
