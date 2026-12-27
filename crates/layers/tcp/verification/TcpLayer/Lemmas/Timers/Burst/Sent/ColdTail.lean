import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Conn.Constants

/-! # TcpLayerTopTimersBurstSent: textColdTail: the cold transmit state of a text send -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstSent

/-! ### The sender cursor through the steps of `output.Conn.sent` -/

theorem cold_tx_ne_iff (m : U8) :
    ((m &&& conn.COLD_TX) != 0#u8) = true ↔ (m.val &&& conn.COLD_TX.val) ≠ 0 := by
  rw [bne_iff_ne]
  constructor
  · intro hne hv
    exact hne (UScalar.eq_of_val_eq (by rw [UScalar.val_and]; exact hv))
  · intro hne he
    exact hne (by rw [← UScalar.val_and, he]; rfl)

abbrev textColdTail (mask : U8) : Prop :=
  ((mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) != 0#u8) = true ∧
    ¬ (mask &&& conn.COLD_IW ≠ 0#u8 ∧ mask &&& conn.COLD_TX = 0#u8)

theorem textColdTail_of_tx (mask : U8)
    (tx : (mask.val &&& conn.COLD_TX.val) ≠ 0) : textColdTail mask := by
  have txBit := bne_iff_ne.mp ((cold_tx_ne_iff mask).mpr tx)
  refine ⟨bne_iff_ne.mpr fun zero => txBit ?_, fun quiet => txBit quiet.2⟩
  have project : (mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) &&&
      conn.COLD_TX = mask &&& conn.COLD_TX := by
    apply UScalar.eq_of_val_eq
    simp only [UScalar.val_and, UScalar.val_or, Nat.and_assoc]
    have bits : ((conn.COLD_TX.val ||| conn.COLD_IW.val) ||| conn.COLD_LIMITED.val) &&&
        conn.COLD_TX.val = conn.COLD_TX.val := by
      rewrite [conn.COLD_TX_eq, conn.COLD_IW_eq, conn.COLD_LIMITED_eq]
      decide
    rw [bits]
  rw [← project, zero]
  apply UScalar.eq_of_val_eq
  simp only [UScalar.val_and, show (0#u8 : U8).val = 0 from rfl, Nat.zero_and]

end TcpLayerTopTimersBurstSent
