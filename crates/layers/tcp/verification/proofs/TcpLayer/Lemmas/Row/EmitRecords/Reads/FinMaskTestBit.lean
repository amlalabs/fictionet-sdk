import RfcFormTcpRowPlaces
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Effect.Arrive.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowEmitRecords

section Emit

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : RowPlaces} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- The SYN/FIN-mask FIN bit of a plan's flags is bit 0. -/
theorem finMask_testBit (f : U8) :
    (((f &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = f.val.testBit 0 := by
  have h1 : ((f &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN).val =
      if f.val.testBit 0 then 1 else 0 := by
    rw [UScalar.val_and, UScalar.val_and, UScalar.val_or]
    have hs : (arrive.SYN : U8).val = 2 := arrive.SYN_val
    have hf : (arrive.FIN : U8).val = 1 := arrive.FIN_val
    rw [hs, hf]
    have : f.val &&& 3 &&& 1 = f.val &&& 1 := by
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and]
      have h1b : (1 : Nat).testBit k = decide (k = 0) := by
        cases k with
        | zero => rfl
        | succ k =>
          have hlt : 1 < 2 ^ (k + 1) := by
            have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k + 1 by omega)
            omega
          rw [Nat.testBit_lt_two_pow hlt]; simp
      have h30 : (3 : Nat).testBit 0 = true := rfl
      rw [h1b]; cases h : decide (k = 0) with
      | false => simp [h]
      | true => have hk : k = 0 := of_decide_eq_true h; subst hk; simp [h30]
    rw [show (2 : Nat) ||| 1 = 3 from rfl, this]
    have h1p : (1 : Nat) = 2 ^ 0 := rfl
    rw [h1p, Nat.and_two_pow]; cases f.val.testBit 0 <;> simp
  cases hb : f.val.testBit 0 with
  | true => rw [hb] at h1; simp only [↓reduceIte] at h1; apply bne_iff_ne.mpr; intro hc; rw [hc] at h1; cases h1
  | false => rw [hb] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1; apply bne_eq_false_iff_eq.mpr; exact UScalar.eq_of_val_eq h1

end Emit
end TcpLayerTopRowEmitRecords
