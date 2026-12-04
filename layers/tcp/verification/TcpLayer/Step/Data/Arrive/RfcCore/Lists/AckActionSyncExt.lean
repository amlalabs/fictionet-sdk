import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveRfcCore

open TcpLayerAcceptable (lifted dist)

open TcpLayerArrive (ofNat32 ok_inj le32_nat lt32_nat)

/-! ## Extended ACK check up to `1073741826` (`RowsInv.slot_wf`) -/

theorem ack_mitigation_ext (U N M w : Nat) (hU : 4294967296 ≤ U) (hN : U ≤ N)
    (hN2 : N ≤ U + 1073741826) (hM : M < 1073741824) (hsum : (N - U) + M < 2147483648)
    (hw : w < 4294967296) :
    (U - M ≤ lifted U w ∧ lifted U w ≤ N) ↔
      (le32 (UInt32.ofNat U - UInt32.ofNat M) (UInt32.ofNat w) = true ∧
        le32 (UInt32.ofNat w) (UInt32.ofNat N) = true) := by
  rw [le32_nat, le32_nat, UInt32.toNat_sub]
  simp only [ofNat32, decide_eq_true_eq, Nat.reducePow]
  have hMv : M % 4294967296 = M := Nat.mod_eq_of_lt (by omega)
  have hwv : w % 4294967296 = w := Nat.mod_eq_of_lt hw
  rw [hMv, hwv]
  unfold lifted TcpLayerAcceptable.dist
  split <;> omega

theorem ack_acceptable_ext (U N w : Nat) (hU : 4294967296 ≤ U) (hN : U ≤ N)
    (hN2 : N ≤ U + 1073741826) (hw : w < 4294967296) :
    (U < lifted U w ∧ lifted U w ≤ N) ↔
      (lt32 (UInt32.ofNat U) (UInt32.ofNat w) = true ∧
        le32 (UInt32.ofNat w) (UInt32.ofNat N) = true) := by
  rw [lt32_nat, le32_nat]
  simp only [ofNat32, decide_eq_true_eq]
  have hwv : w % 4294967296 = w := Nat.mod_eq_of_lt hw
  rw [hwv]
  unfold lifted TcpLayerAcceptable.dist
  split <;> omega

theorem ackAction_sync_ext (U N M w : Nat) (hU : 4294967296 ≤ U) (hN : U ≤ N)
    (hN2 : N ≤ U + 1073741826) (hM : M < 1073741824) (hsum : (N - U) + M < 2147483648)
    (hw : w < 4294967296) :
    ackAction true false (UInt32.ofNat U) (UInt32.ofNat N) M (UInt32.ofNat w) =
      if U - M ≤ lifted U w ∧ lifted U w ≤ N then .process else .replyAck := by
  have e := ack_mitigation_ext U N M w hU hN hN2 hM hsum hw
  unfold ackAction
  by_cases hr : U - M ≤ lifted U w ∧ lifted U w ≤ N
  · have hr' := e.mp hr
    simp only [hr, hr', and_self, not_true_eq_false, and_false, ↓reduceIte, Bool.false_eq_true]
    have : lt32 (UInt32.ofNat N) (UInt32.ofNat w) = false := by
      have h2 := hr'.2
      rw [le32_nat] at h2
      rw [lt32_nat]
      simp only [ofNat32, decide_eq_true_eq] at h2
      simp only [ofNat32, decide_eq_false_iff_not, not_and, not_lt]
      have hwv : w % 4294967296 = w := Nat.mod_eq_of_lt hw
      rw [hwv] at h2 ⊢
      intro h0; omega
    simp [this]
  · have hr' : ¬ (le32 (UInt32.ofNat U - UInt32.ofNat M) (UInt32.ofNat w) = true ∧
        le32 (UInt32.ofNat w) (UInt32.ofNat N) = true) := fun x => hr (e.mpr x)
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hr'⟩), ite_eq_right_of_eq_false _ _ (eq_false hr)]

#print axioms ack_mitigation_ext

#print axioms ack_acceptable_ext

#print axioms ackAction_sync_ext

end TcpLayerTopDataArriveRfcCore
