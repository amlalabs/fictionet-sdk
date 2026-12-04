import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.SentAcks.SentAcksSnocReceived

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwRfc

private theorem le32_refl (a : UInt32) : le32 a a = true := by
  unfold le32; simp

theorem sentAcksBounded_snoc_received_stay {a : Agreed} {p : List Event} {r : Rx}
    {rcvNxt : UInt32} {rcvWnd rcvWnd' : Nat}
    (hb : SentAcksBounded a p rcvNxt rcvWnd)
    (hrn : r.d.rcvNxt = rcvNxt) (hle : rcvWnd ≤ rcvWnd') :
    SentAcksBounded a (p ++ [.received r]) rcvNxt rcvWnd' := by
  intro sa hsa w hrem
  rw [sentAcks_snoc_received] at hsa
  split at hsa
  · obtain ⟨sa0, hsa0, hrem0⟩ := List.mem_filterMap.mp hsa
    rw [hrn] at hrem0
    obtain ⟨h1, h2⟩ := hb sa0 hsa0 sa hrem0
    unfold remainingWindow at hrem
    rw [h1, le32_refl, UInt32.sub_self] at hrem
    simp only [↓reduceIte, UInt32.toNat_zero, Nat.sub_zero] at hrem
    split at hrem
    · obtain rfl := Option.some.inj hrem
      exact ⟨rfl, le_trans h2 hle⟩
    · cases hrem
  · obtain ⟨h1, h2⟩ := hb sa hsa w hrem
    exact ⟨h1, le_trans h2 hle⟩

theorem sentAcksBounded_snoc_received_advance {a : Agreed} {p : List Event} {r : Rx}
    {rcvNxt : UInt32} {rcvWnd d rcvWnd' : Nat}
    (hb : SentAcksBounded a p rcvNxt rcvWnd)
    (hps : (peerSyn p).isSome = true)
    (hrn : r.d.rcvNxt = rcvNxt)
    (hd_le : d ≤ rcvWnd) (hw_lim : rcvWnd ≤ 1073741824)
    (hle : rcvWnd - d ≤ rcvWnd') :
    SentAcksBounded a (p ++ [.received r]) (rcvNxt + UInt32.ofNat d) rcvWnd' := by
  intro sa hsa w hrem
  rw [sentAcks_snoc_received, hps] at hsa
  simp only [↓reduceIte] at hsa
  obtain ⟨sa0, hsa0, hrem0⟩ := List.mem_filterMap.mp hsa
  rw [hrn] at hrem0
  obtain ⟨h1, h2⟩ := hb sa0 hsa0 sa hrem0
  have hsub_eq : (rcvNxt + UInt32.ofNat d - rcvNxt).toNat = d := by
    have h1' : rcvNxt + UInt32.ofNat d - rcvNxt = UInt32.ofNat d := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      simp only [UInt32.toBitVec_sub, UInt32.toBitVec_add, BitVec.toNat_sub, BitVec.toNat_add]
      have := rcvNxt.toBitVec.isLt; have := (UInt32.ofNat d).toBitVec.isLt; omega
    rw [h1', UInt32.toNat_ofNat_of_lt' (by change d < 2 ^ 32; omega)]
  have hle32 : le32 rcvNxt (rcvNxt + UInt32.ofNat d) = true := by
    rw [le32_iff_sub_lt, hsub_eq]; omega
  unfold remainingWindow at hrem
  rw [h1, hle32, hsub_eq] at hrem
  simp only [↓reduceIte] at hrem
  split at hrem
  · obtain rfl := Option.some.inj hrem
    exact ⟨rfl, by omega⟩
  · cases hrem

end TcpLayerTopCloseArriveTwRfc
