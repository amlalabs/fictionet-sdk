import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Close.ReceiveState
import TcpLayer.Lemmas.Sack.Newest

/-! # No newest octets after a consumed FIN (`TcpLayerTopSackNewestFin`)

Once the peer's FIN is consumed it lies just below RCV.NXT (`receiveState_fin_of_finDone`).
`sackTrigger` leaves out every octet at or past a FIN kept before the arrival, and an arrival's
accepted positions lie at or past RCV.NXT, so an arrival after the FIN names no octet:
`newestOctet_snoc_received_finDone`. -/

open TcpProtoSpec
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopSackNewest

/-- After the peer's FIN was consumed, an arrival leaves no newest octets. -/
theorem newestOctet_snoc_received_finDone (a : Agreed) (p : List Event) (x : Rx)
    {rs : ReceiveState} (hrs : receiveState a p = some rs) (hfin : rs.fin = some (rs.next - 1))
    (hps : (peerSyn p).isSome = true) (hrn : x.d.rcvNxt = rs.next) (y : UInt32) :
    newestOctet a (p ++ [.received x]) y = false := by
  have hacc : acceptedPositions a p x = [] := by
    unfold acceptedPositions
    rw [List.filter_eq_nil_iff]
    intro z hz
    have hz' := hz
    unfold receivePositions at hz'
    rw [List.mem_filter] at hz'
    have hps' : (peerSyn p).isNone = false := by
      cases h : peerSyn p with
      | none => rw [h] at hps; cases hps
      | some _ => rfl
    simp only [hps', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hz'
    have hle : le32 rs.next z = true := hrn ▸ hz'.2.1
    simp only [hrs, Option.bind_some, hfin, Bool.and_eq_true, not_and, Bool.not_eq_true]
    intro _
    cases hlt : lt32 z (rs.next - 1) with
    | false => rfl
    | true => exact (TcpLayerTopCloseArriveTwSpec.not_le32_lt32_pred rs.next z hle hlt).elim
  have hnil : triggerPositions a p x = [] := by
    unfold triggerPositions
    rw [hacc, List.takeWhile_nil]
  have h0 : ∀ lo : UInt32, inRange32 lo 0 y = false := by
    intro lo
    unfold inRange32
    cases SerialArithmetic.distance SerialArithmetic.tcpBits lo.toNat y.toNat <;> simp
  rw [newestOctet_snoc_received, hnil]
  simp [h0]

end TcpLayerTopSackNewest
