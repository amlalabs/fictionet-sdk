import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Rfc.ActiveCloseOfOurFinSeqSomePeerFinSeqNone
import TcpLayer.Lemmas.Close.Arrive.Rfc.SnocReceivedCloseReads
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopCloseArriveRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveFinStep

section conn
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## 3. FIN-WAIT-1 -> CLOSING or TIME-WAIT -/

/-- Which way FIN-WAIT-1 goes, read from the log: with our FIN sent at
`at'` (`fin_sent_iff`), the Rust's test `SND.UNA > at'` on the row after the
ACK check is the log's `ourFinAcked` after the arrival, when the ACK check's
new SND.UNA is the log's (`snd_sync` after the ACK, the ACK producer). -/
theorem finWait1_fin_acked_iff (c : conn.Conn B E) (a : Agreed) (p : List Event) (x : Rx)
    (at' : U64)
    (hof : ourFinSeq p = some (UInt32.ofNat at'.val))
    (huna : (sndState a (p ++ [.received x])).una = UInt32.ofNat c.send.una.val)
    (hle : at'.val ≤ c.send.una.val) (hle2 : c.send.una.val ≤ at'.val + 1) :
    ourFinAcked a (p ++ [.received x]) = decide (c.send.una.val > at'.val) := by
  unfold ourFinAcked
  rw [TcpLayerTopCloseArriveRfc.ourFinSeq_snoc_received, hof, huna]
  dsimp only
  rw [TcpLayerArrive.lt32_nat, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32]
  have h1 := at'.hBounds
  have h2 := c.send.una.hBounds
  simp only [UScalar.size, UScalarTy.numBits] at h1 h2
  rcases (show c.send.una.val = at'.val ∨ c.send.una.val = at'.val + 1 by omega) with h | h
  · rw [h]; simp only [decide_eq_decide]; omega
  · rw [h]; simp only [decide_eq_decide]; omega

/-! ## 4. CLOSE-WAIT, CLOSING, LAST-ACK: stay -/

/-- **A FIN on CLOSE-WAIT, CLOSING or LAST-ACK** (RFC 9293 §3.10.7.4,
eighth check: "Remain in the … state"): the peer's FIN is already taken
(`recv.fin`), so `arrive_fin` only owes the ACK; the row is otherwise the
one it was given. In the log, a FIN already done keeps the receive state's
RCV.NXT and FIN, and the peer's FIN where it was
(`receiveState_finDone_snoc_received`).

Premise: `hrs` (the row before it meets `rcv_sync`: a done FIN in the log). -/
theorem stay_fin (c c' : conn.Conn B E) (a : Agreed) (p : List Event) (x : Rx)
    {rs : ReceiveState}
    (hrun : arrive.Conn.arrive_fin iR iM eR eM c = ok c')
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hdone : c.recv.fin = true) (hlim : c.recv.next.val < seq.LIMIT.val)
    (hrs : receiveState a p = some rs) (hrsd : rs.finDone = true) :
    c' = { c with incarnation.ack_owed := true } ∧
      ∃ rs', receiveState a (p ++ [.received x]) = some rs' ∧
        rs'.next = rs.next ∧ rs'.fin = rs.fin ∧ rs'.finDone = true ∧
        peerFinSeq a (p ++ [.received x]) = peerFinSeq a p := by
  obtain ⟨cR, run, dup, -⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM c hlim
  rw [hrun] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  have hne : c.state ≠ .TimeWait := by
    rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  obtain ⟨rs', hrs', hn, hf, hd⟩ := receiveState_finDone_snoc_received a p x hrs hrsd
  refine ⟨(dup hdone).2 hne, rs', hrs', hn, hf, hd, ?_⟩
  unfold peerFinSeq
  rw [hrs', hrs]
  simp [hd, hrsd, hf]

end conn

end TcpLayerTopCloseArriveFinStep

#print axioms TcpLayerTopCloseArriveFinStep.finWait1_fin_acked_iff
#print axioms TcpLayerTopCloseArriveFinStep.stay_fin
