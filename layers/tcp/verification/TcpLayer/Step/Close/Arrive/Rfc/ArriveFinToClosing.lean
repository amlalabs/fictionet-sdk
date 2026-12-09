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
import TcpLayer.Lemmas.Close.Arrive.Rfc.ActiveCloseOfOurFinSeqSomePeerFinSeqNone
import TcpLayer.Lemmas.Close.Arrive.Rfc.ArriveFinToTimeWait
import TcpLayer.Lemmas.Close.Arrive.Rfc.SnocReceivedCloseReads

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveRfc

theorem lastAck_to_finished (a : Agreed) (p : List Event) (r : Rx)
    (hla : lastAck a p = true)
    (hofa : ourFinAcked a (p ++ [.received r]) = true) :
    lastAck a (p ++ [.received r]) = true ∧
    ourFinAcked a (p ++ [.received r]) = true := by
  unfold lastAck at hla ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hla ⊢
  obtain ⟨⟨hnac, hof_some⟩, hpf_some⟩ := hla
  cases hpf : peerFinSeq a p with
  | none => rw [hpf] at hpf_some; cases hpf_some
  | some fs =>
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hofa⟩
    · rw [activeClose_snoc_received]; exact hnac
    · rw [ourFinSeq_snoc_received]; exact hof_some
    · rw [peerFinSeq_snoc_received_of_some a p r hpf]; rfl

/-- Incoming in-order `<FIN>` when our FIN was already sent (`FinWait1` with
`Fin::Sent`, still unacknowledged after this segment) enters `Closing`. -/
theorem arrive_fin_to_closing (a : Agreed) (p : List Event) (r : Rx)
    {fs_our fs : UInt32}
    (hof : ourFinSeq p = some fs_our) (hpf_pre : peerFinSeq a p = none)
    (hpf_post : peerFinSeq a (p ++ [.received r]) = some fs)
    (hofa_post : ourFinAcked a (p ++ [.received r]) = false) :
    timeWait a (p ++ [.received r]) = false ∧
    closing a (p ++ [.received r]) = true ∧
    lastAck a (p ++ [.received r]) = false ∧
    ourFinAcked a (p ++ [.received r]) = false := by
  have hac : activeClose a p = true := activeClose_of_ourFinSeq_some_peerFinSeq_none a p hof hpf_pre
  have hac' : activeClose a (p ++ [.received r]) = true := by rw [activeClose_snoc_received]; exact hac
  exact ⟨by unfold timeWait; simp [hofa_post],
    by unfold closing; simp [hac', hpf_post, hofa_post],
    by unfold lastAck; simp [hac'], hofa_post⟩

end TcpLayerTopCloseArriveRfc
