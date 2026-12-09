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
import TcpLayer.Lemmas.Close.Arrive.Rfc.SnocReceivedCloseReads

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveRfc

theorem peerFinSeq_snoc_received_of_some (a : Agreed) (p : List Event) (r : Rx)
    {fs : UInt32} (hpf : peerFinSeq a p = some fs) :
    peerFinSeq a (p ++ [.received r]) = some fs := by
  unfold peerFinSeq at hpf ⊢
  cases hrs : receiveState a p with
  | none => simp [hrs] at hpf
  | some rs =>
    simp only [hrs, Option.bind_some] at hpf
    cases hdone : rs.finDone with
    | false => simp [hdone] at hpf
    | true =>
      simp only [hdone, ↓reduceIte] at hpf
      obtain ⟨rs', hrs', -, hfin', hdone'⟩ := receiveState_finDone_snoc_received a p r hrs hdone
      simp [hrs', hdone', hfin', hpf]

theorem timeWait_snoc_received_of_timeWait (a : Agreed) (p : List Event) (r : Rx)
    (htw : timeWait a p = true)
    (hofa : ourFinAcked a (p ++ [.received r]) = true) :
    timeWait a (p ++ [.received r]) = true := by
  unfold timeWait at htw ⊢
  simp only [Bool.and_eq_true] at htw ⊢
  obtain ⟨⟨hac, _⟩, hpf_some⟩ := htw
  cases hpf : peerFinSeq a p with
  | none => rw [hpf] at hpf_some; cases hpf_some
  | some fs =>
    refine ⟨⟨?_, hofa⟩, ?_⟩
    · rw [activeClose_snoc_received]; exact hac
    · rw [peerFinSeq_snoc_received_of_some a p r hpf]; rfl

theorem closing_to_timeWait (a : Agreed) (p : List Event) (r : Rx)
    (hcl : closing a p = true)
    (hofa : ourFinAcked a (p ++ [.received r]) = true) :
    timeWait a (p ++ [.received r]) = true ∧
    closing a (p ++ [.received r]) = false ∧
    lastAck a (p ++ [.received r]) = false ∧
    twAnchor a (p ++ [.received r]) = r.t := by
  unfold closing at hcl
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcl
  obtain ⟨⟨hac, hpf_some⟩, hofa_pre⟩ := hcl
  have htw_pre : timeWait a p = false := by unfold timeWait; simp [hofa_pre]
  cases hpf : peerFinSeq a p with
  | none => rw [hpf] at hpf_some; cases hpf_some
  | some fs =>
    have hpf' := peerFinSeq_snoc_received_of_some a p r hpf
    have hac' : activeClose a (p ++ [.received r]) = true := by
      rw [activeClose_snoc_received]; exact hac
    have htw' : timeWait a (p ++ [.received r]) = true := by
      unfold timeWait; simp [hac', hofa, hpf']
    exact ⟨htw', by unfold closing; simp [hofa], by unfold lastAck; simp [hac'],
      twAnchor_snoc_received_enter a p r htw_pre htw'⟩

/-- Incoming in-order `<FIN>` when our FIN was already sent and is now
acknowledged (`FinWait2`, or `FinWait1` whose FIN is ACKed by this same segment)
enters `TimeWait` with `twAnchor = r.t`. -/
theorem arrive_fin_to_timeWait (a : Agreed) (p : List Event) (r : Rx)
    {fs_our fs : UInt32}
    (hof : ourFinSeq p = some fs_our) (hpf_pre : peerFinSeq a p = none)
    (hpf_post : peerFinSeq a (p ++ [.received r]) = some fs)
    (hofa_post : ourFinAcked a (p ++ [.received r]) = true) :
    timeWait a (p ++ [.received r]) = true ∧
    closing a (p ++ [.received r]) = false ∧
    lastAck a (p ++ [.received r]) = false ∧
    ourFinAcked a (p ++ [.received r]) = true ∧
    twAnchor a (p ++ [.received r]) = r.t := by
  have hac : activeClose a p = true := activeClose_of_ourFinSeq_some_peerFinSeq_none a p hof hpf_pre
  have hac' : activeClose a (p ++ [.received r]) = true := by rw [activeClose_snoc_received]; exact hac
  have htw_pre : timeWait a p = false := by unfold timeWait; simp [hpf_pre]
  have htw_post : timeWait a (p ++ [.received r]) = true := by
    unfold timeWait; simp [hac', hofa_post, hpf_post]
  exact ⟨htw_post, by unfold closing; simp [hofa_post], by unfold lastAck; simp [hac'],
    hofa_post, twAnchor_snoc_received_enter a p r htw_pre htw_post⟩

end TcpLayerTopCloseArriveRfc
