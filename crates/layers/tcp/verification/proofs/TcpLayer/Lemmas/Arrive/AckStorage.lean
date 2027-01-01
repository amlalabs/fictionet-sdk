import TcpLayer.Effect.Arrive.EnterSackRecovery
import TcpLayer.Effect.Arrive.AcceptAckKeeps
import TcpLayer.Effect.Arrive.ArriveAckWith
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Arrive.UnaStepReceiveStorage

/-! # What an accepted ACK keeps of the receive side and the sender's records -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerArrive

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
variable (full : Bool)

theorem enter_sack_ack_storage (x d : conn.Conn B E) (ece ended newSack : Bool)
    (h : arrive.Conn.enter_sack_recovery iR iM eR eM x ece ended newSack = ok d) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  cases TcpEffect.enter_sack_recovery_to_run iR iM eR eM h with
  | inRecovery | noFlight => rfl
  | beforeRecover _ dupStep | noLostEdge _ dupStep => obtain ⟨_, _, same⟩ := dupStep.exists_shape; rw [same]
  | @entered _ _ _ _ _ _ _ counted capped cleared _ _ _ dupStep _ _ _ _ _ _ _ _ cap clear _ budget refresh =>
    have capKept : ackReceiveStorage full capped = ackReceiveStorage full x := by
      obtain ⟨_, _, same⟩ := dupStep.exists_shape
      refine (cap_successive_loss_ack_frame iR iM eR eM full _ _ _ _ _ cap).2.2.2.1.trans ?_
      dsimp only [TcpEffect.enterSackPreCap, ackReceiveStorage]
      rw [same]
    have limitKept : ackReceiveStorage full (TcpEffect.enterSackCapCwnd counted capped ece) = ackReceiveStorage full x := by
      cases ece <;> simpa [TcpEffect.enterSackCapCwnd, ackReceiveStorage] using capKept
    exact (refresh_cold_mask_ack_storage iR iM eR eM full _ _ refresh).trans
      ((init_recovery_budget_ack_storage iR iM eR eM full _ _ _ _ _ budget).trans
        ((clear_limited_storage_frame iR iM eR eM full _ _ clear).receiveStorage.trans limitKept))

private theorem accept_ack_go_storage (x d : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8)
    (ack : U64)
    (h : arrive.Conn.accept_ack iR iM eR eM x seg sack len ack = ok (.Go, d))
    (hfull : full = false → ack.val < x.incarnation.send.max.val) : AckKeptButProbe full x d := by
  have ends := TcpEffect.accept_ack_keeps (K := AckKeptButProbe full) h .trans (fun _ => ackKeptButProbe_of_eq rfl)
    (fun _ run => ackKeptButProbe_of_eq (ingest_sack_ack_storage iR iM eR eM full _ _ _ _ _ _ _ run))
    (fun run => ackKeptButProbe_of_eq (handle_ece_ack_storage iR iM eR eM full _ _ run))
    (fun kept run => ackKeptButProbe_of_eq (advance_una_inner_ack_storage iR iM eR eM full _ _ _ _ _ run fun part =>
      (hfull part).trans_eq (congrArg (·.2.2.2.2.2.2.1.val) kept).symm))
    (fun _ _ _ => ackKeptButProbe_of_eq rfl)
    (fun run => ackKeptButProbe_of_eq (duplicate_ack_storage iR iM eR eM full _ _ _ _ _ run))
    (fun _ run => ackKeptButProbe_of_eq (enter_sack_ack_storage iR iM eR eM full _ _ _ _ _ run))
    (fun step => congrArg (ackReceiveStorage full) step.1)
  rcases ends with ⟨-, -, kept⟩ | ⟨_, kept, after⟩
  · exact kept
  · exact kept.trans_eq (after_ack_go_storage iR iM eR eM full _ _ after)

/-- An accepted ACK that goes on keeps what `ackReceiveStorage` reads but the probe fields. -/
theorem arrive_ack_with_go_storage (x d : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8)
    (h : arrive.Conn.arrive_ack_with iR iM eR eM x seg sack len = ok (.Go, d))
    (hfull : full = false → ∀ ack, seq.lift_seq x.incarnation.send.una seg.ack = ok ack →
      ack.val < x.incarnation.send.max.val) : AckKeptButProbe full x d := by
  cases (TcpEffect.arrive_ack_with_effect iR iM eR eM x seg sack len _).mp h with
  | @accept ack opened _ lift _ _ opening accept =>
    have openedStorage : ackReceiveStorage full opened = ackReceiveStorage full x := by
      cases opening with
      | ackOfSyn _ _ run => exact ack_of_syn_ack_storage iR iM eR eM full _ _ _ _ _ run
      | kept _ => rfl
    exact (ackKeptButProbe_of_eq openedStorage).trans
      (accept_ack_go_storage iR iM eR eM full _ _ seg sack len ack accept (fun hf => by
      have hm : opened.incarnation.send.max = x.incarnation.send.max :=
        congrArg (fun t => t.2.2.2.2.2.2.1) openedStorage
      rw [hm]
      exact hfull hf ack lift))

end TcpLayerArrive
