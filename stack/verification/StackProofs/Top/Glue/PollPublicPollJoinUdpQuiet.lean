import StackProofs.Top.Glue.PollPublicPollJoinUdpLedger
import StackProofs.Top.Glue.PollPublicPollJoinUdpReturns
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceFrameLiftCalls

/-! # The UDP calls of a poll that pass nothing: `unblocked`, `wake` and the path lesson -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p} {u u' : Udp p.UM p.U p.P p.Rows p.Addr}
  {h : List PublicUdpHistoryItem}
local notation "udpOf" => StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst

/-- A change the history does not read: the same history, log, numbers and ends. -/
theorem PublicUdpAt.framed {next log accepted ends owing q tagged}
    (at_ : PublicUdpAt m u h next log accepted ends owing q tagged)
    (frame : UdpSourceFrame p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpRows u u')
    (chosen : u'.chosen = u.chosen) : PublicUdpAt m u' h next log accepted ends owing q tagged := by
  have slot : u'.send_error = u.send_error ∧ u'.send_error_at = u.send_error_at := by
    rw [frame.fields]; exact ⟨rfl, rfl⟩
  exact { at_ with
    owing := ⟨by rw [slot.1]; exact at_.owing.slot, fun id owes => by rw [slot.2]; exact at_.owing.row id owes⟩
    state := (at_.state.framed (udpRowsOkOfLawful p.storage.udpLayer.rows) frame).2 chosen }

theorem PublicUdpOn.framed (on : PublicUdpOn m u h)
    (frame : UdpSourceFrame p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpRows u u')
    (chosen : u'.chosen = u.chosen) : PublicUdpOn m u' h :=
  let ⟨next, log, accepted, ends, owing, q, tagged, at_⟩ := on
  ⟨next, log, accepted, ends, owing, q, tagged, at_.framed frame chosen⟩

/-- UDP told that it may send: the same history, log, numbers and ends. -/
theorem PublicUdpAt.unblocked {next log accepted ends owing q tagged}
    (at_ : PublicUdpAt m u h next log accepted ends owing q tagged) :
    ∃ u', (udpOf).LayerInst.unblocked u = ok u' ∧ PublicUdpAt m u' h next log accepted ends owing q tagged := by
  have laws := udpRowsOkOfLawful p.storage.udpLayer.rows
  have count := at_.state.body.count
  obtain ⟨u', run⟩ := udp_unblocked_returns laws count
  obtain ⟨read, _⟩ := udp_unblocked_of_run laws count run
  refine ⟨u', run, at_.framed ⟨by rw [read.fields], read.count, fun i _ => ⟨fun none => ?_, fun sock some_ => ?_⟩⟩
    (by rw [read.fields])⟩
  · rw [read.row i, none, Std.bind_ok]; rfl
  · exact ⟨_, by rw [read.row i, some_, Std.bind_ok]; rfl⟩

theorem PublicUdpOn.unblocked (on : PublicUdpOn m u h) :
    ∃ u', (udpOf).LayerInst.unblocked u = ok u' ∧ PublicUdpOn m u' h :=
  let ⟨next, log, accepted, ends, owing, q, tagged, at_⟩ := on
  let ⟨u', run, after⟩ := at_.unblocked
  ⟨u', run, next, log, accepted, ends, owing, q, tagged, after⟩

theorem PublicUdpOn.wake (on : PublicUdpOn m u h) : ∃ w, (udpOf).LayerInst.wake u = ok w :=
  let ⟨_, _, _, _, _, _, _, at_⟩ := on
  udp_wake_returns (udpRowsOkOfLawful p.storage.udpLayer.rows) at_.state.body.count

/-- The stack took the path lesson UDP held. -/
theorem PublicUdpOn.learned (on : PublicUdpOn m u h) : PublicUdpOn m { u with too_big := none } h :=
  on.framed ⟨rfl, rfl, fun _ _ => ⟨id, fun sock read => ⟨sock.deferred, read⟩⟩⟩ rfl

#print axioms PublicUdpAt.unblocked
#print axioms PublicUdpOn.unblocked
#print axioms PublicUdpOn.wake
#print axioms PublicUdpOn.learned

end StackGlue.Poll
