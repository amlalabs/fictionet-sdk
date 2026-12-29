import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollNetTraceUdpSaw
import StackProofs.Top.Glue.PollNetTraceUdpSendRoomsKept
import StackProofs.Top.Glue.PollPublicUdpGiveUpRoom

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `giveUpUdpRoom` moves a reached state to a reached state. -/
theorem PublicCall.giveUpUdpRoom_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64}
    {answer : core.result.Result Unit sockets.InvalidHandle} {next : p.UdpTable}
    (ran : sockets.calls.UdpCallsMutAUdpSockets.give_up_room p.udp before.sockets.udp handle = ok (answer, next)) :
    (PublicCall.giveUpUdpRoom (p := p) (before := before) handle minted answer next ran : PublicCall p before
      (before.withUdp next)).StepsSaw model := by
  rw [StackEffect.udp_view_give_up_room] at ran
  have call := udpSockets_give_up_room_call p.storage.udpEntries ran
  have layer : next.udp = before.sockets.udp.udp := by rw [call.rest]
  have table := reached.udp.carrier.table
  have rooms : UdpRoomsMade p.udp next := by
    cases call with
    | refused _ same => rw [same]; exact reached.udp.rooms
    | gone _ written rest =>
      exact reached.udp.rooms.slot ⟨written, fun _ _ => by rw [rest]⟩ fun stands =>
        (stands (by simp [udpEntryReserved, sockets.udp.Pending.NONE])).elim
  exact .udpRan (run := []) (items := []) rfl reached rfl (fun _ here => nomatch here)
    ((call.effect table minted fun _ => False).occupied p.storage.udpLayer.rows id table) rooms
    (by rw [call.rest]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩) fun q _ st => ⟨q, by simpa [layer] using st⟩

#print axioms PublicCall.giveUpUdpRoom_steps

end StackGlue.Poll
