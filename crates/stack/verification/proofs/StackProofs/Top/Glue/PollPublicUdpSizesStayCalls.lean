import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollPublicReachedSettingsSource
import StackProofs.Top.Glue.PollPublicUdpEffect
import StackProofs.Top.Glue.PollPublicUdpSizesStay

/-! # No public call changes the sizes of a UDP socket's queues -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

theorem PublicReached.udp_sizes_stay {before after : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    (call : PublicCall p before after) : UdpSizesStay p.udp before.sockets.udp after.sockets.udp := by
  have storage := p.storage.udpLayer
  have entries := p.storage.udpEntries
  have table := reached.udp.carrier.table
  cases reached.udp_effect call with
  | steady kept => exact .of_rows (fun _ _ read => kept.sizes storage read) kept.none_
  | added kept added _ => exact added.sizes storage kept (kept.occupied table storage.rows)
  | ended _ _ _ _ _ _ own =>
    cases call with
    | removeUdp _ minted _ next ran =>
      exact .close storage entries p.storage.udpMemory table minted
        (udpRoomCall_of_remove (before := before) (after := before.withSockets next) ran).1
    | closeUdp _ minted _ _ ran =>
      exact .close storage entries p.storage.udpMemory table minted (StackEffect.udp_view_close p.udp ▸ ran)
    | udpSendSlice _ _ _ _ _ _ ran =>
      rw [StackEffect.udp_view_send_slice] at ran
      exact .sendSlice storage (udpSockets_send_slice_call storage.rows entries ran)
    | udpSendWritten _ _ _ _ ran =>
      exact .sendWritten (udpQueuesRead_of_source_history storage reached.udp.carrier.rows)
        (udpSockets_send_written_call storage entries (StackEffect.udp_view_send_written p.udp ▸ ran))
    | giveUpUdpRoom _ _ _ _ ran =>
      rw [StackEffect.udp_view_give_up_room] at ran
      exact .same fun _ => by rw [(udpSockets_give_up_room_call entries ran).rest]
    | _ => exact own.elim
  | gave _ _ _ _ _ got =>
    obtain ⟨_, got⟩ := got
    cases call with
    | udpSendRoom _ _ _ _ answer _ written ran length =>
      rw [StackEffect.udp_view_send_room] at ran
      have done := udpSockets_send_room_call storage entries ran written length
      rw [show udpRoomReturned answer written = loanReturned answer written by cases answer <;> rfl] at done
      exact .sendRoom done
    | _ => exact got.elim

end StackGlue.Poll
