import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollPublicReachedSettingsSource
import StackProofs.Top.Glue.PollPublicUdpEffect
import StackProofs.Top.Glue.PollPublicUdpPlaces
import UdpLayer.Top.NewRowsUnbound

/-! # No public call changes how many places UDP's send queues have for entries -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {n : Nat}

/-- In a new network each has the places its UDP configuration says. -/
theorem PublicNetStart.udp_places {state : p.State} (start : PublicNetStart p state) :
    UdpTxPlaces p.udp start.udpCfg.entries.val state.sockets.udp := by
  intro slot row read
  rw [(socket_set_new_fields start.socketsNew).udpLayerEq] at read
  exact UdpLayerTop.udp_new_rows_places _ p.storage.udpLayer.rows start.udpNew read

theorem PublicReached.udp_places {before after : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    (call : PublicCall p before after) (places : UdpTxPlaces p.udp n before.sockets.udp)
    (size : before.sockets.udp.queue_entries.val = n) :
    UdpTxPlaces p.udp n after.sockets.udp := by
  have storage := p.storage.udpLayer
  have entries := p.storage.udpEntries
  have table := reached.udp.carrier.table
  have queues := udpQueuesRead_of_source_history storage reached.udp.carrier.rows
  cases reached.udp_effect call with
  | steady kept => exact places.steady storage queues kept
  | added _ kept => exact places.add storage.rows size kept
  | ended _ _ _ _ _ own =>
    cases call with
    | removeUdp _ minted _ next ran =>
      exact places.close storage.rows entries table minted
        (udpRoomCall_of_remove (before := before) (after := before.withSockets next) ran).1
    | closeUdp _ minted _ _ ran =>
      exact places.close storage.rows entries table minted (StackEffect.udp_view_close p.udp ▸ ran)
    | udpSendSlice _ _ _ _ _ _ ran =>
      rw [StackEffect.udp_view_send_slice] at ran
      exact places.sendSlice storage queues (udpSockets_send_slice_call storage.rows entries ran)
    | udpSendWritten _ _ _ _ ran =>
      exact places.sendWritten queues (udpSockets_send_written_call storage entries
        (StackEffect.udp_view_send_written p.udp ▸ ran))
    | giveUpUdpRoom _ _ _ _ ran =>
      rw [StackEffect.udp_view_give_up_room] at ran
      intro slot row read
      exact places slot row (by rw [(udpSockets_give_up_room_call entries ran).rest] at read; exact read)
    | _ => exact own.elim
  | gave _ _ _ _ got =>
    obtain ⟨_, got⟩ := got
    cases call with
    | udpSendRoom _ _ _ _ answer _ written ran length =>
      rw [StackEffect.udp_view_send_room] at ran
      have done := udpSockets_send_room_call storage entries ran written length
      rw [show udpRoomReturned answer written = loanReturned answer written by cases answer <;> rfl] at done
      exact places.sendRoom done
    | _ => exact got.elim

#print axioms PublicNetStart.udp_places
#print axioms PublicReached.udp_places

end StackGlue.Poll
