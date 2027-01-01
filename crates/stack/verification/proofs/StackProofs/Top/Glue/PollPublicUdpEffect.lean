import StackProofs.Effect.SocketViewCalls
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Effect.InterfaceSettings
import StackProofs.Top.Glue.PollPublicUdpBindTable
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicLearnNeighbourStage
import StackProofs.Top.Glue.PollPublicUdpGiveUpRoom
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeLedger
import StackProofs.Top.Glue.PollPublicListenerSteps
import StackProofs.Top.Glue.PollTcpTableRanAdd
import StackProofs.Top.Glue.PollTcpTableRanClose
import StackProofs.Top.Glue.PollTcpTableRanOpen

/-! # What every public call does to the UDP table

`PublicReached.udp_effect`: a call ends the room of the socket it sends on, closes or gives the room up of, gives one
to the socket whose `send_room` it answered, adds a socket, or takes no room from any (`UdpCallEffect`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m : PublicModel p}

/-- The call ends the room of `handle`, whatever it answers. -/
def PublicCall.EndsRoom (call : PublicCall p before after) (handle : sockets.UdpHandle) : Prop :=
  match call with
  | .udpSendSlice h .. | .udpSendWritten h .. | .giveUpUdpRoom h .. | .closeUdp h .. | .removeUdp h .. => h = handle
  | _ => False

/-- The call gave `handle` a room, and its caller left `octets` in it. -/
def PublicCall.GivesRoom (call : PublicCall p before after) (handle : sockets.UdpHandle) (octets : Slice U8) : Prop :=
  match call with
  | .udpSendRoom h _ _ _ answer _ written _ _ => h = handle ∧ written = octets ∧ ∃ lent, answer = .Ok lent
  | _ => False

/-- The call adds a UDP socket, whatever it answers. -/
def PublicCall.AddsUdp : PublicCall p before after → Prop
  | .addUdp .. => True
  | _ => False

theorem PublicReached.udp_effect (reached : PublicReached p before m) (call : PublicCall p before after) :
    UdpCallEffect p.udp before.sockets.udp after.sockets.udp m.udpRows call.AddsUdp call.EndsRoom
      fun handle => ∃ octets, call.GivesRoom handle octets := by
  have storage := p.storage.udpLayer
  have effect {after : p.State} (call : NativeUdpRoomCall p.driver p.tcp p.udp before after) (minted : call.Minted) :=
    call.effect storage p.storage.udpEntries p.storage.udpMemory minted reached.udp.carrier.table
  have named {handle h : sockets.UdpHandle} (minted : handle.tag ≠ 0#u64) (is : some handle = some h) : h.tag ≠ 0#u64 :=
    Option.some.inj is ▸ minted
  have listener on := (call.listener_steps on .any trivial fun _ _ => trivial).1.udp_kept
  cases call with
  | poll now answer _ ran => exact effect (.poll now answer ran) nofun
  | pollIngressSingle now answer _ ran => exact effect (.pollIngress now answer ran) nofun
  | pollEgress now answer _ ran => exact effect (.pollEgress now answer ran) nofun
  | applyRoutes _ _ waits ran => exact .steady (public_sync_udp_aged storage (StackEffect.apply_routes_ran waits ran).2).steady fun _ none_ => none_.elim
  | setAnyIp _ _ _ ran => exact .steady (public_sync_udp_aged storage (StackEffect.set_any_ip_ran ran).2.2).steady fun _ none_ => none_.elim
  | setIpAddrs _ _ _ _ ran =>
    obtain ⟨_, -, ⟨-, -, rfl⟩ | ⟨-, tells⟩⟩ := StackEffect.set_ip_addrs_ran ran
    · exact effect (.beside rfl) nofun
    · exact .steady (tell_ip_addrs_udp_aged storage p.storage.udpEntries tells).steady fun _ none_ => none_.elim
  | learnNeighbour4 _ _ _ _ ran =>
    exact .steady (udpSocketUnblocked_aged storage (interface_learn_neighbour4_told ran)).steady fun _ none_ => none_.elim
  | addTcp _ _ _ ran => exact effect (.beside (congrArg (·.udp) (tcp_add_only ran))) nofun
  | removeTcp _ _ _ _ ran => exact effect (.beside (congrArg (·.udp) (tcp_remove_only ran))) nofun
  | releaseTcp _ _ _ _ ran => exact effect (.beside (congrArg (·.udp) (tcp_release_only ran))) nofun
  | openListener | accept | closeListener | abortListener | setListenerOptions =>
    exact effect (.beside (listener rfl)) nofun
  | addUdp _ answer next ran =>
    obtain ⟨added, rest⟩ := udpRoomCall_of_add (before := before) (after := before.withSockets next) ran
    exact effect (.table (.add _ answer added) (congrArg before.withSockets rest)) nofun
  | removeUdp handle minted answer next ran =>
    obtain ⟨closed, rest⟩ := udpRoomCall_of_remove (before := before) (after := before.withSockets next) ran
    exact effect (.table (.close handle answer closed) (congrArg before.withSockets rest)) fun _ => named minted
  | closeUdp handle minted answer _ ran =>
    exact effect (.table (.close handle answer (StackEffect.udp_view_close p.udp ▸ ran)) rfl) fun _ => named minted
  | bindUdp _ minted _ _ _ ran => exact .steady (public_bind_steady minted ran) fun _ none_ => none_.elim
  | setUdpOptions handle minted options _ answer _ ran =>
    rw [StackEffect.udp_view_set_options] at ran
    exact effect (.table (.setOptions handle options answer ran) rfl) fun _ => named minted
  | takeUdpError handle minted answer _ ran =>
    rw [StackEffect.udp_view_take_error] at ran
    exact effect (.table (.takeIcmpError handle answer ran) rfl) fun _ => named minted
  | permitBootstrap handle minted answer _ ran => exact effect (.permit handle answer ran rfl) fun _ => named minted
  | endBootstrap handle minted answer _ ran => exact effect (.endPermit handle answer ran rfl) fun _ => named minted
  | udpSendSlice handle minted data to_ answer _ ran =>
    rw [StackEffect.udp_view_send_slice] at ran
    exact effect (.table (.sendSlice handle data to_ answer ran) rfl) fun _ => named minted
  | udpSendRoom handle minted len to_ answer back written ran length =>
    rw [StackEffect.udp_view_send_room] at ran
    exact effect (.splitSend (.room handle len to_ answer back written ran length
      (congrArg back (by cases answer <;> rfl)) rfl)) fun _ => named minted
  | udpSendWritten handle minted answer _ ran =>
    rw [StackEffect.udp_view_send_written] at ran
    exact effect (.splitSend (.written handle answer ran rfl)) fun _ => named minted
  | giveUpUdpRoom _ minted _ _ ran =>
    rw [StackEffect.udp_view_give_up_room] at ran
    exact (udpSockets_give_up_room_call p.storage.udpEntries ran).effect reached.udp.carrier.table minted _
  | udpRecv handle minted answer _ ran =>
    exact effect (.table (.recv handle answer (StackEffect.udp_view_recv p.udp ▸ ran)) rfl) fun _ => named minted
  | udpRecvSlice handle minted out answer _ filled ran =>
    rw [StackEffect.udp_view_recv_slice] at ran
    exact effect (.table (.recvSlice handle out filled answer ran) rfl) fun _ => named minted
  | _ => exact effect (.beside rfl) nofun

#print axioms PublicReached.udp_effect

end StackGlue.Poll
