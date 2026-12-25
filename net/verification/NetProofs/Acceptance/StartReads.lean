import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollInterfaceConstructor
import StackProofs.Top.Glue.PollNetTraceStart
import TcpLayer.Top.Calls.Keys
import UdpLayer.Top.NewFacts

/-! # What a new state shows of its settings

A `PublicNetStart` has the settings and the runs of the constructors on them. These are the
settings that the state itself holds, so one state is not a start on two of them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {state : p.State} (start : PublicNetStart p state)
include start

theorem now_shown : state.ifaceState.now = start.now := by
  obtain ⟨_, _, _, _, now, _⟩ := interface_new_some start.ifaceNew
  exact (congrArg (·.now) start.iface).trans now

/-- The device answered, and the MTU is what it and the hardware address give. -/
theorem mtu_shown : ∃ caps, p.driver.capabilities start.device = ok caps ∧
    state.ifaceState.cx.device_ip_mtu.val = usedMtu p.R p.MB caps start.address := by
  obtain ⟨caps, capable, _, _, _, mtu⟩ := interface_new_some start.ifaceNew
  exact ⟨caps, capable, (congrArg (·.cx.device_ip_mtu.val) start.iface).trans mtu⟩

theorem limit_shown : state.ifaceState.stack.link.receive_limit = start.receiveLimit := by
  have ran := start.limited
  simp only [Stack.set_receive_limit, fictionet_layer_link.Link.set_receive_limit, Std.bind_ok] at ran
  rw [← Library.ok_inj ran]

theorem host_shown : state.sockets.tcp.host = start.tcpHost ∧ state.sockets.udp.udp = start.udp :=
  ⟨(socket_set_new_fields start.socketsNew).tcpHostEq, (socket_set_new_fields start.socketsNew).udpLayerEq⟩

/-- The key for cookies is installed over the rest, which stays. -/
private theorem keyed : start.tcpHost.key = start.tcpFresh.key ∧
    start.tcpHost.cookies.isSome = start.cookieKey.isSome := by
  have installed := start.installed
  have none_ := (TcpTop.new_keys start.tcpNew).2
  revert installed
  cases start.cookieKey with
  | none => intro installed; rw [show start.tcpHost = start.tcpFresh from installed, none_]; exact ⟨rfl, rfl⟩
  | some k => intro installed; exact TcpTop.set_cookie_key_keys installed

theorem isn_shown : state.sockets.tcp.host.key = start.tcpKey := by
  rw [(host_shown start).1, (keyed start).1, (TcpTop.new_keys start.tcpNew).1]

theorem cookie_shown : state.sockets.tcp.host.cookies.isSome = start.cookieKey.isSome := by
  rw [(host_shown start).1, (keyed start).2]

theorem udp_key_shown : state.sockets.udp.udp.ephemeral_key = start.udpHost.ephemeral_key := by
  rw [(host_shown start).2]
  exact (UdpLayerTop.udp_new_made _ _ _ _ _ start.udpNew).layerEphemeralKey

/-- The set has its number, and the sizes of the buffers it tells. -/
theorem set_shown : state.sockets.tcp.set = start.id ∧ state.sockets.tcp.receive_bytes = start.caps.tcp_receive ∧
    state.sockets.tcp.send_bytes = start.caps.tcp_send := by
  obtain ⟨_, _, _, _, _, _, _, _, made, _, matched, _, _, _, _, _, _, _, _, same⟩ :=
    StackEffect.socketSet_new_ok_iff.mp start.socketsNew
  rw [same]
  cases Library.ok_inj made
  unfold sockets.tcp.TcpSockets.entries_match at matched
  obtain ⟨_, -, matched⟩ := Library.bind_ok_inv matched
  obtain ⟨⟨entries, back⟩, -, matched⟩ := Library.bind_ok_inv matched
  change (if (entries.len != _) = true then _ else _) = _ at matched
  split at matched
  · cases (Prod.mk.inj (Library.ok_inj matched)).1
  · obtain ⟨_, -, matched⟩ := Library.bind_ok_inv matched
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj matched)
    exact ⟨rfl, rfl, rfl⟩

end NetAccept
