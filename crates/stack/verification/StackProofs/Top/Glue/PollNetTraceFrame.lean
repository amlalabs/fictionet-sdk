import StackProofs.Effect.Stack.SetReceiveLimit
import StackProofs.Top.Glue.PollPublicStackStep
import StackProofs.Top.Glue.PollNetTraceReplay

/-! # Calls that leave the layers where they were

Each frame names what the call kept. A law of a quiet call is one line with them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {model : PublicModel p}

/-- A run that shows nothing: the same model, and a device without a call. -/
theorem PublicStepValid.nothing {onDevice : List (PublicDeviceEvent p.D) → Prop}
    {onIp : List (IpStepMade p.R p.MB p.TransportTurn) → Prop} (device : onDevice []) (ip : onIp []) :
    PublicStepValid p before onDevice onIp model model [] :=
  .stepless (.refl model) device ip rfl rfl rfl rfl List.prefix_rfl rfl rfl (fun _ here => nomatch here)
    (fun _ here => nomatch here) (fun _ here => nomatch here)

/-- A call that shows nothing. -/
theorem PublicCall.Valid.quiet (call : PublicCall p before after) (device : call.DeviceCalls [])
    (ip : call.IpSteps []) :
    call.Valid p model model [] :=
  .nothing device ip

theorem PublicCall.Steps.quiet {call : PublicCall p before after} (device : call.DeviceCalls [])
    (reached : PublicReached p after model) (ip : call.IpSteps [] := by exact rfl) : call.Steps model :=
  ⟨model, [], .quiet call device ip, reached⟩

/-- The UDP part reads the UDP table alone. -/
theorem PublicUdpReached.withTcp {sockets : p.Sockets} (udp : PublicUdpReached p sockets model) (tcp : p.TcpTable) :
    PublicUdpReached p { sockets with tcp } model :=
  ⟨⟨udp.carrier.rows, udp.carrier.table, udp.carrier.eligible, udp.carrier.aligned⟩, udp.aligned, udp.ledger, udp.rooms, udp.order⟩

/-- A call on the TCP table that leaves the TCP layer as it was. -/
theorem PublicReached.tcpFacade (reached : PublicReached p before model) {next : p.TcpTable}
    (host : next.host = before.sockets.tcp.host) : PublicReached p (before.withTcp next) model where
  lower := reached.lower
  tcp := by have := reached.tcp; unfold PublicTcpReached at this ⊢; rw [host]; exact this
  udp := reached.udp.withTcp next
  crossed := reached.crossed
  synced := reached.synced.imp_left (·.withTcp (congrArg (·.device_mtu) host))
  linkLeft := reached.linkLeft

/-- A call on the UDP table that leaves the UDP layer as it was, and the count of the
entries with it. -/
theorem PublicReached.udpFacade (reached : PublicReached p before model) {next : p.UdpTable}
    (layer : next.udp = before.sockets.udp.udp)
    (table : UdpSocketOccupiedTable p.udp next model.base.udpRows) (rooms : UdpRoomsMade p.udp next) :
    PublicReached p (before.withUdp next) model where
  lower := reached.lower
  tcp := reached.tcp
  udp := by
    obtain ⟨⟨⟨logged, q, tagged, st⟩, _, eligible, aligned⟩, sends, ledger, _, order⟩ := reached.udp
    refine ⟨⟨⟨logged, q, tagged, ?_⟩, table, ?_, aligned⟩, ?_, ?_, rooms, order⟩
    · simpa only [layer] using st
    · simpa only [layer] using eligible
    · simpa only [layer] using sends
    · simpa only [layer] using ledger
  crossed := reached.crossed
  synced := reached.synced.imp_left (·.withUdp (congrArg udpSizes layer))
  linkLeft := reached.linkLeft

/-- A call that leaves the stack, the clock and the device MTU. The routes the interface shows may change. -/
theorem PublicReached.sameStack (reached : PublicReached p before model) {next : p.Iface}
    (stack : next.stack = before.ifaceState.stack) (now : next.now = before.ifaceState.now)
    (mtu : next.cx.device_ip_mtu = before.ifaceState.cx.device_ip_mtu) (held : AppliedHeld next model.applied) :
    PublicReached p (before.withIface next) model where
  lower := by
    obtain ⟨lower, ready, sources, anyIpCopied, sizesCopied, medium, marked, deviceMtu, maxTime, timeRead, installed, owed, called, -, arp⟩ := reached.lower
    constructor
    case held => exact held
    case arp => intro eth tick latest; rw [stack]; exact arp eth tick latest
    case called => exact StackStep.keeps_linkCalled (.untouched (by rw [stack])) called
    all_goals first
      | simpa only [stack, now, mtu]
      | exact installed.of_same (by rw [stack]; exact .refl _)
  tcp := reached.tcp
  udp := { reached.udp with }
  crossed := reached.crossed
  synced := reached.synced
  linkLeft := reached.linkLeft

/-- Setting the receive limit moves nothing that a reached state reads. -/
theorem PublicReached.receiveLimit (reached : PublicReached p before model) {limit : Usize} {next : Stack p.R p.MB}
    (ran : Stack.set_receive_limit before.ifaceState.stack limit = ok next) :
    PublicReached p (before.withStack next) model := by
  have called := StackStep.keeps_linkCalled (.set_receive_limit ran) reached.lower.called
  rw [StackEffect.set_receive_limit_eq] at ran
  cases Library.ok_inj ran
  exact reached.of_same_link rfl rfl rfl
    { reached.lower with
      ready := { reached.lower.ready with }, sources := { reached.lower.sources with }, called
      held := reached.lower.held.of_same
      arp := fun eth time latest => (reached.lower.arp eth time latest).of_rows rfl rfl }
    reached.tcp { reached.udp with } reached.crossed reached.synced

end StackGlue.Poll
