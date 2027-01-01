import LinkLayer.Top.SendTo
import StackProofs.Top.Glue.PollTcpRetryLive
import StackProofs.Top.Glue.PollEgressLowerReadinessLeaves
import StackProofs.Top.Glue.PollLayerLiveHistoryParametricCore
import StackProofs.Top.Glue.PollTcpEgressConcreteAux
import StackProofs.Top.Glue.PollEgressTx
import StackProofs.Effect.Iface.Stayed
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareTcpEth

/-! # Native TCP `.Retry` branch receipts on Bare IP and Ethernet

Extracts every native operation executed when `InterfaceOf.tcp_step` returns
`.Retry` on Bare IP (`isIp = true`) or Ethernet (`isIp = false`), with no extra
lower prepare and no global quiet premise. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams (IpSend SendRefusal)
open fictionet_interface_packets (Frame)
open fictionet_layer_link (Link)
open Machines Machines.Calls
open StackDriven.Prepare (ipLayer ipTakes ipLearns linkTold networkTakes)
open StackEffect.Tx (ipMem)
open StackGlue (tcpLayer ip_prepared_refusal_eq)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-! ## Section 1: `tx_ip_header` inversion -/

private theorem tx_ip_header_inv {stack : stackOn! lm im} {req : IpSend U32 fictionet_interface_datagrams.Leading}
    {decision : layer.Sending (Frame U32) SendRefusal}
    (ran : tx.Stack.tx_ip_header lm.mem im.mem { stack with turn := .First } req = ok decision) :
    match (generalizing := false) decision with
    | .Now ipHdr =>
        Link.supports_family lm.mem stack.link req.destination = ok true ∧
        (ipLayer im).header stack.ip req = ok (.Now ipHdr, stack.ip)
    | .Later => (ipLayer im).header stack.ip req = ok (.Later, stack.ip)
    | .Never why =>
        (ipLayer im).header stack.ip req = ok (.Never why, stack.ip) ∨
        (why = .LocalNetwork ∧
          Link.supports_family lm.mem stack.link req.destination = ok false ∧
          ∃ ipHdr,
            (ipLayer im).header stack.ip req = ok (.Now ipHdr, stack.ip) ∧
            LinkEffect.v6DisabledHop stack.link req.destination ∧
            LinkEffect.v6DisabledHop stack.link ipHdr.requested.next_hop) := by
  unfold tx.Stack.tx_ip_header at ran
  obtain ⟨carried, hFam, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨ipAns, hFor, ran⟩ := Library.bind_ok_inv ran
  have hIpHdr : (ipLayer im).header stack.ip req = ok (ipAns, stack.ip) := by
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header
      (ipMem im) stack.ip req = _
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header ipMem
    rw [hFor, bind_ok]
  cases carried with
  | true =>
    simp only [↓reduceIte, ok.injEq] at ran; subst decision
    cases ipAns with
    | Now _ => exact ⟨hFam, hIpHdr⟩
    | Later => exact hIpHdr
    | Never _ => exact Or.inl hIpHdr
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ran
    cases ipAns with
    | Now ipHdr =>
      simp only [bind_ok, ↓reduceIte, ok.injEq] at ran; subst decision
      obtain ⟨hDest, hHop⟩ := ip_ready_v6_next_hop_disabled hFam hIpHdr
      exact Or.inr ⟨rfl, hFam, ipHdr, hIpHdr, hDest, hHop⟩
    | Later => simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq] at ran; subst decision; exact hIpHdr
    | Never _ => simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq] at ran; subst decision; exact Or.inl hIpHdr

/-! ## Section 2: Exhaustive native TCP `.Retry` operations on Bare IP and Ethernet -/

/-- Exhaustive native operation receipt for `InterfaceOf.tcp_step` returning
`.Retry` across Bare IP (`isIp = true`) and Ethernet (`isIp = false`), with no
extra lower prepare or global quiet premise. Unlike `prepare_udp_eth_unit`, both
`prepare_tcp_ip` and `prepare_tcp_eth` invoke `tx.Stack.tx_ip_header`, so
`.familyDisabled` occurs on both media (`isIp : Bool`). -/
inductive TcpRetryOps
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    Bool → ifaceOn! lm im → ifaceOn! lm im → fictionet_core.Time → D → D →
    Sockets → Sockets → Prop
  /-- The segment is for the host itself and IP gives it no header. -/
  | inside {isIp : Bool} {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D} {set set' : Sockets}
      (unheaded : StackEffect.Iface.TcpUnheaded tcp s set s' set')
      (devEq : dev' = dev) (txTrace : TxDeviceTrace driver ts dev [] dev')
      (netWrite : TransportRetryNetworkWrite s.stack s'.stack) :
      TcpRetryOps driver tcp udp isIp s s' ts dev dev' set set'
  | ipWait {isIp : Bool} {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
      {set set' : Sockets} {unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading)}
      {offered afterTcp : fictionet_layer_tcp.Tcp TM B G C O} {ipWaiting : StackDriven.IpState im}
      (tcpPrep : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host s.stack.last_now = ok (some unit, offered))
      (ipHdr : (ipLayer im).header s.stack.ip unit.requested = ok (.Later, s.stack.ip))
      (ipWant : (ipLayer im).want s.stack.ip s.stack.last_now unit.requested = ok ipWaiting)
      (tcpDefer : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).deferred offered s.stack.last_now = ok afterTcp)
      (ifaceEq : s' = { s with stack := { s.stack with ip := ipWaiting, turn := .Second } })
      (devEq : dev' = dev) (txTrace : TxDeviceTrace driver ts dev [] dev')
      (socketsEq : set' = { set with tcp := { set.tcp with host := afterTcp } })
      (netWrite : TransportRetryNetworkWrite s.stack s'.stack) :
      TcpRetryOps driver tcp udp isIp s s' ts dev dev' set set'
  | ipRefused {isIp : Bool} {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
      {set set' : Sockets} {unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading)}
      {offered afterTcp : fictionet_layer_tcp.Tcp TM B G C O} {why : SendRefusal}
      (tcpPrep : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host s.stack.last_now = ok (some unit, offered))
      (ipHdr : (ipLayer im).header s.stack.ip unit.requested = ok (.Never why, s.stack.ip))
      (tcpUnsent : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unsent offered s.stack.last_now why = ok afterTcp)
      (ifaceEq : s' = { s with stack := { s.stack with turn := .Second } })
      (devEq : dev' = dev) (txTrace : TxDeviceTrace driver ts dev [] dev')
      (socketsEq : set' = { set with tcp := { set.tcp with host := afterTcp } })
      (netWrite : TransportRetryNetworkWrite s.stack s'.stack)
      (away : tx.Stack.turns_back lm.mem im.mem s.stack unit.requested.destination = ok false) :
      TcpRetryOps driver tcp udp isIp s s' ts dev dev' set set'
  | familyDisabled {isIp : Bool} {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
      {set set' : Sockets} {unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading)}
      {offered afterTcp : fictionet_layer_tcp.Tcp TM B G C O} {ipHdr : layer.Header (Frame U32)}
      (tcpPrep : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host s.stack.last_now = ok (some unit, offered))
      (notCarried : Link.supports_family lm.mem s.stack.link unit.requested.destination = ok false)
      (destDisabled : LinkEffect.v6DisabledHop s.stack.link unit.requested.destination)
      (hopDisabled : LinkEffect.v6DisabledHop s.stack.link ipHdr.requested.next_hop)
      (ipReady : (ipLayer im).header s.stack.ip unit.requested = ok (.Now ipHdr, s.stack.ip))
      (txHdr : tx.Stack.tx_ip_header lm.mem im.mem { s.stack with turn := .First } unit.requested = ok (.Never .LocalNetwork))
      (tcpUnsent : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unsent offered s.stack.last_now .LocalNetwork = ok afterTcp)
      (ifaceEq : s' = { s with stack := { s.stack with turn := .Second } })
      (devEq : dev' = dev) (txTrace : TxDeviceTrace driver ts dev [] dev')
      (socketsEq : set' = { set with tcp := { set.tcp with host := afterTcp } })
      (netWrite : TransportRetryNetworkWrite s.stack s'.stack)
      (away : tx.Stack.turns_back lm.mem im.mem s.stack unit.requested.destination = ok false) :
      TcpRetryOps driver tcp udp isIp s s' ts dev dev' set set'
  | ethLinkWait {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
      {set set' : Sockets} {unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading)}
      {offered marked afterTcp : fictionet_layer_tcp.Tcp TM B G C O} {ipHdr : layer.Header (Frame U32)}
      {asked : stackOn! lm im} {token : Option U128}
      (tcpPrep : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host s.stack.last_now = ok (some unit, offered))
      (carried : Link.supports_family lm.mem s.stack.link unit.requested.destination = ok true)
      (ipReady : (ipLayer im).header s.stack.ip unit.requested = ok (.Now ipHdr, s.stack.ip))
      (sendTo : Link.send_to lm.mem s.stack.link ipHdr.requested = ok (.Later, s.stack.link))
      (linkPrep : Link.prepare_header lm.mem s.stack.link ipHdr.requested = ok (.Later, s.stack.link))
      (linkHdr : lm.takes.LayerInst.header s.stack.link ipHdr.requested = ok (.Later, s.stack.link))
      (asks : StackEffect.Tx.ask { s.stack with turn := .First } s.stack.last_now ipHdr.requested = ok asked)
      (resolving : lm.takes.LayerInst.resolving_v6 asked.link ipHdr.requested = ok (token, asked.link))
      (recorded : (match (generalizing := false) token with
        | none => ok offered
        | some hop => (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).waiting_for_v6 offered hop) = ok marked)
      (tcpDefer : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).deferred marked s.stack.last_now = ok afterTcp)
      (ifaceEq : s' = { s with stack := lookupWaitState asked .Second })
      (devEq : dev' = dev) (txTrace : TxDeviceTrace driver ts dev [] dev')
      (socketsEq : set' = { set with tcp := { set.tcp with host := afterTcp } })
      (netWrite : TransportRetryNetworkWrite s.stack s'.stack)
      (away : tx.Stack.turns_back lm.mem im.mem s.stack unit.requested.destination = ok false) :
      TcpRetryOps driver tcp udp false s s' ts dev dev' set set'
  | ethLinkRefused {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
      {set set' : Sockets} {unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading)}
      {offered afterTcp : fictionet_layer_tcp.Tcp TM B G C O} {ipHdr : layer.Header (Frame U32)}
      {why sr : SendRefusal}
      (tcpPrep : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host s.stack.last_now = ok (some unit, offered))
      (carried : Link.supports_family lm.mem s.stack.link unit.requested.destination = ok true)
      (ipReady : (ipLayer im).header s.stack.ip unit.requested = ok (.Now ipHdr, s.stack.ip))
      (sendTo : Link.send_to lm.mem s.stack.link ipHdr.requested = ok (.Never why, s.stack.link))
      (linkPrep : Link.prepare_header lm.mem s.stack.link ipHdr.requested = ok (.Never why, s.stack.link))
      (linkHdr : lm.takes.LayerInst.header s.stack.link ipHdr.requested = ok (.Never why, s.stack.link))
      (refusalMap : tx.transport_refusal why ipHdr.len = ok sr)
      (tcpUnsent : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unsent offered s.stack.last_now sr = ok afterTcp)
      (ifaceEq : s' = { s with stack := { s.stack with turn := .Second } })
      (devEq : dev' = dev) (txTrace : TxDeviceTrace driver ts dev [] dev')
      (socketsEq : set' = { set with tcp := { set.tcp with host := afterTcp } })
      (netWrite : TransportRetryNetworkWrite s.stack s'.stack)
      (away : tx.Stack.turns_back lm.mem im.mem s.stack unit.requested.destination = ok false) :
      TcpRetryOps driver tcp udp false s s' ts dev dev' set set'

/-- Bare IP (`isIp = true`) native TCP `.Retry` extraction (3-way: `.ipWait`,
`.ipRefused`, or `.familyDisabled`), with no extra lower prepare or quiet premise. -/
theorem tcp_ip_step_retry_operations
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D} {set set' : Sockets}
    (step : iface.egress.InterfaceOf.tcp_step true lm.mem im.mem driver tcp udp s ts dev set = ok (.Retry, s', dev', set')) :
    TcpRetryOps driver tcp udp true s s' ts dev dev' set set' := by
  have hNet : TransportRetryNetworkWrite s.stack s'.stack :=
    tcp_step_retry_network_write (before := ⟨s, dev, set⟩) (after := ⟨s', dev', set'⟩) step
  unfold iface.egress.InterfaceOf.tcp_step at step
  simp only [↓reduceIte] at step
  obtain ⟨⟨action, stackOut, hostOut⟩, hPrep, step⟩ := Library.bind_ok_inv step
  cases action with
  | None => cases (Library.ok_pair_inj step).1
  | Local _ =>
    obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
    cases Library.ok_inj step
    rcases (StackEffect.Iface.TurnBackTcp.of_run turned).counts with ⟨no, -⟩ | ⟨⟨no, -⟩, -⟩ <;> cases no
  | Emit _ =>
    obtain ⟨⟨sent, _, _, _⟩, _, step⟩ := Library.bind_ok_inv step
    cases sent <;> cases (Library.ok_pair_inj step).1
  | Retry =>
    have hOut := Library.ok_inj step; simp only [Prod.mk.injEq] at hOut
    obtain ⟨-, hIface, hDev, hSet⟩ := hOut
    have hDev' : dev' = dev := hDev.symm
    have hTx : TxDeviceTrace driver ts dev [] dev' := hDev'.symm ▸ .nil dev
    cases StackEffect.Tx.PrepareTcpIp.of_run hPrep with
    | later hTcpPrep found hWant hDefer =>
      cases found with
      | stays headed home =>
        subst hIface hSet; exact .inside (.waits hTcpPrep headed home hWant hDefer) hDev' hTx hNet
      | leaves hTxHdr =>
        have hInv := tx_ip_header_inv ((StackEffect.Tx.tx_ip_header_turn _ .First _).trans hTxHdr)
        exact .ipWait hTcpPrep hInv hWant hDefer hIface.symm hDev' hTx hSet.symm hNet
    | never hTcpPrep found hUnsent =>
      cases found with
      | stays headed home =>
        subst hIface hSet; exact .inside (.refused hTcpPrep headed home hUnsent) hDev' hTx hNet
      | leaves hTxHdr away =>
        replace hTxHdr := (StackEffect.Tx.tx_ip_header_turn _ .First _).trans hTxHdr
        rcases tx_ip_header_inv hTxHdr with hIpRef | ⟨rfl, hNotFam, ipHdr, hIpReady, hDestDis, hHopDis⟩
        · exact .ipRefused hTcpPrep hIpRef hUnsent hIface.symm hDev' hTx hSet.symm hNet away
        · exact .familyDisabled hTcpPrep hNotFam hDestDis hHopDis hIpReady hTxHdr hUnsent
            hIface.symm hDev' hTx hSet.symm hNet away

/-- Ethernet (`isIp = false`) native TCP `.Retry` extraction (5-way: `.ipWait`,
`.ipRefused`, `.familyDisabled`, `.ethLinkWait`, or `.ethLinkRefused`), with no
extra lower prepare or global quiet premise. -/
theorem tcp_eth_step_retry_operations
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D} {set set' : Sockets}
    (step : iface.egress.InterfaceOf.tcp_step false lm.mem im.mem driver tcp udp s ts dev set = ok (.Retry, s', dev', set')) :
    TcpRetryOps driver tcp udp false s s' ts dev dev' set set' := by
  have hNet : TransportRetryNetworkWrite s.stack s'.stack :=
    tcp_step_retry_network_write (before := ⟨s, dev, set⟩) (after := ⟨s', dev', set'⟩) step
  unfold iface.egress.InterfaceOf.tcp_step at step
  simp only [Bool.false_eq_true, ↓reduceIte] at step
  obtain ⟨⟨action, stackOut, hostOut⟩, hPrep, step⟩ := Library.bind_ok_inv step
  cases action with
  | None => cases (Library.ok_pair_inj step).1
  | Local _ =>
    obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
    cases Library.ok_inj step
    rcases (StackEffect.Iface.TurnBackTcp.of_run turned).counts with ⟨no, -⟩ | ⟨⟨no, -⟩, -⟩ <;> cases no
  | Emit _ =>
    obtain ⟨⟨sent, _, _, _⟩, _, step⟩ := Library.bind_ok_inv step
    cases sent <;> cases (Library.ok_pair_inj step).1
  | Retry =>
    have hOut := Library.ok_inj step; simp only [Prod.mk.injEq] at hOut
    obtain ⟨-, hIface, hDev, hSet⟩ := hOut
    have hDev' : dev' = dev := hDev.symm
    have hTx : TxDeviceTrace driver ts dev [] dev' := hDev'.symm ▸ .nil dev
    cases StackEffect.Tx.PrepareTcpEth.of_run hPrep with
    | later hTcpPrep found hWant hDefer =>
      cases found with
      | stays headed home =>
        subst hIface hSet; exact .inside (.waits hTcpPrep headed home hWant hDefer) hDev' hTx hNet
      | leaves hTxHdr =>
        have hInv := tx_ip_header_inv ((StackEffect.Tx.tx_ip_header_turn _ .First _).trans hTxHdr)
        exact .ipWait hTcpPrep hInv hWant hDefer hIface.symm hDev' hTx hSet.symm hNet
    | never hTcpPrep found hUnsent =>
      cases found with
      | stays headed home =>
        subst hIface hSet; exact .inside (.refused hTcpPrep headed home hUnsent) hDev' hTx hNet
      | leaves hTxHdr away =>
        replace hTxHdr := (StackEffect.Tx.tx_ip_header_turn _ .First _).trans hTxHdr
        rcases tx_ip_header_inv hTxHdr with hIpRef | ⟨rfl, hNotFam, ipHdr, hIpReady, hDestDis, hHopDis⟩
        · exact .ipRefused hTcpPrep hIpRef hUnsent hIface.symm hDev' hTx hSet.symm hNet away
        · exact .familyDisabled hTcpPrep hNotFam hDestDis hHopDis hIpReady hTxHdr hUnsent
            hIface.symm hDev' hTx hSet.symm hNet away
    | unresolved hTcpPrep hTxHdr hSendTo hDeferEth away =>
      obtain ⟨hCarried, hIpReady⟩ := tx_ip_header_inv ((StackEffect.Tx.tx_ip_header_turn _ .First _).trans hTxHdr)
      obtain ⟨rfl, hLinkPrep, hLinkHdr⟩ := LinkLayerTop.send_to_prepared hSendTo
      obtain ⟨_, _, _, asks, hResolving, hRec, hTcpDefer, rfl⟩ := tcp_defer_eth_operations hDeferEth.run
      exact .ethLinkWait hTcpPrep hCarried hIpReady hSendTo hLinkPrep hLinkHdr
        asks hResolving hRec hTcpDefer hIface.symm hDev' hTx hSet.symm hNet away
    | refused hTcpPrep hTxHdr hSendTo hMap hUnsent away =>
      obtain ⟨hCarried, hIpReady⟩ := tx_ip_header_inv ((StackEffect.Tx.tx_ip_header_turn _ .First _).trans hTxHdr)
      obtain ⟨rfl, hLinkPrep, hLinkHdr⟩ := LinkLayerTop.send_to_prepared hSendTo
      exact .ethLinkRefused hTcpPrep hCarried hIpReady hSendTo hLinkPrep hLinkHdr
        hMap hUnsent hIface.symm hDev' hTx hSet.symm hNet away

/-- Unified native TCP `.Retry` extraction across Bare IP (`isIp = true`) and
Ethernet (`isIp = false`), with no extra lower prepare or global quiet premise. -/
theorem tcp_step_retry_operations
    {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D} {set set' : Sockets}
    (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s ts dev set = ok (.Retry, s', dev', set')) :
    TcpRetryOps driver tcp udp isIp s s' ts dev dev' set set' := by
  cases isIp with
  | true => exact tcp_ip_step_retry_operations step
  | false => exact tcp_eth_step_retry_operations step

/-! ## Section 3: Joined `networkTakes` operations on arbitrary `netPending` -/

/-- Joined Link/IP `networkTakes` operation receipt matching a native TCP
`.Retry` on arbitrary `netPending`, without any extra lower prepare or global
quiet premise. -/
inductive TcpRetryNetworkOps
    (tcp : sockets.TcpMemory TM TE B G C O)
    (s s' : ifaceOn! lm im) (set set' : Sockets)
    (netPending : layer.Pending (Frame U32)) : Prop
  | deferred {unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading)}
      {offered marked afterTcp : fictionet_layer_tcp.Tcp TM B G C O} {token : Option U128}
      (tcpPrep : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host s.stack.last_now = ok (some unit, offered))
      (netHdr : (networkTakes lm im).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (.Later, ⟨s.stack.link, s.stack.ip, netPending⟩))
      (netAsked : (networkTakes lm im).LayerInst.want ⟨s.stack.link, s.stack.ip, netPending⟩ s.stack.last_now
          unit.requested = ok ⟨s'.stack.link, s'.stack.ip, netPending⟩ ∨
        (⟨s'.stack.link, s'.stack.ip, netPending⟩ : Network lm im) = ⟨s.stack.link, s.stack.ip, netPending⟩)
      (netResolving : (networkTakes lm im).LayerInst.resolving_v6 ⟨s'.stack.link, s'.stack.ip, netPending⟩ unit.requested =
        ok (token, ⟨s'.stack.link, s'.stack.ip, netPending⟩))
      (recorded : (match (generalizing := false) token with
        | none => ok offered
        | some hop => (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).waiting_for_v6 offered hop) = ok marked)
      (tcpDefer : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).deferred marked s.stack.last_now = ok afterTcp)
      (turnEq : s'.stack.turn = .Second)
      (socketsEq : set' = { set with tcp := { set.tcp with host := afterTcp } }) :
      TcpRetryNetworkOps tcp s s' set set' netPending
  | refused {unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading)}
      {offered afterTcp : fictionet_layer_tcp.Tcp TM B G C O} {reported : SendRefusal}
      (tcpPrep : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host s.stack.last_now = ok (some unit, offered))
      (netHdr : (networkTakes lm im).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (.Never reported, ⟨s.stack.link, s.stack.ip, netPending⟩))
      (tcpUnsent : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unsent offered s.stack.last_now reported = ok afterTcp)
      (linkEq : s'.stack.link = s.stack.link) (ipEq : s'.stack.ip = s.stack.ip)
      (turnEq : s'.stack.turn = .Second)
      (socketsEq : set' = { set with tcp := { set.tcp with host := afterTcp } })
      (away : tx.Stack.turns_back lm.mem im.mem s.stack unit.requested.destination = ok false) :
      TcpRetryNetworkOps tcp s s' set set' netPending

section Network

variable {tcp : sockets.TcpMemory TM TE B G C O} {s s' : ifaceOn! lm im}
  {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
  {unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading)} {offered afterTcp : fictionet_layer_tcp.Tcp TM B G C O}

/-- A segment that IP cannot head yet waits on the network. -/
private theorem network_waits {ipWaiting : StackDriven.IpState im} (netPending : layer.Pending (Frame U32))
    (hTcpPrep : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host s.stack.last_now = ok (some unit, offered))
    (hIpHdr : (ipLayer im).header s.stack.ip unit.requested = ok (.Later, s.stack.ip))
    (hIpWant : (ipLayer im).want s.stack.ip s.stack.last_now unit.requested = ok ipWaiting)
    (hTcpDefer : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).deferred offered s.stack.last_now = ok afterTcp) :
    TcpRetryNetworkOps tcp s { s with stack := { s.stack with ip := ipWaiting, turn := .Second } } set
      { set with tcp := { set.tcp with host := afterTcp } } netPending := by
  have hNetHdr : (networkTakes lm im).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
      ok (.Later, ⟨s.stack.link, s.stack.ip, netPending⟩) := by
    change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes im) (ipLayer im)
      lm.takes linkTold (ipLearns im) ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested = _
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
    rw [hIpHdr, bind_ok]; simp only [uncurry_apply_pair, bind_ok]
  have hNetWant : (networkTakes lm im).LayerInst.want ⟨s.stack.link, s.stack.ip, netPending⟩ s.stack.last_now unit.requested =
      ok ⟨s.stack.link, ipWaiting, netPending⟩ := by
    change layer.Chain.Insts.Fictionet_coreLayerLayer.want (ipTakes im) (ipLayer im)
      lm.takes linkTold (ipLearns im) ⟨s.stack.link, s.stack.ip, netPending⟩ s.stack.last_now unit.requested = _
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.want
    rw [hIpHdr, bind_ok]
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.want
      (ipMem im) s.stack.ip s.stack.last_now unit.requested = _ at hIpWant
    simp only [uncurry_apply_pair, hIpWant, bind_ok]
  have hNoRes := ip_want_keeps_resolving_v6_none (link := s.stack.link) (pending := netPending) hIpHdr hIpWant
  exact .deferred hTcpPrep hNetHdr (.inl hNetWant) hNoRes rfl hTcpDefer rfl rfl

/-- A segment that IP refuses is refused on the network. -/
private theorem network_refuses {why : SendRefusal} (netPending : layer.Pending (Frame U32))
    (hTcpPrep : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host s.stack.last_now = ok (some unit, offered))
    (hIpHdr : (ipLayer im).header s.stack.ip unit.requested = ok (.Never why, s.stack.ip))
    (hTcpUnsent : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unsent offered s.stack.last_now why = ok afterTcp)
    (away : tx.Stack.turns_back lm.mem im.mem s.stack unit.requested.destination = ok false) :
    TcpRetryNetworkOps tcp s { s with stack := { s.stack with turn := .Second } } set
      { set with tcp := { set.tcp with host := afterTcp } } netPending := by
  have hNetHdr : (networkTakes lm im).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
      ok (.Never why, ⟨s.stack.link, s.stack.ip, netPending⟩) := by
    change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes im) (ipLayer im)
      lm.takes linkTold (ipLearns im) ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested = _
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
    rw [hIpHdr, bind_ok]; simp only [uncurry_apply_pair, bind_ok]
  exact .refused hTcpPrep hNetHdr hTcpUnsent rfl rfl rfl rfl away

/-- The segment is for the host itself, and IP refuses it for its addresses or its length (`IpLayerTop.header_inside_never`).
TCP is told, and nothing else moves. -/
inductive TcpRefusedInside (tcp : sockets.TcpMemory TM TE B G C O) (s : ifaceOn! lm im) (set : Sockets) :
    ifaceOn! lm im → Sockets → Prop
  | mk {unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading)} {offered told : fictionet_layer_tcp.Tcp TM B G C O} {why}
      (prepared : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host s.stack.last_now = ok
          (some unit, offered))
      (headed : fictionet_layer_ip.Ip.header_inside (ipMem im) s.stack.ip unit.requested =
        ok (.Never why))
      (home : tx.Stack.turns_back lm.mem im.mem s.stack unit.requested.destination = ok true)
      (unsent : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unsent offered s.stack.last_now why = ok told) :
      TcpRefusedInside tcp s set { s with stack := { s.stack with turn := .Second } }
        { set with tcp := { set.tcp with host := told } }

/-- A segment for the host itself that gets no header is refused, or it waits as the network would have it wait. -/
theorem TcpUnheaded.network (unheaded : StackEffect.Iface.TcpUnheaded tcp s set s' set')
    (outside : ∀ {rq}, fictionet_layer_ip.Ip.header_inside (ipMem im) s.stack.ip rq = ok .Later →
      (ipLayer im).header s.stack.ip rq = ok (.Later, s.stack.ip)) (netPending : layer.Pending (Frame U32)) :
    TcpRefusedInside tcp s set s' set' ∨ TcpRetryNetworkOps tcp s s' set set' netPending := by
  cases unheaded with
  | waits offered headed home asked deferred =>
    exact .inr (network_waits netPending offered (outside headed) asked deferred)
  | refused offered headed home unsent => exact .inl (.mk offered headed home unsent)

end Network

/-- Map every `TcpRetryOps` branch of a segment for the link to its exact joined
`(networkTakes im).LayerInst.{header,want,resolving_v6}` operations on
`⟨s.stack.link, s.stack.ip, netPending⟩` for arbitrary `netPending`. No lower
prepare or global quiet premise is assumed; the IP header-length bound is only
consulted on Ethernet link refusals. -/
theorem tcp_retry_network_operations
    {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D} {set set' : Sockets}
    (ops : TcpRetryOps driver tcp udp isIp s s' ts dev dev' set set')
    (netPending : layer.Pending (Frame U32))
    (ipHeaderBound : isIp = false → ∀ req (hdr : layer.Header (Frame U32)),
      (ipLayer im).header s.stack.ip req = ok (.Now hdr, s.stack.ip) → hdr.len.val ≤ U32.max) :
    StackEffect.Iface.TcpUnheaded tcp s set s' set' ∨ TcpRetryNetworkOps tcp s s' set set' netPending := by
  cases ops with
  | inside unheaded => exact .inl unheaded
  | ipWait hTcpPrep hIpHdr hIpWant hTcpDefer hIfaceEq _ _ hSetEq _ =>
    subst hIfaceEq hSetEq; exact .inr (network_waits netPending hTcpPrep hIpHdr hIpWant hTcpDefer)
  | ipRefused hTcpPrep hIpHdr hTcpUnsent hIfaceEq _ _ hSetEq _ away =>
    subst hIfaceEq hSetEq; exact .inr (network_refuses netPending hTcpPrep hIpHdr hTcpUnsent away)
  | @familyDisabled _ _ _ _ _ _ _ _ unit _ _ ipHdr hTcpPrep _ _ hHopDis hIpReady _ hTcpUnsent
      hIfaceEq _ _ hSetEq _ away =>
    have hLinkHdr := LinkLayerTop.header_refused (mem := lm.mem) (.disabledV6 hHopDis)
    have hFwd : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.forward_prepared_refusal
        (ipMem im) s.stack.ip .LocalNetwork ipHdr.len = ok .LocalNetwork := rfl
    have hNetHdr : (networkTakes lm im).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (.Never .LocalNetwork, ⟨s.stack.link, s.stack.ip, netPending⟩) := by
      change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes im) (ipLayer im)
        lm.takes linkTold (ipLearns im) ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested = _
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
      rw [hIpReady, bind_ok]
      simp only [uncurry_apply_pair, hLinkHdr, bind_ok, hFwd]
    rw [hIfaceEq]; exact .inr <| .refused hTcpPrep hNetHdr hTcpUnsent rfl rfl rfl hSetEq away
  | @ethLinkWait _ _ _ _ _ _ _ unit _ _ _ ipHdr asked token hTcpPrep _ hIpReady _ _ hLinkHdr
      asks hResolving hRec hTcpDefer hIfaceEq _ _ hSetEq _ =>
    have hNetHdr : (networkTakes lm im).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (.Later, ⟨s.stack.link, s.stack.ip, netPending⟩) := by
      change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes im) (ipLayer im)
        lm.takes linkTold (ipLearns im) ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested = _
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
      rw [hIpReady, bind_ok]
      change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        lm.mem s.stack.link ipHdr.requested = _ at hLinkHdr
      simp only [hLinkHdr, uncurry_apply_pair, bind_ok]
    have hNetAsked : (networkTakes lm im).LayerInst.want ⟨s.stack.link, s.stack.ip, netPending⟩ s.stack.last_now
          unit.requested = ok ⟨asked.link, asked.ip, netPending⟩ ∨
        (⟨asked.link, asked.ip, netPending⟩ : Network lm im) = ⟨s.stack.link, s.stack.ip, netPending⟩ := by
      rcases StackEffect.Tx.ask_ran asks with ⟨_, hLinkWant, rfl⟩ | rfl
      · left
        change layer.Chain.Insts.Fictionet_coreLayerLayer.want (ipTakes im) (ipLayer im)
          lm.takes linkTold (ipLearns im) ⟨s.stack.link, s.stack.ip, netPending⟩ s.stack.last_now unit.requested = _
        unfold layer.Chain.Insts.Fictionet_coreLayerLayer.want
        rw [hIpReady, bind_ok, uncurry_apply_pair]
        simp only [hLinkWant, bind_ok]
      · exact .inr rfl
    have sameIp : asked.ip = s.stack.ip := by rw [StackEffect.Tx.ask_frame asks]
    have hNetRes : (networkTakes lm im).LayerInst.resolving_v6
        ⟨asked.link, asked.ip, netPending⟩ unit.requested =
        ok (token, ⟨asked.link, asked.ip, netPending⟩) := by
      rw [sameIp]
      change layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6 (ipTakes im) (ipLayer im)
        lm.takes linkTold (ipLearns im) ⟨asked.link, s.stack.ip, netPending⟩ unit.requested = _
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6
      rw [hIpReady, bind_ok]
      change (do
        let (tok, l) ← lm.takes.LayerInst.resolving_v6 asked.link ipHdr.requested
        ok (tok, (⟨l, s.stack.ip, netPending⟩ :
          layer.Chain _ _ (IpSend U32 fictionet_interface_datagrams.Leading) (Frame U32) SendRefusal))) =
        ok (token, ⟨asked.link, s.stack.ip, netPending⟩)
      rw [hResolving, bind_ok]; rfl
    rw [hIfaceEq]; exact .inr <| .deferred hTcpPrep hNetHdr hNetAsked hNetRes hRec hTcpDefer rfl hSetEq
  | @ethLinkRefused _ _ _ _ _ _ _ unit _ _ ipHdr why sr hTcpPrep _ hIpReady _ _ hLinkHdr
      hMap hTcpUnsent hIfaceEq _ _ hSetEq _ away =>
    have hFits : ipHdr.len.val ≤ U32.max := ipHeaderBound rfl unit.requested ipHdr hIpReady
    have hConv := ip_prepared_refusal_eq s.stack.ip why ipHdr.len hFits
    have hNetHdr : (networkTakes lm im).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (.Never sr, ⟨s.stack.link, s.stack.ip, netPending⟩) := by
      change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes im) (ipLayer im)
        lm.takes linkTold (ipLearns im) ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested = _
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
      rw [hIpReady, bind_ok]
      change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        lm.mem s.stack.link ipHdr.requested = _ at hLinkHdr
      simp only [hLinkHdr, hConv, hMap, uncurry_apply_pair, bind_ok]
    rw [hIfaceEq]; exact .inr <| .refused hTcpPrep hNetHdr hTcpUnsent rfl rfl rfl hSetEq away

/-! ## Section 4: Framing, network history, and single-following `lower_step` handoff -/

/-- Bundled native framing, readiness, device-invariance, and offer witness for
any `InterfaceOf.tcp_step` `.Retry` on Bare IP or Ethernet, with no extra lower
prepare or global quiet premise. -/
theorem tcp_step_retry_frame_and_handoff_state
    {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D} {set set' : Sockets}
    (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s ts dev set = ok (.Retry, s', dev', set')) :
    TransportRetryNetworkWrite s.stack s'.stack ∧
    dev' = dev ∧ TxDeviceTrace driver ts dev [] dev' ∧
    s' = { s with stack := s'.stack } ∧ s'.now = s.now ∧
    s'.stack.last_now = s.stack.last_now ∧ s'.stack.turn = .Second ∧
    set' = { set with tcp := { set.tcp with host := set'.tcp.host } } ∧
    (LowerStackReady s.stack → LowerStackReady s'.stack) ∧
    (∃ unit offered,
      (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host s.stack.last_now =
        ok (some unit, offered)) := by
  have hReady : LowerStackReady s.stack → LowerStackReady s'.stack :=
    fun hr => (tcp_step_retry_ready isIp driver tcp udp step hr).1
  cases tcp_step_retry_operations step with
  | inside unheaded hDev hTx hNet =>
    cases unheaded with
    | waits hPrep | refused hPrep => exact ⟨hNet, hDev, hTx, rfl, rfl, rfl, rfl, rfl, hReady, ⟨_, _, hPrep⟩⟩
  | ipWait hPrep _ _ _ hIface hDev hTx hSet hNet =>
    subst hIface hDev hSet; exact ⟨hNet, rfl, hTx, rfl, rfl, rfl, rfl, rfl, hReady, ⟨_, _, hPrep⟩⟩
  | ipRefused hPrep _ _ hIface hDev hTx hSet hNet _ =>
    subst hIface hDev hSet; exact ⟨hNet, rfl, hTx, rfl, rfl, rfl, rfl, rfl, hReady, ⟨_, _, hPrep⟩⟩
  | familyDisabled hPrep _ _ _ _ _ _ hIface hDev hTx hSet hNet =>
    subst hIface hDev hSet; exact ⟨hNet, rfl, hTx, rfl, rfl, rfl, rfl, rfl, hReady, ⟨_, _, hPrep⟩⟩
  | ethLinkWait hPrep _ _ _ _ _ asks _ _ _ hIface hDev hTx hSet hNet =>
    subst hIface hDev hSet
    exact ⟨hNet, rfl, hTx, rfl, rfl, (congrArg Stack.last_now (StackEffect.Tx.ask_frame asks) :), rfl, rfl, hReady,
      ⟨_, _, hPrep⟩⟩
  | ethLinkRefused hPrep _ _ _ _ _ _ _ hIface hDev hTx hSet hNet =>
    subst hIface hDev hSet; exact ⟨hNet, rfl, hTx, rfl, rfl, rfl, rfl, rfl, hReady, ⟨_, _, hPrep⟩⟩

end StackGlue.Poll
