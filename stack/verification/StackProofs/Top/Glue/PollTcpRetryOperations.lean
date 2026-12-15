import StackProofs.Top.Glue.PollTcpRetryLive
import StackProofs.Top.Glue.PollEgressLowerReadinessLeaves
import StackProofs.Top.Glue.PollEgressNetworkHistory
import StackProofs.Top.Glue.PollAddressedTransportReplay
import StackProofs.Top.Glue.PollTcpEgressConcreteAux
import StackProofs.Top.Glue.PollEgressTx

/-! # Native TCP `.Retry` branch receipts on Bare IP and Ethernet

Extracts every native operation executed when `InterfaceOf.tcp_step` returns
`.Retry` on Bare IP (`isIp = true`) or Ethernet (`isIp = false`), with no extra
lower prepare and no global quiet premise. Reuses `tcp_step_retry_network_write`,
`TransportRetryNetworkWrite.keeps_network_history`, `tcp_step_retry_ready`,
`link_prepare_nonready_keeps_link`, `ip_ready_v6_next_hop_disabled`,
`ip_want_keeps_resolving_v6_none`, `ip_prepared_refusal_eq`, and
`lower_step_replay_after_transport_retry`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend SendRefusal)
open fictionet_interface_packets (Frame)
open fictionet_layer_link (Link)
open Machines Machines.Calls
open StackDriven.Prepare (ipLayer ipTakes ipLearns linkTakes linkTold networkTakes)
open StackEffect.Tx (ipMem linkMem)
open StackGlue (tcpLayer ip_prepared_refusal_eq)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

/-! ## Section 1: Public Ethernet deferral unpacking and `tx_ip_header` inversion -/

/-- Unpack `tx.Stack.defer_tcp_eth` into its exact Link `want`, read-only
`resolving_v6` query, conditional TCP `waiting_for_v6` write, TCP `deferred`
write, and cached `link_due` + `turn := .Second` update. -/
theorem tcp_defer_eth_operations
    {tcp : fictionet_layer_tcp.memory.Memory TM B G C O}
    {stack next : Stack R MB} {offered after : fictionet_layer_tcp.Tcp TM B G C O}
    {tick : U64} {frame : Frame U32}
    (returned : tx.Stack.defer_tcp_eth tcp stack offered tick frame = ok (next, after)) :
    ∃ waiting token marked,
      linkTakes.LayerInst.want stack.link tick frame = ok waiting ∧
      linkTakes.LayerInst.resolving_v6 waiting frame = ok (token, waiting) ∧
      (match (generalizing := false) token with
        | none => ok offered
        | some hop => (tcpLayer tcp).waiting_for_v6 offered hop) = ok marked ∧
      (tcpLayer tcp).deferred marked tick = ok after ∧
      next = { stack with
        link := waiting
        turn := .Second
        link_due := if waiting.due < waiting.arp_due then waiting.due else waiting.arp_due } := by
  unfold tx.Stack.defer_tcp_eth at returned
  obtain ⟨waiting, hWant, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨token, resolved⟩, hRead, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨answer, hResolving, _⟩ := LinkEffect.resolving_v6_read waiting frame
  obtain ⟨hTok, hLink⟩ := Prod.mk.inj (Library.ok_inj (hRead.symm.trans hResolving))
  subst answer; subst resolved
  obtain ⟨marked, hRec, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨cached, hSync, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨deferred, hWrote, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨hStackEq, hTcpEq⟩ := Prod.mk.inj (Library.ok_inj returned)
  subst deferred
  have hCache : cached = { stack with
      link := waiting
      link_due := if waiting.due < waiting.arp_due then waiting.due else waiting.arp_due } := by
    unfold Stack.sync_link_due at hSync
    by_cases hEarlier : waiting.due < waiting.arp_due <;>
      simp only [hEarlier, ↓reduceIte] at hSync ⊢ <;> exact (Library.ok_inj hSync).symm
  refine ⟨waiting, token, marked, hWant, hRead, hRec, hWrote, ?_⟩
  exact hStackEq.symm.trans (congrArg (fun st : Stack R MB => { st with turn := .Second }) hCache)

private theorem tx_ip_header_inv {stack : Stack R MB} {req : IpSend U32 Unit}
    {decision : layer.Sending (Frame U32) SendRefusal}
    (ran : tx.Stack.tx_ip_header { stack with turn := .First } req = ok decision) :
    match decision with
    | .Now ipHdr =>
        Link.supports_family linkMem stack.link req.destination = ok true ∧
        (ipLayer R MB).header stack.ip req = ok (.Now ipHdr, stack.ip)
    | .Later => (ipLayer R MB).header stack.ip req = ok (.Later, stack.ip)
    | .Never why =>
        (ipLayer R MB).header stack.ip req = ok (.Never why, stack.ip) ∨
        (why = .LocalNetwork ∧
          Link.supports_family linkMem stack.link req.destination = ok false ∧
          ∃ ipHdr,
            (ipLayer R MB).header stack.ip req = ok (.Now ipHdr, stack.ip) ∧
            LinkEffect.v6DisabledHop stack.link req.destination ∧
            LinkEffect.v6DisabledHop stack.link ipHdr.requested.next_hop) := by
  have unitOptions : { req with options := () } = req := by
    cases req with | mk _ _ _ _ _ _ opts _ _ _ => cases opts; rfl
  unfold tx.Stack.tx_ip_header at ran
  rw [unitOptions] at ran
  obtain ⟨carried, hFam, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨ipAns, hFor, ran⟩ := Library.bind_ok_inv ran
  have hIpHdr : (ipLayer R MB).header stack.ip req = ok (ipAns, stack.ip) := by
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      (ipMem R MB) stack.ip req = _
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header ipMem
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
    Bool → iface.InterfaceOf R MB → iface.InterfaceOf R MB → time.Instant → D → D →
    Sockets → Sockets → Prop
  | ipWait {isIp : Bool} {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
      {set set' : Sockets} {unit : layer.Header (IpSend U32 Unit)}
      {offered afterTcp : fictionet_layer_tcp.Tcp TM B G C O} {ipWaiting : StackDriven.IpState R MB}
      (tcpPrep : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host s.stack.last_now = ok (some unit, offered))
      (ipHdr : (ipLayer R MB).header s.stack.ip unit.requested = ok (.Later, s.stack.ip))
      (ipWant : (ipLayer R MB).want s.stack.ip s.stack.last_now unit.requested = ok ipWaiting)
      (tcpDefer : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).deferred offered s.stack.last_now = ok afterTcp)
      (ifaceEq : s' = { s with stack := { s.stack with ip := ipWaiting, turn := .Second } })
      (devEq : dev' = dev) (txTrace : TxDeviceTrace driver ts dev [] dev')
      (socketsEq : set' = { set with tcp := { set.tcp with host := afterTcp } })
      (netWrite : TransportRetryNetworkWrite s.stack s'.stack) :
      TcpRetryOps driver tcp udp isIp s s' ts dev dev' set set'
  | ipRefused {isIp : Bool} {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
      {set set' : Sockets} {unit : layer.Header (IpSend U32 Unit)}
      {offered afterTcp : fictionet_layer_tcp.Tcp TM B G C O} {why : SendRefusal}
      (tcpPrep : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host s.stack.last_now = ok (some unit, offered))
      (ipHdr : (ipLayer R MB).header s.stack.ip unit.requested = ok (.Never why, s.stack.ip))
      (tcpUnsent : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unsent offered s.stack.last_now why = ok afterTcp)
      (ifaceEq : s' = { s with stack := { s.stack with turn := .Second } })
      (devEq : dev' = dev) (txTrace : TxDeviceTrace driver ts dev [] dev')
      (socketsEq : set' = { set with tcp := { set.tcp with host := afterTcp } })
      (netWrite : TransportRetryNetworkWrite s.stack s'.stack) :
      TcpRetryOps driver tcp udp isIp s s' ts dev dev' set set'
  | familyDisabled {isIp : Bool} {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
      {set set' : Sockets} {unit : layer.Header (IpSend U32 Unit)}
      {offered afterTcp : fictionet_layer_tcp.Tcp TM B G C O} {ipHdr : layer.Header (Frame U32)}
      (tcpPrep : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host s.stack.last_now = ok (some unit, offered))
      (notCarried : Link.supports_family linkMem s.stack.link unit.requested.destination = ok false)
      (destDisabled : LinkEffect.v6DisabledHop s.stack.link unit.requested.destination)
      (hopDisabled : LinkEffect.v6DisabledHop s.stack.link ipHdr.requested.next_hop)
      (ipReady : (ipLayer R MB).header s.stack.ip unit.requested = ok (.Now ipHdr, s.stack.ip))
      (txHdr : tx.Stack.tx_ip_header { s.stack with turn := .First } unit.requested = ok (.Never .LocalNetwork))
      (tcpUnsent : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unsent offered s.stack.last_now .LocalNetwork = ok afterTcp)
      (ifaceEq : s' = { s with stack := { s.stack with turn := .Second } })
      (devEq : dev' = dev) (txTrace : TxDeviceTrace driver ts dev [] dev')
      (socketsEq : set' = { set with tcp := { set.tcp with host := afterTcp } })
      (netWrite : TransportRetryNetworkWrite s.stack s'.stack) :
      TcpRetryOps driver tcp udp isIp s s' ts dev dev' set set'
  | ethLinkWait {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
      {set set' : Sockets} {unit : layer.Header (IpSend U32 Unit)}
      {offered marked afterTcp : fictionet_layer_tcp.Tcp TM B G C O} {ipHdr : layer.Header (Frame U32)}
      {linkWaiting : StackDriven.LinkState} {token : Option U64}
      (tcpPrep : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host s.stack.last_now = ok (some unit, offered))
      (carried : Link.supports_family linkMem s.stack.link unit.requested.destination = ok true)
      (ipReady : (ipLayer R MB).header s.stack.ip unit.requested = ok (.Now ipHdr, s.stack.ip))
      (sendTo : Link.send_to linkMem s.stack.link ipHdr.requested = ok (.Later, s.stack.link))
      (linkPrep : Link.prepare_header linkMem s.stack.link ipHdr.requested = ok (.Later, s.stack.link))
      (linkHdr : linkTakes.LayerInst.header s.stack.link ipHdr.requested = ok (.Later, s.stack.link))
      (linkWant : linkTakes.LayerInst.want s.stack.link s.stack.last_now ipHdr.requested = ok linkWaiting)
      (resolving : linkTakes.LayerInst.resolving_v6 linkWaiting ipHdr.requested = ok (token, linkWaiting))
      (recorded : (match (generalizing := false) token with
        | none => ok offered
        | some hop => (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).waiting_for_v6 offered hop) = ok marked)
      (tcpDefer : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).deferred marked s.stack.last_now = ok afterTcp)
      (ifaceEq : s' = { s with stack := { s.stack with
        link := linkWaiting, turn := .Second,
        link_due := if linkWaiting.due < linkWaiting.arp_due then linkWaiting.due else linkWaiting.arp_due } })
      (devEq : dev' = dev) (txTrace : TxDeviceTrace driver ts dev [] dev')
      (socketsEq : set' = { set with tcp := { set.tcp with host := afterTcp } })
      (netWrite : TransportRetryNetworkWrite s.stack s'.stack) :
      TcpRetryOps driver tcp udp false s s' ts dev dev' set set'
  | ethLinkRefused {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
      {set set' : Sockets} {unit : layer.Header (IpSend U32 Unit)}
      {offered afterTcp : fictionet_layer_tcp.Tcp TM B G C O} {ipHdr : layer.Header (Frame U32)}
      {why sr : SendRefusal}
      (tcpPrep : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host s.stack.last_now = ok (some unit, offered))
      (carried : Link.supports_family linkMem s.stack.link unit.requested.destination = ok true)
      (ipReady : (ipLayer R MB).header s.stack.ip unit.requested = ok (.Now ipHdr, s.stack.ip))
      (sendTo : Link.send_to linkMem s.stack.link ipHdr.requested = ok (.Never why, s.stack.link))
      (linkPrep : Link.prepare_header linkMem s.stack.link ipHdr.requested = ok (.Never why, s.stack.link))
      (linkHdr : linkTakes.LayerInst.header s.stack.link ipHdr.requested = ok (.Never why, s.stack.link))
      (refusalMap : tx.transport_refusal why ipHdr.len = ok sr)
      (tcpUnsent : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unsent offered s.stack.last_now sr = ok afterTcp)
      (ifaceEq : s' = { s with stack := { s.stack with turn := .Second } })
      (devEq : dev' = dev) (txTrace : TxDeviceTrace driver ts dev [] dev')
      (socketsEq : set' = { set with tcp := { set.tcp with host := afterTcp } })
      (netWrite : TransportRetryNetworkWrite s.stack s'.stack) :
      TcpRetryOps driver tcp udp false s s' ts dev dev' set set'

/-- Bare IP (`isIp = true`) native TCP `.Retry` extraction (3-way: `.ipWait`,
`.ipRefused`, or `.familyDisabled`), with no extra lower prepare or quiet premise. -/
theorem tcp_ip_step_retry_operations
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D} {set set' : Sockets}
    (step : iface.egress.InterfaceOf.tcp_step true driver tcp udp s ts dev set = ok (.Retry, s', dev', set')) :
    TcpRetryOps driver tcp udp true s s' ts dev dev' set set' := by
  have hNet : TransportRetryNetworkWrite s.stack s'.stack :=
    tcp_step_retry_network_write (before := ⟨s, dev, set⟩) (after := ⟨s', dev', set'⟩) step
  unfold iface.egress.InterfaceOf.tcp_step at step
  simp only [↓reduceIte] at step
  obtain ⟨⟨action, stackOut, hostOut⟩, hPrep, step⟩ := Library.bind_ok_inv step
  cases action with
  | None => cases (Library.ok_pair_inj step).1
  | Emit _ =>
    obtain ⟨⟨sent, _, _, _⟩, _, step⟩ := Library.bind_ok_inv step
    cases sent <;> cases (Library.ok_pair_inj step).1
  | Retry =>
    have hOut := Library.ok_inj step; simp only [Prod.mk.injEq] at hOut
    obtain ⟨-, hIface, hDev, hSet⟩ := hOut
    have hDev' : dev' = dev := hDev.symm
    have hTx : TxDeviceTrace driver ts dev [] dev' := hDev'.symm ▸ .nil dev
    unfold tx.Stack.prepare_tcp_ip at hPrep
    obtain ⟨⟨offer, offered⟩, hTcpPrep, hPrep⟩ := Library.bind_ok_inv hPrep
    cases offer with
    | none => cases (Library.ok_pair_inj hPrep).1
    | some unit =>
      obtain ⟨decision, hTxHdr, hPrep⟩ := Library.bind_ok_inv hPrep
      have hInv := tx_ip_header_inv hTxHdr
      cases decision with
      | Now _ =>
        obtain ⟨_, _, hPrep⟩ := Library.bind_ok_inv hPrep
        cases (Library.ok_pair_inj hPrep).1
      | Later =>
        obtain ⟨ipWaiting, hWant, hPrep⟩ := Library.bind_ok_inv hPrep
        obtain ⟨afterTcp, hDefer, hPrep⟩ := Library.bind_ok_inv hPrep
        have hRes := Library.ok_inj hPrep; simp only [Prod.mk.injEq] at hRes
        obtain ⟨-, rfl, rfl⟩ := hRes
        exact .ipWait hTcpPrep hInv hWant hDefer hIface.symm hDev' hTx hSet.symm hNet
      | Never why =>
        obtain ⟨afterTcp, hUnsent, hPrep⟩ := Library.bind_ok_inv hPrep
        have hRes := Library.ok_inj hPrep; simp only [Prod.mk.injEq] at hRes
        obtain ⟨-, rfl, rfl⟩ := hRes
        rcases hInv with hIpRef | ⟨rfl, hNotFam, ipHdr, hIpReady, hDestDis, hHopDis⟩
        · exact .ipRefused hTcpPrep hIpRef hUnsent hIface.symm hDev' hTx hSet.symm hNet
        · exact .familyDisabled hTcpPrep hNotFam hDestDis hHopDis hIpReady hTxHdr hUnsent
            hIface.symm hDev' hTx hSet.symm hNet

/-- Ethernet (`isIp = false`) native TCP `.Retry` extraction (5-way: `.ipWait`,
`.ipRefused`, `.familyDisabled`, `.ethLinkWait`, or `.ethLinkRefused`), with no
extra lower prepare or global quiet premise. -/
theorem tcp_eth_step_retry_operations
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D} {set set' : Sockets}
    (step : iface.egress.InterfaceOf.tcp_step false driver tcp udp s ts dev set = ok (.Retry, s', dev', set')) :
    TcpRetryOps driver tcp udp false s s' ts dev dev' set set' := by
  have hNet : TransportRetryNetworkWrite s.stack s'.stack :=
    tcp_step_retry_network_write (before := ⟨s, dev, set⟩) (after := ⟨s', dev', set'⟩) step
  unfold iface.egress.InterfaceOf.tcp_step at step
  simp only [Bool.false_eq_true, ↓reduceIte] at step
  obtain ⟨⟨action, stackOut, hostOut⟩, hPrep, step⟩ := Library.bind_ok_inv step
  cases action with
  | None => cases (Library.ok_pair_inj step).1
  | Emit _ =>
    obtain ⟨⟨sent, _, _, _⟩, _, step⟩ := Library.bind_ok_inv step
    cases sent <;> cases (Library.ok_pair_inj step).1
  | Retry =>
    have hOut := Library.ok_inj step; simp only [Prod.mk.injEq] at hOut
    obtain ⟨-, hIface, hDev, hSet⟩ := hOut
    have hDev' : dev' = dev := hDev.symm
    have hTx : TxDeviceTrace driver ts dev [] dev' := hDev'.symm ▸ .nil dev
    unfold tx.Stack.prepare_tcp_eth at hPrep
    obtain ⟨⟨offer, offered⟩, hTcpPrep, hPrep⟩ := Library.bind_ok_inv hPrep
    cases offer with
    | none => cases (Library.ok_pair_inj hPrep).1
    | some unit =>
      obtain ⟨decision, hTxHdr, hPrep⟩ := Library.bind_ok_inv hPrep
      have hInv := tx_ip_header_inv hTxHdr
      cases decision with
      | Later =>
        obtain ⟨ipWaiting, hWant, hPrep⟩ := Library.bind_ok_inv hPrep
        obtain ⟨afterTcp, hDefer, hPrep⟩ := Library.bind_ok_inv hPrep
        have hRes := Library.ok_inj hPrep; simp only [Prod.mk.injEq] at hRes
        obtain ⟨-, rfl, rfl⟩ := hRes
        exact .ipWait hTcpPrep hInv hWant hDefer hIface.symm hDev' hTx hSet.symm hNet
      | Never why =>
        obtain ⟨afterTcp, hUnsent, hPrep⟩ := Library.bind_ok_inv hPrep
        have hRes := Library.ok_inj hPrep; simp only [Prod.mk.injEq] at hRes
        obtain ⟨-, rfl, rfl⟩ := hRes
        rcases hInv with hIpRef | ⟨rfl, hNotFam, ipHdr, hIpReady, hDestDis, hHopDis⟩
        · exact .ipRefused hTcpPrep hIpRef hUnsent hIface.symm hDev' hTx hSet.symm hNet
        · exact .familyDisabled hTcpPrep hNotFam hDestDis hHopDis hIpReady hTxHdr hUnsent
            hIface.symm hDev' hTx hSet.symm hNet
      | Now ipHdr =>
        obtain ⟨hCarried, hIpReady⟩ := hInv
        obtain ⟨⟨st, linkAfter⟩, hSendTo, hPrep⟩ := Library.bind_ok_inv hPrep
        have hSendTo' : Link.send_to linkMem s.stack.link ipHdr.requested = ok (st, linkAfter) := hSendTo
        unfold Link.send_to at hSendTo
        obtain ⟨⟨linkAns, linkWritten⟩, hLinkPrep, hSendTail⟩ := Library.bind_ok_inv hSendTo
        cases linkAns with
        | Now _ =>
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hSendTail
          obtain ⟨_, _, hPrep⟩ := Library.bind_ok_inv hPrep
          obtain ⟨_, _, hPrep⟩ := Library.bind_ok_inv hPrep
          split at hPrep <;> cases (Library.ok_pair_inj hPrep).1
        | Later =>
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hSendTail
          have hSameLink := link_prepare_nonready_keeps_link (fun _ eq => by cases eq) hLinkPrep
          subst linkWritten
          have hLinkHdr :=
            (LinkEffect.send_to_header linkMem s.stack.link ipHdr.requested .Later s.stack.link hLinkPrep).2
          obtain ⟨⟨stOut, tcpOut⟩, hDeferEth, hPrep⟩ := Library.bind_ok_inv hPrep
          have hRes := Library.ok_inj hPrep; simp only [Prod.mk.injEq] at hRes
          obtain ⟨-, rfl, rfl⟩ := hRes
          obtain ⟨linkWaiting, token, marked, hLinkWant, hResolving, hRec, hTcpDefer, hStEq⟩ :=
            tcp_defer_eth_operations hDeferEth
          have hIfaceEq : s' = { s with stack := { s.stack with
              link := linkWaiting, turn := .Second,
              link_due := if linkWaiting.due < linkWaiting.arp_due then linkWaiting.due else linkWaiting.arp_due } } := by
            rw [← hIface, hStEq]
          exact .ethLinkWait hTcpPrep hCarried hIpReady hSendTo' hLinkPrep hLinkHdr
            hLinkWant hResolving hRec hTcpDefer hIfaceEq hDev' hTx hSet.symm hNet
        | Never why =>
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hSendTail
          have hSameLink := link_prepare_nonready_keeps_link (fun _ eq => by cases eq) hLinkPrep
          subst linkWritten
          have hLinkHdr :=
            (LinkEffect.send_to_header linkMem s.stack.link ipHdr.requested (.Never why) s.stack.link hLinkPrep).2
          obtain ⟨sr, hMap, hPrep⟩ := Library.bind_ok_inv hPrep
          obtain ⟨afterTcp, hUnsent, hPrep⟩ := Library.bind_ok_inv hPrep
          have hRes := Library.ok_inj hPrep; simp only [Prod.mk.injEq] at hRes
          obtain ⟨-, rfl, rfl⟩ := hRes
          exact .ethLinkRefused hTcpPrep hCarried hIpReady hSendTo' hLinkPrep hLinkHdr
            hMap hUnsent hIface.symm hDev' hTx hSet.symm hNet

/-- Unified native TCP `.Retry` extraction across Bare IP (`isIp = true`) and
Ethernet (`isIp = false`), with no extra lower prepare or global quiet premise. -/
theorem tcp_step_retry_operations
    {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D} {set set' : Sockets}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s ts dev set = ok (.Retry, s', dev', set')) :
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
    (s s' : iface.InterfaceOf R MB) (set set' : Sockets)
    (netPending : layer.Pending (Frame U32)) : Prop
  | deferred {unit : layer.Header (IpSend U32 Unit)}
      {offered marked afterTcp : fictionet_layer_tcp.Tcp TM B G C O} {token : Option U64}
      (tcpPrep : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host s.stack.last_now = ok (some unit, offered))
      (netHdr : (networkTakes R MB).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (.Later, ⟨s.stack.link, s.stack.ip, netPending⟩))
      (netWant : (networkTakes R MB).LayerInst.want ⟨s.stack.link, s.stack.ip, netPending⟩ s.stack.last_now unit.requested =
        ok ⟨s'.stack.link, s'.stack.ip, netPending⟩)
      (netResolving : (networkTakes R MB).LayerInst.resolving_v6 ⟨s'.stack.link, s'.stack.ip, netPending⟩ unit.requested =
        ok (token, ⟨s'.stack.link, s'.stack.ip, netPending⟩))
      (recorded : (match (generalizing := false) token with
        | none => ok offered
        | some hop => (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).waiting_for_v6 offered hop) = ok marked)
      (tcpDefer : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).deferred marked s.stack.last_now = ok afterTcp)
      (turnEq : s'.stack.turn = .Second)
      (socketsEq : set' = { set with tcp := { set.tcp with host := afterTcp } }) :
      TcpRetryNetworkOps tcp s s' set set' netPending
  | refused {unit : layer.Header (IpSend U32 Unit)}
      {offered afterTcp : fictionet_layer_tcp.Tcp TM B G C O} {reported : SendRefusal}
      (tcpPrep : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host s.stack.last_now = ok (some unit, offered))
      (netHdr : (networkTakes R MB).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (.Never reported, ⟨s.stack.link, s.stack.ip, netPending⟩))
      (tcpUnsent : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unsent offered s.stack.last_now reported = ok afterTcp)
      (linkEq : s'.stack.link = s.stack.link) (ipEq : s'.stack.ip = s.stack.ip)
      (turnEq : s'.stack.turn = .Second)
      (socketsEq : set' = { set with tcp := { set.tcp with host := afterTcp } }) :
      TcpRetryNetworkOps tcp s s' set set' netPending

/-- Map every `TcpRetryOps` branch to its exact joined
`(networkTakes R MB).LayerInst.{header,want,resolving_v6}` operations on
`⟨s.stack.link, s.stack.ip, netPending⟩` for arbitrary `netPending`. No lower
prepare or global quiet premise is assumed; the IP header-length bound is only
consulted on Ethernet link refusals. -/
theorem tcp_retry_network_operations
    {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D} {set set' : Sockets}
    (ops : TcpRetryOps driver tcp udp isIp s s' ts dev dev' set set')
    (netPending : layer.Pending (Frame U32))
    (ipHeaderBound : isIp = false → ∀ req (hdr : layer.Header (Frame U32)),
      (ipLayer R MB).header s.stack.ip req = ok (.Now hdr, s.stack.ip) → hdr.len.val ≤ U32.max) :
    TcpRetryNetworkOps tcp s s' set set' netPending := by
  cases ops with
  | @ipWait _ _ _ _ _ _ _ _ unit _ _ ipWaiting hTcpPrep hIpHdr hIpWant hTcpDefer hIfaceEq _ _ hSetEq _ =>
    have hNetHdr : (networkTakes R MB).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (.Later, ⟨s.stack.link, s.stack.ip, netPending⟩) := by
      change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
        linkTakes linkTold (ipLearns R MB) ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested = _
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
      rw [hIpHdr, bind_ok]; simp only [uncurry_apply_pair, bind_ok]
    have hNetWant : (networkTakes R MB).LayerInst.want ⟨s.stack.link, s.stack.ip, netPending⟩ s.stack.last_now unit.requested =
        ok ⟨s.stack.link, ipWaiting, netPending⟩ := by
      change layer.Chain.Insts.Fictionet_coreLayerLayer.want (ipTakes R MB) (ipLayer R MB)
        linkTakes linkTold (ipLearns R MB) ⟨s.stack.link, s.stack.ip, netPending⟩ s.stack.last_now unit.requested = _
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.want
      rw [hIpHdr, bind_ok]
      change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
        (ipMem R MB) s.stack.ip s.stack.last_now unit.requested = _ at hIpWant
      simp only [uncurry_apply_pair, hIpWant, bind_ok]
    have hNoRes := ip_want_keeps_resolving_v6_none (link := s.stack.link) (pending := netPending) hIpHdr hIpWant
    rw [hIfaceEq]; exact .deferred hTcpPrep hNetHdr hNetWant hNoRes rfl hTcpDefer rfl hSetEq
  | @ipRefused _ _ _ _ _ _ _ _ unit _ _ why hTcpPrep hIpHdr hTcpUnsent hIfaceEq _ _ hSetEq _ =>
    have hNetHdr : (networkTakes R MB).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (.Never why, ⟨s.stack.link, s.stack.ip, netPending⟩) := by
      change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
        linkTakes linkTold (ipLearns R MB) ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested = _
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
      rw [hIpHdr, bind_ok]; simp only [uncurry_apply_pair, bind_ok]
    rw [hIfaceEq]; exact .refused hTcpPrep hNetHdr hTcpUnsent rfl rfl rfl hSetEq
  | @familyDisabled _ _ _ _ _ _ _ _ unit _ _ ipHdr hTcpPrep _ _ hHopDis hIpReady _ hTcpUnsent
      hIfaceEq _ _ hSetEq _ =>
    obtain ⟨_, _, hDec⟩ := LinkEffect.decide_of_header linkMem (.disabledV6 hHopDis)
    have hLinkPrep : Link.prepare_header linkMem s.stack.link ipHdr.requested =
        ok (.Never .LocalNetwork, s.stack.link) := by
      unfold Link.prepare_header; rw [LinkEffect.decide_of_run linkMem hDec, bind_ok]; rfl
    have hLinkHdr := (LinkEffect.send_to_header linkMem s.stack.link ipHdr.requested
      (.Never .LocalNetwork) s.stack.link hLinkPrep).2
    change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      linkMem s.stack.link ipHdr.requested = ok (.Never .LocalNetwork, s.stack.link) at hLinkHdr
    have hFwd : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.forward_prepared_refusal
        (ipMem R MB) s.stack.ip .LocalNetwork ipHdr.len = ok .LocalNetwork := rfl
    have hNetHdr : (networkTakes R MB).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (.Never .LocalNetwork, ⟨s.stack.link, s.stack.ip, netPending⟩) := by
      change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
        linkTakes linkTold (ipLearns R MB) ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested = _
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
      rw [hIpReady, bind_ok]
      simp only [uncurry_apply_pair, hLinkHdr, bind_ok, hFwd]
    rw [hIfaceEq]; exact .refused hTcpPrep hNetHdr hTcpUnsent rfl rfl rfl hSetEq
  | @ethLinkWait _ _ _ _ _ _ _ unit _ _ _ ipHdr linkWaiting token hTcpPrep _ hIpReady _ _ hLinkHdr
      hLinkWant hResolving hRec hTcpDefer hIfaceEq _ _ hSetEq _ =>
    have hNetHdr : (networkTakes R MB).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (.Later, ⟨s.stack.link, s.stack.ip, netPending⟩) := by
      change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
        linkTakes linkTold (ipLearns R MB) ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested = _
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
      rw [hIpReady, bind_ok]
      change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        linkMem s.stack.link ipHdr.requested = _ at hLinkHdr
      simp only [hLinkHdr, uncurry_apply_pair, bind_ok]
    have hNetWant : (networkTakes R MB).LayerInst.want ⟨s.stack.link, s.stack.ip, netPending⟩
        s.stack.last_now unit.requested = ok ⟨linkWaiting, s.stack.ip, netPending⟩ := by
      change layer.Chain.Insts.Fictionet_coreLayerLayer.want (ipTakes R MB) (ipLayer R MB)
        linkTakes linkTold (ipLearns R MB) ⟨s.stack.link, s.stack.ip, netPending⟩ s.stack.last_now unit.requested = _
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.want
      rw [hIpReady, bind_ok, uncurry_apply_pair]
      change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
        linkMem s.stack.link s.stack.last_now ipHdr.requested = _ at hLinkWant
      simp only [hLinkWant, bind_ok]
    have hNetRes : (networkTakes R MB).LayerInst.resolving_v6
        ⟨linkWaiting, s.stack.ip, netPending⟩ unit.requested =
        ok (token, ⟨linkWaiting, s.stack.ip, netPending⟩) := by
      change layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6 (ipTakes R MB) (ipLayer R MB)
        linkTakes linkTold (ipLearns R MB) ⟨linkWaiting, s.stack.ip, netPending⟩ unit.requested = _
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6
      rw [hIpReady, bind_ok]
      change (do
        let (tok, l) ← linkTakes.LayerInst.resolving_v6 linkWaiting ipHdr.requested
        ok (tok, (⟨l, s.stack.ip, netPending⟩ :
          layer.Chain _ _ (IpSend U32 Unit) (Frame U32) SendRefusal))) =
        ok (token, ⟨linkWaiting, s.stack.ip, netPending⟩)
      rw [hResolving, bind_ok]; rfl
    rw [hIfaceEq]; exact .deferred hTcpPrep hNetHdr hNetWant hNetRes hRec hTcpDefer rfl hSetEq
  | @ethLinkRefused _ _ _ _ _ _ _ unit _ _ ipHdr why sr hTcpPrep _ hIpReady _ _ hLinkHdr
      hMap hTcpUnsent hIfaceEq _ _ hSetEq _ =>
    have hFits : ipHdr.len.val ≤ U32.max := ipHeaderBound rfl unit.requested ipHdr hIpReady
    have hConv := ip_prepared_refusal_eq s.stack.ip why ipHdr.len hFits
    have hNetHdr : (networkTakes R MB).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (.Never sr, ⟨s.stack.link, s.stack.ip, netPending⟩) := by
      change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
        linkTakes linkTold (ipLearns R MB) ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested = _
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
      rw [hIpReady, bind_ok]
      change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        linkMem s.stack.link ipHdr.requested = _ at hLinkHdr
      simp only [hLinkHdr, hConv, hMap, uncurry_apply_pair, bind_ok]
    rw [hIfaceEq]; exact .refused hTcpPrep hNetHdr hTcpUnsent rfl rfl rfl hSetEq

/-! ## Section 4: Framing, network history, and single-following `lower_step` handoff -/

/-- Bundled native framing, readiness, device-invariance, and offer witness for
any `InterfaceOf.tcp_step` `.Retry` on Bare IP or Ethernet, with no extra lower
prepare or global quiet premise. -/
theorem tcp_step_retry_frame_and_handoff_state
    {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D} {set set' : Sockets}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s ts dev set = ok (.Retry, s', dev', set')) :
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
  | ipWait hPrep _ _ _ hIface hDev hTx hSet hNet =>
    subst hIface hDev hSet; exact ⟨hNet, rfl, hTx, rfl, rfl, rfl, rfl, rfl, hReady, ⟨_, _, hPrep⟩⟩
  | ipRefused hPrep _ _ hIface hDev hTx hSet hNet =>
    subst hIface hDev hSet; exact ⟨hNet, rfl, hTx, rfl, rfl, rfl, rfl, rfl, hReady, ⟨_, _, hPrep⟩⟩
  | familyDisabled hPrep _ _ _ _ _ _ hIface hDev hTx hSet hNet =>
    subst hIface hDev hSet; exact ⟨hNet, rfl, hTx, rfl, rfl, rfl, rfl, rfl, hReady, ⟨_, _, hPrep⟩⟩
  | ethLinkWait hPrep _ _ _ _ _ _ _ _ _ hIface hDev hTx hSet hNet =>
    subst hIface hDev hSet; exact ⟨hNet, rfl, hTx, rfl, rfl, rfl, rfl, rfl, hReady, ⟨_, _, hPrep⟩⟩
  | ethLinkRefused hPrep _ _ _ _ _ _ _ hIface hDev hTx hSet hNet =>
    subst hIface hDev hSet; exact ⟨hNet, rfl, hTx, rfl, rfl, rfl, rfl, rfl, hReady, ⟨_, _, hPrep⟩⟩

/-- Transport the Link/IP `ChainInv` across a native TCP `.Retry` (either
medium, arbitrary `pendingBefore`/`pendingAfter`), reusing
`tcp_step_retry_network_write` and `TransportRetryNetworkWrite.keeps_network_history`. -/
theorem tcp_step_retry_keeps_network_history
    {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {LQ LA IQ IA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {linkBound ipBound linkBack ipBack pairBack linkInv ipInv
      ipSized linkSized wireSized linkInside ipInside}
    {linkArrival ipArrival : _ → Prop}
    (linkLaws : Lawful linkTakes linkApi linkBound linkBack ipBack linkInv linkSized wireSized
      (fun _ => True) linkInside linkArrival)
    (ipLaws : Lawful (ipTakes R MB) ipApi ipBound ipBack pairBack ipInv ipSized linkSized
      (fun _ => True) ipInside ipArrival)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D} {set set' : Sockets}
    {pendingBefore pendingAfter : layer.Pending (Frame U32)} {history : _}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s ts dev set = ok (.Retry, s', dev', set'))
    (live : ChainInv linkTakes (ipTakes R MB) linkInv ipInv
      ⟨s.stack.link, s.stack.ip, pendingBefore⟩ history) :
    ChainInv linkTakes (ipTakes R MB) linkInv ipInv
      ⟨s'.stack.link, s'.stack.ip, pendingAfter⟩ history := by
  have hWrite : TransportRetryNetworkWrite s.stack s'.stack :=
    tcp_step_retry_network_write (before := ⟨s, dev, set⟩) (after := ⟨s', dev', set'⟩) step
  exact hWrite.keeps_network_history linkLaws ipLaws live

/-- Interface a native TCP `.Retry` directly with the single immediately
following `InterfaceOf.lower_step` and an existing `RetryHandoff`, deriving
post-retry `LowerStackReady` automatically from pre-retry `LowerStackReady` and
reusing `lower_step_replay_after_transport_retry` with no extra lower prepare. -/
theorem tcp_step_retry_following_lower_step_handoff
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A}
    {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ Q₃ A₃ Q₄ A₄ : Type}
    {a₃ : Api (fictionet_layer_tcp.Tcp TM B G C O) Q₃ A₃}
    {a₄ : Api (fictionet_layer_udp.Udp UM U P Rows Addr) Q₄ A₄}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
    {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
    {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
    {sz₁ : Frame U32 → Nat → Prop} {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
    {bk₂ : fictionet_interface_datagrams.PortUnreachable
      (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
    {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
    {sz₂ : IpSend U32 Unit → Nat → Prop} {al₂ : Bool}
    {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃} {b₃ : Nat}
    {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
    {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄} {b₄ : Nat}
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
    {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
    {initial : Layers}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {ready preRetry mid : Point} {isIp : Bool} {answer : iface.Went} {stack : Stack R MB} {dev : D}
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (live : LayerStatesLive bundle ready.joined)
    (related : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      ready.concrete.ifaceState ready.concrete.sockets ready.control ready.joined)
    (midRelated : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      mid.concrete.ifaceState mid.concrete.sockets mid.control mid.joined)
    (reach : PollReach tcp udp api initial preRetry.joined)
    (handoff : RetryHandoff driver now tcp udp api initial preRetry mid)
    (retry : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp ready.concrete.ifaceState now
      ready.concrete.dev ready.concrete.sockets = ok (.Retry, mid.concrete.toTuple))
    (readyStack : LowerStackReady ready.concrete.ifaceState.stack)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (deviceExact : DeviceTransmitExact driver ready.concrete.dev now)
    (lower : iface.egress.InterfaceOf.lower_step driver mid.concrete.ifaceState.stack now
      mid.concrete.dev = ok (answer, stack, dev)) :
    ∃ control joined output ops,
      let next : Point := ⟨{ mid.concrete with
        ifaceState := { mid.concrete.ifaceState with stack }, dev }, control, joined⟩
      LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst mid answer output next ∧
      RelatedByRows
        tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        next.concrete.ifaceState next.concrete.sockets next.control next.joined ∧
      PollReach tcp udp api initial next.joined ∧ LayerStatesLive bundle next.joined ∧
      TxDeviceTrace driver now ready.concrete.dev ops next.concrete.dev ∧
      ops.map FrameOp.bytes = output.toList := by
  have hDevEq : mid.concrete.dev = ready.concrete.dev :=
    (tcp_step_retry_frame_and_handoff_state retry).2.1
  have hMidReady : LowerStackReady mid.concrete.ifaceState.stack :=
    (tcp_step_retry_ready isIp driver tcp udp retry readyStack).1
  obtain ⟨control, joined, output, ops, hCall, hRel, hReach, hLive, hTx, hBytes⟩ :=
    lower_step_replay_after_transport_retry extract live related midRelated reach handoff
      (.inl retry) hMidReady sizeBound (hDevEq.symm ▸ deviceExact) lower
  exact ⟨control, joined, output, ops, hCall, hRel, hReach, hLive, hDevEq ▸ hTx, hBytes⟩

#print axioms tcp_defer_eth_operations
#print axioms tcp_ip_step_retry_operations
#print axioms tcp_eth_step_retry_operations
#print axioms tcp_step_retry_operations
#print axioms tcp_retry_network_operations
#print axioms tcp_step_retry_frame_and_handoff_state
#print axioms tcp_step_retry_keeps_network_history
#print axioms tcp_step_retry_following_lower_step_handoff

end StackGlue.Poll
