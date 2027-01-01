import LinkLayer.Top.Resolving
import LinkLayer.Top.SendTo
import LinkLayer.Top.HeaderWaits
import StackProofs.Top.Glue.PollUdpRetryLive
import StackProofs.Top.Glue.PollUdpRetryClock
import StackProofs.Top.Glue.PollEgressLowerReadinessLeaves
import StackProofs.Top.Glue.PollLayerLiveHistoryParametricCore
import StackProofs.Top.Glue.PollIpWantReadback
import StackProofs.Top.Glue.PollUdpSentOperationLeaves
import StackProofs.Top.Glue.BareNetwork
import StackProofs.Effect.Iface.Stayed
import StackProofs.Effect.Tx.DeferUdpEth
import StackProofs.Effect.Tx.PrepareUdpEth
import StackProofs.Effect.Tx.PrepareUdpIp
import LinkLayer.Effect.Header
import LinkLayer.Effect.Discovery.Resolving

/-! Exact native operation extraction for `InterfaceOf.udp_step` returning `.Retry`
on both Bare IP (`isIp = true`) and Ethernet (`isIp = false`), completely
independent of an extra same-tick lower prepare or global quiet premise.

Exposes the selected UDP offer and poll clock, exact IP/Link `.Later`/`.Never` or
native family-disabled failure, corresponding UDP `waiting_for_v6`/`deferred`/`unsent`
and native cached writes (`Ip.want`, `Link.want`, `Stack.sync_link_due`), unchanged
device with zero frames (`dev' = dev`, `TxDeviceTrace driver ts dev [] dev'`),
joined `(networkTakes im).LayerInst.{header,want,resolving_v6}` adapters for
arbitrary retained `netPending`, and the single following `lower_step` without running or assuming a second lower prepare. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams (IpSend SendRefusal)
open fictionet_interface_packets (Frame)
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (ipLayer ipTakes ipLearns linkTold networkTakes)
open StackEffect.Tx (ipMem)
open StackGlue (udpLayer)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section UdpRetryOperations

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

private abbrev UdpRetrySockets (TM UM TE UE B G C O U P Rows Addr : Type) :=
  sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-! ## Section 1: Public Ethernet deferral unpacking and native header helpers -/

/-- Unpack `tx.Stack.prepare_udp_unresolved_eth` into its lookup outcome,
read-only `resolving_v6` token, conditional UDP `waiting_for_v6`, UDP `deferred`,
and cached `link_due` synchronization with `turn := .First`. -/
theorem udp_unresolved_eth_operations
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {stack next : stackOn! lm im} {offered after : fictionet_layer_udp.Udp UM U P Rows Addr}
    {tick : U64} {frame : Frame U32}
    (returned : tx.Stack.prepare_udp_unresolved_eth lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst
      stack offered tick frame = ok (next, after)) :
    ∃ (asked : stackOn! lm im) (token : Option U128)
      (marked : fictionet_layer_udp.Udp UM U P Rows Addr),
      StackEffect.Tx.ask stack tick frame = ok asked ∧
      lm.takes.LayerInst.resolving_v6 asked.link frame = ok (token, asked.link) ∧
      (match (generalizing := false) token with
        | none => ok offered
        | some hop => (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).waiting_for_v6 offered hop) =
        ok marked ∧
      (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).deferred marked tick = ok after ∧
      next = lookupWaitState asked layer.Turn.First := by
  cases StackEffect.Tx.DeferUdpEth.of_run returned with
  | @waits asked _ token marked synced _ asks hRead hMark hSync hDef =>
    obtain ⟨ans, hResolving, _⟩ := LinkLayerTop.resolving_v6_answers asked.link frame
    obtain ⟨sameToken, sameLink⟩ := Prod.mk.inj (Library.ok_inj (hRead.symm.trans hResolving))
    subst ans
    subst sameLink
    have sameAsked : ({ asked with link := asked.link } : stackOn! lm im) = asked := by cases asked; rfl
    rw [sameAsked] at hSync
    have hSyncEq : synced = { asked with
        link_due := if asked.link.due < asked.link.arp_due then asked.link.due else asked.link.arp_due } := by
      rw [StackEffect.sync_link_due_eq] at hSync
      by_cases hLt : asked.link.due < asked.link.arp_due <;>
        simp only [hLt, ↓reduceIte, ok.injEq] at hSync ⊢ <;> exact hSync.symm
    subst hSyncEq
    exact ⟨asked, token, marked, asks, hRead, hMark, hDef, rfl⟩

/-- The layer's header is the host's, and IP stays as it is. -/
private theorem ip_header_of_host {ip : StackDriven.IpState im} {req : IpSend U32 fictionet_interface_datagrams.Leading}
    {answer : layer.Sending (Frame U32) SendRefusal}
    (header : fictionet_layer_ip.Host.header_for (ipMem im) ip.host req = ok answer) :
    (ipLayer im).header ip req = ok (answer, ip) := by
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header
    (ipMem im) ip req = _
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header
  simp only [header, bind_ok]

private theorem tx_ip_header_later_inv {s : stackOn! lm im} {req : IpSend U32 fictionet_interface_datagrams.Leading}
    (h : tx.Stack.tx_ip_header lm.mem im.mem s req = ok .Later) :
    (ipLayer im).header s.ip req = ok (.Later, s.ip) := by
  unfold tx.Stack.tx_ip_header at h
  obtain ⟨carried, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨ans, hHdr, h⟩ := Library.bind_ok_inv h
  have hAns : ans = .Later := by
    cases carried with
    | true =>
      simp only [↓reduceIte, ok.injEq] at h; exact h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases ans with
      | Now _ => simp only [bind_ok, ↓reduceIte, ok.injEq] at h; cases h
      | Later => rfl
      | Never _ => simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; cases h
  subst hAns
  exact ip_header_of_host hHdr

private theorem tx_ip_header_never_inv {s : stackOn! lm im} {req : IpSend U32 fictionet_interface_datagrams.Leading} {why : SendRefusal}
    (h : tx.Stack.tx_ip_header lm.mem im.mem s req = ok (.Never why)) :
    (ipLayer im).header s.ip req = ok (.Never why, s.ip) ∨
    (why = .LocalNetwork ∧
      Link.supports_family lm.mem s.link req.destination = ok false ∧
      LinkEffect.v6DisabledHop s.link req.destination ∧
      ∃ ipHdr,
        (ipLayer im).header s.ip req = ok (.Now ipHdr, s.ip) ∧
        LinkEffect.v6DisabledHop s.link ipHdr.requested.next_hop) := by
  unfold tx.Stack.tx_ip_header at h
  obtain ⟨carried, hFam, h⟩ := Library.bind_ok_inv h
  obtain ⟨ans, hHdr, h⟩ := Library.bind_ok_inv h
  have hIp : (ipLayer im).header s.ip req = ok (ans, s.ip) := ip_header_of_host hHdr
  cases carried with
  | true =>
    simp only [↓reduceIte, ok.injEq] at h
    subst h
    exact Or.inl hIp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases ans with
    | Now ipHdr =>
      simp only [bind_ok, ↓reduceIte, ok.injEq] at h
      cases h
      have hDstDis : LinkEffect.v6DisabledHop s.link req.destination :=
        Classical.byContradiction fun hEn => by
          have hT := LinkEffect.supported_family lm.mem s.link req.destination hEn
          cases Library.ok_inj (hFam.symm.trans hT)
      have hHopDis := ip_ready_next_hop_disabled (s := s) hDstDis hIp
      exact Or.inr ⟨rfl, hFam, hDstDis, ipHdr, hIp, hHopDis⟩
    | Later =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; cases h
    | Never why' =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
      cases h
      exact Or.inl hIp

/-! ## Section 2: Exhaustive native `.Retry` operation extractions -/

/-- Exact native operation record for a `.Retry` `InterfaceOf.udp_step` across
both Bare IP (`isIp = true`) and Ethernet (`isIp = false`), with zero extra
lower prepare or global quiet premise. -/
inductive UdpRetryOps
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp : Bool) (s s' : ifaceOn! lm im) (ts : fictionet_core.Time) (dev dev' : D)
    (set set' : UdpRetrySockets TM UM TE UE B G C O U P Rows Addr) : Prop where
  /-- The datagram is for the host itself and IP gives it no header. -/
  | inside (unheaded : StackEffect.Iface.UdpUnheaded udp s set s' set')
      (netWrite : TransportRetryNetworkWrite s.stack s'.stack) (devWrite : dev' = dev)
      (txTrace : TxDeviceTrace driver ts dev [] dev') :
      UdpRetryOps driver tcp udp isIp s s' ts dev dev' set set'
  | ipWait
      (unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading))
      (offered afterUdp : fictionet_layer_udp.Udp UM U P Rows Addr) (ipWaiting : StackDriven.IpState im)
      (udpOffer : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare set.udp.udp s.stack.last_now = ok (some unit, offered))
      (ipHeader : (ipLayer im).header s.stack.ip unit.requested = ok (.Later, s.stack.ip))
      (ipWant : (ipLayer im).want s.stack.ip s.stack.last_now unit.requested = ok ipWaiting)
      (udpDeferred : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).deferred offered s.stack.last_now = ok afterUdp)
      (netWrite : TransportRetryNetworkWrite s.stack s'.stack) (devWrite : dev' = dev)
      (txTrace : TxDeviceTrace driver ts dev [] dev')
      (stateWrite : s' = { s with stack := { s.stack with ip := ipWaiting, turn := layer.Turn.First } })
      (socketsWrite : set' = { set with udp := { set.udp with udp := afterUdp } }) :
      UdpRetryOps driver tcp udp isIp s s' ts dev dev' set set'
  | ipRefused
      (unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading))
      (offered afterUdp : fictionet_layer_udp.Udp UM U P Rows Addr) (why : SendRefusal)
      (udpOffer : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare set.udp.udp s.stack.last_now = ok (some unit, offered))
      (ipHeader : (ipLayer im).header s.stack.ip unit.requested = ok (.Never why, s.stack.ip))
      (udpUnsent : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unsent offered s.stack.last_now why = ok afterUdp)
      (netWrite : TransportRetryNetworkWrite s.stack s'.stack) (devWrite : dev' = dev)
      (txTrace : TxDeviceTrace driver ts dev [] dev')
      (stateWrite : s' = { s with stack := { s.stack with turn := layer.Turn.First } })
      (socketsWrite : set' = { set with udp := { set.udp with udp := afterUdp } })
      (away : tx.Stack.turns_back lm.mem im.mem s.stack unit.requested.destination = ok false) :
      UdpRetryOps driver tcp udp isIp s s' ts dev dev' set set'
  | bareDisabled
      (hIsIp : isIp = true) (unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading))
      (offered afterUdp : fictionet_layer_udp.Udp UM U P Rows Addr) (ipHdr : layer.Header (Frame U32))
      (udpOffer : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare set.udp.udp s.stack.last_now = ok (some unit, offered))
      (ipHeader : (ipLayer im).header s.stack.ip unit.requested = ok (.Now ipHdr, s.stack.ip))
      (unsupported : Link.supports_family lm.mem s.stack.link unit.requested.destination = ok false)
      (dstDisabled : LinkEffect.v6DisabledHop s.stack.link unit.requested.destination)
      (hopDisabled : LinkEffect.v6DisabledHop s.stack.link ipHdr.requested.next_hop)
      (fastHeader : tx.Stack.tx_ip_header lm.mem im.mem { s.stack with turn := layer.Turn.Second } unit.requested = ok (.Never .LocalNetwork))
      (udpUnsent : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unsent offered s.stack.last_now .LocalNetwork = ok afterUdp)
      (netWrite : TransportRetryNetworkWrite s.stack s'.stack) (devWrite : dev' = dev)
      (txTrace : TxDeviceTrace driver ts dev [] dev')
      (stateWrite : s' = { s with stack := { s.stack with turn := layer.Turn.First } })
      (socketsWrite : set' = { set with udp := { set.udp with udp := afterUdp } })
      (away : tx.Stack.turns_back lm.mem im.mem s.stack unit.requested.destination = ok false) :
      UdpRetryOps driver tcp udp isIp s s' ts dev dev' set set'
  | ethLinkWait
      (hIsIp : isIp = false) (unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading))
      (offered marked afterUdp : fictionet_layer_udp.Udp UM U P Rows Addr)
      (ipHdr : layer.Header (Frame U32)) (linkWaiting : lm.State) (token : Option U128)
      (udpOffer : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare set.udp.udp s.stack.last_now = ok (some unit, offered))
      (ipHeader : (ipLayer im).header s.stack.ip unit.requested = ok (.Now ipHdr, s.stack.ip))
      (sendTo : Link.send_to lm.mem s.stack.link ipHdr.requested = ok (.Later, s.stack.link))
      (linkPrepHdr : Link.prepare_header lm.mem s.stack.link ipHdr.requested = ok (.Later, s.stack.link))
      (linkHeader : lm.takes.LayerInst.header s.stack.link ipHdr.requested = ok (.Later, s.stack.link))
      (linkWant : lm.takes.LayerInst.want s.stack.link s.stack.last_now ipHdr.requested = ok linkWaiting)
      (resolving : lm.takes.LayerInst.resolving_v6 linkWaiting ipHdr.requested = ok (token, linkWaiting))
      (waitV6 : (match (generalizing := false) token with
        | none => ok offered
        | some hop => (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).waiting_for_v6 offered hop) = ok marked)
      (udpDeferred : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).deferred marked s.stack.last_now = ok afterUdp)
      (netWrite : TransportRetryNetworkWrite s.stack s'.stack) (devWrite : dev' = dev)
      (txTrace : TxDeviceTrace driver ts dev [] dev')
      (stateWrite : s' = { s with stack := { s.stack with
        link := linkWaiting, turn := layer.Turn.First,
        link_due := if linkWaiting.due < linkWaiting.arp_due then linkWaiting.due else linkWaiting.arp_due } })
      (socketsWrite : set' = { set with udp := { set.udp with udp := afterUdp } })
      (away : tx.Stack.turns_back lm.mem im.mem s.stack unit.requested.destination = ok false) :
      UdpRetryOps driver tcp udp isIp s s' ts dev dev' set set'
  | ethLookupPutOff
      (hIsIp : isIp = false) (unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading))
      (offered marked afterUdp : fictionet_layer_udp.Udp UM U P Rows Addr)
      (ipHdr : layer.Header (Frame U32)) (token : Option U128)
      (udpOffer : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare set.udp.udp s.stack.last_now = ok (some unit, offered))
      (ipHeader : (ipLayer im).header s.stack.ip unit.requested = ok (.Now ipHdr, s.stack.ip))
      (sendTo : Link.send_to lm.mem s.stack.link ipHdr.requested = ok (.Later, s.stack.link))
      (linkPrepHdr : Link.prepare_header lm.mem s.stack.link ipHdr.requested = ok (.Later, s.stack.link))
      (linkHeader : lm.takes.LayerInst.header s.stack.link ipHdr.requested = ok (.Later, s.stack.link))
      (resolving : lm.takes.LayerInst.resolving_v6 s.stack.link ipHdr.requested = ok (token, s.stack.link))
      (waitV6 : (match (generalizing := false) token with
        | none => ok offered
        | some hop => (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).waiting_for_v6 offered hop) = ok marked)
      (udpDeferred : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).deferred marked s.stack.last_now = ok afterUdp)
      (netWrite : TransportRetryNetworkWrite s.stack s'.stack) (devWrite : dev' = dev)
      (txTrace : TxDeviceTrace driver ts dev [] dev')
      (stateWrite : s' = { s with stack := (lookupWaitState { s.stack with turn := .Second, lookups := .PutOff } layer.Turn.First) })
      (nextPass : tx.Stack.lookups_next lm.mem im.mem s'.stack = ok (true, { s'.stack with lookups := .Now }))
      (socketsWrite : set' = { set with udp := { set.udp with udp := afterUdp } })
      (away : tx.Stack.turns_back lm.mem im.mem s.stack unit.requested.destination = ok false) :
      UdpRetryOps driver tcp udp isIp s s' ts dev dev' set set'
  | ethLinkRefused
      (hIsIp : isIp = false) (unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading))
      (offered afterUdp : fictionet_layer_udp.Udp UM U P Rows Addr)
      (ipHdr : layer.Header (Frame U32)) (why sr : SendRefusal)
      (udpOffer : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare set.udp.udp s.stack.last_now = ok (some unit, offered))
      (ipHeader : (ipLayer im).header s.stack.ip unit.requested = ok (.Now ipHdr, s.stack.ip))
      (sendTo : Link.send_to lm.mem s.stack.link ipHdr.requested = ok (.Never why, s.stack.link))
      (linkPrepHdr : Link.prepare_header lm.mem s.stack.link ipHdr.requested = ok (.Never why, s.stack.link))
      (linkHeader : lm.takes.LayerInst.header s.stack.link ipHdr.requested = ok (.Never why, s.stack.link))
      (refusalConv : tx.transport_refusal why ipHdr.len = ok sr)
      (udpUnsent : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unsent offered s.stack.last_now sr = ok afterUdp)
      (netWrite : TransportRetryNetworkWrite s.stack s'.stack) (devWrite : dev' = dev)
      (txTrace : TxDeviceTrace driver ts dev [] dev')
      (stateWrite : s' = { s with stack := { s.stack with turn := layer.Turn.First } })
      (socketsWrite : set' = { set with udp := { set.udp with udp := afterUdp } })
      (away : tx.Stack.turns_back lm.mem im.mem s.stack unit.requested.destination = ok false) :
      UdpRetryOps driver tcp udp isIp s s' ts dev dev' set set'

/-- Exact 3-way Bare IP (`isIp = true`) extraction for `InterfaceOf.udp_step`
returning `.Retry` (`.ipWait`, `.ipRefused`, or `.bareDisabled`). -/
theorem udp_ip_step_retry_operations
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : UdpRetrySockets TM UM TE UE B G C O U P Rows Addr}
    (step : iface.egress.InterfaceOf.udp_step true lm.mem im.mem driver tcp udp s ts dev set =
      ok (.Retry, s', dev', set')) :
    UdpRetryOps driver tcp udp true s s' ts dev dev' set set' := by
  unfold iface.egress.InterfaceOf.udp_step at step
  simp only [↓reduceIte] at step
  obtain ⟨⟨offer, st1, u1⟩, ranPrepare, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  cases offer with
  | None => cases (Prod.mk.inj (Library.ok_inj step)).1
  | Local _ =>
    obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
    cases Library.ok_inj step
    rcases (StackEffect.Iface.TurnBackUdp.of_run turned).counts with ⟨no, -⟩ | ⟨⟨no, -⟩, -⟩ <;> cases no
  | Emit plan =>
    obtain ⟨⟨sent, _, _, _⟩, _, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases sent <;> simp only [Bool.false_eq_true, ↓reduceIte] at step <;>
      cases (Prod.mk.inj (Library.ok_inj step)).1
  | Retry =>
    simp only [ok.injEq, Prod.mk.injEq] at step
    obtain ⟨-, rfl, rfl, rfl⟩ := step
    cases StackEffect.Tx.PrepareUdpIp.of_run ranPrepare with
    | later udpOffer found hWant hDef =>
      cases found with
      | stays headed home =>
        exact .inside (.waits udpOffer headed home hWant hDef) (.ipWant _ rfl hWant) rfl (.nil dev)
      | leaves fastHdr =>
        exact .ipWait _ _ _ _ udpOffer (tx_ip_header_later_inv fastHdr) hWant hDef
          (.ipWant _ rfl hWant) rfl (.nil dev) rfl rfl
    | never udpOffer found hUnsent =>
      cases found with
      | stays headed home =>
        exact .inside (.refused udpOffer headed home hUnsent) (.unchanged rfl rfl) rfl (.nil dev)
      | leaves fastHdr away =>
        rcases tx_ip_header_never_inv fastHdr with hIpRef | ⟨rfl, hUnsup, hDstDis, ipHdr, hIpHdr, hHopDis⟩
        · exact .ipRefused _ _ _ _ udpOffer hIpRef hUnsent (.unchanged rfl rfl) rfl (.nil dev) rfl rfl away
        · exact .bareDisabled rfl _ _ _ ipHdr udpOffer hIpHdr hUnsup hDstDis hHopDis
            ((StackEffect.Tx.tx_ip_header_turn _ .Second _).trans fastHdr) hUnsent
            (.unchanged rfl rfl) rfl (.nil dev) rfl rfl away

/-- Exact 4-way Ethernet (`isIp = false`) extraction for `InterfaceOf.udp_step`
returning `.Retry` (`.ipWait`, `.ipRefused`, `.ethLinkWait`, or `.ethLinkRefused`). -/
theorem udp_eth_step_retry_operations
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : UdpRetrySockets TM UM TE UE B G C O U P Rows Addr}
    (step : iface.egress.InterfaceOf.udp_step false lm.mem im.mem driver tcp udp s ts dev set =
      ok (.Retry, s', dev', set')) :
    UdpRetryOps driver tcp udp false s s' ts dev dev' set set' := by
  unfold iface.egress.InterfaceOf.udp_step at step
  simp only [Bool.false_eq_true, ↓reduceIte] at step
  obtain ⟨⟨offer, st1, u1⟩, ranPrepare, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  cases offer with
  | None => cases (Prod.mk.inj (Library.ok_inj step)).1
  | Local _ =>
    obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
    cases Library.ok_inj step
    rcases (StackEffect.Iface.TurnBackUdp.of_run turned).counts with ⟨no, -⟩ | ⟨⟨no, -⟩, -⟩ <;> cases no
  | Emit plan =>
    obtain ⟨⟨sent, _, _, _⟩, _, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases sent <;> simp only [Bool.false_eq_true, ↓reduceIte] at step <;>
      cases (Prod.mk.inj (Library.ok_inj step)).1
  | Retry =>
    simp only [ok.injEq, Prod.mk.injEq] at step
    obtain ⟨-, rfl, rfl, rfl⟩ := step
    cases StackEffect.Tx.PrepareUdpEth.of_run ranPrepare with
    | later udpOffer found hWant hDef =>
      cases found with
      | stays headed home =>
        exact .inside (.waits udpOffer headed home hWant hDef) (.ipWant _ rfl hWant) rfl (.nil dev)
      | leaves header =>
        exact .ipWait _ _ _ _ udpOffer (ip_header_of_host header) hWant hDef
          (.ipWant _ rfl hWant) rfl (.nil dev) rfl rfl
    | never udpOffer found hUnsent =>
      cases found with
      | stays headed home =>
        exact .inside (.refused udpOffer headed home hUnsent) (.unchanged rfl rfl) rfl (.nil dev)
      | leaves header away =>
        exact .ipRefused _ _ _ _ udpOffer (ip_header_of_host header) hUnsent (.unchanged rfl rfl) rfl (.nil dev) rfl rfl away
    | @unresolved offered _ unit ipHdr _ _ _ udpOffer ipHdrRun sendToRun waits away =>
      obtain rfl := ip_header_eq_self ipHdrRun
      obtain ⟨rfl, linkPrepHdr, hLinkHdr⟩ := LinkLayerTop.send_to_prepared sendToRun
      obtain ⟨asked, token, marked, asks, hRes, hWaitV6, hDef, rfl⟩ := udp_unresolved_eth_operations udp waits.run
      rcases ask_lookup_wait layer.Turn.First linkPrepHdr asks with ⟨hLinkWant, hWrote⟩ | ⟨hWrote, hNextPass⟩
      · have hSt : lookupWaitState asked layer.Turn.First = { s.stack with
            link := asked.link, turn := layer.Turn.First,
            link_due := if asked.link.due < asked.link.arp_due then asked.link.due else asked.link.arp_due } := by
          rw [hWrote]; rfl
        rw [hSt]
        exact .ethLinkWait rfl unit offered marked _ ipHdr asked.link token
          udpOffer ipHdrRun sendToRun linkPrepHdr hLinkHdr hLinkWant hRes hWaitV6 hDef
          (.linkWant ipHdr.requested rfl hLinkWant) rfl (.nil dev) rfl rfl away
      · have hLinkEq : asked.link = s.stack.link := by rw [hWrote]
        rw [hLinkEq] at hRes
        rw [hWrote] at hNextPass ⊢
        exact .ethLookupPutOff rfl unit offered marked _ ipHdr token
          udpOffer ipHdrRun sendToRun linkPrepHdr hLinkHdr hRes hWaitV6 hDef
          (.unchanged rfl rfl) rfl (.nil dev) rfl hNextPass rfl away
    | refused udpOffer ipHdrRun sendToRun hConv hUnsent away =>
      obtain rfl := ip_header_eq_self ipHdrRun
      obtain ⟨rfl, linkPrepHdr, hLinkHdr⟩ := LinkLayerTop.send_to_prepared sendToRun
      exact .ethLinkRefused rfl _ _ _ _ _ _ udpOffer ipHdrRun sendToRun linkPrepHdr hLinkHdr hConv hUnsent
        (.unchanged rfl rfl) rfl (.nil dev) rfl rfl away

/-- Unified extraction of `UdpRetryOps` from any native `InterfaceOf.udp_step`
returning `.Retry` across both media (zero extra lower prepare or quiet premise). -/
theorem udp_step_retry_operations
    (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : UdpRetrySockets TM UM TE UE B G C O U P Rows Addr}
    (step : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s ts dev set =
      ok (.Retry, s', dev', set')) :
    UdpRetryOps driver tcp udp isIp s s' ts dev dev' set set' := by
  cases isIp with
  | true => exact udp_ip_step_retry_operations driver tcp udp step
  | false => exact udp_eth_step_retry_operations driver tcp udp step

/-! ## Section 3: Joined `networkTakes` adapters (arbitrary retained `netPending`) -/

/-- Joined `(networkTakes im).LayerInst.{header,want,resolving_v6}` view of
each UDP `.Retry` branch on `⟨s.stack.link, s.stack.ip, netPending⟩`, preserving
any retained `netPending` with zero extra lower prepare or global quiet premise. -/
inductive UdpRetryNetworkOps
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s s' : ifaceOn! lm im)
    (set set' : UdpRetrySockets TM UM TE UE B G C O U P Rows Addr)
    (netPending : layer.Pending (Frame U32)) : Prop
  | deferred {unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading)}
      {offered marked afterUdp : fictionet_layer_udp.Udp UM U P Rows Addr} {token : Option U128}
      (udpPrep : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare set.udp.udp s.stack.last_now = ok (some unit, offered))
      (netHdr : (networkTakes lm im).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (.Later, ⟨s.stack.link, s.stack.ip, netPending⟩))
      (netWant : (networkTakes lm im).LayerInst.want ⟨s.stack.link, s.stack.ip, netPending⟩ s.stack.last_now unit.requested =
        ok ⟨s'.stack.link, s'.stack.ip, netPending⟩)
      (netResolving : (networkTakes lm im).LayerInst.resolving_v6 ⟨s'.stack.link, s'.stack.ip, netPending⟩ unit.requested =
        ok (token, ⟨s'.stack.link, s'.stack.ip, netPending⟩))
      (recorded : (match (generalizing := false) token with
        | none => ok offered
        | some hop => (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).waiting_for_v6 offered hop) = ok marked)
      (udpDefer : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).deferred marked s.stack.last_now = ok afterUdp)
      (turnEq : s'.stack.turn = layer.Turn.First)
      (socketsEq : set' = { set with udp := { set.udp with udp := afterUdp } }) :
      UdpRetryNetworkOps udp s s' set set' netPending
  | putOff {unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading)}
      {offered marked afterUdp : fictionet_layer_udp.Udp UM U P Rows Addr} {token : Option U128}
      (udpPrep : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare set.udp.udp s.stack.last_now = ok (some unit, offered))
      (netHdr : (networkTakes lm im).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (.Later, ⟨s.stack.link, s.stack.ip, netPending⟩))
      (netResolving : (networkTakes lm im).LayerInst.resolving_v6 ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (token, ⟨s.stack.link, s.stack.ip, netPending⟩))
      (recorded : (match (generalizing := false) token with
        | none => ok offered
        | some hop => (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).waiting_for_v6 offered hop) = ok marked)
      (udpDefer : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).deferred marked s.stack.last_now = ok afterUdp)
      (linkEq : s'.stack.link = s.stack.link) (ipEq : s'.stack.ip = s.stack.ip)
      (turnEq : s'.stack.turn = layer.Turn.First)
      (nextPass : tx.Stack.lookups_next lm.mem im.mem s'.stack = ok (true, { s'.stack with lookups := .Now }))
      (socketsEq : set' = { set with udp := { set.udp with udp := afterUdp } }) :
      UdpRetryNetworkOps udp s s' set set' netPending
  | refused {unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading)}
      {offered afterUdp : fictionet_layer_udp.Udp UM U P Rows Addr} {reported : SendRefusal}
      (udpPrep : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare set.udp.udp s.stack.last_now = ok (some unit, offered))
      (netHdr : (networkTakes lm im).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (.Never reported, ⟨s.stack.link, s.stack.ip, netPending⟩))
      (udpUnsent : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unsent offered s.stack.last_now reported = ok afterUdp)
      (linkEq : s'.stack.link = s.stack.link) (ipEq : s'.stack.ip = s.stack.ip)
      (turnEq : s'.stack.turn = layer.Turn.First)
      (socketsEq : set' = { set with udp := { set.udp with udp := afterUdp } })
      (away : tx.Stack.turns_back lm.mem im.mem s.stack unit.requested.destination = ok false) :
      UdpRetryNetworkOps udp s s' set set' netPending

section Network

variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {s s' : ifaceOn! lm im}
  {set set' : UdpRetrySockets TM UM TE UE B G C O U P Rows Addr}
  {unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading)} {offered afterUdp : fictionet_layer_udp.Udp UM U P Rows Addr}

/-- A datagram that IP cannot head yet waits on the network. -/
private theorem network_waits {ipWaiting : StackDriven.IpState im} (netPending : layer.Pending (Frame U32))
    (udpOffer : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare set.udp.udp s.stack.last_now = ok (some unit, offered))
    (ipHeader : (ipLayer im).header s.stack.ip unit.requested = ok (.Later, s.stack.ip))
    (ipWant : (ipLayer im).want s.stack.ip s.stack.last_now unit.requested = ok ipWaiting)
    (udpDeferred : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).deferred offered s.stack.last_now = ok afterUdp) :
    UdpRetryNetworkOps udp s { s with stack := { s.stack with ip := ipWaiting, turn := .First } } set
      { set with udp := { set.udp with udp := afterUdp } } netPending := by
  have hNetHdr : (networkTakes lm im).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
      ok (.Later, ⟨s.stack.link, s.stack.ip, netPending⟩) := by
    unfold networkTakes; dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
    rw [ipHeader, bind_ok]; simp only [uncurry_apply_pair, bind_ok]
  have hIpWant : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.want
      (ipMem im) s.stack.ip s.stack.last_now unit.requested = ok ipWaiting := ipWant
  have hNetWant : (networkTakes lm im).LayerInst.want ⟨s.stack.link, s.stack.ip, netPending⟩
      s.stack.last_now unit.requested = ok ⟨s.stack.link, ipWaiting, netPending⟩ := by
    unfold networkTakes; dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.want
    rw [ipHeader, bind_ok]; simp only [uncurry_apply_pair, hIpWant, bind_ok]
  exact .deferred udpOffer hNetHdr hNetWant
    (network_ip_wait_has_no_resolution ipHeader ipWant) rfl udpDeferred rfl rfl

/-- A datagram that IP refuses is refused on the network. -/
private theorem network_refuses {why : SendRefusal} (netPending : layer.Pending (Frame U32))
    (udpOffer : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare set.udp.udp s.stack.last_now = ok (some unit, offered))
    (ipHeader : (ipLayer im).header s.stack.ip unit.requested = ok (.Never why, s.stack.ip))
    (udpUnsent : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unsent offered s.stack.last_now why = ok afterUdp)
    (away : tx.Stack.turns_back lm.mem im.mem s.stack unit.requested.destination = ok false) :
    UdpRetryNetworkOps udp s { s with stack := { s.stack with turn := .First } } set
      { set with udp := { set.udp with udp := afterUdp } } netPending := by
  have hNetHdr : (networkTakes lm im).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
      ok (.Never why, ⟨s.stack.link, s.stack.ip, netPending⟩) := by
    unfold networkTakes; dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
    rw [ipHeader, bind_ok]; simp only [uncurry_apply_pair, bind_ok]
  exact .refused udpOffer hNetHdr udpUnsent rfl rfl rfl rfl away

/-- The datagram is for the host itself, and IP refuses it for its addresses or its length (`IpLayerTop.header_inside_never`).
UDP is told, and nothing else moves. -/
inductive UdpRefusedInside (udp : sockets.UdpMemory UM UE U P Rows Addr) (s : ifaceOn! lm im)
    (set : UdpRetrySockets TM UM TE UE B G C O U P Rows Addr) :
    ifaceOn! lm im → UdpRetrySockets TM UM TE UE B G C O U P Rows Addr → Prop
  | mk {unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading)} {offered told : fictionet_layer_udp.Udp UM U P Rows Addr} {why}
      (prepared : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare set.udp.udp s.stack.last_now = ok (some unit, offered))
      (headed : fictionet_layer_ip.Ip.header_inside (ipMem im) s.stack.ip unit.requested =
        ok (.Never why))
      (home : tx.Stack.turns_back lm.mem im.mem s.stack unit.requested.destination = ok true)
      (unsent : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unsent offered s.stack.last_now why = ok told) :
      UdpRefusedInside udp s set { s with stack := { s.stack with turn := .First } }
        { set with udp := { set.udp with udp := told } }

/-- A datagram for the host itself that gets no header is refused, or it waits as the network would have it wait. -/
theorem UdpUnheaded.network (unheaded : StackEffect.Iface.UdpUnheaded udp s set s' set')
    (outside : ∀ {rq}, fictionet_layer_ip.Ip.header_inside (ipMem im) s.stack.ip rq = ok .Later →
      (ipLayer im).header s.stack.ip rq = ok (.Later, s.stack.ip)) (netPending : layer.Pending (Frame U32)) :
    UdpRefusedInside udp s set s' set' ∨ UdpRetryNetworkOps udp s s' set set' netPending := by
  cases unheaded with
  | waits offered headed home asked deferred =>
    exact .inr (network_waits netPending offered (outside headed) asked deferred)
  | refused offered headed home unsent => exact .inl (.mk offered headed home unsent)

end Network

/-- Map every `UdpRetryOps` branch of a datagram for the link to its exact joined
`(networkTakes im).LayerInst.{header,want,resolving_v6}` operations on
`⟨s.stack.link, s.stack.ip, netPending⟩` for arbitrary `netPending`. -/
theorem udp_retry_network_operations
    {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp : Bool} {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : UdpRetrySockets TM UM TE UE B G C O U P Rows Addr}
    (ops : UdpRetryOps driver tcp udp isIp s s' ts dev dev' set set')
    (netPending : layer.Pending (Frame U32))
    (ipHeaderBound : isIp = false → ∀ req (hdr : layer.Header (Frame U32)),
      (ipLayer im).header s.stack.ip req = ok (.Now hdr, s.stack.ip) → hdr.len.val ≤ U32.max) :
    StackEffect.Iface.UdpUnheaded udp s set s' set' ∨ UdpRetryNetworkOps udp s s' set set' netPending := by
  cases ops with
  | inside unheaded => exact .inl unheaded
  | ipWait _ _ _ _ udpOffer ipHeader ipWant udpDeferred _ _ _ stateWrite socketsWrite =>
    subst stateWrite socketsWrite; exact .inr (network_waits netPending udpOffer ipHeader ipWant udpDeferred)
  | ipRefused _ _ _ _ udpOffer ipHeader udpUnsent _ _ _ stateWrite socketsWrite away =>
    subst stateWrite socketsWrite; exact .inr (network_refuses netPending udpOffer ipHeader udpUnsent away)
  | bareDisabled _ unit _ _ ipHdr udpOffer ipHeader _ _ hopDisabled _ udpUnsent _ _ _ stateWrite socketsWrite away =>
    subst stateWrite
    have hLinkHdr := LinkLayerTop.header_refused (mem := lm.mem) (.disabledV6 hopDisabled)
    have hFwd : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.forward_prepared_refusal
        (ipMem im) s.stack.ip .LocalNetwork ipHdr.len = ok .LocalNetwork := rfl
    have hNetHdr : (networkTakes lm im).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (.Never .LocalNetwork, ⟨s.stack.link, s.stack.ip, netPending⟩) := by
      unfold networkTakes; dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
      rw [ipHeader, bind_ok]; simp only [uncurry_apply_pair, hLinkHdr, bind_ok, hFwd]
    exact .inr <| .refused udpOffer hNetHdr udpUnsent rfl rfl rfl socketsWrite away
  | ethLinkWait _ unit _ _ _ ipHdr linkWaiting token udpOffer ipHeader _ _ linkHeader linkWant resolving waitV6 udpDeferred _ _ _
      stateWrite socketsWrite _ =>
    subst stateWrite
    have hLinkHdr : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        lm.mem s.stack.link ipHdr.requested = ok (.Later, s.stack.link) := linkHeader
    have hLinkWant : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
        lm.mem s.stack.link s.stack.last_now ipHdr.requested = ok linkWaiting := linkWant
    have hRes : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6
        lm.mem linkWaiting ipHdr.requested = ok (token, linkWaiting) := resolving
    have hNetHdr : (networkTakes lm im).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (.Later, ⟨s.stack.link, s.stack.ip, netPending⟩) := by
      unfold networkTakes; dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
      rw [ipHeader, bind_ok]; simp only [uncurry_apply_pair, hLinkHdr, bind_ok]
    have hNetWant : (networkTakes lm im).LayerInst.want ⟨s.stack.link, s.stack.ip, netPending⟩
        s.stack.last_now unit.requested = ok ⟨linkWaiting, s.stack.ip, netPending⟩ := by
      unfold networkTakes; dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.want
      rw [ipHeader, bind_ok]; simp only [uncurry_apply_pair, hLinkWant, bind_ok]
    have hNetRes : (networkTakes lm im).LayerInst.resolving_v6 ⟨linkWaiting, s.stack.ip, netPending⟩
        unit.requested = ok (token, ⟨linkWaiting, s.stack.ip, netPending⟩) := by
      unfold networkTakes; dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6
      rw [ipHeader, bind_ok]; simp only [uncurry_apply_pair, hRes, bind_ok]
    exact .inr <| .deferred udpOffer hNetHdr hNetWant hNetRes waitV6 udpDeferred rfl socketsWrite
  | ethLookupPutOff _ unit _ _ _ ipHdr token udpOffer ipHeader _ _ linkHeader resolving waitV6 udpDeferred _ _ _ stateWrite nextPass
      socketsWrite _ =>
    subst stateWrite
    have hLinkHdr : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        lm.mem s.stack.link ipHdr.requested = ok (.Later, s.stack.link) := linkHeader
    have hRes : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6
        lm.mem s.stack.link ipHdr.requested = ok (token, s.stack.link) := resolving
    have hNetHdr : (networkTakes lm im).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (.Later, ⟨s.stack.link, s.stack.ip, netPending⟩) := by
      unfold networkTakes; dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
      rw [ipHeader, bind_ok]; simp only [uncurry_apply_pair, hLinkHdr, bind_ok]
    have hNetRes : (networkTakes lm im).LayerInst.resolving_v6 ⟨s.stack.link, s.stack.ip, netPending⟩
        unit.requested = ok (token, ⟨s.stack.link, s.stack.ip, netPending⟩) := by
      unfold networkTakes; dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6
      rw [ipHeader, bind_ok]; simp only [uncurry_apply_pair, hRes, bind_ok]
    exact .inr <| .putOff udpOffer hNetHdr hNetRes waitV6 udpDeferred rfl rfl rfl nextPass socketsWrite
  | ethLinkRefused hIsIp unit _ _ ipHdr why sr udpOffer ipHeader _ _ linkHeader refusalConv udpUnsent _ _ _ stateWrite socketsWrite
      away =>
    subst stateWrite
    have hLinkHdr : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        lm.mem s.stack.link ipHdr.requested = ok (.Never why, s.stack.link) := linkHeader
    have hFwd := StackGlue.ip_prepared_refusal_eq s.stack.ip why ipHdr.len
      (ipHeaderBound hIsIp unit.requested ipHdr ipHeader)
    rw [refusalConv] at hFwd
    have hNetHdr : (networkTakes lm im).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (.Never sr, ⟨s.stack.link, s.stack.ip, netPending⟩) := by
      unfold networkTakes; dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
      rw [ipHeader, bind_ok]; simp only [uncurry_apply_pair, hLinkHdr, hFwd, bind_ok]
    exact .inr <| .refused udpOffer hNetHdr udpUnsent rfl rfl rfl socketsWrite away

/-! ## Section 4: Framing, network-history transport, and following `lower_step` handoff -/

/-- Concise both-media framing and handoff-readiness corollary for native
`InterfaceOf.udp_step` returning `.Retry`. -/
theorem udp_step_retry_frame_and_handoff_state
    (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : UdpRetrySockets TM UM TE UE B G C O U P Rows Addr}
    (step : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s ts dev set =
      ok (.Retry, s', dev', set')) :
    TransportRetryNetworkWrite s.stack s'.stack ∧ dev' = dev ∧
    TxDeviceTrace driver ts dev [] dev' ∧ s' = { s with stack := s'.stack } ∧
    s'.now = s.now ∧ s'.stack.last_now = s.stack.last_now ∧
    s'.stack.turn = layer.Turn.First ∧ set'.tcp = set.tcp ∧
    set' = { set with udp := { set.udp with udp := set'.udp.udp } } ∧
    (LowerStackReady s.stack → LowerStackReady s'.stack) ∧
    (∃ unit offered, (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare
      set.udp.udp s.stack.last_now = ok (some unit, offered)) := by
  have hWrite : TransportRetryNetworkWrite s.stack s'.stack :=
    udp_step_retry_network_write (before := ⟨s, dev, set⟩) (after := ⟨s', dev', set'⟩) step
  have hClock : s'.stack.last_now = s.stack.last_now := udp_step_retry_keeps_clock step
  have hReady : LowerStackReady s.stack → LowerStackReady s'.stack :=
    fun hr => (udp_step_retry_ready isIp driver tcp udp step hr).1
  cases udp_step_retry_operations isIp driver tcp udp step with
  | inside unheaded _ devWrite txTrace =>
    cases unheaded with
    | waits udpOffer | refused udpOffer =>
      exact ⟨hWrite, devWrite, txTrace, rfl, rfl, rfl, rfl, rfl, rfl, hReady, ⟨_, _, udpOffer⟩⟩
  | ipWait unit offered _ _ udpOffer _ _ _ _ devWrite txTrace stateWrite socketsWrite =>
    subst stateWrite; subst socketsWrite; exact ⟨hWrite, devWrite, txTrace, rfl, rfl, hClock, rfl, rfl, rfl, hReady, ⟨unit, offered, udpOffer⟩⟩
  | ipRefused unit offered _ _ udpOffer _ _ _ devWrite txTrace stateWrite socketsWrite =>
    subst stateWrite; subst socketsWrite; exact ⟨hWrite, devWrite, txTrace, rfl, rfl, hClock, rfl, rfl, rfl, hReady, ⟨unit, offered, udpOffer⟩⟩
  | bareDisabled _ unit offered _ _ udpOffer _ _ _ _ _ _ _ devWrite txTrace stateWrite socketsWrite =>
    subst stateWrite; subst socketsWrite; exact ⟨hWrite, devWrite, txTrace, rfl, rfl, hClock, rfl, rfl, rfl, hReady, ⟨unit, offered, udpOffer⟩⟩
  | ethLinkWait _ unit offered _ _ _ _ _ udpOffer _ _ _ _ _ _ _ _ _ devWrite txTrace stateWrite socketsWrite _ =>
    subst stateWrite; subst socketsWrite; exact ⟨hWrite, devWrite, txTrace, rfl, rfl, hClock, rfl, rfl, rfl, hReady, ⟨unit, offered, udpOffer⟩⟩
  | ethLookupPutOff _ unit offered _ _ _ _ udpOffer _ _ _ _ _ _ _ _ devWrite txTrace stateWrite _ socketsWrite _ =>
    subst stateWrite; subst socketsWrite; exact ⟨hWrite, devWrite, txTrace, rfl, rfl, hClock, rfl, rfl, rfl, hReady, ⟨unit, offered, udpOffer⟩⟩
  | ethLinkRefused _ unit offered _ _ _ _ udpOffer _ _ _ _ _ _ _ devWrite txTrace stateWrite socketsWrite =>
    subst stateWrite; subst socketsWrite; exact ⟨hWrite, devWrite, txTrace, rfl, rfl, hClock, rfl, rfl, rfl, hReady, ⟨unit, offered, udpOffer⟩⟩

end UdpRetryOperations

end StackGlue.Poll
