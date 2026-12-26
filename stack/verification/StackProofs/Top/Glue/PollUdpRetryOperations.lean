import StackProofs.Top.Glue.PollUdpRetryLive
import StackProofs.Top.Glue.PollUdpRetryClock
import StackProofs.Top.Glue.PollEgressLowerReadinessLeaves
import StackProofs.Top.Glue.PollEgressNetworkHistory
import StackProofs.Top.Glue.PollLayerLiveHistoryParametricCore
import StackProofs.Top.Glue.PollIpWantReadback
import StackProofs.Top.Glue.PollUdpSentOperationLeaves
import StackProofs.Top.Glue.BareNetwork
import LinkLayer.Effect.Header
import LinkLayer.Effect.Discovery.Resolving

/-! Exact native operation extraction for `InterfaceOf.udp_step` returning `.Retry`
on both Bare IP (`isIp = true`) and Ethernet (`isIp = false`), completely
independent of an extra same-tick lower prepare or global quiet premise.

Reuses `udp_step_retry_network_write`, `udp_step_retry_ready`,
`udp_step_retry_keeps_clock`, `TransportRetryNetworkWrite.keeps_network_history`,
`link_prepare_nonready_keeps_link`, `StackGlue.ip_prepared_refusal_eq`,
`network_ip_wait_has_no_resolution`, and `lower_step_replay_after_udp_retry`.

Exposes the selected UDP offer and poll clock, exact IP/Link `.Later`/`.Never` or
native family-disabled failure, corresponding UDP `waiting_for_v6`/`deferred`/`unsent`
and native cached writes (`Ip.want`, `Link.want`, `Stack.sync_link_due`), unchanged
device with zero frames (`dev' = dev`, `TxDeviceTrace driver ts dev [] dev'`),
joined `(networkTakes R MB).LayerInst.{header,want,resolving_v6}` adapters for
arbitrary retained `netPending`, and the single following `lower_step` / `RetryHandoff`
interface without running or assuming a second lower prepare. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open fictionet_interface_datagrams (IpSend SendRefusal)
open fictionet_interface_packets (Frame)
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (ipLayer ipTakes ipLearns linkTakes linkTold networkTakes)
open StackEffect.Tx (ipMem linkMem)
open StackGlue (udpLayer)

set_option autoImplicit false

namespace StackGlue.Poll

section UdpRetryOperations

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

private abbrev UdpRetrySockets (TM UM TE UE B G C O U P Rows Addr : Type) :=
  sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-! ## Section 1: Public Ethernet deferral unpacking and native header helpers -/

/-- Unpack `tx.Stack.prepare_udp_unresolved_eth` into its exact Link `want`,
read-only `resolving_v6` token, conditional UDP `waiting_for_v6`, UDP `deferred`,
and cached `link_due` synchronization with `turn := .First`. -/
theorem udp_unresolved_eth_operations
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {stack next : Stack R MB} {offered after : fictionet_layer_udp.Udp UM U P Rows Addr}
    {tick : U64} {frame : Frame U32}
    (returned : tx.Stack.prepare_udp_unresolved_eth udp.fictionet_layer_udpmemoryMemoryInst
      stack offered tick frame = ok (next, after)) :
    ∃ (waiting : StackDriven.LinkState) (token : Option U64)
      (marked : fictionet_layer_udp.Udp UM U P Rows Addr),
      linkTakes.LayerInst.want stack.link tick frame = ok waiting ∧
      linkTakes.LayerInst.resolving_v6 waiting frame = ok (token, waiting) ∧
      (match (generalizing := false) token with
        | none => ok offered
        | some hop => (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).waiting_for_v6 offered hop) =
        ok marked ∧
      (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).deferred marked tick = ok after ∧
      next = { stack with
        link := waiting
        turn := layer.Turn.First
        link_due := if waiting.due < waiting.arp_due then waiting.due else waiting.arp_due } := by
  unfold tx.Stack.prepare_udp_unresolved_eth at returned
  obtain ⟨waiting, hWant, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨token, resolved⟩, hRead, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨ans, hResolving, _⟩ := LinkEffect.resolving_v6_read waiting frame
  obtain ⟨sameToken, sameLink⟩ := Prod.mk.inj (Library.ok_inj (hRead.symm.trans hResolving))
  subst ans
  subst resolved
  obtain ⟨marked, hMark, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨synced, hSync, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨after1, hDef, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨hStackEq, hUdpEq⟩ := Prod.mk.inj (Library.ok_inj returned)
  subst after1
  have hSyncEq : synced = { stack with
      link := waiting
      link_due := if waiting.due < waiting.arp_due then waiting.due else waiting.arp_due } := by
    rw [StackEffect.sync_link_due_eq] at hSync
    by_cases hLt : waiting.due < waiting.arp_due <;>
      simp only [hLt, ↓reduceIte, ok.injEq] at hSync ⊢ <;> exact hSync.symm
  refine ⟨waiting, token, marked, hWant, hRead, hMark, hDef, ?_⟩
  exact hStackEq.symm.trans (congrArg (fun st : Stack R MB => { st with turn := layer.Turn.First }) hSyncEq)

private theorem tx_ip_header_later_inv {s : Stack R MB} {req : IpSend U32 Unit}
    (h : tx.Stack.tx_ip_header s req = ok .Later) :
    (ipLayer R MB).header s.ip req = ok (.Later, s.ip) := by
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
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
    (ipMem R MB) s.ip req = _
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
  have hUnit : { req with options := () } = req := by
    cases req; rfl
  rw [hUnit] at hHdr
  simp only [hHdr, bind_ok]

private theorem tx_ip_header_never_inv {s : Stack R MB} {req : IpSend U32 Unit} {why : SendRefusal}
    (h : tx.Stack.tx_ip_header s req = ok (.Never why)) :
    (ipLayer R MB).header s.ip req = ok (.Never why, s.ip) ∨
    (why = .LocalNetwork ∧
      Link.supports_family linkMem s.link req.destination = ok false ∧
      LinkEffect.v6DisabledHop s.link req.destination ∧
      ∃ ipHdr,
        (ipLayer R MB).header s.ip req = ok (.Now ipHdr, s.ip) ∧
        LinkEffect.v6DisabledHop s.link ipHdr.requested.next_hop) := by
  unfold tx.Stack.tx_ip_header at h
  obtain ⟨carried, hFam, h⟩ := Library.bind_ok_inv h
  obtain ⟨ans, hHdr, h⟩ := Library.bind_ok_inv h
  have hUnit : { req with options := () } = req := by
    cases req; rfl
  rw [hUnit] at hHdr
  have hIp : (ipLayer R MB).header s.ip req = ok (ans, s.ip) := by
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      (ipMem R MB) s.ip req = _
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
    simp only [hHdr, bind_ok]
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
          have hT := LinkEffect.supported_family linkMem s.link req.destination hEn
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
    (isIp : Bool) (s s' : iface.InterfaceOf R MB) (ts : time.Instant) (dev dev' : D)
    (set set' : UdpRetrySockets TM UM TE UE B G C O U P Rows Addr) : Prop where
  | ipWait
      (unit : layer.Header (IpSend U32 Unit))
      (offered afterUdp : fictionet_layer_udp.Udp UM U P Rows Addr) (ipWaiting : StackDriven.IpState R MB)
      (udpOffer : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare set.udp.udp s.stack.last_now = ok (some unit, offered))
      (ipHeader : (ipLayer R MB).header s.stack.ip unit.requested = ok (.Later, s.stack.ip))
      (ipWant : (ipLayer R MB).want s.stack.ip s.stack.last_now unit.requested = ok ipWaiting)
      (udpDeferred : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).deferred offered s.stack.last_now = ok afterUdp)
      (netWrite : TransportRetryNetworkWrite s.stack s'.stack) (devWrite : dev' = dev)
      (txTrace : TxDeviceTrace driver ts dev [] dev')
      (stateWrite : s' = { s with stack := { s.stack with ip := ipWaiting, turn := layer.Turn.First } })
      (socketsWrite : set' = { set with udp := { set.udp with udp := afterUdp } }) :
      UdpRetryOps driver tcp udp isIp s s' ts dev dev' set set'
  | ipRefused
      (unit : layer.Header (IpSend U32 Unit))
      (offered afterUdp : fictionet_layer_udp.Udp UM U P Rows Addr) (why : SendRefusal)
      (udpOffer : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare set.udp.udp s.stack.last_now = ok (some unit, offered))
      (ipHeader : (ipLayer R MB).header s.stack.ip unit.requested = ok (.Never why, s.stack.ip))
      (udpUnsent : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unsent offered s.stack.last_now why = ok afterUdp)
      (netWrite : TransportRetryNetworkWrite s.stack s'.stack) (devWrite : dev' = dev)
      (txTrace : TxDeviceTrace driver ts dev [] dev')
      (stateWrite : s' = { s with stack := { s.stack with turn := layer.Turn.First } })
      (socketsWrite : set' = { set with udp := { set.udp with udp := afterUdp } }) :
      UdpRetryOps driver tcp udp isIp s s' ts dev dev' set set'
  | bareDisabled
      (hIsIp : isIp = true) (unit : layer.Header (IpSend U32 Unit))
      (offered afterUdp : fictionet_layer_udp.Udp UM U P Rows Addr) (ipHdr : layer.Header (Frame U32))
      (udpOffer : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare set.udp.udp s.stack.last_now = ok (some unit, offered))
      (ipHeader : (ipLayer R MB).header s.stack.ip unit.requested = ok (.Now ipHdr, s.stack.ip))
      (unsupported : Link.supports_family linkMem s.stack.link unit.requested.destination = ok false)
      (dstDisabled : LinkEffect.v6DisabledHop s.stack.link unit.requested.destination)
      (hopDisabled : LinkEffect.v6DisabledHop s.stack.link ipHdr.requested.next_hop)
      (fastHeader : tx.Stack.tx_ip_header { s.stack with turn := layer.Turn.Second } unit.requested = ok (.Never .LocalNetwork))
      (udpUnsent : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unsent offered s.stack.last_now .LocalNetwork = ok afterUdp)
      (netWrite : TransportRetryNetworkWrite s.stack s'.stack) (devWrite : dev' = dev)
      (txTrace : TxDeviceTrace driver ts dev [] dev')
      (stateWrite : s' = { s with stack := { s.stack with turn := layer.Turn.First } })
      (socketsWrite : set' = { set with udp := { set.udp with udp := afterUdp } }) :
      UdpRetryOps driver tcp udp isIp s s' ts dev dev' set set'
  | ethLinkWait
      (hIsIp : isIp = false) (unit : layer.Header (IpSend U32 Unit))
      (offered marked afterUdp : fictionet_layer_udp.Udp UM U P Rows Addr)
      (ipHdr : layer.Header (Frame U32)) (linkWaiting : StackDriven.LinkState) (token : Option U64)
      (udpOffer : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare set.udp.udp s.stack.last_now = ok (some unit, offered))
      (ipHeader : (ipLayer R MB).header s.stack.ip unit.requested = ok (.Now ipHdr, s.stack.ip))
      (sendTo : Link.send_to linkMem s.stack.link ipHdr.requested = ok (.Later, s.stack.link))
      (linkPrepHdr : Link.prepare_header linkMem s.stack.link ipHdr.requested = ok (.Later, s.stack.link))
      (linkHeader : linkTakes.LayerInst.header s.stack.link ipHdr.requested = ok (.Later, s.stack.link))
      (linkWant : linkTakes.LayerInst.want s.stack.link s.stack.last_now ipHdr.requested = ok linkWaiting)
      (resolving : linkTakes.LayerInst.resolving_v6 linkWaiting ipHdr.requested = ok (token, linkWaiting))
      (waitV6 : (match (generalizing := false) token with
        | none => ok offered
        | some hop => (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).waiting_for_v6 offered hop) = ok marked)
      (udpDeferred : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).deferred marked s.stack.last_now = ok afterUdp)
      (netWrite : TransportRetryNetworkWrite s.stack s'.stack) (devWrite : dev' = dev)
      (txTrace : TxDeviceTrace driver ts dev [] dev')
      (stateWrite : s' = { s with stack := { s.stack with
        link := linkWaiting, turn := layer.Turn.First,
        link_due := if linkWaiting.due < linkWaiting.arp_due then linkWaiting.due else linkWaiting.arp_due } })
      (socketsWrite : set' = { set with udp := { set.udp with udp := afterUdp } }) :
      UdpRetryOps driver tcp udp isIp s s' ts dev dev' set set'
  | ethLinkRefused
      (hIsIp : isIp = false) (unit : layer.Header (IpSend U32 Unit))
      (offered afterUdp : fictionet_layer_udp.Udp UM U P Rows Addr)
      (ipHdr : layer.Header (Frame U32)) (why sr : SendRefusal)
      (udpOffer : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare set.udp.udp s.stack.last_now = ok (some unit, offered))
      (ipHeader : (ipLayer R MB).header s.stack.ip unit.requested = ok (.Now ipHdr, s.stack.ip))
      (sendTo : Link.send_to linkMem s.stack.link ipHdr.requested = ok (.Never why, s.stack.link))
      (linkPrepHdr : Link.prepare_header linkMem s.stack.link ipHdr.requested = ok (.Never why, s.stack.link))
      (linkHeader : linkTakes.LayerInst.header s.stack.link ipHdr.requested = ok (.Never why, s.stack.link))
      (refusalConv : tx.transport_refusal why ipHdr.len = ok sr)
      (udpUnsent : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unsent offered s.stack.last_now sr = ok afterUdp)
      (netWrite : TransportRetryNetworkWrite s.stack s'.stack) (devWrite : dev' = dev)
      (txTrace : TxDeviceTrace driver ts dev [] dev')
      (stateWrite : s' = { s with stack := { s.stack with turn := layer.Turn.First } })
      (socketsWrite : set' = { set with udp := { set.udp with udp := afterUdp } }) :
      UdpRetryOps driver tcp udp isIp s s' ts dev dev' set set'

/-- Exact 3-way Bare IP (`isIp = true`) extraction for `InterfaceOf.udp_step`
returning `.Retry` (`.ipWait`, `.ipRefused`, or `.bareDisabled`). -/
theorem udp_ip_step_retry_operations
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : UdpRetrySockets TM UM TE UE B G C O U P Rows Addr}
    (step : iface.egress.InterfaceOf.udp_step true driver tcp udp s ts dev set =
      ok (.Retry, s', dev', set')) :
    UdpRetryOps driver tcp udp true s s' ts dev dev' set set' := by
  unfold iface.egress.InterfaceOf.udp_step at step
  simp only [↓reduceIte] at step
  obtain ⟨⟨offer, st1, u1⟩, ranPrepare, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  cases offer with
  | None => cases (Prod.mk.inj (Library.ok_inj step)).1
  | Emit plan =>
    obtain ⟨⟨sent, _, _, _⟩, _, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases sent <;> simp only [Bool.false_eq_true, ↓reduceIte] at step <;>
      cases (Prod.mk.inj (Library.ok_inj step)).1
  | Retry =>
    simp only [ok.injEq, Prod.mk.injEq] at step
    obtain ⟨-, rfl, rfl, rfl⟩ := step
    unfold tx.Stack.prepare_udp_ip at ranPrepare
    obtain ⟨⟨found, offered⟩, udpOffer, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
    simp only [uncurry_apply_pair] at ranPrepare
    cases found with
    | none => cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
    | some unit =>
      obtain ⟨ans, fastHdr, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
      cases ans with
      | Now ipHdr =>
        obtain ⟨_, _, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
        cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
      | Later =>
        obtain ⟨ipWaiting, hWant, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
        obtain ⟨afterUdp, hDef, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
        simp only [ok.injEq, Prod.mk.injEq] at ranPrepare
        obtain ⟨-, rfl, rfl⟩ := ranPrepare
        have hIpHdr : (ipLayer R MB).header s.stack.ip unit.requested = ok (.Later, s.stack.ip) :=
          tx_ip_header_later_inv fastHdr
        exact .ipWait unit offered afterUdp ipWaiting udpOffer hIpHdr hWant hDef
          (.ipWant unit.requested rfl hWant) rfl (.nil dev) rfl rfl
      | Never why =>
        obtain ⟨afterUdp, hUnsent, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
        simp only [ok.injEq, Prod.mk.injEq] at ranPrepare
        obtain ⟨-, rfl, rfl⟩ := ranPrepare
        rcases tx_ip_header_never_inv fastHdr with hIpRef | ⟨rfl, hUnsup, hDstDis, ipHdr, hIpHdr, hHopDis⟩
        · exact .ipRefused unit offered afterUdp why udpOffer hIpRef hUnsent
            (.unchanged rfl rfl) rfl (.nil dev) rfl rfl
        · exact .bareDisabled rfl unit offered afterUdp ipHdr udpOffer hIpHdr
            hUnsup hDstDis hHopDis fastHdr hUnsent
            (.unchanged rfl rfl) rfl (.nil dev) rfl rfl

/-- Exact 4-way Ethernet (`isIp = false`) extraction for `InterfaceOf.udp_step`
returning `.Retry` (`.ipWait`, `.ipRefused`, `.ethLinkWait`, or `.ethLinkRefused`). -/
theorem udp_eth_step_retry_operations
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : UdpRetrySockets TM UM TE UE B G C O U P Rows Addr}
    (step : iface.egress.InterfaceOf.udp_step false driver tcp udp s ts dev set =
      ok (.Retry, s', dev', set')) :
    UdpRetryOps driver tcp udp false s s' ts dev dev' set set' := by
  unfold iface.egress.InterfaceOf.udp_step at step
  simp only [Bool.false_eq_true, ↓reduceIte] at step
  obtain ⟨⟨offer, st1, u1⟩, ranPrepare, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  cases offer with
  | None => cases (Prod.mk.inj (Library.ok_inj step)).1
  | Emit plan =>
    obtain ⟨⟨sent, _, _, _⟩, _, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases sent <;> simp only [Bool.false_eq_true, ↓reduceIte] at step <;>
      cases (Prod.mk.inj (Library.ok_inj step)).1
  | Retry =>
    simp only [ok.injEq, Prod.mk.injEq] at step
    obtain ⟨-, rfl, rfl, rfl⟩ := step
    unfold tx.Stack.prepare_udp_eth at ranPrepare
    obtain ⟨⟨found, offered⟩, udpOffer, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
    simp only [uncurry_apply_pair] at ranPrepare
    cases found with
    | none => cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
    | some unit =>
      unfold tx.Stack.prepare_udp_eth_unit at ranPrepare
      obtain ⟨⟨ipAns, ip1⟩, ipHdrRun, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
      simp only [uncurry_apply_pair] at ranPrepare
      have hIpEq : ip1 = s.stack.ip := ip_header_eq_self ipHdrRun
      subst hIpEq
      cases ipAns with
      | Later =>
        obtain ⟨ipWaiting, hWant, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
        obtain ⟨afterUdp, hDef, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
        simp only [ok.injEq, Prod.mk.injEq] at ranPrepare
        obtain ⟨-, rfl, rfl⟩ := ranPrepare
        exact .ipWait unit offered afterUdp ipWaiting udpOffer ipHdrRun hWant hDef
          (.ipWant unit.requested rfl hWant) rfl (.nil dev) rfl rfl
      | Never why =>
        obtain ⟨afterUdp, hUnsent, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
        simp only [ok.injEq, Prod.mk.injEq] at ranPrepare
        obtain ⟨-, rfl, rfl⟩ := ranPrepare
        exact .ipRefused unit offered afterUdp why udpOffer ipHdrRun hUnsent
          (.unchanged rfl rfl) rfl (.nil dev) rfl rfl
      | Now ipHdr =>
        obtain ⟨⟨stLink, link1⟩, sendToRun, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
        simp only [uncurry_apply_pair] at ranPrepare
        have hSendSave := sendToRun
        unfold Link.send_to at sendToRun
        obtain ⟨⟨linkAns, link2⟩, linkPrepHdr, hSendEnd⟩ := Library.bind_ok_inv sendToRun
        simp only [uncurry_apply_pair] at hSendEnd
        cases linkAns with
        | Now _ =>
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hSendEnd
          obtain ⟨_, _, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          obtain ⟨_, _, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          split at ranPrepare <;> cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
        | Later =>
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hSendEnd
          have hLinkSame : link2 = s.stack.link :=
            link_prepare_nonready_keeps_link (fun _ eq => by cases eq) linkPrepHdr
          subst hLinkSame
          obtain ⟨⟨st2, afterUdp⟩, hUnres, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at ranPrepare
          obtain ⟨-, rfl, rfl⟩ := ranPrepare
          have hLinkHdr := (LinkEffect.send_to_header linkMem s.stack.link ipHdr.requested
            .Later s.stack.link linkPrepHdr).2
          obtain ⟨linkWaiting, token, marked, hLinkWant, hRes, hWaitV6, hDef, hStEq⟩ :=
            udp_unresolved_eth_operations udp hUnres
          subst hStEq
          exact .ethLinkWait rfl unit offered marked afterUdp ipHdr linkWaiting token
            udpOffer ipHdrRun hSendSave linkPrepHdr hLinkHdr hLinkWant hRes hWaitV6 hDef
            (.linkWant ipHdr.requested rfl hLinkWant) rfl (.nil dev) rfl rfl
        | Never why =>
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hSendEnd
          have hLinkSame : link2 = s.stack.link :=
            link_prepare_nonready_keeps_link (fun _ eq => by cases eq) linkPrepHdr
          subst hLinkSame
          obtain ⟨sr, hConv, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          obtain ⟨afterUdp, hUnsent, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          simp only [ok.injEq, Prod.mk.injEq] at ranPrepare
          obtain ⟨-, rfl, rfl⟩ := ranPrepare
          have hLinkHdr := (LinkEffect.send_to_header linkMem s.stack.link ipHdr.requested
            (.Never why) s.stack.link linkPrepHdr).2
          exact .ethLinkRefused rfl unit offered afterUdp ipHdr why sr
            udpOffer ipHdrRun hSendSave linkPrepHdr hLinkHdr hConv hUnsent
            (.unchanged rfl rfl) rfl (.nil dev) rfl rfl

/-- Unified extraction of `UdpRetryOps` from any native `InterfaceOf.udp_step`
returning `.Retry` across both media (zero extra lower prepare or quiet premise). -/
theorem udp_step_retry_operations
    (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : UdpRetrySockets TM UM TE UE B G C O U P Rows Addr}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
      ok (.Retry, s', dev', set')) :
    UdpRetryOps driver tcp udp isIp s s' ts dev dev' set set' := by
  cases isIp with
  | true => exact udp_ip_step_retry_operations driver tcp udp step
  | false => exact udp_eth_step_retry_operations driver tcp udp step

/-! ## Section 3: Joined `networkTakes` adapters (arbitrary retained `netPending`) -/

/-- Joined `(networkTakes R MB).LayerInst.{header,want,resolving_v6}` view of
each UDP `.Retry` branch on `⟨s.stack.link, s.stack.ip, netPending⟩`, preserving
any retained `netPending` with zero extra lower prepare or global quiet premise. -/
inductive UdpRetryNetworkOps
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s s' : iface.InterfaceOf R MB)
    (set set' : UdpRetrySockets TM UM TE UE B G C O U P Rows Addr)
    (netPending : layer.Pending (Frame U32)) : Prop
  | deferred {unit : layer.Header (IpSend U32 Unit)}
      {offered marked afterUdp : fictionet_layer_udp.Udp UM U P Rows Addr} {token : Option U64}
      (udpPrep : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare set.udp.udp s.stack.last_now = ok (some unit, offered))
      (netHdr : (networkTakes R MB).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (.Later, ⟨s.stack.link, s.stack.ip, netPending⟩))
      (netWant : (networkTakes R MB).LayerInst.want ⟨s.stack.link, s.stack.ip, netPending⟩ s.stack.last_now unit.requested =
        ok ⟨s'.stack.link, s'.stack.ip, netPending⟩)
      (netResolving : (networkTakes R MB).LayerInst.resolving_v6 ⟨s'.stack.link, s'.stack.ip, netPending⟩ unit.requested =
        ok (token, ⟨s'.stack.link, s'.stack.ip, netPending⟩))
      (recorded : (match (generalizing := false) token with
        | none => ok offered
        | some hop => (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).waiting_for_v6 offered hop) = ok marked)
      (udpDefer : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).deferred marked s.stack.last_now = ok afterUdp)
      (turnEq : s'.stack.turn = layer.Turn.First)
      (socketsEq : set' = { set with udp := { set.udp with udp := afterUdp } }) :
      UdpRetryNetworkOps udp s s' set set' netPending
  | refused {unit : layer.Header (IpSend U32 Unit)}
      {offered afterUdp : fictionet_layer_udp.Udp UM U P Rows Addr} {reported : SendRefusal}
      (udpPrep : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare set.udp.udp s.stack.last_now = ok (some unit, offered))
      (netHdr : (networkTakes R MB).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (.Never reported, ⟨s.stack.link, s.stack.ip, netPending⟩))
      (udpUnsent : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unsent offered s.stack.last_now reported = ok afterUdp)
      (linkEq : s'.stack.link = s.stack.link) (ipEq : s'.stack.ip = s.stack.ip)
      (turnEq : s'.stack.turn = layer.Turn.First)
      (socketsEq : set' = { set with udp := { set.udp with udp := afterUdp } }) :
      UdpRetryNetworkOps udp s s' set set' netPending

/-- Map every `UdpRetryOps` branch to its exact joined
`(networkTakes R MB).LayerInst.{header,want,resolving_v6}` operations on
`⟨s.stack.link, s.stack.ip, netPending⟩` for arbitrary `netPending`. -/
theorem udp_retry_network_operations
    {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp : Bool} {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : UdpRetrySockets TM UM TE UE B G C O U P Rows Addr}
    (ops : UdpRetryOps driver tcp udp isIp s s' ts dev dev' set set')
    (netPending : layer.Pending (Frame U32))
    (ipHeaderBound : isIp = false → ∀ req (hdr : layer.Header (Frame U32)),
      (ipLayer R MB).header s.stack.ip req = ok (.Now hdr, s.stack.ip) → hdr.len.val ≤ U32.max) :
    UdpRetryNetworkOps udp s s' set set' netPending := by
  cases ops with
  | ipWait unit _ _ ipWaiting udpOffer ipHeader ipWant udpDeferred _ _ _ stateWrite socketsWrite =>
    subst stateWrite
    have hNetHdr : (networkTakes R MB).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (.Later, ⟨s.stack.link, s.stack.ip, netPending⟩) := by
      unfold networkTakes; dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
      rw [ipHeader, bind_ok]; simp only [uncurry_apply_pair, bind_ok]
    have hIpWant : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
        (ipMem R MB) s.stack.ip s.stack.last_now unit.requested = ok ipWaiting := ipWant
    have hNetWant : (networkTakes R MB).LayerInst.want ⟨s.stack.link, s.stack.ip, netPending⟩
        s.stack.last_now unit.requested = ok ⟨s.stack.link, ipWaiting, netPending⟩ := by
      unfold networkTakes; dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.want
      rw [ipHeader, bind_ok]; simp only [uncurry_apply_pair, hIpWant, bind_ok]
    exact .deferred udpOffer hNetHdr hNetWant
      (network_ip_wait_has_no_resolution ipHeader ipWant) rfl udpDeferred rfl socketsWrite
  | ipRefused unit _ _ why udpOffer ipHeader udpUnsent _ _ _ stateWrite socketsWrite =>
    subst stateWrite
    have hNetHdr : (networkTakes R MB).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (.Never why, ⟨s.stack.link, s.stack.ip, netPending⟩) := by
      unfold networkTakes; dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
      rw [ipHeader, bind_ok]; simp only [uncurry_apply_pair, bind_ok]
    exact .refused udpOffer hNetHdr udpUnsent rfl rfl rfl socketsWrite
  | bareDisabled _ unit _ _ ipHdr udpOffer ipHeader _ _ hopDisabled _ udpUnsent _ _ _ stateWrite socketsWrite =>
    subst stateWrite
    obtain ⟨_, _, hDec⟩ := LinkEffect.decide_of_header linkMem (.disabledV6 hopDisabled)
    have hPrepLink : Link.prepare_header linkMem s.stack.link ipHdr.requested = ok (.Never .LocalNetwork, s.stack.link) := by
      unfold Link.prepare_header; rw [LinkEffect.decide_of_run linkMem hDec, bind_ok]; rfl
    have hLinkHdr : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header linkMem s.stack.link
        ipHdr.requested = ok (.Never .LocalNetwork, s.stack.link) :=
      (LinkEffect.send_to_header linkMem s.stack.link ipHdr.requested (.Never .LocalNetwork) s.stack.link hPrepLink).2
    have hFwd : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.forward_prepared_refusal
        (ipMem R MB) s.stack.ip .LocalNetwork ipHdr.len = ok .LocalNetwork := rfl
    have hNetHdr : (networkTakes R MB).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (.Never .LocalNetwork, ⟨s.stack.link, s.stack.ip, netPending⟩) := by
      unfold networkTakes; dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
      rw [ipHeader, bind_ok]; simp only [uncurry_apply_pair, hLinkHdr, bind_ok, hFwd]
    exact .refused udpOffer hNetHdr udpUnsent rfl rfl rfl socketsWrite
  | ethLinkWait _ unit _ _ _ ipHdr linkWaiting token udpOffer ipHeader _ _ linkHeader linkWant resolving waitV6 udpDeferred _ _ _ stateWrite socketsWrite =>
    subst stateWrite
    have hLinkHdr : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        linkMem s.stack.link ipHdr.requested = ok (.Later, s.stack.link) := linkHeader
    have hLinkWant : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
        linkMem s.stack.link s.stack.last_now ipHdr.requested = ok linkWaiting := linkWant
    have hRes : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6
        linkMem linkWaiting ipHdr.requested = ok (token, linkWaiting) := resolving
    have hNetHdr : (networkTakes R MB).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (.Later, ⟨s.stack.link, s.stack.ip, netPending⟩) := by
      unfold networkTakes; dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
      rw [ipHeader, bind_ok]; simp only [uncurry_apply_pair, hLinkHdr, bind_ok]
    have hNetWant : (networkTakes R MB).LayerInst.want ⟨s.stack.link, s.stack.ip, netPending⟩
        s.stack.last_now unit.requested = ok ⟨linkWaiting, s.stack.ip, netPending⟩ := by
      unfold networkTakes; dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.want
      rw [ipHeader, bind_ok]; simp only [uncurry_apply_pair, hLinkWant, bind_ok]
    have hNetRes : (networkTakes R MB).LayerInst.resolving_v6 ⟨linkWaiting, s.stack.ip, netPending⟩
        unit.requested = ok (token, ⟨linkWaiting, s.stack.ip, netPending⟩) := by
      unfold networkTakes; dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6
      rw [ipHeader, bind_ok]; simp only [uncurry_apply_pair, hRes, bind_ok]
    exact .deferred udpOffer hNetHdr hNetWant hNetRes waitV6 udpDeferred rfl socketsWrite
  | ethLinkRefused hIsIp unit _ _ ipHdr why sr udpOffer ipHeader _ _ linkHeader refusalConv udpUnsent _ _ _ stateWrite socketsWrite =>
    subst stateWrite
    have hLinkHdr : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        linkMem s.stack.link ipHdr.requested = ok (.Never why, s.stack.link) := linkHeader
    have hFwd := StackGlue.ip_prepared_refusal_eq s.stack.ip why ipHdr.len
      (ipHeaderBound hIsIp unit.requested ipHdr ipHeader)
    rw [refusalConv] at hFwd
    have hNetHdr : (networkTakes R MB).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
        ok (.Never sr, ⟨s.stack.link, s.stack.ip, netPending⟩) := by
      unfold networkTakes; dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
      rw [ipHeader, bind_ok]; simp only [uncurry_apply_pair, hLinkHdr, hFwd, bind_ok]
    exact .refused udpOffer hNetHdr udpUnsent rfl rfl rfl socketsWrite

/-! ## Section 4: Framing, network-history transport, and following `lower_step` handoff -/

/-- Concise both-media framing and handoff-readiness corollary for native
`InterfaceOf.udp_step` returning `.Retry`. -/
theorem udp_step_retry_frame_and_handoff_state
    (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : UdpRetrySockets TM UM TE UE B G C O U P Rows Addr}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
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
  | ipWait unit offered _ _ udpOffer _ _ _ _ devWrite txTrace stateWrite socketsWrite =>
    subst stateWrite; subst socketsWrite; exact ⟨hWrite, devWrite, txTrace, rfl, rfl, hClock, rfl, rfl, rfl, hReady, ⟨unit, offered, udpOffer⟩⟩
  | ipRefused unit offered _ _ udpOffer _ _ _ devWrite txTrace stateWrite socketsWrite =>
    subst stateWrite; subst socketsWrite; exact ⟨hWrite, devWrite, txTrace, rfl, rfl, hClock, rfl, rfl, rfl, hReady, ⟨unit, offered, udpOffer⟩⟩
  | bareDisabled _ unit offered _ _ udpOffer _ _ _ _ _ _ _ devWrite txTrace stateWrite socketsWrite =>
    subst stateWrite; subst socketsWrite; exact ⟨hWrite, devWrite, txTrace, rfl, rfl, hClock, rfl, rfl, rfl, hReady, ⟨unit, offered, udpOffer⟩⟩
  | ethLinkWait _ unit offered _ _ _ _ _ udpOffer _ _ _ _ _ _ _ _ _ devWrite txTrace stateWrite socketsWrite =>
    subst stateWrite; subst socketsWrite; exact ⟨hWrite, devWrite, txTrace, rfl, rfl, hClock, rfl, rfl, rfl, hReady, ⟨unit, offered, udpOffer⟩⟩
  | ethLinkRefused _ unit offered _ _ _ _ udpOffer _ _ _ _ _ _ _ devWrite txTrace stateWrite socketsWrite =>
    subst stateWrite; subst socketsWrite; exact ⟨hWrite, devWrite, txTrace, rfl, rfl, hClock, rfl, rfl, rfl, hReady, ⟨unit, offered, udpOffer⟩⟩

/-- Transport the joined Link/IP `ChainInv` across any native `.Retry` UDP step
for arbitrary pre/post `networkPending`, with zero extra lower prepare or global quiet premise. -/
theorem udp_step_retry_keeps_network_history
    {LQ LA IQ IA : Type}
    {linkApi : Api StackDriven.LinkState LQ LA} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {linkBound ipBound linkBack ipBack pairBack linkInv ipInv
      ipSized linkSized wireSized linkInside ipInside}
    {linkArrival ipArrival : _ → Prop}
    (linkLaws : Lawful linkTakes linkApi linkBound linkBack ipBack linkInv linkSized wireSized
      (fun _ => True) linkInside linkArrival)
    (ipLaws : Lawful (ipTakes R MB) ipApi ipBound ipBack pairBack ipInv ipSized linkSized
      (fun _ => True) ipInside ipArrival)
    {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : UdpRetrySockets TM UM TE UE B G C O U P Rows Addr}
    {pending pendingAfter : layer.Pending (Frame U32)} {history : _}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
      ok (.Retry, s', dev', set'))
    (live : ChainInv linkTakes (ipTakes R MB) linkInv ipInv ⟨s.stack.link, s.stack.ip, pending⟩ history) :
    ChainInv linkTakes (ipTakes R MB) linkInv ipInv ⟨s'.stack.link, s'.stack.ip, pendingAfter⟩ history :=
  (udp_step_retry_network_write (before := ⟨s, dev, set⟩) (after := ⟨s', dev', set'⟩) step).keeps_network_history
    linkLaws ipLaws live

/-- Interface a native UDP `.Retry` directly with the single following native
`lower_step` and its `RetryHandoff`, deriving `LowerStackReady mid` automatically
from `LowerStackReady ready` via `udp_step_retry_ready`. -/
theorem udp_step_retry_following_lower_step_handoff
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api (Joined R MB TM UM B G C O U P Rows Addr) Q A}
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
    {initial : Joined R MB TM UM B G C O U P Rows Addr}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {ready preRetry mid : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    {isIp : Bool} {answer : iface.Went} {stack : Stack R MB} {dev : D}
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
    (retry : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.concrete.ifaceState now
      ready.concrete.dev ready.concrete.sockets = ok (.Retry, mid.concrete.toTuple))
    (readyOk : LowerStackReady ready.concrete.ifaceState.stack)
    (sizeBound : HEADER.val + b₂ ≤ Usize.max)
    (deviceExact : DeviceTransmitExact driver ready.concrete.dev now)
    (lower : iface.egress.InterfaceOf.lower_step driver mid.concrete.ifaceState.stack now
      mid.concrete.dev = ok (answer, stack, dev)) :
    ∃ control joined output ops,
      let next : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr :=
        ⟨{ mid.concrete with ifaceState := { mid.concrete.ifaceState with stack }, dev }, control, joined⟩
      LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst mid answer output next ∧
      RelatedByRows
        tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        next.concrete.ifaceState next.concrete.sockets next.control next.joined ∧
      PollReach tcp udp api initial next.joined ∧
      LayerStatesLive bundle next.joined ∧
      TxDeviceTrace driver now ready.concrete.dev ops next.concrete.dev ∧
      ops.map FrameOp.bytes = output.toList := by
  have hDevEq : mid.concrete.dev = ready.concrete.dev :=
    (udp_step_retry_frame_and_handoff_state isIp driver tcp udp retry).2.1
  have hMidReady : LowerStackReady mid.concrete.ifaceState.stack :=
    (udp_step_retry_ready isIp driver tcp udp retry readyOk).1
  obtain ⟨control, joined, output, ops, hCall, hRel, hReach, hLive, hTx, hBytes⟩ :=
    lower_step_replay_after_udp_retry extract live related midRelated reach handoff retry
      hMidReady sizeBound (hDevEq.symm ▸ deviceExact) lower
  exact ⟨control, joined, output, ops, hCall, hRel, hReach, hLive, hDevEq ▸ hTx, hBytes⟩

end UdpRetryOperations

#print axioms udp_unresolved_eth_operations
#print axioms udp_ip_step_retry_operations
#print axioms udp_eth_step_retry_operations
#print axioms udp_step_retry_operations
#print axioms udp_retry_network_operations
#print axioms udp_step_retry_frame_and_handoff_state
#print axioms udp_step_retry_keeps_network_history
#print axioms udp_step_retry_following_lower_step_handoff

end StackGlue.Poll
