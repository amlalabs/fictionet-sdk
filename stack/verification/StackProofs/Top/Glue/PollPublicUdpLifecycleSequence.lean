import StackProofs.Top.Glue.PollNativeEmptyRoutesInductive
import StackProofs.Top.Glue.PollPublicUdpLifecycleBootstrap
import StackProofs.Top.Glue.PollPublicUdpLifecycleLayerMatch
import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseSend
import StackProofs.Top.Glue.PollPublicUdpLifecycleAddRows
import StackProofs.Top.Glue.PollPublicUdpLifecycleReach

/-! # Interleaved public UDP lifecycle, empty-route `configure`, and `InterfaceOf.poll` sequences

Lifts public UDP `SocketSet` and `UdpSockets` lifecycle operations (`add_udp`,
`remove_udp`, layer-admissible `bind`, `close`, `recv`,
`recv_slice`, `permit_ipv4_bootstrap`, `end_ipv4_bootstrap`, `set_options`,
`take_icmp_error`, and matched `Udp.call .Send`) directly into
`PollLiveStateByRows`, `AdmittedNativeEmptyRoutesStagedLive`, `RelatedByRows`,
and `PollReach`, interleaving them freely with empty-route `InterfaceOf.configure`
and public `InterfaceOf.poll` calls. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open UdpLayerTop UdpLayerSim
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

section StagedUdpCallLifting

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
  List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Any `Udp.call` step advances `AdmittedStagedOuter` (both stable and
link-staged branches) without touching Link, IP, or TCP. -/
theorem admitted_staged_outer_udp_call
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {stack : Stack R MB} {j : Layers} {now : U64}
    {cmd : fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8)}
    {scratch scratch' : Slice U8}
    {ans : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
      fictionet_interface_datagrams.IcmpMessage)}
    {u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    (st : AdmittedStagedOuter bundle linkLaws stack j)
    (hCall : Udp.call Udp j.upper.second now cmd scratch = ok (ans, u', scratch')) :
    AdmittedStagedOuter bundle linkLaws stack
      { j with upper := { j.upper with second := u' } } := by
  let q : UdpLayerTop.UdpPullCall := .inl (cmd, scratch)
  let x : UdpLayerTop.UdpPullAnswer := .inl (ans, scratch')
  have hApiCall : (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp)).call
      j.upper.second now q = ok (x, u') := by
    simp [StackDriven.udpApi, q, x, hCall]
  have hStep : ∀ {h}, (∃ log, Rel₄ j.upper.second log h) →
      ∃ log', Rel₄ u' log' (h ++ [.above (.call q), .up (.answer x)]) := by
    rintro h ⟨log, hLive⟩
    obtain ⟨_, _, _, hAct, hAfter, _, _⟩ := bundle.m₄.call now q trivial hLive
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hApiCall.symm.trans hAct)
    exact ⟨_, hAfter⟩
  rcases st with ⟨H, hChain⟩ | ⟨target, hLe, H, hChain⟩
  · exact Or.inl (chainInv_upper_second_call (q := q) (x := x) hChain hStep)
  · exact Or.inr ⟨target, hLe, chainInv_upper_second_call (q := q) (x := x) hChain hStep⟩

/-- Any `Udp.call` step advances `PollReach` under `openPollAddressedConfigApi`. -/
theorem pollReach_udp_call
    {deviceMtu : U32} {allowTcp : Bool} {initial j : Layers} {now : U64}
    {cmd : fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8)}
    {scratch scratch' : Slice U8}
    {ans : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
      fictionet_interface_datagrams.IcmpMessage)}
    {u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial j)
    (hCall : Udp.call Udp j.upper.second now cmd scratch = ok (ans, u', scratch')) :
    PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial
      { j with upper := { j.upper with second := u' } } := by
  have hOne : PollReach tcp udp (openPollApi tcp udp deviceMtu) j
      { j with upper := { j.upper with second := u' } } := by
    refine Reach.call (now := now) (q := .inl (.Second (.inl (cmd, scratch))))
      (x := .inl (.Second (.inl (ans, scratch')))) Reach.start trivial ?_
    simp [openPollApi, chainScheduleApi, pollUdpCallsApi, chainApi, pairApi,
      StackDriven.udpApi, hCall]
  exact PollReach.append prior (with_addressed_config_api hOne allowTcp)

/-- Facade stutter preservation on `PollLiveStateByRows`: any public UDP
operation leaving `ss.udp.udp`, `ss.tcp`, `ifaceState`, and `dev` unchanged
while maintaining `PrefixUdp.socketReady` preserves the complete staged
poll-entry invariant verbatim. -/
theorem pollLiveState_udp_stutter_step
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {ctrl : Control} {j : Layers}
    (hInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws) initial s ss ctrl j)
    (hTcp : ss'.tcp = ss.tcp) (hUdp : ss'.udp.udp = ss.udp.udp)
    (hReady : PrefixUdp.socketReady udp ss') :
    PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws) initial s ss' ctrl j := by
  have hRel' : RelatedByRows TcpRows s ss' ctrl j := by
    refine ⟨by rw [hTcp]; exact hInv.related.1, ?_⟩
    rw [hInv.related.2]
    unfold withTcpRows joinedView
    rw [hTcp, hUdp]
  have hPollReady' : AdmittedNativePollReady udp s ss' :=
    { hInv.startLive.1 with socketsReady := hReady }
  exact { hInv with
    related := hRel'
    quiet := by rw [hTcp, hUdp]; exact hInv.quiet
    startLive := ⟨hPollReady', hInv.startLive.2.1, hInv.startLive.2.2.1, hInv.startLive.2.2.2⟩ }

/-- Matched `Udp.call` preservation on `PollLiveStateByRows`: any public UDP
operation leaving `ss.tcp`, `ifaceState`, and `dev` unchanged whose `ss'.udp.udp`
matches `Udp.call` (keeping `too_big = none` and `PrefixUdp.socketReady`)
advances `PollReach`, `RelatedByRows`, and `AdmittedNativeEmptyRoutesStagedLive`. -/
theorem pollLiveState_udp_matched_call_step
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {ctrl : Control} {j : Layers} {now : U64}
    {cmd : fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8)}
    {scratch scratch' : Slice U8}
    {ans : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
      fictionet_interface_datagrams.IcmpMessage)}
    (hInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws) initial s ss ctrl j)
    (hTcp : ss'.tcp = ss.tcp) (hTooBig : ss'.udp.udp.too_big = none)
    (hReady : PrefixUdp.socketReady udp ss')
    (hCall : Udp.call Udp ss.udp.udp now cmd scratch = ok (ans, ss'.udp.udp, scratch')) :
    PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws) initial s ss' ctrl
      { j with upper := { j.upper with second := ss'.udp.udp } } := by
  have hSameUdp : j.upper.second = ss.udp.udp := by rw [hInv.related.2]; rfl
  rw [← hSameUdp] at hCall
  have hRel' : RelatedByRows TcpRows s ss' ctrl
      { j with upper := { j.upper with second := ss'.udp.udp } } := by
    refine ⟨by rw [hTcp]; exact hInv.related.1, ?_⟩
    conv_lhs => rw [hInv.related.2]
    unfold withTcpRows joinedView
    rw [hTcp]
  have hPollReady' : AdmittedNativePollReady udp s ss' :=
    { hInv.startLive.1 with socketsReady := hReady }
  exact { hInv with
    related := hRel'
    prior := pollReach_udp_call hInv.prior hCall
    quiet := ⟨by rw [hTcp]; exact hInv.quiet.1, hTooBig⟩
    startLive := ⟨hPollReady', hInv.startLive.2.1, hInv.startLive.2.2.1,
      admitted_staged_outer_udp_call hInv.startLive.2.2.2 hCall⟩ }

end StagedUdpCallLifting

section LifecycleStepDefinitions

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- One step in an interleaved public UDP lifecycle sequence:
- `addUdp`: `SocketSet.add_udp` that leaves the UDP rows as they were (`of_add` says when it does)
- `udpFacadeStutter`: facade-only UDP operations (`set_options`, `take_icmp_error`, invalid-handle rejections)
- `permitBootstrap`: `SocketSet.permit_ipv4_bootstrap` (unconditional `Udp.call .PermitBootstrap` match)
- `endBootstrap`: `SocketSet.end_ipv4_bootstrap` (unconditional `Udp.call .EndBootstrap` match)
- `udpLayerCall`: any direct layer-admissible `Udp.call` step (including layer-matched `bind`, `close`/`remove_udp`, `recv`/`recv_slice`, and `.Send`)
- `configure`: empty-route `InterfaceOf.configure` (accepted or rejected)
- `poll`: public `InterfaceOf.poll`. -/
inductive PublicUdpLifecycleStep
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → State → Prop where
  | addUdp {before after : State} (res : core.result.Result sockets.UdpHandle sockets.Full)
      (ran : sockets.SocketSet.add_udp tcp udp before.sockets = ok (res, after.sockets))
      (udpEq : after.sockets.udp.udp = before.sockets.udp.udp)
      (readyAfter : PrefixUdp.socketReady udp after.sockets)
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      PublicUdpLifecycleStep driver tcp udp before after
  | udpFacadeStutter {before after : State}
      (tcpEq : after.sockets.tcp = before.sockets.tcp)
      (udpEq : after.sockets.udp.udp = before.sockets.udp.udp)
      (readyAfter : PrefixUdp.socketReady udp after.sockets)
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      PublicUdpLifecycleStep driver tcp udp before after
  | permitBootstrap {before after : State} (h : sockets.UdpHandle)
      (res : core.result.Result Unit sockets.udp.BootstrapError)
      (ran : sockets.SocketSet.permit_ipv4_bootstrap tcp udp before.sockets h = ok (res, after.sockets))
      (tooBigAfter : after.sockets.udp.udp.too_big = none)
      (readyAfter : PrefixUdp.socketReady udp after.sockets)
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      PublicUdpLifecycleStep driver tcp udp before after
  | endBootstrap {before after : State} (h : sockets.UdpHandle)
      (res : core.result.Result Unit sockets.InvalidHandle)
      (ran : sockets.SocketSet.end_ipv4_bootstrap tcp udp before.sockets h = ok (res, after.sockets))
      (tooBigAfter : after.sockets.udp.udp.too_big = none)
      (readyAfter : PrefixUdp.socketReady udp after.sockets)
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      PublicUdpLifecycleStep driver tcp udp before after
  | udpLayerCall {before after : State} (now : U64)
      (cmd : fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8))
      (scratch scratch' : Slice U8)
      (ans : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage))
      (ran : Udp.call (udpMemOf udp) before.sockets.udp.udp now cmd scratch =
        ok (ans, after.sockets.udp.udp, scratch'))
      (tcpEq : after.sockets.tcp = before.sockets.tcp)
      (tooBigAfter : after.sockets.udp.udp.too_big = none)
      (readyAfter : PrefixUdp.socketReady udp after.sockets)
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      PublicUdpLifecycleStep driver tcp udp before after
  | configure {before after : State} (addressing : iface.Addressing) (applied : Bool)
      (empty : applied = true → EmptyRouting addressing.routing)
      (ran : iface.InterfaceOf.configure before.ifaceState addressing = ok (applied, after.ifaceState))
      (devEq : after.dev = before.dev) (sockEq : after.sockets = before.sockets) :
      PublicUdpLifecycleStep driver tcp udp before after
  | poll {before after : State} (timestamp : time.Instant) (answer : iface.PollResult)
      (ran : iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
        ok (answer, after.toTuple)) :
      PublicUdpLifecycleStep driver tcp udp before after

/-- Finite interleaved sequence of public UDP lifecycle steps, empty-route
`InterfaceOf.configure` calls, and public `InterfaceOf.poll` calls. -/
inductive PublicUdpLifecycleSequence
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → State → Prop where
  | nil (s : State) : PublicUdpLifecycleSequence driver tcp udp s s
  | cons {s₁ s₂ s₃ : State}
      (step : PublicUdpLifecycleStep driver tcp udp s₁ s₂)
      (rest : PublicUdpLifecycleSequence driver tcp udp s₂ s₃) :
      PublicUdpLifecycleSequence driver tcp udp s₁ s₃

/-- Construct a `PublicUdpLifecycleStep` from a layer-admissible `UdpSockets.bind`
using `udpSockets_bind_eq_udp_call`. -/
theorem PublicUdpLifecycleStep.of_bind_admissible
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    {before : State} {us' : sockets.udp.UdpSockets UM UE U P Rows Addr}
    {h : sockets.UdpHandle} {loc : sockets.ListenEndpoint} {count slot : Usize}
    (now : U64)
    (hCount : (udpRowsOf udp).count before.sockets.udp.udp.rows = ok count)
    (hRowOf : sockets.udp.UdpSockets.row_of udp before.sockets.udp h = ok (.Ok slot))
    (hSlotLt : slot.val < count.val)
    (hFirstFree : ∀ (j : Usize) (s : Socket U P), j.val < slot.val →
      (udpRowsOf udp).row before.sockets.udp.udp.rows j = ok (some s) → s.port ≠ 0#u16)
    (hOwn : ∀ a, loc.address = some a → Udp.own (udpMemOf udp) before.sockets.udp.udp a = ok true)
    (hNoOverlap : ∀ (j : Usize) (s : Socket U P) rp, j.val < count.val →
      (udpRowsOf udp).row before.sockets.udp.udp.rows j = ok (some s) → s.port ≠ 0#u16 →
      Socket.receive_port (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
        (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst s = ok rp →
      overlaps rp { address := loc.address, port := loc.port, remote := none } = ok false)
    (hBind : sockets.udp_calls.UdpSockets.bind udp before.sockets.udp h loc = ok (.Ok (), us'))
    (hTooBig : us'.udp.too_big = none)
    (hReady : PrefixUdp.socketReady udp { before.sockets with udp := us' }) :
    PublicUdpLifecycleStep driver tcp udp before
      { before with sockets := { before.sockets with udp := us' } } := by
  obtain ⟨bo, hCall⟩ := udpSockets_bind_eq_udp_call udpRows now (Slice.new U8)
    hCount hRowOf hSlotLt hFirstFree hOwn hNoOverlap hBind
  exact .udpLayerCall now (.Bind { address := loc.address, port := loc.port, remote := none })
    (Slice.new U8) (Slice.new U8) (some (.Bound bo (some slot))) hCall rfl hTooBig hReady rfl rfl

/-- `SocketSet.add_udp` is one step, full or not, with Leaving rows in the
table or not, when no empty row is deferred. -/
theorem PublicUdpLifecycleStep.of_add
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp)) (injective : RowsReadInjective (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before : State} {ss' : Socks} {capacity : Usize} {res : core.result.Result sockets.UdpHandle sockets.Full}
    (table : UdpSocketOccupiedTable udp before.sockets.udp capacity)
    (clean : UdpNoEmptyDeferred udp before.sockets.udp.udp)
    (hAdd : sockets.SocketSet.add_udp tcp udp before.sockets = ok (res, ss')) :
    PublicUdpLifecycleStep driver tcp udp before { before with sockets := ss' } := by
  have native := hAdd
  unfold sockets.SocketSet.add_udp at native
  obtain ⟨⟨_, us'⟩, run, native⟩ := Library.bind_ok_inv native
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj native)
  have after := (udpSockets_add_native_exact udpRows entriesLaw table run).2
  exact .addUdp _ hAdd (udpSockets_add_keeps_udp udpRows injective entriesLaw table clean run)
    ⟨⟨capacity, after.rowCount⟩, after.toUdpNoNamedEmpty⟩ rfl rfl

/-- A successful `UdpSockets.close` is one step, with datagrams queued or not.
An empty row that is still deferred is left out: its step also clears that
deferral, which the layer's `Close` does not. -/
theorem PublicUdpLifecycleStep.of_close
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp)) (injective : RowsReadInjective (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before : State} {us' : sockets.udp.UdpSockets UM UE U P Rows Addr}
    {h : sockets.UdpHandle} {capacity slot : Usize} (now : U64)
    (table : UdpSocketOccupiedTable udp before.sockets.udp capacity) (minted : h.tag ≠ 0#u64)
    (hRowOf : sockets.udp.UdpSockets.row_of udp before.sockets.udp h = ok (.Ok slot))
    (hKept : ∀ row, (udpRowsOf udp).row before.sockets.udp.udp.rows slot = ok (some row) →
      row.tx.len = 0#usize → row.deferred = false)
    (hClose : sockets.udp_calls.UdpSockets.close udp before.sockets.udp h = ok (.Ok (), us'))
    (hTooBig : before.sockets.udp.udp.too_big = none) :
    PublicUdpLifecycleStep driver tcp udp before
      { before with sockets := { before.sockets with udp := us' } } := by
  obtain ⟨after, _, _, _, _, closed⟩ := udpSockets_close_outcome udpRows entriesLaw table minted hClose
  exact .udpLayerCall now (.Close slot) (Slice.new U8) (Slice.new U8) (some (.Closed slot))
    (udpSockets_close_eq_udp_call udpRows injective entriesLaw now (Slice.new U8) table minted hRowOf hKept hClose)
    rfl ((congrArg (fun us => us.udp.too_big) closed.fields).trans hTooBig)
    ⟨⟨capacity, after.rowCount⟩, after.toUdpNoNamedEmpty⟩ rfl rfl

/-- A successful `SocketSet.remove_udp` is the same step. -/
theorem PublicUdpLifecycleStep.of_remove
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp)) (injective : RowsReadInjective (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before : State} {ss' : Socks} {h : sockets.UdpHandle} {capacity slot : Usize} (now : U64)
    (table : UdpSocketOccupiedTable udp before.sockets.udp capacity) (minted : h.tag ≠ 0#u64)
    (hRowOf : sockets.udp.UdpSockets.row_of udp before.sockets.udp h = ok (.Ok slot))
    (hKept : ∀ row, (udpRowsOf udp).row before.sockets.udp.udp.rows slot = ok (some row) →
      row.tx.len = 0#usize → row.deferred = false)
    (hRem : sockets.SocketSet.remove_udp tcp udp before.sockets h = ok (.Ok (), ss'))
    (hTooBig : before.sockets.udp.udp.too_big = none) :
    PublicUdpLifecycleStep driver tcp udp before { before with sockets := ss' } := by
  unfold sockets.SocketSet.remove_udp at hRem
  obtain ⟨⟨_, us'⟩, hClose, hRem⟩ := Library.bind_ok_inv hRem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hRem)
  exact .of_close udpRows injective entriesLaw now table minted hRowOf hKept hClose hTooBig

end LifecycleStepDefinitions

section InterleavedLifecycleSequence

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
  List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst
local notation "initialSix" => RfcFormIpReading.ipSixOf 0#u128 []

/-- Arbitrary interleaved sequences of public UDP lifecycle operations,
empty-route `InterfaceOf.configure`, and public `InterfaceOf.poll` preserve
`AdmittedNativeEmptyRoutesStagedLive`, `EmptyContextRoutes`, `RelatedByRows`,
`PollReach`, and live `Rel₂ final.lower.upper`. -/
theorem admitted_public_udp_lifecycle_sequence
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State} {bundleInitial : Layers}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (laws : EmptyRouteConfigBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    (seed : AdmittedLayerStatesLive bundle (joinedView s ss initControl))
    (seq : PublicUdpLifecycleSequence driver tcp udp ⟨s, dev', ss⟩ out) :
    ∃ controlOut final,
      dev' = dev ∧
      EmptyContextRoutes out.ifaceState.cx ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedNativeEmptyRoutesStagedLive bundle laws.linkLaws)
        (joinedView s ss initControl) out.ifaceState out.sockets controlOut final ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      ∃ g₂ h₂, Rel₂ final.lower.upper g₂ h₂ := by
  have hSock := initial_sockets_of_new tcpRows udpRows startTcp installed onDevice startUdp sockNew
  have hReady : PrefixUdp.socketReady udp ss := ⟨hSock.udpCount, hSock.udpNoNamed⟩
  obtain ⟨hDevEq, _, hInitLive, _, _, _⟩ := pollLiveState_of_new
    (api := openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
    (live := AdmittedNativeEmptyRoutesStagedLive bundle laws.linkLaws)
    tcpRows udpRows ifaceNew startTcp installed onDevice startUdp sockNew
    ⟨admittedNativePollReady_of_new ifaceNew hReady, rfl,
      emptyContextRoutes_of_iface_new ifaceNew, Or.inl seed.outerInv⟩
  let receipts := AdmittedPollStepReceipts.of_empty_routes_staged
    (driver := trimmedDriver driver) (bundle := bundle) (initial := joinedView s ss initControl)
    laws tcpRows udpRows entries copyValid sizeBound ipHeaderBound
    (fun t => trimmedDriver_exactTxGrant driver t)
    linkMediumStable ipPayloadFits bareIpMtus ethCoherent
  have hRun : ∀ {a b : State} {ctrl : Control} {j : Layers},
      PublicUdpLifecycleSequence driver tcp udp a b →
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedNativeEmptyRoutesStagedLive bundle laws.linkLaws)
        (joinedView s ss initControl) a.ifaceState a.sockets ctrl j →
      ∃ ctrlOut fin,
        PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
          (AdmittedNativeEmptyRoutesStagedLive bundle laws.linkLaws)
          (joinedView s ss initControl) b.ifaceState b.sockets ctrlOut fin := by
    intro a b ctrl j hSeq
    induction hSeq generalizing ctrl j with
    | nil _ => exact fun hInv => ⟨ctrl, j, hInv⟩
    | @cons s₁ s₂ s₃ step _ ih =>
      intro hInv
      cases step with
      | addUdp res ran udpEq readyAfter ifaceEq _ =>
        have tcpEq : s₂.sockets.tcp = s₁.sockets.tcp := by
          unfold sockets.SocketSet.add_udp at ran
          obtain ⟨⟨_, us'⟩, _, hTail⟩ := Library.bind_ok_inv ran
          rw [← (Prod.mk.inj (Library.ok_inj hTail)).2]
        have hMid := pollLiveState_udp_stutter_step hInv tcpEq udpEq readyAfter
        rw [← ifaceEq] at hMid
        exact ih hMid
      | udpFacadeStutter tcpEq udpEq readyAfter ifaceEq _ =>
        have hMid := pollLiveState_udp_stutter_step hInv tcpEq udpEq readyAfter
        rw [← ifaceEq] at hMid
        exact ih hMid
      | permitBootstrap h res ran tooBigAfter readyAfter ifaceEq _ =>
        obtain ⟨hTcp, hCase⟩ := socketSet_permit_ipv4_bootstrap_eq_udp_call 0#u64 (Slice.new U8) ran
        rcases hCase with hUdpEq | ⟨slot, ans, _, hCall⟩
        · have hMid := pollLiveState_udp_stutter_step hInv hTcp hUdpEq readyAfter
          rw [← ifaceEq] at hMid; exact ih hMid
        · have hMid := pollLiveState_udp_matched_call_step hInv hTcp tooBigAfter readyAfter hCall
          rw [← ifaceEq] at hMid; exact ih hMid
      | endBootstrap h res ran tooBigAfter readyAfter ifaceEq _ =>
        obtain ⟨hTcp, hCase⟩ := socketSet_end_ipv4_bootstrap_eq_udp_call 0#u64 (Slice.new U8) ran
        rcases hCase with hUdpEq | ⟨slot, ans, _, hCall⟩
        · have hMid := pollLiveState_udp_stutter_step hInv hTcp hUdpEq readyAfter
          rw [← ifaceEq] at hMid; exact ih hMid
        · have hMid := pollLiveState_udp_matched_call_step hInv hTcp tooBigAfter readyAfter hCall
          rw [← ifaceEq] at hMid; exact ih hMid
      | udpLayerCall now cmd scratch scratch' ans ran tcpEq tooBigAfter readyAfter ifaceEq _ =>
        have hMid := pollLiveState_udp_matched_call_step hInv tcpEq tooBigAfter readyAfter ran
        rw [← ifaceEq] at hMid
        exact ih hMid
      | configure addressing applied empty ran _ sockEq =>
        obtain ⟨jMid, hMid, _⟩ := emptyRoutes_iface_configure_step laws hInv copyValid empty ran
        have hMid' : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
            (AdmittedNativeEmptyRoutesStagedLive bundle laws.linkLaws)
            (joinedView s ss initControl) s₂.ifaceState s₂.sockets ctrl jMid := by
          rw [sockEq]; exact hMid
        exact ih hMid'
      | poll timestamp answer ran =>
        have hTrim := poll_trimmed_of_native (start := s₁) (out := s₂) ran
        obtain ⟨ctrlMid, jMid, _, _, hMid, _, _, _⟩ :=
          admitted_public_poll_step_of_receipts (deviceMtu := s.cx.device_ip_mtu) tcpRows
            (fun r => with_addressed_config_api r false) receipts hInv hTrim
        exact ih hMid
  obtain ⟨controlOut, final, hFinal⟩ := hRun seq hInitLive
  have hIpEq : final.lower.upper = out.ifaceState.stack.ip := by rw [hFinal.related.2]; rfl
  obtain ⟨g₂, h₂, hIpLive⟩ := emptyRoutes_staged_outer_ip_live hFinal.startLive.2.2.2 hIpEq
  exact ⟨controlOut, final, hDevEq, hFinal.startLive.2.2.1, hFinal, hFinal.related, hFinal.prior,
    g₂, h₂, hIpEq.symm ▸ hIpLive⟩

/-- An arbitrary `PublicUdpLifecycleSequence` followed by a public
`InterfaceOf.poll` recovers full four-layer `AdmittedLayerStatesLive`,
`Machines.Calls.Joined`, `JoinedPairRecorded`, native TX observations, and
`EmptyContextRoutes`. -/
theorem admitted_public_udp_lifecycle_then_poll
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {mid out : State} {answer : iface.PollResult}
    {bundleInitial : Layers}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (laws : EmptyRouteConfigBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    (seed : AdmittedLayerStatesLive bundle (joinedView s ss initControl))
    (prefixSeq : PublicUdpLifecycleSequence driver tcp udp ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicGrantPollStepObservation driver tcp udp mid out timestamp answer ∧
      EmptyContextRoutes out.ifaceState.cx ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧ Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧ Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  obtain ⟨_, _, devEq, _, hMidInv, _, _, _⟩ :=
    admitted_public_udp_lifecycle_sequence tcpRows udpRows ifaceNew startTcp installed
      onDevice startUdp sockNew laws entries copyValid sizeBound ipHeaderBound linkMediumStable
      ipPayloadFits bareIpMtus ethCoherent seed prefixSeq
  let receipts := AdmittedPollStepReceipts.of_empty_routes_staged
    (driver := trimmedDriver driver) (bundle := bundle) (initial := joinedView s ss initControl)
    laws tcpRows udpRows entries copyValid sizeBound ipHeaderBound
    (fun t => trimmedDriver_exactTxGrant driver t)
    linkMediumStable ipPayloadFits bareIpMtus ethCoherent
  have hTrim := poll_trimmed_of_native (start := mid) (out := out) returned
  obtain ⟨controlOut, final, _, _, hOutInv, _, _, hFinalLayers⟩ :=
    admitted_public_poll_step_of_receipts (deviceMtu := s.cx.device_ip_mtu) tcpRows
      (fun r => with_addressed_config_api r false) receipts hMidInv hTrim
  exact ⟨controlOut, final, devEq, public_grant_poll_step_observation_iff.1 returned,
    hOutInv.startLive.2.2.1, hOutInv.related, hOutInv.prior, hFinalLayers, hFinalLayers.unpacked⟩

end InterleavedLifecycleSequence

#print axioms admitted_staged_outer_udp_call
#print axioms pollReach_udp_call
#print axioms pollLiveState_udp_stutter_step
#print axioms pollLiveState_udp_matched_call_step
#print axioms PublicUdpLifecycleStep.of_bind_admissible
#print axioms PublicUdpLifecycleStep.of_add
#print axioms PublicUdpLifecycleStep.of_close
#print axioms PublicUdpLifecycleStep.of_remove
#print axioms admitted_public_udp_lifecycle_sequence
#print axioms admitted_public_udp_lifecycle_then_poll

end StackGlue.Poll
