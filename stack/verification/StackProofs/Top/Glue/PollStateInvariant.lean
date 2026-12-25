import StackProofs.Top.Glue.PollHeadline
import StackProofs.Top.Glue.PollEntryLive
import StackProofs.Top.Glue.PollCachedGuardsCore

/-! Unified 7-premise poll-entry invariant (`PollLiveState` and row-agreement
`PollLiveStateByRows`) matching `StackGlue.Poll.public_poll_history_joined_open_api`
verbatim, together with its interface/socket sub-invariants and Astra's 6-field
`PollPrefixLive` / `PollPrefixLiveByRows` shapes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls StackHeadlineJoin StackIpTold StackIpLessons

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "ipMem" => StackEffect.Tx.ipMem R MB

/-- Interface/network concrete invariants required at poll entry of the headline. -/
structure PollIfaceInvariants (s : iface.InterfaceOf R MB) : Prop where
  lastNowLeMax : s.stack.last_now ≤ facade.MAX_INSTANT_MS
  clockMicros : fictionet_core.clock.micros_to_ms s.now.micros = ok s.stack.last_now
  linkDue : s.stack.link_due.val = min s.stack.link.due.val s.stack.link.arp_due.val

/-- Socket-set concrete invariants required at poll entry (`quiet` plus the
socket fields of Astra's `PrefixLive` predicate). -/
structure PollSocketEntryInvariants
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (ss : Sockets) : Prop where
  quiet : ss.tcp.host.too_big = none ∧ ss.udp.udp.too_big = none
  tcpCache : ∀ tick : U64, tick ≤ facade.MAX_INSTANT_MS → TcpDueCacheOk tcp ss.tcp tick
  udpCount : ∃ count,
    udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
      ss.udp.udp.rows = ok count
  udpNoNamed : UdpNoNamedEmpty udp ss.udp
  udpUnchosen : ss.udp.udp.chosen = core.num.Usize.MAX

/-- Alias for `PrefixLive` (`PollEntryLive.lean`), sharing the exact 6-field
entry predicate across constructor, entry, and induction proofs. -/
abbrev PollPrefixLive := @PrefixLive

/-- An expired `due_at = 0` satisfies `TcpDueCacheOk` at every timestamp. -/
theorem tcpDueCacheOk_of_due_at_zero
    {ts : sockets.tcp.TcpSockets TM TE B G C O}
    (hZero : ts.due_at = 0#u64) (tick : U64) :
    TcpDueCacheOk tcp ts tick := by
  left
  rw [hZero]
  exact Nat.zero_le _

/-- Build `PrefixLive` from `Related`, a layer invariant, and
`PollSocketEntryInvariants`. -/
theorem PollPrefixLive.of_socketEntry
    {layers : Layers → Prop} {s : iface.InterfaceOf R MB} {ss : Sockets}
    {control : Control} {joined : Layers}
    (hRel : Related s ss control joined)
    (hLay : layers joined)
    (hSock : PollSocketEntryInvariants tcp udp ss) :
    PrefixLive tcp udp layers s ss control joined :=
  ⟨hRel, hLay, fun tick _ hMax => hSock.tcpCache tick hMax,
    hSock.udpCount, hSock.udpNoNamed⟩

/-- Unified 7-premise poll-entry state invariant packaging ALL 7 initial
premises of `public_poll_history_joined_open_api`
verbatim. -/
structure PollLiveState
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A)
    (live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop)
    (initial : Layers) (ifaceState : iface.InterfaceOf R MB)
    (sockets : Sockets) (control : Control) (joined : Layers) : Prop where
  related : Related ifaceState sockets control joined
  prior : PollReach tcp udp api initial joined
  lastNowLeMax : ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS
  clockMicros : fictionet_core.clock.micros_to_ms ifaceState.now.micros = ok ifaceState.stack.last_now
  linkDue : ifaceState.stack.link_due.val =
    min ifaceState.stack.link.due.val ifaceState.stack.link.arp_due.val
  quiet : sockets.tcp.host.too_big = none ∧ sockets.udp.udp.too_big = none
  startLive : live ifaceState sockets control joined

/-- Row-agreement counterpart of `PrefixLive` (using `RelatedByRows` per
`RULING_TCP_ROW_SEAM`, requiring no storage extensionality). -/
structure PollPrefixLiveByRows
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (layers : Layers → Prop)
    (s : iface.InterfaceOf R MB) (ss : Sockets) (control : Control) (joined : Layers) : Prop where
  related : RelatedByRows
    tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
    s ss control joined
  invariant : layers joined
  cache : ∀ tick : U64, s.stack.last_now.val ≤ tick.val → tick ≤ facade.MAX_INSTANT_MS →
    TcpDueCacheOk tcp ss.tcp tick
  udpCount : ∃ count,
    udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
      ss.udp.udp.rows = ok count
  udpNoNamed : UdpNoNamedEmpty udp ss.udp

/-- Upgrade `PrefixLive` to `PollPrefixLiveByRows` via `Related.byRows`. -/
theorem PollPrefixLive.toByRows
    {layers : Layers → Prop} {s : iface.InterfaceOf R MB} {ss : Sockets}
    {control : Control} {joined : Layers}
    (h : PrefixLive tcp udp layers s ss control joined) :
    PollPrefixLiveByRows tcp udp layers s ss control joined :=
  ⟨h.related.byRows, h.invariant, h.cache, h.udpCount, h.udpNoNamed⟩

/-- Row-agreement counterpart of `PollLiveState`: identical 7 fields with
`RelatedByRows` in place of exact `Related`, so multi-poll preservation relies
strictly on `RowsLawful` (zero extra storage laws). -/
structure PollLiveStateByRows
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A)
    (live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop)
    (initial : Layers) (ifaceState : iface.InterfaceOf R MB)
    (sockets : Sockets) (control : Control) (joined : Layers) : Prop where
  related : RelatedByRows
    tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
    ifaceState sockets control joined
  prior : PollReach tcp udp api initial joined
  lastNowLeMax : ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS
  clockMicros : fictionet_core.clock.micros_to_ms ifaceState.now.micros = ok ifaceState.stack.last_now
  linkDue : ifaceState.stack.link_due.val =
    min ifaceState.stack.link.due.val ifaceState.stack.link.arp_due.val
  quiet : sockets.tcp.host.too_big = none ∧ sockets.udp.udp.too_big = none
  startLive : live ifaceState sockets control joined

/-- Project `PollIfaceInvariants` from `PollLiveState`. -/
theorem PollLiveState.ifaceInvariants
    {Q A : Type} {api : Api Layers Q A}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {initial joined : Layers} {s : iface.InterfaceOf R MB} {ss : Sockets} {control : Control}
    (h : PollLiveState tcp udp api live initial s ss control joined) :
    PollIfaceInvariants s :=
  ⟨h.lastNowLeMax, h.clockMicros, h.linkDue⟩

/-- Project `RelatedByRows` from `PollLiveState`. -/
theorem PollLiveState.relatedByRows
    {Q A : Type} {api : Api Layers Q A}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {initial joined : Layers} {s : iface.InterfaceOf R MB} {ss : Sockets} {control : Control}
    (h : PollLiveState tcp udp api live initial s ss control joined) :
    RelatedByRows rowOps s ss control joined :=
  h.related.byRows

/-- Upgrade `PollLiveState` (exact `Related` at construction) to
`PollLiveStateByRows` via `Related.byRows` with zero extra storage laws. -/
theorem PollLiveState.toByRows
    {Q A : Type} {api : Api Layers Q A}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {initial joined : Layers} {s : iface.InterfaceOf R MB} {ss : Sockets} {control : Control}
    (h : PollLiveState tcp udp api live initial s ss control joined) :
    PollLiveStateByRows tcp udp api live initial s ss control joined :=
  ⟨h.related.byRows, h.prior, h.lastNowLeMax, h.clockMicros, h.linkDue, h.quiet, h.startLive⟩

/-- Construct `PollLiveState` from its modular parts. -/
theorem PollLiveState.of_parts
    {Q A : Type} {api : Api Layers Q A}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {initial joined : Layers} {s : iface.InterfaceOf R MB} {ss : Sockets} {control : Control}
    (hRel : Related s ss control joined)
    (hPrior : PollReach tcp udp api initial joined)
    (hIface : PollIfaceInvariants s)
    (hQuiet : ss.tcp.host.too_big = none ∧ ss.udp.udp.too_big = none)
    (hLive : live s ss control joined) :
    PollLiveState tcp udp api live initial s ss control joined :=
  ⟨hRel, hPrior, hIface.lastNowLeMax, hIface.clockMicros, hIface.linkDue, hQuiet, hLive⟩

/-- Construct `PollLiveState` at construction (`initial = joined`, discharging
`prior` via `Reach.start`). -/
theorem PollLiveState.of_initial
    {Q A : Type} {api : Api Layers Q A}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {initial : Layers} {s : iface.InterfaceOf R MB} {ss : Sockets} {control : Control}
    (hRel : Related s ss control initial)
    (hIface : PollIfaceInvariants s)
    (hQuiet : ss.tcp.host.too_big = none ∧ ss.udp.udp.too_big = none)
    (hLive : live s ss control initial) :
    PollLiveState tcp udp api live initial s ss control initial :=
  PollLiveState.of_parts hRel Reach.start hIface hQuiet hLive

/-- Map/weaken the caller-supplied `live` predicate inside `PollLiveState`. -/
theorem PollLiveState.map_live
    {Q A : Type} {api : Api Layers Q A}
    {live₁ live₂ : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {initial joined : Layers} {s : iface.InterfaceOf R MB} {ss : Sockets} {control : Control}
    (h : PollLiveState tcp udp api live₁ initial s ss control joined)
    (hMap : live₁ s ss control joined → live₂ s ss control joined) :
    PollLiveState tcp udp api live₂ initial s ss control joined :=
  ⟨h.related, h.prior, h.lastNowLeMax, h.clockMicros, h.linkDue, h.quiet, hMap h.startLive⟩

/-- Project `PollIfaceInvariants` from `PollLiveStateByRows`. -/
theorem PollLiveStateByRows.ifaceInvariants
    {Q A : Type} {api : Api Layers Q A}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {initial joined : Layers} {s : iface.InterfaceOf R MB} {ss : Sockets} {control : Control}
    (h : PollLiveStateByRows tcp udp api live initial s ss control joined) :
    PollIfaceInvariants s :=
  ⟨h.lastNowLeMax, h.clockMicros, h.linkDue⟩

/-- Construct `PollLiveStateByRows` from its modular parts. -/
theorem PollLiveStateByRows.of_parts
    {Q A : Type} {api : Api Layers Q A}
    {live : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {initial joined : Layers} {s : iface.InterfaceOf R MB} {ss : Sockets} {control : Control}
    (hRel : RelatedByRows rowOps s ss control joined)
    (hPrior : PollReach tcp udp api initial joined)
    (hIface : PollIfaceInvariants s)
    (hQuiet : ss.tcp.host.too_big = none ∧ ss.udp.udp.too_big = none)
    (hLive : live s ss control joined) :
    PollLiveStateByRows tcp udp api live initial s ss control joined :=
  ⟨hRel, hPrior, hIface.lastNowLeMax, hIface.clockMicros, hIface.linkDue, hQuiet, hLive⟩

/-- Map/weaken the caller-supplied `live` predicate inside `PollLiveStateByRows`. -/
theorem PollLiveStateByRows.map_live
    {Q A : Type} {api : Api Layers Q A}
    {live₁ live₂ : iface.InterfaceOf R MB → Sockets → Control → Layers → Prop}
    {initial joined : Layers} {s : iface.InterfaceOf R MB} {ss : Sockets} {control : Control}
    (h : PollLiveStateByRows tcp udp api live₁ initial s ss control joined)
    (hMap : live₁ s ss control joined → live₂ s ss control joined) :
    PollLiveStateByRows tcp udp api live₂ initial s ss control joined :=
  ⟨h.related, h.prior, h.lastNowLeMax, h.clockMicros, h.linkDue, h.quiet, hMap h.startLive⟩

#print axioms tcpDueCacheOk_of_due_at_zero
#print axioms PollPrefixLive.of_socketEntry
#print axioms PollPrefixLive.toByRows
#print axioms PollLiveState.ifaceInvariants
#print axioms PollLiveState.relatedByRows
#print axioms PollLiveState.toByRows
#print axioms PollLiveState.of_parts
#print axioms PollLiveState.of_initial
#print axioms PollLiveState.map_live
#print axioms PollLiveStateByRows.ifaceInvariants
#print axioms PollLiveStateByRows.of_parts
#print axioms PollLiveStateByRows.map_live

end StackGlue.Poll
