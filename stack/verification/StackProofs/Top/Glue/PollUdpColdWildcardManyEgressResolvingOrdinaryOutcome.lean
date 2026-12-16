import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingOutcome
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryNoSend
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressOrdinaryUdp
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressOrdinaryIpSent

/-! # Ordinary sends while cold UDP wildcards wait for IPv6 lookups: the outcomes

What a native `udp_step` did when the row it chose has an ordinary packet first,
and any other row may have a wildcard that waits for a lookup. Every lookup and
its log stay as they were, since the chosen row had none. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Udp

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- Native `prepare` on `u` answered `unit` and left `prepared`; native `emit`
then wrote `wire` and left `next`. The send was the ordinary `w.packet`. This is
`ColdWildcardOrdinarySent` at the tables with their lookups. -/
structure ColdWildcardResolvingOrdinarySent (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg)
    (facts₀ : Udp.Host.Facts) (n : Usize) (u prepared next : UdpState)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem) (tracked : List ColdWildcardTracked)
    (lookups : ColdWildcardLookups)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) (wire : Slice U8)
    (w : ColdWildcardOrdinaryValues) : Prop where
  start : ColdWildcardManyResolvingState mem c₀ facts₀ n u l h w.run w.tagged tracked lookups none
  /-- The chosen row has no wildcard lookup. -/
  idle : lookups prepared.chosen = .none
  kept : ∀ t ∈ tracked, t.Kept mem u.rows prepared.rows
  selected : ColdWildcardOrdinarySelected mem c₀ prepared w.run w.tagged w.earlier w.later w.packet
    w.src w.addrs w.sent unit
  source : w.src = toAddress unit.requested.source
  destination : w.packet.request.destination = toAddress unit.requested.destination
  /-- The octets, with the RFC 768 checksum, and the native rows. Every other row
  is the same, its lookup included. -/
  emitted : UdpHeadEmitted mem prepared next (udpDatagramOf w.packet) w.addrs wire
  down : downRel (.unit unit.requested wire.val) (.send w.sent)
  /-- Every wildcard of that row was behind the send. -/
  behind : ∀ t ∈ tracked, t.occ.slot = prepared.chosen → 0 < t.pos
  /-- Each wildcard is the same native entry, one index nearer the front on that row. -/
  moved : ∀ t ∈ tracked, t.settled.KeptBehindHead mem prepared.rows next.rows prepared.chosen
  finish : ColdWildcardManyResolvingState mem c₀ facts₀ n next (l ++ [w.event c₀])
    (h ++ [.down (.unit unit.requested wire.val)])
    (udpRunSent w.run (w.earlier ++ w.later)) (w.earlier ++ w.later)
    (tracked.map fun t => t.settled.behindHead prepared.chosen) lookups none

end Udp

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

/-- The device side of a step that sent: `unit` is the SEND UDP prepared,
`prepared` the state after it, and `wire` what `emit` wrote. -/
inductive ColdWildcardResolvingOrdinaryMedia (driver : device.Device D)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (s s' : iface.InterfaceOf R MB) (ts : time.Instant)
    (dev dev' : D) (set set' : Sockets) : Bool →
    layer.Header (fictionet_interface_datagrams.IpSend U32 Unit) → UdpState → Slice U8 → Prop
  | bareIp {v : IpUdpValues D UM U P Rows Addr} (sent : IpUdpSent driver udp s s' ts dev dev' set set' v) :
      ColdWildcardResolvingOrdinaryMedia driver udp s s' ts dev dev' set set' true v.unit v.prepared v.wire
  | ethernet {v : EthernetUdpValues D UM U P Rows Addr}
      (sent : EthernetUdpSent driver udp s s' ts dev dev' set set' v) :
      ColdWildcardResolvingOrdinaryMedia driver udp s s' ts dev dev' set set' false
        v.unit v.prepared v.slices.wire

/-- What a step at `now` that answered `.Retry` did with the ordinary packet first
on its chosen row, whatever the wildcards on other rows wait for. -/
inductive ColdWildcardResolvingOrdinaryRetry (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (isIp : Bool) (now : U64)
    (history : ColdWildcardResolvingHistory) (set set' : Sockets) : Prop
  /-- IP or Link refused `packet`. It left its queue. `why` is owed for row `i`,
  and nothing has reported it yet. -/
  | refused {i : Usize} {ready : UdpState}
      {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      {why : fictionet_interface_datagrams.SendRefusal} {q : RunWithConfig}
      {tagged earlier later : List (Usize × Udp.Host.PendingSend)} {packet : Udp.Host.PendingSend}
      {src : Udp.Host.Address} {addrs : Udp.IpAddrs} {sent : Udp.Host.IpSend}
      (head : OrdinaryHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready now
        history.base.tracked i header)
      (idle : history.lookups i = .none)
      (unsent : udpUnsent udp.fictionet_layer_udpmemoryMemoryInst ready now why = ok set'.udp.udp)
      (before : ColdWildcardManyResolvingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ready
        history.base.events.ordinary history.base.events.pulls q tagged
        (history.base.tracked.map (·.settled)) history.lookups none)
      (selected : ColdWildcardOrdinarySelected udp.fictionet_layer_udpmemoryMemoryInst c₀ ready q tagged
        earlier later packet src addrs sent header)
      (left : UdpHeadUnsent udp.fictionet_layer_udpmemoryMemoryInst ready set'.udp.udp why)
      (behind : ∀ t ∈ history.base.tracked, t.occ.slot = i → 0 < t.pos)
      (kept : ∀ t ∈ history.base.tracked, t.settled.KeptBehindHead udp.fictionet_layer_udpmemoryMemoryInst
        ready.rows set'.udp.udp.rows i)
      (after : ColdWildcardManyResolvingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n set'.udp.udp
        (history.base.events.ordinary ++ udpRefusedEvents c₀ q packet src sent why)
        (history.base.events.pulls ++ [.down (.request header.requested), .unsent why])
        (udpRunRefused q (earlier ++ later) why) (earlier ++ later)
        (history.base.tracked.map fun t => t.settled.behindHead i) history.lookups none)
      (at_ : (history.next ⟨udpRefusedEvents c₀ q packet src sent why,
          [.down (.request header.requested), .unsent why], []⟩
        (history.base.tracked.map fun t => t.settled.behindHead i) none history.lookups []).At
        udp c₀ facts₀ n set')
      (noneFailed : NoFailedLookupBelow udp.fictionet_layer_udpmemoryMemoryInst set'.udp.udp.rows n.val) :
      ColdWildcardResolvingOrdinaryRetry udp c₀ facts₀ n isIp now history set set'
  /-- `packet` waits for the IPv6 lookup `hop`, the token Link gave. It is still
  first on row `i`. `plain` is what `deferred` alone returns. -/
  | waits {i : Usize} {ready marked plain : UdpState}
      {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {hop : U64}
      {q : RunWithConfig} {tagged earlier later : List (Usize × Udp.Host.PendingSend)}
      {packet : Udp.Host.PendingSend} {src : Udp.Host.Address} {addrs : Udp.IpAddrs}
      {sent : Udp.Host.IpSend}
      (ethernet : isIp = false) (ipv6 : ∃ address, header.requested.destination = .V6 address)
      (head : OrdinaryHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready now
        history.base.tracked i header)
      (idle : history.lookups i = .none)
      (waiting : udpWaitingV6 udp.fictionet_layer_udpmemoryMemoryInst ready hop = ok marked)
      (deferred : udpDeferred udp.fictionet_layer_udpmemoryMemoryInst marked now = ok set'.udp.udp)
      (alone : udpDeferred udp.fictionet_layer_udpmemoryMemoryInst ready now = ok plain)
      (onlyWait : UdpWaitMarked udp.fictionet_layer_udpmemoryMemoryInst plain set'.udp.udp i hop)
      (before : ColdWildcardManyResolvingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ready
        history.base.events.ordinary history.base.events.pulls q tagged
        (history.base.tracked.map (·.settled)) history.lookups none)
      (selected : ColdWildcardOrdinarySelected udp.fictionet_layer_udpmemoryMemoryInst c₀ ready q tagged
        earlier later packet src addrs sent header)
      (row : ∃ sock d,
        udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row ready.rows i =
          ok (some sock) ∧
        udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
          set'.udp.udp.rows i = ok (some { sock with wait_v6 := .Resolving hop, deferred := d }))
      (other : ∀ j, j ≠ i →
        udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row set'.udp.udp.rows j =
          udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row ready.rows j)
      (kept : ∀ t ∈ history.base.tracked, t.settled.KeptQueued udp.fictionet_layer_udpmemoryMemoryInst
        ready.rows set'.udp.udp.rows)
      (after : ColdWildcardManyResolvingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n set'.udp.udp
        (history.base.events.ordinary ++ [udpWaitingEvent hop])
        (history.base.events.pulls ++ [.waiting hop.val, .deferred (callTime now)])
        (udpRunWaiting q (earlier ++ (i, udpPacketWaiting packet hop) :: later))
        (earlier ++ (i, udpPacketWaiting packet hop) :: later) (history.base.tracked.map (·.settled))
        history.lookups none)
      (at_ : (history.next ⟨[udpWaitingEvent hop], [.waiting hop.val, .deferred (callTime now)], []⟩
        (history.base.tracked.map (·.settled)) none history.lookups []).At udp c₀ facts₀ n set') :
      ColdWildcardResolvingOrdinaryRetry udp c₀ facts₀ n isIp now history set set'
  /-- IP, or Link without an IPv6 lookup to wait for, answered "later". This is
  `ColdWildcardResolvingNoSend.ordinaryDeferred`. -/
  | deferred {i : Usize} {ready : UdpState}
      {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      (head : OrdinaryHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready now
        history.base.tracked i header)
      (deferred : udpDeferred udp.fictionet_layer_udpmemoryMemoryInst ready now = ok set'.udp.udp)
      (row : UdpDeferredRow udp.fictionet_layer_udpmemoryMemoryInst n ready set'.udp.udp now i)
      (at_ : (history.next ⟨[], [.deferred (callTime now)], []⟩ (history.base.tracked.map (·.settled)) none
        history.lookups []).At udp c₀ facts₀ n set') :
      ColdWildcardResolvingOrdinaryRetry udp c₀ facts₀ n isIp now history set set'

end StackGlue.Poll
