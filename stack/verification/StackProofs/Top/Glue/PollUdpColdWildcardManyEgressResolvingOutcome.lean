import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingState
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSend
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressStep
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressEthernetSent
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullOwedOutcome

/-! # What native steps do while a cold UDP wildcard waits for an IPv6 lookup

The outcomes of `udp_step`, of `failed_v6`, and of the pull that hands a SEND
error up, for any lookups. No lookup included, so a first wait is
`ColdWildcardResolvingNoSend.wildcardWaits` from a history with no lookup. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- The history after `events` and `log`, with these wildcards, refusal and lookups. -/
def ColdWildcardResolvingHistory.next (history : ColdWildcardResolvingHistory)
    (events : ColdWildcardEgressEvents) (tracked : List ColdWildcardTracked)
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal))
    (lookups : ColdWildcardLookups) (log : List ColdWildcardLookupEvent) : ColdWildcardResolvingHistory :=
  ⟨history.base.next events tracked refusal, lookups, history.log ++ log⟩

section Udp

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsRo (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `occ` was the first entry of its row in `before`, and left it in `after`. The
row waits for nothing. Every other row is the same. -/
structure ColdWildcardHeadLeft (mem : memory.Memory UM U P Rows Addr) (before after : Rows)
    (occ : ColdWildcardOccurrence) : Prop where
  count : (uRowsRo mem).count after = (uRowsRo mem).count before
  row : ∃ sock tx' m rest met check, ∃ pay : Slice U8,
    (uRowsRo mem).row before occ.slot = ok (some sock) ∧
    (uRowsRo mem).row after occ.slot = ok (some { sock with tx := tx', wait_v6 := .None }) ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (m :: rest) met pay ∧
    ColdWildcardEntryMatch occ check pay.val m ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      tx' rest met pay
  other : ∀ j, j ≠ occ.slot → (uRowsRo mem).row after j = (uRowsRo mem).row before j

/-- Native `unsent` of the chosen wildcard `occ`, whether or not it waited. -/
structure ColdWildcardResolvingUnsent (mem : memory.Memory UM U P Rows Addr) (s s' : UdpState)
    (occ : ColdWildcardOccurrence) (why : fictionet_interface_datagrams.SendRefusal) : Prop where
  frame : s' = { s with
    rows := s'.rows, turn := s'.turn, chosen := core.num.Usize.MAX,
    send_error := some why, send_error_at := occ.slot }
  turn : s'.turn.val = occ.slot.val + 1
  left : ColdWildcardHeadLeft mem s.rows s'.rows occ

/-- Native `emit` of the chosen wildcard `occ`, whether or not it waited. -/
structure ColdWildcardResolvingEmitted (mem : memory.Memory UM U P Rows Addr) (s s' : UdpState)
    (occ : ColdWildcardOccurrence) (wire : Slice U8) : Prop where
  length : wire.length = 8 + occ.payload.length
  payload : wire.val.drop 8 = occ.payload
  layout : octs wire.val = Udp.layout ⟨occ.srcPort.val, occ.dstPort.val, octs occ.payload⟩
    (Udp.transmittedChecksum (Udp.computedChecksum
      (coldWildcardEmittedAddrs occ.family s.source4 s.source6 occ.remote)
      (Udp.layout ⟨occ.srcPort.val, occ.dstPort.val, octs occ.payload⟩ 0)))
  encodes : Udp.Encodes { addrs := coldWildcardEmittedAddrs occ.family s.source4 s.source6 occ.remote }
    ⟨occ.srcPort.val, occ.dstPort.val, octs occ.payload⟩ (octs wire.val)
  frame : s' = { s with rows := s'.rows, turn := s'.turn, chosen := core.num.Usize.MAX }
  turn : s'.turn.val = occ.slot.val + 1
  left : ColdWildcardHeadLeft mem s.rows s'.rows occ

/-- The `send_error` slot of `u'` after one native `queue_failed_v6` on `u` with
its slot emptied. The first row whose lookup failed loses its first entry, an
ordinary packet or a wildcard, and its report takes the slot. -/
inductive ColdWildcardResolvingRefill (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (u u' : UdpState)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem) (q : RunWithConfig)
    (tagged : List (Usize × Udp.Host.PendingSend)) (tracked : List ColdWildcardTracked)
    (lookups : ColdWildcardLookups) : Prop
  | empty (noneFailed : NoFailedLookupBelow mem u.rows n.val)
      (frame : u' = { u with send_error := none })
      (state : ColdWildcardManyResolvingState mem c₀ facts₀ n u' l h q tagged tracked lookups none)
  /-- The wildcard `occ`, whose lookup `hop` failed. The ordinary run stays. -/
  | wildcard (before after : List ColdWildcardTracked) (occ : ColdWildcardOccurrence)
      (phase : ColdWildcardPhase) (hop : U64)
      (split : tracked = before ++ ⟨occ, 0, phase⟩ :: after)
      (was : lookups occ.slot = .failed hop)
      (first : NoFailedLookupBelow mem u.rows occ.slot.val)
      (left : ColdWildcardHeadLeft mem u.rows u'.rows occ)
      (frame : u' = { u with
        rows := u'.rows, send_error := some .AddressUnreachable6, send_error_at := occ.slot })
      (state : ColdWildcardManyResolvingState mem c₀ facts₀ n u' l h q tagged
        ((before ++ after).map (·.behindHead occ.slot)) (lookups.set occ.slot .none)
        (some (occ, .AddressUnreachable6)))
  /-- The ordinary `packet` first on row `i`. A wildcard behind it moves down by one. -/
  | ordinary (i : Usize) (packet : Udp.Host.PendingSend) (token : Nat)
      (earlier later : List (Usize × Udp.Host.PendingSend))
      (inside : i.val < n.val) (first : NoFailedLookupBelow mem u.rows i.val)
      (untracked : coldWildcardAt tracked i 0 = false)
      (split : tagged = earlier ++ (i, packet) :: later) (head : pendingAtRow i earlier = [])
      (failed : packet.resolution = .failed token)
      (other : ∀ j, j ≠ i → (uRowsRo mem).row u'.rows j = (uRowsRo mem).row u.rows j)
      (frame : u' = { u with
        rows := u'.rows, send_error := some .AddressUnreachable6, send_error_at := i })
      (state : ColdWildcardManyResolvingState mem c₀ facts₀ n u' (l ++ [coldWildcardRefillEvent]) h
        (coldWildcardLookupRefused q (earlier ++ later)) (earlier ++ later)
        (tracked.map (·.behindHead i)) lookups none)

/-- Native `failed_v6` for `token`. It marks every row that waits for `token`,
and fills the SEND error slot if that is empty. -/
inductive ColdWildcardResolvingFailed (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (s next : UdpState) (token : U64)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem) (q : RunWithConfig)
    (tagged : List (Usize × Udp.Host.PendingSend)) (tracked : List ColdWildcardTracked)
    (lookups : ColdWildcardLookups)
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)) : Prop
  /-- A SEND error is owed already. Every entry stays queued. -/
  | owed (occupied : s.send_error ≠ none) (fields : next = { s with rows := next.rows })
      (rows : UdpEverySocket mem (markResolutionFailed token) s.rows next.rows)
      (state : ColdWildcardManyResolvingState mem c₀ facts₀ n next (l ++ [retainedFailedV6 token])
        (h ++ [.failed token.val])
        { q with res := { q.res with pending := Udp.Host.recordResolutionFailure token.val q.res.pending } }
        (tagged.map (pendingAfterFailedV6 token)) tracked (fun i => (lookups i).fail token) refusal)
  | free (empty : s.send_error = none) (noRefusal : refusal = none) (marked : Rows)
      (rows : UdpEverySocket mem (markResolutionFailed token) s.rows marked)
      (refill : ColdWildcardResolvingRefill mem c₀ facts₀ n { s with rows := marked } next
        (l ++ [retainedFailedV6 token]) (h ++ [.failed token.val])
        { q with res := { q.res with pending := Udp.Host.recordResolutionFailure token.val q.res.pending } }
        (tagged.map (pendingAfterFailedV6 token)) (tracked.map (·.settled))
        (fun i => (lookups i).fail token))

end Udp

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

/-- What a step that sent nothing did with the tracked wildcards, their lookups
and the histories, at the sockets it returned. -/
inductive ColdWildcardResolvingNoSend (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (isIp : Bool) (now : U64)
    (history : ColdWildcardResolvingHistory) (set set' : Sockets) : iface.Went → Prop
  | quiet
      (prepare : udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp now = ok (none, set'.udp.udp))
      (at_ : (history.next .empty (history.base.tracked.map (·.settled)) history.base.refusal
        history.lookups []).At udp c₀ facts₀ n set') :
      ColdWildcardResolvingNoSend udp c₀ facts₀ n isIp now history set set' .Nothing
  /-- The device had no room for the wildcard `occ`. A lookup it waits for stays. -/
  | wildcardFull {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence}
      {phase : ColdWildcardPhase} {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      (head : ColdWildcardHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp set'.udp.udp now
        history.base before after occ phase header)
      (at_ : (history.next ⟨[], [], [.prepareSelectSource occ (coldWildcardSource occ set.udp.udp)]⟩
        (before.map (·.settled) ++
          ⟨occ, 0, phase.afterPrepare (coldWildcardSource occ set.udp.udp)⟩ :: after.map (·.settled)) none
        history.lookups []).At udp c₀ facts₀ n set') :
      ColdWildcardResolvingNoSend udp c₀ facts₀ n isIp now history set set' .Full
  /-- The wildcard `occ` has to wait for something other than a lookup. -/
  | wildcardDeferred {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence}
      {phase : ColdWildcardPhase} {ready : UdpState}
      {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      (head : ColdWildcardHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready now
        history.base before after occ phase header)
      (deferred : udpDeferred udp.fictionet_layer_udpmemoryMemoryInst ready now = ok set'.udp.udp)
      (row : UdpDeferredRow udp.fictionet_layer_udpmemoryMemoryInst n ready set'.udp.udp now occ.slot)
      (at_ : (history.next ⟨[], [], [.prepareSelectSource occ (coldWildcardSource occ set.udp.udp)]⟩
        (history.base.tracked.map (·.settled)) none history.lookups []).At udp c₀ facts₀ n set') :
      ColdWildcardResolvingNoSend udp c₀ facts₀ n isIp now history set set' .Retry
  /-- The IPv6 wildcard `occ` waits for the lookup `hop`, for the first time or
  again. It stays first on its row, every other lookup stays, and every index
  stays. `plain` is what `deferred` alone returns. -/
  | wildcardWaits {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence}
      {phase : ColdWildcardPhase} {ready marked plain : UdpState}
      {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {hop : U64}
      (ethernet : isIp = false) (ipv6 : occ.family = .v6)
      (head : ColdWildcardHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready now
        history.base before after occ phase header)
      (waiting : udpWaitingV6 udp.fictionet_layer_udpmemoryMemoryInst ready hop = ok marked)
      (deferred : udpDeferred udp.fictionet_layer_udpmemoryMemoryInst marked now = ok set'.udp.udp)
      (alone : udpDeferred udp.fictionet_layer_udpmemoryMemoryInst ready now = ok plain)
      (onlyWait : UdpWaitMarked udp.fictionet_layer_udpmemoryMemoryInst plain set'.udp.udp occ.slot hop)
      (at_ : (history.next ⟨[], [], [.prepareSelectSource occ (coldWildcardSource occ set.udp.udp)]⟩
        (history.base.tracked.map (·.settled)) none (history.lookups.set occ.slot (.resolving hop))
        [.waits occ (coldWildcardSource occ set.udp.udp) hop]).At udp c₀ facts₀ n set') :
      ColdWildcardResolvingNoSend udp c₀ facts₀ n isIp now history set set' .Retry
  /-- The wildcard `occ` was refused and left its queue, and its lookup with it. -/
  | wildcardRefused {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence}
      {phase : ColdWildcardPhase} {ready : UdpState}
      {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      {why : fictionet_interface_datagrams.SendRefusal}
      (head : ColdWildcardHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready now
        history.base before after occ phase header)
      (unsent : udpUnsent udp.fictionet_layer_udpmemoryMemoryInst ready now why = ok set'.udp.udp)
      (left : ColdWildcardResolvingUnsent udp.fictionet_layer_udpmemoryMemoryInst ready set'.udp.udp occ why)
      (at_ : (history.next ⟨[], [], [.prepareSelectSource occ (coldWildcardSource occ set.udp.udp),
          .unsentRefusal occ why]⟩
        ((before ++ after).map fun t => t.settled.behindHead occ.slot) (some (occ, why))
        (history.lookups.set occ.slot .none) []).At udp c₀ facts₀ n set') :
      ColdWildcardResolvingNoSend udp c₀ facts₀ n isIp now history set set' .Retry
  | ordinaryFull {i : Usize} {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      (head : OrdinaryHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp set'.udp.udp now
        history.base.tracked i header)
      (at_ : (history.next .empty (history.base.tracked.map (·.settled)) none history.lookups []).At
        udp c₀ facts₀ n set') :
      ColdWildcardResolvingNoSend udp c₀ facts₀ n isIp now history set set' .Full
  | ordinaryDeferred {i : Usize} {ready : UdpState}
      {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      (head : OrdinaryHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready now
        history.base.tracked i header)
      (deferred : udpDeferred udp.fictionet_layer_udpmemoryMemoryInst ready now = ok set'.udp.udp)
      (row : UdpDeferredRow udp.fictionet_layer_udpmemoryMemoryInst n ready set'.udp.udp now i)
      (at_ : (history.next ⟨[], [.deferred (callTime now)], []⟩ (history.base.tracked.map (·.settled)) none
        history.lookups []).At udp c₀ facts₀ n set') :
      ColdWildcardResolvingNoSend udp c₀ facts₀ n isIp now history set set' .Retry
  /-- For ordinary continuation, as in `ColdWildcardNoSendBoundary.ordinaryRefused`. -/
  | ordinaryRefused {i : Usize} {ready : UdpState}
      {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      {why : fictionet_interface_datagrams.SendRefusal}
      (head : OrdinaryHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready now
        history.base.tracked i header)
      (related : (history.next .empty (history.base.tracked.map (·.settled)) none history.lookups []).At
        udp c₀ facts₀ n { set with udp := { set.udp with udp := ready } })
      (unsent : udpUnsent udp.fictionet_layer_udpmemoryMemoryInst ready now why = ok set'.udp.udp) :
      ColdWildcardResolvingNoSend udp c₀ facts₀ n isIp now history set set' .Retry
  /-- For ordinary continuation, as in `ColdWildcardNoSendBoundary.ordinaryWaits`. -/
  | ordinaryWaits {i : Usize} {ready marked plain : UdpState}
      {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {hop : U64}
      (ethernet : isIp = false) (ipv6 : ∃ address, header.requested.destination = .V6 address)
      (head : OrdinaryHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready now
        history.base.tracked i header)
      (waiting : udpWaitingV6 udp.fictionet_layer_udpmemoryMemoryInst ready hop = ok marked)
      (deferred : udpDeferred udp.fictionet_layer_udpmemoryMemoryInst marked now = ok set'.udp.udp)
      (alone : udpDeferred udp.fictionet_layer_udpmemoryMemoryInst ready now = ok plain)
      (onlyWait : UdpWaitMarked udp.fictionet_layer_udpmemoryMemoryInst plain set'.udp.udp i hop)
      (related : (history.next ⟨[], [.deferred (callTime now)], []⟩ (history.base.tracked.map (·.settled)) none
        history.lookups []).At udp c₀ facts₀ n { set with udp := { set.udp with udp := plain } }) :
      ColdWildcardResolvingNoSend udp c₀ facts₀ n isIp now history set set' .Retry

/-- The device side of a sent step: `header` is the SEND UDP prepared, `ready`
the state after it, `body` the slice `emit` wrote `wire` into. -/
inductive ColdWildcardResolvingSentMedia (driver : device.Device D)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (s s' : iface.InterfaceOf R MB) (ts : time.Instant)
    (dev dev' : D) (set set' : Sockets) : Bool →
    layer.Header (fictionet_interface_datagrams.IpSend U32 Unit) → UdpState → Slice U8 → Slice U8 → Prop
  | bareIp (sent : BareUdpStepSent driver udp s s' ts set set' dev dev') :
      ColdWildcardResolvingSentMedia driver udp s s' ts dev dev' set set' true
        sent.1 sent.prepared sent.payload sent.udpBytes
  | ethernet {v : EthernetUdpValues D UM U P Rows Addr}
      (sent : EthernetUdpSent driver udp s s' ts dev dev' set set' v) :
      ColdWildcardResolvingSentMedia driver udp s s' ts dev dev' set set' false
        v.unit v.prepared v.slices.body v.slices.wire

end StackGlue.Poll
