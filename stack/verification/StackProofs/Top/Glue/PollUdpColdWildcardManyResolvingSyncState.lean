import StackProofs.Top.Glue.PollUdpColdWildcardManySync
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingOutcome

/-! # Native `sync_sockets_slow` while cold wildcards wait for lookups: the statement

The first drain takes the first entry off every row whose lookup had failed, in
row order, wildcards included (`ColdWildcardFailedDrops`). After it no row has a
failed lookup, so every entry the new limits drop went because it did not fit
(`ColdWildcardDrops`). Both lists are read off the native rows.

A row that lost an entry waits for nothing. Any other row keeps its `wait_v6`,
token included (`ColdWildcardLookups.left`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The lookups after `gone i` entries left the front of each row `i`. -/
def ColdWildcardLookups.left (lookups : ColdWildcardLookups) (gone : Usize → Nat) : ColdWildcardLookups :=
  fun i => if gone i = 0 then lookups i else .none

/-- What the lookup log gains: each wildcard that left because its lookup had
failed, in native order. -/
def coldWildcardFailedLog (lookups : ColdWildcardLookups) (drops : List ColdWildcardManyDrop) :
    List ColdWildcardLookupEvent :=
  drops.filterMap fun d =>
    match d.occ, lookups d.slot with
    | some occ, .failed hop => some (.refused occ hop)
    | _, _ => none

/-- A wildcard whose lookup had failed is refused, and the next pull reports it. -/
def coldWildcardFailedEvents (drops : List ColdWildcardManyDrop) : List ColdWildcardEvent :=
  drops.flatMap fun d =>
    match d.occ with
    | some occ => [.unsentRefusal occ .AddressUnreachable6, .drainUnsentRefusal occ .AddressUnreachable6 d.report]
    | none => []

section ResolvingSyncDrops

variable {UM U P Rows Addr : Type}
private abbrev uRowsRy (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The first entry of the first row whose lookup had failed leaves. It is an
ordinary packet, or the wildcard `lookups` names for that row. -/
structure ColdWildcardFailedDropAt (mem : memory.Memory UM U P Rows Addr)
    (rows : Rows) (tracked : List ColdWildcardTracked) (lookups : ColdWildcardLookups)
    (d : ColdWildcardManyDrop)
    (rows' : Rows) (tracked' : List ColdWildcardTracked) (lookups' : ColdWildcardLookups) : Prop where
  first : NoFailedLookupBelow mem rows d.slot.val
  /-- The row loses exactly its first entry and its wait. The metadata and octets
  stay where they were. -/
  head : ∃ sock tx' es met pay, (uRowsRy mem).row rows d.slot = ok (some sock) ∧
    (uRowsRy mem).row rows' d.slot = ok (some { sock with tx := tx', wait_v6 := .None }) ∧
    sock.wait_v6 = .Failed ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (d.entry :: es) met pay ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      tx' es met pay ∧
    ∀ occ, d.occ = some occ → ∃ check, (check = .Unchecked ∨ check = .Held) ∧
      ColdWildcardEntryMatch occ check pay.val d.entry
  report : d.report = .IpResult (some d.slot) (.Refused .AddressUnreachable6)
  lookup : ∀ occ, d.occ = some occ → ∃ hop, lookups d.slot = .failed hop
  other : ∀ j, j ≠ d.slot → (uRowsRy mem).row rows' j = (uRowsRy mem).row rows j
  count : (uRowsRy mem).count rows' = (uRowsRy mem).count rows
  occ : d.occ = coldWildcardOccAt tracked d.slot 0
  trackers : tracked' = coldWildcardAfterDrops (coldWildcardOneGone d.slot) tracked
  lookupsLeft : lookups' = lookups.set d.slot .none

/-- The failed heads one drain took off, in the order they went. -/
inductive ColdWildcardFailedDrops (mem : memory.Memory UM U P Rows Addr) :
    Rows → List ColdWildcardTracked → ColdWildcardLookups → List ColdWildcardManyDrop →
    Rows → List ColdWildcardTracked → ColdWildcardLookups → Prop where
  | nil (rows : Rows) (tracked : List ColdWildcardTracked) (lookups : ColdWildcardLookups) :
      ColdWildcardFailedDrops mem rows tracked lookups [] rows tracked lookups
  | cons {rows rows₁ rows' : Rows} {tracked tracked₁ tracked' : List ColdWildcardTracked}
      {lookups lookups₁ lookups' : ColdWildcardLookups}
      {d : ColdWildcardManyDrop} {drops : List ColdWildcardManyDrop}
      (first : ColdWildcardFailedDropAt mem rows tracked lookups d rows₁ tracked₁ lookups₁)
      (rest : ColdWildcardFailedDrops mem rows₁ tracked₁ lookups₁ drops rows' tracked' lookups') :
      ColdWildcardFailedDrops mem rows tracked lookups (d :: drops) rows' tracked' lookups'

end ResolvingSyncDrops

/-- The wildcard events of one sync: the refusal owed on entry, the wildcards
whose lookup had failed, the ones that do not fit, and the source check. Every
index is the one before the sync. -/
def coldWildcardResolvingSyncEvents {UM U P Rows Addr : Type} (live : UdpLiveCfg) (u : Udp UM U P Rows Addr)
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal))
    (pre post : List ColdWildcardManyDrop) (tracked : List ColdWildcardTracked) : List ColdWildcardEvent :=
  coldWildcardOwedEvents u refusal ++ coldWildcardFailedEvents pre ++ coldWildcardDropEvents live pre post ++
    coldWildcardRecheckEvents live (coldWildcardGone (pre ++ post)) tracked

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- What one native `sync_sockets_slow` from `ss` returned in `ss'`. `pre` are the
entries the first drain took off, `post` those dropped at the new limits.
`esPre` and `esPost` are the ordinary run's events for the two drains, and
`oldAddrs` is what the UDP host's addresses read as before the call. -/
structure ColdWildcardResolvingSynced
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : iface.InterfaceOf R MB) (ss ss' : Sockets)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (history : ColdWildcardResolvingHistory)
    (pre post : List ColdWildcardManyDrop)
    (esPre esPost : List RetainedUdpEvent) (oldAddrs : UdpEffect.AddressLists) : Prop where
  ret : SyncSocketsSlowReturn tcp udp s ss ss'
  /-- The native stages, with both report lists in native order. The first drain
  runs at the old limits and leaves no failed lookup. The second runs at the new
  ones. Then the sources are checked and the marks cleared. -/
  stages : ∃ addrs' uPre uSized uDrained uChecked tMtu tracked₁ tracked₂,
    RetainedUdpSyncReportReceipt tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu
      ((coldWildcardOwed ss.udp.udp history.base.refusal ++ coldWildcardDropReports pre).map Prod.fst)
      ((coldWildcardDropReports post).map Prod.fst) ∧
    uPre.size4_max = ss.udp.udp.size4_max ∧ uPre.size6_max = ss.udp.udp.size6_max ∧
    ColdWildcardFailedDrops udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp.rows history.base.tracked
      history.lookups pre uPre.rows tracked₁ (history.lookups.left (coldWildcardGone pre)) ∧
    NoFailedLookupBelow udp.fictionet_layer_udpmemoryMemoryInst uPre.rows n.val ∧
    ColdWildcardDrops udp.fictionet_layer_udpmemoryMemoryInst s.stack.sizes.1 s.stack.sizes.2
      uPre.rows tracked₁ post uDrained.rows tracked₂ ∧
    UdpTableChecked udp.fictionet_layer_udpmemoryMemoryInst (addressListsOf s.stack.addresses)
      uDrained uChecked ∧
    UdpUnblocked udp.fictionet_layer_udpmemoryMemoryInst uChecked ss'.udp.udp
  postUnfit : ∀ d ∈ post, d.report = .Sent (.Refused .DoesNotFit)
  /-- Row by row: the entries that went, the ones left with their source checks,
  and the fields no step writes. -/
  table : UdpSyncedTable udp.fictionet_layer_udpmemoryMemoryInst (udpSyncLive s.stack) (pre ++ post)
    ss.udp.udp ss'.udp.udp
  /-- The wait each row returned with. -/
  waits : ∀ i sock sock',
    udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
      ss.udp.udp.rows i = ok (some sock) →
    udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
      ss'.udp.udp.rows i = ok (some sock') →
    sock'.wait_v6 = if coldWildcardGone (pre ++ post) i = 0 then sock.wait_v6 else .None
  oldReads : UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst
    ss.udp.udp.addresses oldAddrs
  /-- A drain that reported only wildcards is no event of the ordinary run. -/
  preQuiet : (∀ r ∈ coldWildcardOwed ss.udp.udp history.base.refusal ++ coldWildcardDropReports pre,
    r.2.isSome) → esPre = []
  postQuiet : (∀ r ∈ coldWildcardDropReports post, r.2.isSome) → esPost = []
  at_ : (history.next
    ⟨esPre ++ [.configured (.configure
        { s4 := ss.udp.udp.source4, s6 := ss.udp.udp.source6, addrs := oldAddrs
          z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 })] ++
      esPost ++ [.refresh (udpSyncLive s.stack)],
      pullHistoryOfReports (coldWildcardOrdinaryReports
        (coldWildcardOwed ss.udp.udp history.base.refusal ++ coldWildcardDropReports (pre ++ post))),
      coldWildcardResolvingSyncEvents (udpSyncLive s.stack) ss.udp.udp history.base.refusal pre post
        history.base.tracked⟩
    (coldWildcardSynced (udpSyncLive s.stack) (pre ++ post) history.base.tracked) none
    (history.lookups.left (coldWildcardGone (pre ++ post)))
    (coldWildcardFailedLog history.lookups pre)).At udp c₀ facts₀ n ss'

end StackGlue.Poll
