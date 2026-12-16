import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSyncState
import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceSyncReportLimitsList

/-! # The native reports of one `sync_sockets_slow` while cold wildcards wait: the statement

Each queued wildcard is named by its index in the tracked list before the sync.
The first drain removes the ones whose IPv6 lookup had failed, and the pull after
each answers `AddressUnreachable6`. The second removes the ones that do not fit
the new limits, and the pull after each answers `DoesNotFit`. Both are read off
the native states, in native order, ordinary packets included. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- What the pull answers for a removed wildcard on row `i`. -/
def ColdWildcardSyncDrain.answer (drain : ColdWildcardSyncDrain) (i : Usize) : Ab :=
  drain.pick (.IpResult (some i) (.Refused .AddressUnreachable6)) (.Sent (.Refused .DoesNotFit))

/-- One report for each removed index, in the order of `removed`. -/
def coldWildcardRemovedReports (tracked : List ColdWildcardTracked) (removed : List ColdWildcardSyncRemoval) :
    List (Ab × ColdWildcardOccurrence) :=
  removed.filterMap fun r => (tracked[r.index]?).map fun t => (r.drain.answer t.occ.slot, t.occ)

section ResolvingSyncReports

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
private abbrev uRowsRr (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Drop number `k` of the first drain, which starts at `u`. Pull number `k`
hands up the report owed before it, finds the first row whose lookup had failed,
takes that row's first entry `d.entry` off, and puts `AddressUnreachable6` for
the row in the slot. The next pull answers it. -/
structure ColdWildcardFailedRefused (mem : memory.Memory UM U P Rows Addr) (now : U64) (u : UdpState)
    (tracked : List ColdWildcardTracked) (lookups : ColdWildcardLookups)
    (drops : List ColdWildcardManyDrop) (k : Nat) (d : ColdWildcardManyDrop) : Prop where
  report : d.report = .IpResult (some d.slot) (.Refused .AddressUnreachable6)
  taken : ∃ prior why next before lookups₁ after lookups₂ answers mid,
    UdpReportPulls mem now u prior answers ∧ answers.length = k ∧
    prior.send_error = some why ∧ prior.send_error_at ≠ UNFIT ∧
    (UdpTakes mem).pull prior now = ok (.Up (.IpResult (some prior.send_error_at) (.Refused why)), next) ∧
    Udp.queue_failed_v6 mem { prior with send_error := none } = ok next ∧
    ColdWildcardFailedDrops mem u.rows tracked lookups (drops.take k) prior.rows before lookups₁ ∧
    ColdWildcardFailedDropAt mem prior.rows before lookups₁ d next.rows after lookups₂ ∧
    next.send_error = some .AddressUnreachable6 ∧ next.send_error_at = d.slot ∧
    (UdpTakes mem).pull next now = ok (.Up d.report, mid)

/-- The lookup of the wildcard first on row `i`, over a whole sync from `u` to
`final`: its native token, and what the lookup log gains for it. -/
inductive ColdWildcardTokenOutcome (mem : memory.Memory UM U P Rows Addr) (u final : UdpState)
    (pre post : List ColdWildcardManyDrop) (tracked : List ColdWildcardTracked)
    (lookups : ColdWildcardLookups) (i : Usize) : Prop where
  /-- The lookup had failed. The first drain removed the wildcard and the failed
  wait, and the log gains its refusal. -/
  | failed {t : ColdWildcardTracked} {d : ColdWildcardManyDrop} {hop : U64} {sock sock' : Socket U P}
      (was : lookups i = .failed hop) (queued : t ∈ tracked) (slot : t.occ.slot = i) (head : t.pos = 0)
      (read : (uRowsRr mem).row u.rows i = ok (some sock)) (wait : sock.wait_v6 = .Failed)
      (dropped : coldWildcardDropsAt pre i = [d]) (own : d.occ = some t.occ)
      (logged : .refused t.occ hop ∈ coldWildcardFailedLog lookups pre)
      (read' : (uRowsRr mem).row final.rows i = ok (some sock')) (wait' : sock'.wait_v6 = .None)
      (now_ : lookups.left (coldWildcardGone (pre ++ post)) i = .none)
  /-- Nothing left the row. It returns with the same token. -/
  | kept {t : ColdWildcardTracked} {hop : U64} {sock sock' : Socket U P}
      (was : lookups i = .resolving hop) (queued : t ∈ tracked) (slot : t.occ.slot = i) (head : t.pos = 0)
      (read : (uRowsRr mem).row u.rows i = ok (some sock)) (wait : sock.wait_v6 = .Resolving hop)
      (dropped : coldWildcardDropsAt (pre ++ post) i = [])
      (read' : (uRowsRr mem).row final.rows i = ok (some sock')) (wait' : sock'.wait_v6 = .Resolving hop)
      (now_ : lookups.left (coldWildcardGone (pre ++ post)) i = .resolving hop)
  /-- The waiting wildcard did not fit. Its token went with it, and nothing the
  log gains is for this row. -/
  | unfit {t : ColdWildcardTracked} {d : ColdWildcardManyDrop} {rest : List ColdWildcardManyDrop} {hop : U64}
      {sock sock' : Socket U P}
      (was : lookups i = .resolving hop) (queued : t ∈ tracked) (slot : t.occ.slot = i) (head : t.pos = 0)
      (read : (uRowsRr mem).row u.rows i = ok (some sock)) (wait : sock.wait_v6 = .Resolving hop)
      (early : coldWildcardDropsAt pre i = []) (dropped : coldWildcardDropsAt post i = d :: rest)
      (own : d.occ = some t.occ) (report : d.report = .Sent (.Refused .DoesNotFit))
      (unlogged : ∀ e ∈ coldWildcardFailedLog lookups pre, ∃ occ hop', e = .refused occ hop' ∧ occ.slot ≠ i)
      (read' : (uRowsRr mem).row final.rows i = ok (some sock')) (wait' : sock'.wait_v6 = .None)
      (now_ : lookups.left (coldWildcardGone (pre ++ post)) i = .none)

/-- The reports of one slow sync. The first drain runs from `u` to `uPre`.
`set_sizes` writes the limits `b` over `uPre` and gives `uSized`, the second
drain ends at `uDrained`, and the sync returns `final`. `owed` is the report
owed on entry, `pre` and `post` the entries the two drains took, all in native
order. -/
structure ColdWildcardResolvingReports (mem : memory.Memory UM U P Rows Addr) (now : U64)
    (b : Usize × Usize) (u uPre uSized uDrained final : UdpState) (live : UdpLiveCfg)
    (owed : List (Ab × Option ColdWildcardOccurrence)) (pre post : List ColdWildcardManyDrop)
    (tracked : List ColdWildcardTracked) (lookups : ColdWildcardLookups) : Prop where
  /-- The slot's report on entry is for a row, and the first pull answers it. -/
  owedFirst : ∀ r ∈ owed, owed = [r] ∧
    (∃ why, u.send_error = some why ∧ u.send_error_at ≠ UNFIT ∧
      r.1 = .IpResult (some u.send_error_at) (.Refused why)) ∧
    UdpReportPulled mem now u uPre ((owed ++ coldWildcardDropReports pre).map Prod.fst) 0 r.1
  /-- Every entry the first drain took, ordinary or wildcard. Nothing goes unless
  a report was owed on entry. -/
  failed : ∀ k d, pre[k]? = some d →
    owed.length = 1 ∧ ColdWildcardFailedRefused mem now u tracked lookups pre k d
  /-- Every entry that did not fit, ordinary or wildcard, with the pull that reads
  the state its drop left. -/
  sized : ColdWildcardDropsPulled mem now b uPre.rows
    (coldWildcardAfterDrops (coldWildcardGone pre) tracked) uSized 0 post
  /-- The wildcard removed at index `r.index` was `t`. On entry its entry was at
  place `t.pos` of its row's queue. It was first on the row when its turn came,
  and pull number `r.rank`, after the one owed on entry, answered for it. -/
  removed : ∀ r ∈ coldWildcardSyncRemoved tracked pre post, ∃ t d sock es met pay check,
    tracked[r.index]? = some t ∧ (r.drain.pick pre post)[r.rank]? = some d ∧
    d.slot = t.occ.slot ∧ d.occ = some t.occ ∧ d.report = r.drain.answer t.occ.slot ∧
    t.pos = coldWildcardGone (r.drain.pick [] pre ++ (r.drain.pick pre post).take r.rank) t.occ.slot ∧
    (uRowsRr mem).row u.rows t.occ.slot = ok (some sock) ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx es met pay ∧
    es[t.pos]? = some d.entry ∧ (check = .Unchecked ∨ check = .Held) ∧
    ColdWildcardEntryMatch t.occ check pay.val d.entry ∧
    UdpReportPulled mem now (r.drain.pick u uSized) (r.drain.pick uPre uDrained)
      ((r.drain.pick (owed ++ coldWildcardDropReports pre) (coldWildcardDropReports post)).map Prod.fst)
      (r.drain.pick owed.length 0 + r.rank) d.report
  /-- A wildcard the first drain removed was first on its row on entry, and its
  lookup had failed. -/
  removedFailed : ∀ r ∈ coldWildcardSyncRemoved tracked pre post, r.drain = .first → ∃ t hop,
    tracked[r.index]? = some t ∧ t.pos = 0 ∧ lookups t.occ.slot = .failed hop
  /-- The native size check behind a wildcard the second drain removed, with the
  limit it put in the slot. The answer does not carry that number. -/
  removedUnfit : ∀ r ∈ coldWildcardSyncRemoved tracked pre post, r.drain = .second → ∃ t d,
    tracked[r.index]? = some t ∧ post[r.rank]? = some d ∧
    ColdWildcardSizeRefused mem now b (some uPre) uSized uPre.rows
      (coldWildcardAfterDrops (coldWildcardGone pre) tracked) post r.rank r.rank d t.occ
  /-- All reports for wildcards, in native order: the one owed on entry, if any,
  then one for each removed index. There are no others. -/
  reports : coldWildcardOwnReports (owed ++ coldWildcardDropReports pre ++ coldWildcardDropReports post) =
    coldWildcardOwnReports owed ++
      coldWildcardRemovedReports tracked (coldWildcardSyncRemoved tracked pre post)
  ordered : (coldWildcardSyncRemoved tracked pre post).Pairwise fun r later =>
    (r.drain = .first ∧ later.drain = .second) ∨ (r.drain = later.drain ∧ r.rank < later.rank)
  once : ((coldWildcardSyncRemoved tracked pre post).map (·.index)).Nodup
  /-- A queued index was removed exactly when fewer entries were ahead of it than
  left its row. -/
  split : ∀ j t, tracked[j]? = some t →
    (j ∈ (coldWildcardSyncRemoved tracked pre post).map (·.index) ↔
      t.pos < coldWildcardGone (pre ++ post) t.occ.slot)
  left : coldWildcardSynced live (pre ++ post) tracked =
    coldWildcardSyncLeft live (pre ++ post)
      ((coldWildcardSyncRemoved tracked pre post).map (·.index)) tracked
  /-- Any other index is still queued in the returned row, the entries gone from
  the row nearer the front, over the same octets, with its source checked again. -/
  kept : ∀ j t, tracked[j]? = some t → j ∉ (coldWildcardSyncRemoved tracked pre post).map (·.index) →
    ∃ sock es met pay m check sock' es' met' m' check',
      (uRowsRr mem).row u.rows t.occ.slot = ok (some sock) ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock.tx es met pay ∧
      es[t.pos]? = some m ∧ ColdWildcardEntryMatch t.occ check pay.val m ∧
      (uRowsRr mem).row final.rows t.occ.slot = ok (some sock') ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock'.tx es' met' pay ∧
      es'[t.pos - coldWildcardGone (pre ++ post) t.occ.slot]? = some m' ∧
      QueueRechecked live.s4 live.s6 live.addrs m m' ∧ ColdWildcardEntryMatch t.occ check' pay.val m'
  tokens : ∀ i, lookups i ≠ .none → ColdWildcardTokenOutcome mem u final pre post tracked lookups i

end ResolvingSyncReports

end StackGlue.Poll
