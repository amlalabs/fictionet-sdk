import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Top.Glue.PollActiveUdpSocketRetainedOps
import StackProofs.Top.Glue.PollPublicUdpSplitSendRoom
import StackProofs.Top.Glue.PollPublicUdpSplitSendWritten

/-! # Active UDP `send_room`, `send_written`, and pending-room cancellation paths

Covers native `UdpSockets.send_room`, `UdpSockets.send_written`, and all five
native pending-room cancellation paths over retained UDP history, indexed by
exact native return values (`UdpPendingRoomReceipt`, free-tail disjointness,
and `Queue.reserve` commit). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ActiveUdpSendRoom

variable {UM UE U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- Receipt witnessing an active staged UDP `send_room` free-tail write: records
the reservation stored in `entries[slot]` (where the call says the datagram goes, and its
run), the source `loc` and check `sc` native code found at `send_room`, the placement in the free
tail `[place, place + len)`, disjointness from all live TX entries `es`, and
the written payload bytes in `pay'`. -/
structure UdpPendingRoomReceipt (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (usBefore usStaged : UdpSocks) (h : sockets.UdpHandle) (len : Usize)
    (to_ : sockets.udp.UdpTo) (written : Slice U8) : Type where
  slot : Usize
  row : Socket U P
  tx' : Queue U P
  loc : fictionet_core.addresses.Address
  sc : SourceCheck
  place : Usize
  es : List Meta
  met : Slice Meta
  pay : Slice U8
  pay' : Slice U8
  rowOf : sockets.udp.UdpSockets.row_of udp usBefore h = ok (.Ok slot)
  rowOfAfter : sockets.udp.UdpSockets.row_of udp usStaged h = ok (.Ok slot)
  rowBefore : (udpRowsOf udp).row usBefore.udp.rows slot = ok (some row)
  rowAfter : (udpRowsOf udp).row usStaged.udp.rows slot = ok (some { row with tx := tx' })
  otherRows : ∀ j, j ≠ slot → (udpRowsOf udp).row usStaged.udp.rows j =
    (udpRowsOf udp).row usBefore.udp.rows j
  countEq : (udpRowsOf udp).count usStaged.udp.rows = (udpRowsOf udp).count usBefore.udp.rows
  txShape : tx'.meta = row.tx.meta ∧ tx'.start = row.tx.start ∧
    tx'.len = row.tx.len ∧ tx'.tail = row.tx.tail
  prov : UdpSendProvenanceClass row to_ loc sc
  placed : Placement row.tx len met pay place
  viewBefore : View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
    (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay
  viewAfter : View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
    (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst tx' es met pay'
  keepsLive : ∀ m ∈ es, octetsOf pay'.val m = octetsOf pay.val m
  writtenLen : written.length = len.val
  writtenAt : ((pay'.val.drop place.val).take len.val) = written.val
  pendingStored : ∃ esE e',
    udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref usStaged.entries = ok esE ∧
    esE[slot]? = some e' ∧
    e'.pending = sockets.udp.Pending.mk to_ place len (udpFromZero sc)

/-- Native `UdpSockets.send_room` indexed by its exact return value `res` and
any writeback `w`:
- On every error (`InvalidHandle`, `Unaddressable`, `TooLarge`, `WouldBlock`),
  writes no entry, so an earlier reservation stands, and proves `UdpRowsExtEq`,
  preserving `UdpSocketTableInv`, `RetainedTableAccepted`, `UdpConfiguredStable`,
  and `RetainedUdpStable`.
- On `Ok s3` with any writeback `written : Slice U8` (`written.length = len.val`),
  produces `UdpPendingRoomReceipt`, keeps `Queue.View` entries `es` and every
  live entry's octets untouched, preserves `UdpSocketTableInv`,
  `RetainedTableAccepted`, `TableAcceptedTags`, and all rows `j ≠ slot`. -/
theorem udpSockets_send_room_retained_outcome
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpLaws : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us : UdpSocks} {h : sockets.UdpHandle} {len : Usize} {to_ : sockets.udp.UdpTo}
    {res : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    {back : core.result.Result (Slice U8) sockets.udp.UdpSendError → UdpSocks}
    (inv : UdpSocketTableInv udp us) (hNz : h.tag ≠ 0#u64)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (hRoom : sockets.udp_calls.UdpSockets.send_room udp us st h len to_ = ok (res, back))
    (w : core.result.Result (Slice U8) sockets.udp.UdpSendError) :
    UdpSocketTableInv udp (back w) ∧
    (back w).count = us.count ∧ (back w).udp.too_big = us.udp.too_big ∧
    (back w).udp.chosen = us.udp.chosen ∧
    match res with
    | .Err _ =>
      UdpRowsExtEq (udpMemOf udp) us.udp (back w).udp ∧
      back w = { us with udp := (back w).udp }
    | .Ok s3 =>
      ∀ (slot : Usize) (row : Socket U P) es met pay,
        sockets.udp.UdpSockets.row_of udp us h = ok (core.result.Result.Ok slot) →
        (udpRowsOf udp).row us.udp.rows slot = ok (some row) →
        View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
          (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay →
        ∀ (written : Slice U8),
          (w = core.result.Result.Ok written ∧ written.length = len.val) ∨
          ((∃ e, w = core.result.Result.Err e) ∧ written = s3) →
          Nonempty (UdpPendingRoomReceipt udp us (back w) h len to_ written) ∧
          (∀ cNow q n tagged,
            RetainedTableAccepted (udpMemOf udp) cNow q n us.udp tagged →
            RetainedTableAccepted (udpMemOf udp) cNow q n (back w).udp tagged) := by
  obtain ⟨inv', hCnt, hTB, hCh⟩ :=
    udpSockets_send_room_preserves_tableInv udpLaws.rows entriesLaw inv hNz hRoom w
  refine ⟨inv', hCnt, hTB, hCh, ?_⟩
  obtain ⟨refusedBack, gaveBack⟩ := udpSockets_send_room_back udpLaws.rows entriesLaw hRoom
  cases res with
  | Err why =>
    have kept := (udpSockets_send_room_call udpLaws entriesLaw hRoom (Slice.new U8) fun _ is => nomatch is).refused
    rw [refusedBack why rfl _ w] at kept
    exact ⟨⟨by rw [kept.frame], kept.rows.count, kept.rows.rows⟩, by rw [kept.frame]⟩
  | Ok first =>
    intro slot row es met pay named read view written returned
    have shownLen : first.length = len.val := by
      have call := udpSockets_send_room_call udpLaws entriesLaw hRoom first fun _ is => by cases is; rfl
      generalize back (udpRoomReturned (.Ok first) first) = after at call
      cases call with
      | room _ _ _ _ shown => exact shown.2
    have size : written.length = first.length := by
      rcases returned with ⟨_, h⟩ | ⟨_, rfl⟩
      · exact h.trans shownLen.symm
      · rfl
    have same_ : back w = back (.Ok written) := by
      rcases returned with ⟨rfl, _⟩ | ⟨⟨why, rfl⟩, rfl⟩
      · rfl
      · exact gaveBack _ rfl why
    rw [same_]
    have call := udpSockets_send_room_call udpLaws entriesLaw hRoom written fun _ is => by cases is; exact size
    change UdpSendRoomCall udp us st h len to_ written (.Ok first) (back (.Ok written)) at call
    generalize back (.Ok written) = after at call ⊢
    cases call with
    | @room _ slot' entry row' tx loc check place _ old selected found placed _ shown filled rows entries frame held =>
      obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (named.symm.trans selected.selected))
      obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans rows.read))
      have writtenLen := size.trans shownLen
      obtain ⟨pay', view', octets⟩ := filled.keeps writtenLen view placed
      have inside := (filled.inside view'.hpay).2
      rw [writtenLen] at inside
      obtain ⟨now, readNow, here⟩ := entries.now
      refine ⟨⟨⟨slot, row, tx, loc, check, place, es, met, pay, pay', named, (entries.selects selected rfl).selected,
        rows.read, rows.wrote, rows.other, rows.count, by rw [filled.queue]; exact ⟨rfl, rfl, rfl, rfl⟩,
        (udpEndsFrom_classify (udpSendEnds_taken found)).2.2.2, udpPlace_placement view placed, view, view', octets,
        writtenLen, inside, now, _, readNow, here, rfl⟩⟩, fun cNow q n tagged accepted j sock hj at_ => ?_⟩
      by_cases own : j = slot
      · subst own
        obtain rfl := Option.some.inj (Library.ok_inj (at_.symm.trans rows.wrote))
        obtain ⟨es2, met2, pay2, view2, len2, all⟩ := accepted j row hj rows.read
        obtain ⟨rfl, rfl, rfl⟩ := view_det view view2
        exact ⟨es, met, pay', view', len2, all⟩
      · exact accepted j sock hj ((rows.other j own).symm.trans at_)

/-- Native `UdpSockets.send_written` indexed by its exact return value `res`:
- Always clears `e'.pending = Pending.NONE` whenever `row_of = Ok slot`.
- On every error (`InvalidHandle`, `InvalidCount`, `Unaddressable`, `TooLarge`), proves
  `UdpRowsExtEq` (preserving `UdpSocketTableInv`, `RetainedTableAccepted`,
  `UdpConfiguredStable`, and `RetainedUdpStable`).
- On `Ok ()` from a `UdpPendingRoomReceipt`, commits the written free-tail
  bytes via `Queue.reserve`, from the source native code finds at this call, extending `Queue.View` with `mNew` carrying exact
  `written.val`, each previously queued datagram in its place (`waited`),
  and every other row `j ≠ slot` untouched. -/
theorem udpSockets_send_written_retained_outcome
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpLaws : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {h : sockets.UdpHandle}
    {res : core.result.Result Unit sockets.udp.UdpSendError}
    (inv : UdpSocketTableInv udp us) (hNz : h.tag ≠ 0#u64)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (hWr : sockets.udp_calls.UdpSockets.send_written udp us st h = ok (res, us')) :
    UdpSocketTableInv udp us' ∧
    us'.count = us.count ∧ us'.udp.too_big = us.udp.too_big ∧ us'.udp.chosen = us.udp.chosen ∧
    (∀ slot, sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot) →
      ∃ es' e', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us'.entries = ok es' ∧
        es'[slot]? = some e' ∧ e'.pending = sockets.udp.Pending.NONE) ∧
    match res with
    | .Err _ => UdpRowsExtEq (udpMemOf udp) us.udp us'.udp
    | .Ok () =>
      ∀ usBefore len to_ written (rec : UdpPendingRoomReceipt udp usBefore us h len to_ written),
        ∃ (q' : Queue U P) (waited : List Meta) (met' : Slice Meta) (pay' : Slice U8) (mNew : Meta) (sc : SourceCheck),
          (udpRowsOf udp).row us'.udp.rows rec.slot = ok (some { rec.row with tx := q' }) ∧
          (udpRowsOf udp).count us'.udp.rows = (udpRowsOf udp).count us.udp.rows ∧
          (∀ j, j ≠ rec.slot →
            (udpRowsOf udp).row us'.udp.rows j = (udpRowsOf udp).row us.udp.rows j) ∧
          UdpSendProvenanceClass { rec.row with tx := rec.tx' } to_ mNew.local sc ∧
          (sc = SourceCheck.Unspecified ∨ udpStackHolds st mNew.local = true) ∧
          mNew.remote = to_.remote.address ∧ mNew.port = to_.remote.port ∧
          mNew.offset = rec.place ∧ mNew.len = len ∧
          View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
            (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst q' (waited ++ [mNew]) met' pay' ∧
          (waited.map (waitingOf pay'.val) = rec.es.map (waitingOf rec.pay.val)) ∧
          octetsOf pay'.val mNew = written.val := by
  obtain ⟨inv', hCnt, hTB, hCh⟩ :=
    udpSockets_send_written_preserves_tableInv udpLaws.rows entriesLaw inv hNz hWr
  refine ⟨inv', hCnt, hTB, hCh, ?_⟩
  have cleared : ∀ slot, sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot) →
      ∃ es' e', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us'.entries = ok es' ∧
        es'[slot]? = some e' ∧ e'.pending = sockets.udp.Pending.NONE := by
    intro slot named
    cases udpSockets_send_written_frame udpLaws.rows entriesLaw hWr with
    | stale refused => rw [named] at refused; cases Library.ok_inj refused
    | wrote selected entries =>
      obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (selected.selected.symm.trans named))
      obtain ⟨new, read, now⟩ := entries.now
      exact ⟨new, _, read, now, rfl⟩
  refine ⟨cleared, ?_⟩
  cases udpSockets_send_written_call udpLaws entriesLaw hWr with
  | invalidHandle => exact .refl _ _
  | noRoom _ _ _ frame | noRow _ _ _ _ frame =>
    show UdpRowsExtEq (udpMemOf udp) us.udp us'.udp
    rw [frame]; exact .refl _ _
  | moved _ _ _ _ _ rows _ frame | refused _ _ _ _ _ rows _ frame =>
    exact ⟨by rw [frame], rows.count, rows.rows⟩
  | @queued _ slot entry row tx loc check selected reserved placed _ appended rows _ frame found goes =>
    intro usBefore len to_ written rec
    obtain rfl : rec.slot = slot :=
      core.result.Result.Ok.inj (Library.ok_inj (rec.rowOfAfter.symm.trans selected.selected))
    obtain ⟨es, e, readEs, here, pending⟩ := rec.pendingStored
    obtain ⟨_, readEs', at_⟩ := selected.read
    obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
    obtain rfl := Option.some.inj (here.symm.trans at_)
    obtain rfl := Option.some.inj (Library.ok_inj (rows.read.symm.trans rec.rowAfter))
    obtain ⟨waited, met', pay', view, _, kept, bytes_⟩ := appended.view rec.viewAfter
    refine ⟨tx, waited, met', pay', udpSplitMeta rec.row e loc check, check, rows.wrote, rows.count, rows.other, ?_, udpSource_held goes, ?_,
      ?_, ?_, ?_, view,
      kept.trans (waiting_same rec.keepsLive), bytes_.trans ?_⟩
    · rw [pending] at found
      exact (udpEndsFrom_classify (udpSendEnds_taken found)).2.2.2
    · show e.pending.to.remote.address = _; rw [pending]
    · show e.pending.to.remote.port = _; rw [pending]
    · show e.pending.place = _; rw [pending]
    · show e.pending.len = _; rw [pending]
    · show ((rec.pay'.val.drop e.pending.place.val).take e.pending.len.val) = _
      rw [pending]; exact rec.writtenAt

/-- What becomes of a staged UDP room on five native paths: (1) dropped without
commit, (2) a refused second `send_room`, which keeps it, (3) `send_slice`, which
ends it with `pending.len = Usize.MAX`, (4) `close`, which resets `pending`, and
(5) a refused `send_written`, which resets `pending` too. None of them queues
the staged datagram. -/
theorem udpSockets_send_room_cancelled_all_paths
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpLaws : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {usBefore usStaged : UdpSocks} {h : sockets.UdpHandle} {len : Usize}
    {to_ : sockets.udp.UdpTo} {written : Slice U8}
    (invStaged : UdpSocketTableInv udp usStaged) (hNz : h.tag ≠ 0#u64)
    (rec : UdpPendingRoomReceipt udp usBefore usStaged h len to_ written)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS} :
    -- (1) Dropped without commit: live TX queue entries are unchanged from `usBefore`.
    (View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst rec.tx' rec.es rec.met rec.pay' ∧
      ∀ m ∈ rec.es, octetsOf rec.pay'.val m = octetsOf rec.pay.val m) ∧
    -- (2) A refused second `send_room` keeps the first reservation, with stutter.
    (∀ len2 to2 err back2 w2,
      sockets.udp_calls.UdpSockets.send_room udp usStaged st h len2 to2 = ok (.Err err, back2) →
      UdpRowsExtEq (udpMemOf udp) usStaged.udp (back2 w2).udp ∧
      ∃ es' e', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref (back2 w2).entries = ok es' ∧
        es'[rec.slot]? = some e' ∧
        e'.pending = sockets.udp.Pending.mk to_ rec.place len (udpFromZero rec.sc)) ∧
    -- (3) Subsequent `send_slice` (ok or err) clears `pending.len = Usize.MAX`.
    (∀ data2 to2 res2 us2,
      sockets.udp_calls.UdpSockets.send_slice udp usStaged st h data2 to2 = ok (res2, us2) →
      ∃ es' e', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us2.entries = ok es' ∧
        es'[rec.slot]? = some e' ∧ e'.pending.len = core.num.Usize.MAX) ∧
    -- (4) `close` resets `pending = Pending.NONE`.
    (∀ us2,
      sockets.udp_calls.UdpSockets.close udp usStaged h = ok (.Ok (), us2) →
      ∃ es' e', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us2.entries = ok es' ∧
        es'[rec.slot]? = some e' ∧ e'.pending = sockets.udp.Pending.NONE) ∧
    -- (5) Moved-queue or invalid-count `send_written` resets `pending = Pending.NONE` with stutter.
    (∀ err us2,
      sockets.udp_calls.UdpSockets.send_written udp usStaged st h = ok (.Err err, us2) →
      UdpRowsExtEq (udpMemOf udp) usStaged.udp us2.udp ∧
      ∃ es' e', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us2.entries = ok es' ∧
        es'[rec.slot]? = some e' ∧ e'.pending = sockets.udp.Pending.NONE) := by
  refine ⟨⟨rec.viewAfter, rec.keepsLive⟩, ?_, ?_, ?_, ?_⟩
  · intro len2 to2 err back2 w2 hR2
    obtain ⟨_, _, _, _, hExt, hKeep⟩ :=
      udpSockets_send_room_retained_outcome udpLaws entriesLaw invStaged hNz hR2 w2
    exact ⟨hExt, by rw [hKeep]; exact rec.pendingStored⟩
  · intro data2 to2 res2 us2 hS2
    obtain ⟨_, _, _, _, hClr, _⟩ :=
      udpSockets_send_slice_retained_outcome udpLaws entriesLaw invStaged hNz hS2
    exact hClr rec.slot rec.rowOfAfter
  · intro us2 hCl
    obtain ⟨_, table⟩ := invStaged.to_occupied
    obtain ⟨_, slot, entries, entry, row, closed⟩ :=
      udpSockets_close_outcome udpLaws.rows entriesLaw table hNz hCl
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (closed.lookup.symm.trans rec.rowOfAfter))
    have bound := (List.getElem?_eq_some_iff.mp
      ((slice_getElem?_eq_val entries rec.slot).symm ▸ closed.selected)).1
    exact ⟨_, _, closed.entriesAfter, slice_set_opt_some_getElem?_self entries rec.slot _ bound, rfl⟩
  · intro err us2 hW2
    obtain ⟨_, _, _, _, hClr, hExt⟩ :=
      udpSockets_send_written_retained_outcome udpLaws entriesLaw invStaged hNz hW2
    exact ⟨hExt, hClr rec.slot rec.rowOfAfter⟩

end ActiveUdpSendRoom

#print axioms udpSockets_send_room_retained_outcome
#print axioms udpSockets_send_written_retained_outcome
#print axioms udpSockets_send_room_cancelled_all_paths

end StackGlue.Poll
