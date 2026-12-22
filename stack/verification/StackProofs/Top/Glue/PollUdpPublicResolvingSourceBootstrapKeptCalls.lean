import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Top.Glue.PollPublicUdpSplitSendRoom
import StackProofs.Top.Glue.PollPublicUdpLifecycleStorage
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapKeptRooms
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapPlain
import StackProofs.Top.Glue.PollPublicUdpSplitSendSlice
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_send_slice

/-! # The public calls that send, and the permission itself

`UdpBootstrapKept` is all a later call needs: the records, the plain facts of the send
queues, and the plain facts of the reservations. Each call here gives it back, whatever
it answers. A send adds at most one record, last on its row. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerRfc UdpQueue Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {n : Usize} {entries : List BootstrapUdpTracked}
variable {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} {handle : sockets.UdpHandle}

/-- One entry written: any other keeps its reservation. -/
theorem UdpSplitEntryWritten.pending_kept {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UE}
    {slot : Usize} {entry next : sockets.UdpEntry} (written : UdpSplitEntryWritten udp before after slot entry next)
    (own : next.pending.len ≠ core.num.Usize.MAX → next.pending = entry.pending) :
    ∀ es' (i : Nat) (entry' : sockets.UdpEntry), udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after = ok es' →
      es'.val[i]? = some entry' → entry'.pending.len ≠ core.num.Usize.MAX →
      ∃ es, ∃ entry : sockets.UdpEntry, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before = ok es ∧
        es.val[i]? = some entry ∧ entry'.pending = entry.pending := by
  intro es' i entry' read at_ stands
  obtain ⟨old, new, readOld, readNew, here, is_⟩ := written
  obtain rfl := Library.ok_inj (readNew.symm.trans read)
  rw [is_] at at_
  by_cases same_ : slot.val = i
  · subst same_
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1] at at_
    obtain rfl := Option.some.inj at_
    exact ⟨old, entry, readOld, here, own stands⟩
  · rw [List.getElem?_set_ne same_] at at_
    exact ⟨old, entry', readOld, at_, rfl⟩

private abbrev uRowsKc (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

private theorem outbound_revoked (port : U16) (m : Meta) :
    (∃ port check tos hop df, m.entry = .Outbound port check tos hop df) →
      ∃ p check tos hop df, (revokeMeta port m).entry = .Outbound p check tos hop df := by
  rintro ⟨p, check, tos, hop, df, e⟩
  unfold revokeMeta
  split
  · split <;> exact ⟨_, _, _, _, _, by first | rfl | exact e⟩
  · exact ⟨_, _, _, _, _, e⟩

/-- The entries were not written, and no row lost the permission. -/
private theorem rooms_same {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} (rooms : UdpRoomsPlain udp before)
    (entries : after.entries = before.entries)
    (rows : ∀ slot row, (uRowsKc (udpMemOf udp)).row before.udp.rows slot = ok (some row) → row.bootstrap = .Acquiring →
      ∃ row', (uRowsKc (udpMemOf udp)).row after.udp.rows slot = ok (some row') ∧ row'.bootstrap = .Acquiring) :
    UdpRoomsPlain udp after :=
  rooms.carried (fun es' i entry' read at_ _ => ⟨es', entry', by rw [← entries]; exact read, at_, rfl⟩)
    fun slot row _ _ read held _ _ _ _ => rows slot row read held

theorem bootstrapUdp_permit_kept (storage : UdpStorageLaws (udpMemOf udp))
    {before after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {answer : core.result.Result Unit sockets.udp.BootstrapError} (kept : UdpBootstrapKept udp n entries before.udp)
    (call : UdpPermitCall udp before handle answer after) :
    ∃ entries', UdpBootstrapKept udp n entries' after.udp ∧
      (entries' = entries ∨ ∃ port, entries' = entries.map (·.permittedOn port)) := by
  have laws := storage.rows
  cases call with
  | invalidHandle | refused => exact ⟨entries, kept, .inl rfl⟩
  | again _ _ _ same_ _ frame =>
    have fields : after.udp.udp.bootstrap = before.udp.udp.bootstrap ∧ after.udp.entries = before.udp.entries := by
      rw [frame]; exact ⟨rfl, rfl⟩
    obtain ⟨records, plain⟩ := bootstrapUdp_reads_same laws kept.records kept.plain same_.count same_.rows fields.1
    exact ⟨entries, ⟨records, plain, rooms_same kept.rooms fields.2 fun slot row read held =>
      ⟨row, (same_.rows slot).trans read, held⟩⟩, .inl rfl⟩
  | @fresh _ slot m row revoked tx named may off count revoke rows gen frame =>
    have fields : after.udp.udp.bootstrap = before.udp.udp.bootstrap ∧ after.udp.entries = before.udp.entries := by
      rw [frame]; exact ⟨rfl, rfl⟩
    obtain ⟨rechecked, boots⟩ := udpRowsRechecked_of_fresh storage count revoke rows
    have plain := kept.plain.recheck laws kept.records.views rechecked fields.1
      (fun m => by rw [revokeMeta_rest]) (outbound_revoked row.port)
    have rooms := rooms_same kept.rooms fields.2 fun i old read held => by
      obtain ⟨new, now, _⟩ := rechecked.row i old read
      refine ⟨new, now, ?_⟩
      rw [boots i old new read now]; split
      · rfl
      · exact held
    rcases (UdpPermitCall.fresh named may off count revoke rows gen frame).table storage kept.records with
      ⟨records, _⟩ | ⟨_, row', _, _, _, _, _, records⟩
    · exact ⟨entries, ⟨records, plain, rooms⟩, .inl rfl⟩
    · exact ⟨_, ⟨records, plain, rooms⟩, .inr ⟨row'.port, rfl⟩⟩

theorem bootstrapUdp_end_kept (storage : UdpStorageLaws (udpMemOf udp))
    {before after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {answer : core.result.Result Unit sockets.InvalidHandle} (kept : UdpBootstrapKept udp n entries before.udp)
    (call : UdpEndCall udp before handle answer after) : UdpBootstrapKept udp n entries after.udp := by
  have laws := storage.rows
  obtain ⟨records, rechecked⟩ := call.table laws kept.records
  have own : ∀ entry : sockets.UdpEntry, (udpEntryEnded entry).pending.len ≠ core.num.Usize.MAX →
      (udpEntryEnded entry).pending = entry.pending := by
    intro entry stands
    unfold udpEntryEnded at stands ⊢
    cases source : entry.pending.source <;> simp only [source] at stands ⊢
    exact (stands rfl).elim
  have plain : after.udp.udp.bootstrap = before.udp.udp.bootstrap → UdpTxPlain (udpMemOf udp) after.udp.udp := fun boot =>
    kept.plain.recheck laws kept.records.views rechecked boot (fun _ => rfl) fun _ h => h
  cases call with
  | invalidHandle => exact kept
  | noRow _ _ wrote frame =>
    have fields : after.udp.udp = before.udp.udp := by rw [frame]
    refine ⟨records, plain (by rw [fields]), kept.rooms.carried (wrote.pending_kept (own _)) ?_⟩
    intro slot row _ _ read held _ _ _ _
    exact ⟨row, by rw [fields]; exact read, held⟩
  | @ended _ slot entry row selected rows wrote frame =>
    refine ⟨records, plain (by rw [frame]), kept.rooms.carried (wrote.pending_kept (own _)) ?_⟩
    intro i old es' entry' read held readEs at_ stands is_
    by_cases here : i = slot
    · subst here
      obtain ⟨_, new, _, readNew, was, eq⟩ := wrote
      obtain rfl := Library.ok_inj (readNew.symm.trans readEs)
      rw [eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp was).1] at at_
      obtain rfl := Option.some.inj at_
      exact (stands (udpEntryEnded_none entry is_)).elim
    · exact ⟨old, (rows.other i here).trans read, held⟩

/-- `send_room`, and the octets the caller wrote into the run it got. -/
theorem bootstrapUdp_send_room_kept (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (kept : UdpBootstrapKept udp n entries before)
    {len : Usize} {to_ : sockets.udp.UdpTo} {answer : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    {back : core.result.Result (Slice U8) sockets.udp.UdpSendError → sockets.udp.UdpSockets UM UE U P Rows Addr}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_room udp before st handle len to_ = ok (answer, back)) {written : Slice U8}
    (length : ∀ first, answer = .Ok first → written.length = first.length) :
    UdpBootstrapKept udp n entries (back (udpRoomReturned answer written)) := by
  have laws := storage.rows
  have call := udpSockets_send_room_call storage entriesLaw ran written length
  generalize back (udpRoomReturned answer written) = after at call
  have refused : UdpRoomRefused udp before after → UdpBootstrapKept udp n entries after := by
    intro same_
    have fields : after.udp.bootstrap = before.udp.bootstrap ∧ after.entries = before.entries := by
      rw [same_.frame]; exact ⟨rfl, rfl⟩
    obtain ⟨records, plain⟩ := bootstrapUdp_reads_same laws kept.records kept.plain same_.rows.count same_.rows.rows fields.1
    exact ⟨records, plain, rooms_same kept.rooms fields.2 fun slot row read held =>
      ⟨row, (same_.rows.rows slot).trans read, held⟩⟩
  cases call with
  | invalidHandle | noRow => exact kept
  | ends _ _ _ same_ => exact refused same_
  | unheld _ _ _ _ _ same_ => exact refused same_
  | full _ _ _ _ same_ => exact refused same_
  | @room _ slot entry row tx loc check place first old selected found placed _ shown filled rows wrote frame =>
    have read := rows.read
    obtain ⟨es, met, pay, view⟩ := kept.records.views slot row read
    obtain ⟨pay', view', octets⟩ := filled.keeps ((length first rfl).trans shown.2) view placed
    obtain ⟨records, plain⟩ := bootstrapUdp_refilled kept.records kept.plain rows.count read rows.wrote rows.other
      (by rw [frame]) view view' octets
    refine ⟨records, plain, ⟨fun es' i entry' readEs at_ stands => ?_⟩⟩
    obtain ⟨oldEs, newEs, readOld, readNew, was, eq⟩ := wrote
    obtain rfl := Library.ok_inj (readNew.symm.trans readEs)
    rw [eq] at at_
    by_cases here : slot.val = i
    · subst here
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp was).1] at at_
      obtain rfl := Option.some.inj at_
      have found : udpSplitEnds udp before row to_ len = ok (.Ok (loc, to_.remote.address, check)) :=
        udpSendEnds_taken found
      obtain ⟨_, dst, _, family, _⟩ := udpSplitEnds_source found
      obtain ⟨iff_, live, zero⟩ := udpSplitEnds_unspecified (kept.records.checks slot row read) found
      refine ⟨?_, live, fun is_ => ?_⟩
      · show same_family loc to_.remote.address = _
        revert family
        cases loc <;> cases to_.remote.address <;> intro family <;> first | rfl | exact family.elim
      · change check = .Unspecified at is_
        obtain ⟨rfl, r, _, remote, nonzero⟩ := zero is_
        exact ⟨⟨is_, rfl, ⟨r, remote, nonzero⟩, dst⟩, slot, _, rfl, rows.wrote, (iff_.mp is_).1⟩
    · rw [List.getElem?_set_ne here] at at_
      obtain ⟨family, live, boot⟩ := kept.rooms.room oldEs i entry' readOld at_ stands
      refine ⟨family, live, fun is_ => ?_⟩
      obtain ⟨reserved, j, r, rfl, readRow, held⟩ := boot is_
      exact ⟨reserved, j, r, rfl, (rows.other j fun e => here (by rw [e])).trans readRow, held⟩

/-- `send_written` needs nothing said of its reservation. -/
theorem bootstrapUdp_send_written_kept (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (kept : UdpBootstrapKept udp n entries before)
    {answer : core.result.Result Unit sockets.udp.UdpSendError}
    (ran : sockets.udp_calls.UdpSockets.send_written udp before handle = ok (answer, after)) :
    ∃ added : List BootstrapUdpTracked, added.length ≤ 1 ∧ UdpBootstrapKept udp n (entries ++ added) after ∧
      (answer ≠ .Ok () → added = []) := by
  have laws := storage.rows
  have spent : sockets.udp.Pending.NONE.len ≠ core.num.Usize.MAX →
      ∀ entry : sockets.UdpEntry, sockets.udp.Pending.NONE = entry.pending := fun h =>
    (h (by simp [sockets.udp.Pending.NONE])).elim
  cases udpSockets_send_written_call storage entriesLaw ran with
  | invalidHandle => exact ⟨[], by simp, by rw [List.append_nil]; exact kept, fun _ => rfl⟩
  | noRoom _ _ wrote frame | noRow _ _ _ wrote frame =>
    have fields : after.udp = before.udp := by rw [frame]
    refine ⟨[], by simp, ?_, fun _ => rfl⟩
    rw [List.append_nil]
    refine ⟨by rw [fields]; exact kept.records, by rw [fields]; exact kept.plain,
      kept.rooms.carried (wrote.pending_kept fun h => spent h _) fun slot row _ _ read held _ _ _ _ =>
        ⟨row, by rw [fields]; exact read, held⟩⟩
  | moved _ _ _ _ _ same_ wrote frame =>
    obtain ⟨records, plain⟩ := bootstrapUdp_reads_same laws kept.records kept.plain same_.count same_.rows (by rw [frame])
    refine ⟨[], by simp, ?_, fun _ => rfl⟩
    rw [List.append_nil]
    exact ⟨records, plain, kept.rooms.carried (wrote.pending_kept fun h => spent h _) fun slot row _ _ read held _ _ _ _ =>
      ⟨row, (same_.rows slot).trans read, held⟩⟩
  | @queued _ slot entry row tx selected reserved placed _ appended rows wrote frame =>
    have read := rows.read
    obtain ⟨es, met, pay, view⟩ := kept.records.views slot row read
    obtain ⟨met', view'⟩ := appended.view view placed
    have boot : after.udp.bootstrap = before.udp.bootstrap := by rw [frame]
    have plain := kept.plain.push read rows.wrote rows.other boot view view' ⟨_, _, _, _, _, rfl⟩
    have rooms : UdpRoomsPlain udp after := kept.rooms.carried (wrote.pending_kept fun h => spent h _)
      fun j r _ _ readRow held _ _ _ _ => by
        by_cases here : j = slot
        · subst here
          obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans readRow))
          exact ⟨_, rows.wrote, held⟩
        · exact ⟨r, (rows.other j here).trans readRow, held⟩
    obtain ⟨esOld, readOld, at_⟩ := selected.read
    obtain ⟨family, live, from_⟩ := kept.rooms.room esOld slot.val entry readOld at_ reserved
    by_cases is_ : entry.pending.source = .Unspecified
    · obtain ⟨reservation, j, r, same_, readRow, held⟩ := from_ is_
      obtain rfl : j = slot := UScalar.eq_of_val_eq same_
      obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans readRow))
      obtain ⟨occ, es₁, _, _, _, _, _, _, _, _, _, _, records⟩ := bootstrapUdp_send_written storage entriesLaw kept.records
        selected reservation read (kept.records.holder _ row read held).1 (kept.records.mode (.inr ⟨_, row, read, held⟩)) ran
      exact ⟨[⟨occ, es₁.length, .Unspecified⟩], by simp, ⟨records, plain, rooms⟩, fun no => (no rfl).elim⟩
    · have records := kept.records.push (added := []) rows.count read rows.wrote rows.other boot view view'
        (fun _ _ => rfl) family (.inl ⟨rfl, by
          rintro ⟨_, _, _, _, _, e, two⟩
          obtain ⟨_, rfl, _⟩ := by simpa [udpSplitMeta, UdpBuild.queueMeta] using e
          exact two.elim is_ live⟩)
      exact ⟨[], by simp, ⟨records, plain, rooms⟩, fun _ => rfl⟩

/-- A refused push changes nothing. -/
private theorem udpPush_refused {M P : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)} {q q' : Queue M P} {loc rem : addresses.Address} {port : U16}
    {entry : Entry} {data : Slice U8}
    (push : Queue.push refM mutM refP mutP q loc rem port entry data = ok (false, q')) : q' = q := by
  unfold Queue.push at push
  obtain ⟨⟨place, q1⟩, reserve, push⟩ := Library.bind_ok_inv push
  cases place with
  | none =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj push)
    unfold Queue.reserve at reserve
    obtain ⟨found, _, reserve⟩ := Library.bind_ok_inv reserve
    cases found with
    | none => exact (Prod.mk.inj (Library.ok_inj reserve)).2.symm
    | some _ =>
      obtain ⟨_, _, reserve⟩ := Library.bind_ok_inv reserve
      obtain ⟨_, _, reserve⟩ := Library.bind_ok_inv reserve
      obtain ⟨_, _, reserve⟩ := Library.bind_ok_inv reserve
      obtain ⟨⟨_, _⟩, _, reserve⟩ := Library.bind_ok_inv reserve
      obtain ⟨_, _, reserve⟩ := Library.bind_ok_inv reserve
      obtain ⟨_, _, reserve⟩ := Library.bind_ok_inv reserve
      obtain ⟨_, _, reserve⟩ := Library.bind_ok_inv reserve
      cases (Prod.mk.inj (Library.ok_inj reserve)).1
  | some _ =>
    obtain ⟨⟨_, _⟩, _, push⟩ := Library.bind_ok_inv push
    obtain ⟨_, _, push⟩ := Library.bind_ok_inv push
    obtain ⟨⟨_, _⟩, _, push⟩ := Library.bind_ok_inv push
    obtain ⟨_, _, push⟩ := Library.bind_ok_inv push
    cases (Prod.mk.inj (Library.ok_inj push)).1

/-- What `send_slice` did to the rows: nothing, or one datagram queued last on the
handle's row. -/
private theorem send_slice_rows (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (records : BootstrapUdpTable (udpMemOf udp) n before.udp entries)
    {data : Slice U8} {to_ : sockets.udp.UdpTo} {answer : core.result.Result Unit sockets.udp.UdpSendError}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp before st handle data to_ = ok (answer, after)) :
    after.udp.bootstrap = before.udp.bootstrap ∧
      ((answer ≠ .Ok () ∧ UdpSplitRowsSame udp before.udp.rows after.udp.rows) ∨
        answer = .Ok () ∧ ∃ slot row tx es met met' m, ∃ pay pay' : Slice U8,
          UdpSplitRowWritten udp before.udp.rows after.udp.rows slot row { row with tx := tx } ∧
          UdpTxView (udpMemOf udp) row.tx es met pay ∧ UdpTxView (udpMemOf udp) tx (es ++ [m]) met' pay' ∧
          ∃ port check tos hop df, m.entry = .Outbound port check tos hop df) := by
  have laws := storage.rows
  unfold sockets.udp_calls.UdpSockets.send_slice at ran
  obtain ⟨r, named, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact ⟨rfl, .inl ⟨by simp, rfl, fun _ => rfl⟩⟩
  | Ok slot =>
  dsimp only at ran
  obtain ⟨entriesOld, entriesBack, readEs, mutEs, _⟩ := entriesLaw before.entries
  obtain ⟨entry, selected⟩ := udpSplitEntryAt_of_row_of readEs named
  obtain ⟨_, readEs', at_⟩ := selected.read
  obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
  have here : entriesOld[slot]? = some entry := at_
  rw [mutEs, Std.bind_ok] at ran
  simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, here] at ran
  obtain ⟨o, back, read, mutable⟩ := laws.1 before.udp.rows slot
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  rw [mutable, Std.bind_ok] at ran
  simp only [uncurry_apply_pair] at ran
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    have same_ := laws.2.2.2 _ _ _ mutable
    exact ⟨rfl, .inl ⟨by simp, by rw [same_], fun _ => by rw [same_]⟩⟩
  | some row =>
  have back_same := udpSplitRowsSame_of_back (udp := udp) laws mutable
  obtain ⟨found, _, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err why =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
    obtain ⟨given, residual, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    refine ⟨rfl, .inl ⟨fun is_ => ?_, back_same⟩⟩
    subst is_
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at residual
  | Ok three =>
  obtain ⟨loc, rem, check⟩ := three
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair] at ran
  obtain ⟨c, _, ran⟩ := Library.bind_ok_inv ran
  split at ran
  rotate_left
  obtain ⟨u, _, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact ⟨rfl, .inl ⟨by simp, back_same⟩⟩
  all_goals
    obtain ⟨⟨taken, tx⟩, push, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    obtain ⟨es, met, pay, view⟩ := records.views slot row read
    cases taken with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ran
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
      have unmoved : tx = row.tx := udpPush_refused push
      subst unmoved
      exact ⟨rfl, .inl ⟨by simp, back_same⟩⟩
    | true =>
    simp only [↓reduceIte] at ran
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    obtain ⟨taken, tx', out⟩ := push_tx_view _ _ _ _ (UdpLayerRfc.Lawful.of_chain storage.metas)
      (UdpLayerRfc.Lawful.of_chain storage.payload) view loc rem to_.remote.port
      (.Outbound row.port check 0#u8 entry.hop_limit entry.df_mode) data
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (push.symm.trans out.call))
    obtain ⟨place, met', pay', queued⟩ := out.queued rfl
    exact ⟨rfl, .inr ⟨rfl, slot, row, tx, es, met, met', _, pay, pay',
      udpSplitRowWritten_of_back laws mutable { row with tx := tx }, view, queued.view, _, _, _, _, _, rfl⟩⟩

theorem bootstrapUdp_send_slice_kept (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (kept : UdpBootstrapKept udp n entries before)
    {data : Slice U8} {to_ : sockets.udp.UdpTo} {answer : core.result.Result Unit sockets.udp.UdpSendError}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp before st handle data to_ = ok (answer, after)) :
    ∃ added : List BootstrapUdpTracked, added.length ≤ 1 ∧ UdpBootstrapKept udp n (entries ++ added) after ∧
      (answer ≠ .Ok () → added = []) := by
  have laws := storage.rows
  obtain ⟨boot, rows⟩ := send_slice_rows storage entriesLaw kept.records ran
  have rooms : UdpRoomsPlain udp after := by
    have holders : ∀ j r, (uRowsKc (udpMemOf udp)).row before.udp.rows j = ok (some r) → r.bootstrap = .Acquiring →
        ∃ r', (uRowsKc (udpMemOf udp)).row after.udp.rows j = ok (some r') ∧ r'.bootstrap = .Acquiring := by
      intro j r read held
      rcases rows with ⟨_, same_⟩ | ⟨_, slot, row, tx, _, _, _, _, _, _, wrote, _⟩
      · exact ⟨r, (same_.rows j).trans read, held⟩
      · by_cases here : j = slot
        · subst here
          obtain rfl := Option.some.inj (Library.ok_inj (wrote.read.symm.trans read))
          exact ⟨_, wrote.wrote, held⟩
        · exact ⟨r, (wrote.other j here).trans read, held⟩
    cases udpSockets_send_slice_gives_up storage entriesLaw ran with
    | invalidHandle _ same_ => rw [same_]; exact kept.rooms
    | named _ wrote _ =>
      exact kept.rooms.carried (wrote.pending_kept fun h => (h rfl).elim) fun j r _ _ read held _ _ _ _ =>
        holders j r read held
  rcases rows with ⟨no, same_⟩ | ⟨rfl, slot, row, tx, es, met, met', m, pay, pay', wrote, view, view', outbound⟩
  · obtain ⟨records, plain⟩ := bootstrapUdp_reads_same laws kept.records kept.plain same_.count same_.rows boot
    exact ⟨[], by simp, by rw [List.append_nil]; exact ⟨records, plain, rooms⟩, fun _ => rfl⟩
  · have plain := kept.plain.push wrote.read wrote.wrote wrote.other boot view view' outbound
    obtain ⟨_, _, es₁, _, _, _, _, _, ⟨_, records⟩ | ⟨_, occ, _, _, _, _, _, _, _, _, _, _, records⟩⟩ :=
      bootstrapUdp_send_slice storage entriesLaw kept.records ran
    · exact ⟨[], by simp, by rw [List.append_nil]; exact ⟨records, plain, rooms⟩, fun _ => rfl⟩
    · exact ⟨_, by simp, ⟨records, plain, rooms⟩, fun no => (no rfl).elim⟩

end StackGlue.Poll
