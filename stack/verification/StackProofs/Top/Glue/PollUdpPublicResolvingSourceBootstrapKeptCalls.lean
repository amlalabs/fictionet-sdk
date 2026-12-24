import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Top.Glue.PollPublicUdpSplitSendRoom
import StackProofs.Top.Glue.PollPublicUdpLifecycleStorage
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapSend
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapKeptRooms
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapPlain
import StackProofs.Top.Glue.PollPublicUdpSplitSendSlice
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_send_slice
import StackProofs.Top.Glue.PollNetTraceUdpRooms
import StackProofs.Top.Glue.PollNetTraceUdpSendRoomsKept
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeEffect

/-! # The public calls that send, and the permission itself

`UdpBootstrapKept` is all a later call needs: the records, the plain facts of the send
queues, and what the standing places say. Each call here gives it back, whatever it answers. A send adds at most one record, last on its row. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerRfc UdpQueue Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {n : Usize} {entries : List BootstrapUdpTracked}
variable {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} {handle : sockets.UdpHandle}

private theorem outbound_revoked (port : U16) (m : Meta) :
    (∃ port check tos hop df, m.entry = .Outbound port check tos hop df) →
      ∃ p check tos hop df, (revokeMeta port m).entry = .Outbound p check tos hop df := by
  rintro ⟨p, check, tos, hop, df, e⟩
  unfold revokeMeta
  split
  · split <;> exact ⟨_, _, _, _, _, by first | rfl | exact e⟩
  · exact ⟨_, _, _, _, _, e⟩

theorem bootstrapUdp_permit_kept (storage : UdpStorageLaws (udpMemOf udp))
    {before after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {answer : core.result.Result Unit sockets.udp.BootstrapError} (kept : UdpBootstrapKept udp n entries before.udp)
    (call : UdpPermitCall udp before handle answer after) :
    ∃ entries', UdpBootstrapKept udp n entries' after.udp ∧
      (entries' = entries ∨ ∃ port, entries' = entries.map (·.permittedOn port)) := by
  have laws := storage.rows
  have rooms := kept.rooms.steady_same (udpPermit_aged storage call).steady call.entries
  cases call with
  | invalidHandle | refused => exact ⟨entries, kept, .inl rfl⟩
  | again _ _ _ same_ _ frame =>
    obtain ⟨records, plain⟩ := bootstrapUdp_reads_same laws kept.records kept.plain same_.count same_.rows (by rw [frame])
    exact ⟨entries, ⟨records, plain, rooms⟩, .inl rfl⟩
  | @fresh _ slot m row revoked tx named may off count revoke rows gen frame =>
    obtain ⟨rechecked, _⟩ := udpRowsRechecked_of_fresh storage count revoke rows
    have plain := kept.plain.recheck laws kept.records.views rechecked (by rw [frame])
      (fun m => by rw [revokeMeta_rest]) (outbound_revoked row.port)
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
  have rooms := call.rooms_made kept.rooms
  have plain : after.udp.udp.bootstrap = before.udp.udp.bootstrap → UdpTxPlain (udpMemOf udp) after.udp.udp := fun boot =>
    kept.plain.recheck laws kept.records.views rechecked boot (fun _ => rfl) fun _ h => h
  cases call with
  | invalidHandle => exact kept
  | noRow _ _ _ frame | ended _ _ _ frame => exact ⟨records, plain (by rw [frame]), rooms⟩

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
  have rooms := call.rooms_made entriesLaw kept.records.checks kept.rooms
  have refused : UdpRoomRefused udp before after → UdpBootstrapKept udp n entries after := by
    intro same_
    obtain ⟨records, plain⟩ := bootstrapUdp_reads_same laws kept.records kept.plain same_.rows.count same_.rows.rows
      (by rw [same_.frame])
    exact ⟨records, plain, rooms⟩
  cases call with
  | invalidHandle | noRow => exact kept
  | ends _ _ _ same_ => exact refused same_
  | unheld _ _ _ _ _ same_ => exact refused same_
  | full _ _ _ _ same_ => exact refused same_
  | @room _ slot entry row tx loc check place first old selected found placed _ shown filled rows wrote frame held =>
    have read := rows.read
    obtain ⟨es, met, pay, view⟩ := kept.records.views slot row read
    obtain ⟨pay', view', octets⟩ := filled.keeps ((length first rfl).trans shown.2) view placed
    obtain ⟨records, plain⟩ := bootstrapUdp_refilled kept.records kept.plain rows.count read rows.wrote rows.other
      (by rw [frame]) view view' octets
    exact ⟨records, plain, rooms⟩

/-- `send_written`, whatever it answers. -/
theorem bootstrapUdp_send_written_kept (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (kept : UdpBootstrapKept udp n entries before)
    {answer : core.result.Result Unit sockets.udp.UdpSendError}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_written udp before st handle = ok (answer, after)) :
    ∃ added : List BootstrapUdpTracked, added.length ≤ 1 ∧ UdpBootstrapKept udp n (entries ++ added) after ∧
      (answer ≠ .Ok () → added = []) := by
  have laws := storage.rows
  have rooms := (udpSockets_send_written_call storage entriesLaw ran).rooms_made kept.rooms
  cases udpSockets_send_written_call storage entriesLaw ran with
  | invalidHandle => exact ⟨[], by simp, by rw [List.append_nil]; exact kept, fun _ => rfl⟩
  | noRoom _ _ _ frame | noRow _ _ _ _ frame =>
    have fields : after.udp = before.udp := by rw [frame]
    exact ⟨[], by simp, by rw [List.append_nil]; exact ⟨by rw [fields]; exact kept.records, by rw [fields]; exact kept.plain, rooms⟩,
      fun _ => rfl⟩
  | moved _ _ _ _ _ same_ _ frame | refused _ _ _ _ _ same_ _ frame =>
    obtain ⟨records, plain⟩ := bootstrapUdp_reads_same laws kept.records kept.plain same_.count same_.rows (by rw [frame])
    exact ⟨[], by simp, by rw [List.append_nil]; exact ⟨records, plain, rooms⟩, fun _ => rfl⟩
  | @queued _ slot entry row tx loc check selected reserved placed _ appended rows _ frame =>
    obtain ⟨es, met, pay, view⟩ := kept.records.views slot row rows.read
    obtain ⟨waited, met', pay', view', _, older, _⟩ := appended.view view
    have plain := kept.plain.push rows.read rows.wrote rows.other (by rw [frame]) view view' older ⟨_, _, _, _, _, rfl⟩
    obtain ⟨_, _, _, es₁, _, _, _, _, _, ⟨_, records⟩ | ⟨occ, _, _, _, _, _, _, _, _, _, records⟩⟩ :=
      bootstrapUdp_send_written storage entriesLaw kept.records ran
    · exact ⟨[], by simp, by rw [List.append_nil]; exact ⟨records, plain, rooms⟩, fun _ => rfl⟩
    · exact ⟨_, by simp, ⟨records, plain, rooms⟩, fun no => (no rfl).elim⟩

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
        answer = .Ok () ∧ ∃ slot row tx es waited met met' m, ∃ pay pay' : Slice U8,
          UdpSplitRowWritten udp before.udp.rows after.udp.rows slot row { row with tx := tx } ∧
          UdpTxView (udpMemOf udp) row.tx es met pay ∧ UdpTxView (udpMemOf udp) tx (waited ++ [m]) met' pay' ∧
          waited.map (UdpLayerTop.waitingOf pay'.val) = es.map (UdpLayerTop.waitingOf pay.val) ∧
          ∃ port check tos hop df, m.entry = .Outbound port check tos hop df) := by
  cases udpSockets_send_slice_call storage.rows entriesLaw ran with
  | invalidHandle => exact ⟨rfl, .inl ⟨by simp, rfl, fun _ => rfl⟩⟩
  | refused _ _ _ frame => exact ⟨by rw [frame], .inl ⟨by simp, by rw [frame], fun _ => by rw [frame]⟩⟩
  | full _ _ _ _ _ mutRow _ frame =>
    exact ⟨by rw [frame], .inl ⟨by simp, by rw [frame]; exact udpSplitRowsSame_of_back storage.rows mutRow⟩⟩
  | @queued _ slot entry row tx loc check _ _ _ push wrote _ frame =>
    obtain ⟨es, met, pay, view⟩ := records.views slot row wrote.read
    obtain ⟨taken, tx', outRan, out⟩ := UdpLayerTop.push_joins _ _ _ _ (UdpLayerRfc.Lawful.of_chain storage.metas)
      (UdpLayerRfc.Lawful.of_chain storage.payload) view loc to_.remote.address to_.remote.port
      (.Outbound row.port check 0#u8 entry.hop_limit entry.df_mode) data
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (push.symm.trans outRan))
    obtain ⟨place, waited, met', pay', queued⟩ := out.joined rfl
    exact ⟨by rw [frame], .inr ⟨rfl, slot, row, tx, es, waited, met, met', _, pay, pay', wrote, view, queued.view, queued.older,
      _, _, _, _, _, rfl⟩⟩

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
  have rooms := udpSockets_send_slice_rooms storage entriesLaw kept.rooms ran
  rcases rows with ⟨no, same_⟩ | ⟨rfl, slot, row, tx, es, waited, met, met', m, pay, pay', wrote, view, view', older, outbound⟩
  · obtain ⟨records, plain⟩ := bootstrapUdp_reads_same laws kept.records kept.plain same_.count same_.rows boot
    exact ⟨[], by simp, by rw [List.append_nil]; exact ⟨records, plain, rooms⟩, fun _ => rfl⟩
  · have plain := kept.plain.push wrote.read wrote.wrote wrote.other boot view view' older outbound
    obtain ⟨_, _, es₁, _, _, _, _, _, ⟨_, records⟩ | ⟨_, occ, _, _, _, _, _, _, _, _, _, _, records⟩⟩ :=
      bootstrapUdp_send_slice storage entriesLaw kept.records ran
    · exact ⟨[], by simp, by rw [List.append_nil]; exact ⟨records, plain, rooms⟩, fun _ => rfl⟩
    · exact ⟨_, by simp, ⟨records, plain, rooms⟩, fun no => (no rfl).elim⟩

end StackGlue.Poll
