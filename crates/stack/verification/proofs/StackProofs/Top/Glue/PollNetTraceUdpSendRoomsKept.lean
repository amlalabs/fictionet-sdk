import StackProofs.Top.Glue.PollNetTraceUdpSendMade
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapFrame
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeTable
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeAdd

/-! # What keeps the standing reservations

A place reads of its row the port and the address. Each step of a poll, which is `UdpTableAged`, keeps all of them. A call that writes one entry is asked of that entry alone. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "entriesOf" udp => sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- A call on the whole table: the form for each step of a poll. -/
theorem UdpRoomsMade.aged {before after : UdpSocks} (rooms : UdpRoomsMade udp before) (entriesLaw : EntriesLaw udp)
    (aged : UdpTableAged udp before after) : UdpRoomsMade udp after := by
  have entries : ∀ new (slot : Usize) entry', (entriesOf udp).as_ref after.entries = ok new →
      new.val[slot.val]? = some entry' → ∃ old was, (entriesOf udp).as_ref before.entries = ok old ∧
        old.val[slot.val]? = some was ∧ UdpEntryAged was entry' := by
    intro new slot entry' read here
    obtain ⟨old, _, readOld, _, _⟩ := entriesLaw before.entries
    obtain ⟨new', readNew, size, each⟩ := aged.entries old readOld
    obtain rfl := Library.ok_inj (read.symm.trans readNew)
    have inside : slot.val < old.val.length := (List.getElem?_eq_some_iff.1 here).1.trans_eq size
    obtain ⟨e', there, one⟩ := each _ _ (List.getElem?_eq_getElem inside)
    obtain rfl := Option.some.inj (here.symm.trans there)
    exact ⟨old, _, readOld, List.getElem?_eq_getElem inside, one⟩
  refine rooms.carried (fun new slot entry' read here => ?_) fun new slot entry' read here _ => ?_
  · obtain ⟨old, was, readOld, there, one⟩ := entries new slot entry' read here
    exact .inr ⟨old, was, readOld, there, by rcases one with rfl | ⟨_, _, rfl⟩ <;> rfl⟩
  · obtain ⟨old, was, readOld, there, one⟩ := entries new slot entry' read here
    refine ⟨old, was, readOld, there, by rcases one with rfl | ⟨_, _, rfl⟩ <;> rfl, fun row at_ _ => ?_⟩
    obtain ⟨next, now, one⟩ := aged.rows.some_ slot row at_
    exact ⟨next, now, one.port, one.address⟩

/-- A steady call that writes no entry: no law of the entries is needed. -/
theorem UdpRoomsMade.steady_same {before after : UdpSocks} (rooms : UdpRoomsMade udp before)
    (steady : UdpTableSteady udp before after) (entries : after.entries = before.entries) : UdpRoomsMade udp after := by
  refine rooms.carried (fun new slot entry read here => .inr ⟨new, entry, entries ▸ read, here, rfl⟩)
    fun new slot entry read here _ => ⟨new, entry, entries ▸ read, here, rfl, fun row at_ bound => ?_⟩
  obtain ⟨next, now, aged⟩ := steady.some_ slot row at_
  exact ⟨next, now, (aged.bound bound).1, (aged.bound bound).2.1⟩

/-- One entry and its row were written: what its reservation says is asked of it alone. -/
theorem UdpRoomsMade.slot {before after : UdpSocks} (rooms : UdpRoomsMade udp before) {at_ : Usize}
    {entry next : sockets.UdpEntry} (wrote : UdpSlotWritten udp at_ entry next before after)
    (options : next.ip_options = entry.ip_options)
    (own : next.pending.len ≠ core.num.Usize.MAX →
      ∃ row, (memOf udp).fictionet_corelayerRowsSelf_RowsSocketInst.row after.udp.rows at_ = ok (some row) ∧ UdpRoomMade row next.pending) :
    UdpRoomsMade udp after := by
  obtain ⟨old, new', readOld, readNew, was, isNew⟩ := wrote.entries
  refine ⟨fun new slot entry' read here => ?_, fun new slot entry' read here stands => ?_⟩ <;>
    obtain rfl := Library.ok_inj (read.symm.trans readNew)
  · rw [isNew, List.getElem?_set] at here
    split at here
    · split at here
      · obtain rfl := Option.some.inj here
        exact options ▸ rooms.words old at_ entry readOld was
      · cases here
    · exact rooms.words old slot entry' readOld here
  rw [isNew] at here
  by_cases same_ : slot = at_
  · subst same_
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 was).1] at here
    obtain rfl := Option.some.inj here
    exact own stands
  · have other : at_.val ≠ slot.val := fun h => same_ (UScalar.eq_of_val_eq h.symm)
    rw [List.getElem?_set_ne other] at here
    obtain ⟨row, at', made⟩ := rooms.stand old slot entry' readOld here stands
    exact ⟨row, (wrote.rows slot same_).trans at', made⟩

/-- `add`, full or not. -/
theorem UdpRoomsMade.added {before after : UdpSocks} (rooms : UdpRoomsMade udp before)
    (entriesLaw : EntriesLaw udp) (added : UdpTableAdded udp before after) : UdpRoomsMade udp after := by
  obtain ⟨old, _, readOld, _, _⟩ := entriesLaw before.entries
  obtain ⟨new', readNew, each⟩ := added.entries old readOld
  refine rooms.carried (fun new slot entry read here => ?_) fun new slot entry read here stands => ?_ <;>
    cases Library.ok_inj (read.symm.trans readNew) <;> have each := each slot.val <;> rw [here] at each
  · generalize there : old.val[slot.val]? = was at each
    cases each with
    | same => exact .inr ⟨old, entry, readOld, there, rfl⟩
    | written _ _ words => exact words.imp_right fun same_ => ⟨old, _, readOld, there, same_⟩
    | new _ words => exact .inl words
  obtain ⟨e, was, pending⟩ : ∃ e, old.val[slot.val]? = some e ∧ entry.pending = e.pending := by
    generalize old.val[slot.val]? = was at each
    cases each with
    | same => exact ⟨entry, rfl, rfl⟩
    | written _ room _ => exact ⟨_, rfl, (room.resolve_left stands).2⟩
    | new none_ _ => exact absurd none_ stands
  refine ⟨old, e, readOld, was, pending, fun row at_ bound => ?_⟩
  obtain ⟨_, now, one⟩ := added.some_ slot row at_
  obtain ⟨_, rfl⟩ := one.waiting bound
  exact ⟨_, now, rfl, rfl⟩

/-- The place `send_room` takes says it. -/
theorem udpSplitEnds_made {table : UdpSocks} {im : IpMemory} {st : stackOn! lm im}
    {row : Socket U P} {to_ : sockets.udp.UdpTo} {len place : Usize} {options : fictionet_interface_datagrams.Leading}
    (fit : UdpOptionsFit to_.remote.address options len.val)
    {loc : addresses.Address} {check : SourceCheck}
    (found : udpSplitEnds udp table st row to_ len = ok (.Ok (loc, check))) :
    UdpRoomMade row ⟨to_, place, len, options⟩ := by
  obtain ⟨srcPort, dstPort, family, _, given, sourced, source⟩ := udpSplitEnds_source found
  refine ⟨srcPort, dstPort, fun a named => ?_, ?_, fit⟩
  · rcases named with names | ⟨unnamed, own⟩
    · rcases sourced.named_family names with same_ | ⟨_, same_⟩
      · exact same_
      · cases source with
        | inCall asked =>
          obtain rfl := Option.some.inj (same_.symm.trans asked)
          exact family
        | bound asked | wildcard asked => cases same_.symm.trans asked
    · have asked : given.local = none := sourced.bound_unnamed unnamed (by simp [own])
      cases source with
      | inCall named => cases asked.symm.trans named
      | bound _ at_ =>
        obtain rfl := Option.some.inj (own.symm.trans at_)
        exact family
      | wildcard _ at_ => cases own.symm.trans at_
  · have given := udpSplitEnds_remote found
    change udpNonzero to_.remote.address
    cases remote : to_.remote.address <;> rw [remote] at given <;> exact fun zero => given (by simp [zero])

/-- `send_room`, whatever it answers. -/
theorem UdpSendRoomCall.rooms_made {before after : UdpSocks} {handle : sockets.UdpHandle} {len : Usize}
    {to_ : sockets.udp.UdpTo} {written : Slice U8} {answer : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    {im : IpMemory} {st : stackOn! lm im} (call : UdpSendRoomCall udp before st handle len to_ written answer after)
    (rooms : UdpRoomsMade udp before) : UdpRoomsMade udp after := by
  cases call with
  | invalidHandle => exact rooms
  | refused _ _ kept | full _ _ _ _ kept =>
    exact rooms.steady_same
      (.of_rows (by rw [kept.frame]) (by rw [kept.frame]) (by rw [kept.frame])
        kept.rows.aged (by rw [kept.frame])) (by rw [kept.frame])
  | room selected found _ _ _ _ _ _ rows entries _ _ go =>
    exact rooms.slot ⟨entries, rows.other⟩ rfl fun _ =>
      ⟨_, rows.wrote, (udpSplitEnds_made (rooms.fit selected go found) (udpSendEnds_taken found)).kept ⟨rfl, rfl⟩⟩

/-- `send_written` gives up the place of its own entry, whatever it answers, and the others
stay. -/
theorem UdpSendWrittenCall.rooms_made {before after : UdpSocks} {handle : sockets.UdpHandle}
    {im : IpMemory} {st : stackOn! lm im} {answer : core.result.Result Unit sockets.udp.UdpSendError}
    (call : UdpSendWrittenCall udp before st handle answer after) (rooms : UdpRoomsMade udp before) :
    UdpRoomsMade udp after := by
  have none_ : ∀ entry, (udpEntryReserved entry sockets.udp.Pending.NONE).pending.len = core.num.Usize.MAX := by
    intro entry; simp only [udpEntryReserved, sockets.udp.Pending.NONE]
  cases call with
  | invalidHandle => exact rooms
  | noRoom _ _ entries frame | noRow _ _ _ entries frame =>
    exact rooms.slot ⟨entries, fun _ _ => by rw [frame]⟩ rfl fun stands => absurd (none_ _) stands
  | moved _ _ _ _ _ rows entries | refused _ _ _ _ _ rows entries =>
    exact rooms.slot ⟨entries, fun j _ => rows.rows j⟩ rfl fun stands => absurd (none_ _) stands
  | queued _ _ _ _ _ rows entries =>
    exact rooms.slot ⟨entries, rows.other⟩ rfl fun stands => absurd (none_ _) stands

/-- `send_slice` gives up the place of its own entry, whatever it answers, and the others
stay. -/
theorem udpSockets_send_slice_rooms {im : IpMemory} (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result Unit sockets.udp.UdpSendError} (rooms : UdpRoomsMade udp before)
    {i : ifaceOn! lm im}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp lm.mem im.mem before i handle data to_ = ok (answer, after)) :
    UdpRoomsMade udp after := by
  cases udpSockets_send_slice_gives_up storage entriesLaw ran with
  | invalidHandle _ same_ => rw [same_]; exact rooms
  | named _ none_ entries rows => exact rooms.slot ⟨entries, rows⟩ rfl fun stands => absurd none_ stands

#print axioms UdpSendRoomCall.rooms_made
#print axioms UdpRoomsMade.aged

end StackGlue.Poll
