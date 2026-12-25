import StackProofs.Top.Glue.PollNetTraceUdpSendMade
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapSend
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeTable
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeAdd

/-! # What keeps the standing reservations

A place reads of its row the port, the address and, when it is marked, the permission. A
call that is `UdpTableSteady` keeps all of them, and so does each step of a poll, which is
`UdpTableAged`. A call that writes one entry is asked of that entry alone. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

theorem UdpRoomsMade.steady {before after : UdpSocks} (rooms : UdpRoomsMade udp before) (entriesLaw : EntriesLaw udp)
    (steady : UdpTableSteady udp before after) : UdpRoomsMade udp after := by
  refine rooms.carried fun new slot entry' read here stands => ?_
  obtain ⟨old, _, readOld, _, _⟩ := entriesLaw before.entries
  obtain ⟨new', readNew, size, each⟩ := steady.entries old readOld
  obtain rfl := Library.ok_inj (read.symm.trans readNew)
  have inside : slot.val < old.val.length := by
    have := (List.getElem?_eq_some_iff.1 here).1
    have size' : new.val.length = old.val.length := size
    omega
  obtain ⟨e, was⟩ : ∃ e, old.val[slot.val]? = some e := ⟨_, List.getElem?_eq_getElem inside⟩
  obtain ⟨e', there, same_⟩ := each _ e was
  obtain rfl := Option.some.inj (here.symm.trans there)
  have pending : entry'.pending = e.pending := by rcases same_ with rfl | h <;> [rfl; exact h.2.2.2.2]
  refine ⟨old, e, readOld, was, pending, fun row at_ bound => ?_⟩
  obtain ⟨next, now, aged⟩ := steady.some_ slot row at_
  exact ⟨next, now, (aged.bound bound).1, (aged.bound bound).2.1, fun marked held =>
    steady.permit old slot e row next readOld was (by rw [← pending]; exact stands) marked at_ bound held now⟩

/-- A steady call that writes no entry: no law of the entries is needed. -/
theorem UdpRoomsMade.steady_same {before after : UdpSocks} (rooms : UdpRoomsMade udp before)
    (steady : UdpTableSteady udp before after) (entries : after.entries = before.entries) : UdpRoomsMade udp after := by
  refine rooms.carried fun new slot entry read here stands => ?_
  have was : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok new := by
    rw [← entries]; exact read
  refine ⟨new, entry, was, here, rfl, fun row at_ bound => ?_⟩
  obtain ⟨next, now, aged⟩ := steady.some_ slot row at_
  exact ⟨next, now, (aged.bound bound).1, (aged.bound bound).2.1, fun marked held =>
    steady.permit new slot entry row next was here stands marked at_ bound held now⟩

/-- One entry and its row were written: what its reservation says is asked of it alone. -/
theorem UdpRoomsMade.slot {before after : UdpSocks} (rooms : UdpRoomsMade udp before) {at_ : Usize}
    {entry next : sockets.UdpEntry} (wrote : UdpSlotWritten udp at_ entry next before after)
    (own : next.pending.len ≠ core.num.Usize.MAX →
      ∃ row, (memOf udp).fictionet_corelayerRowsSelf_RowsSocketInst.row after.udp.rows at_ = ok (some row) ∧ UdpRoomMade row next.pending) :
    UdpRoomsMade udp after := by
  intro new slot entry' read here stands
  obtain ⟨old, new', readOld, readNew, was, isNew⟩ := wrote.entries
  obtain rfl := Library.ok_inj (read.symm.trans readNew)
  rw [isNew] at here
  by_cases same_ : slot = at_
  · subst same_
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 was).1] at here
    obtain rfl := Option.some.inj here
    exact own stands
  · have other : at_.val ≠ slot.val := fun h => same_ (UScalar.eq_of_val_eq h.symm)
    rw [List.getElem?_set_ne other] at here
    obtain ⟨row, at', made⟩ := rooms old slot entry' readOld here stands
    exact ⟨row, (wrote.rows slot same_).trans at', made⟩

/-- `add`, full or not. -/
theorem UdpRoomsMade.added {before after : UdpSocks} (rooms : UdpRoomsMade udp before) (entriesLaw : EntriesLaw udp)
    (added : UdpTableAdded udp before after) : UdpRoomsMade udp after := by
  refine rooms.carried fun new slot entry' read here stands => ?_
  obtain ⟨old, _, readOld, _, _⟩ := entriesLaw before.entries
  obtain ⟨new', readNew, size, each⟩ := added.entries old readOld
  obtain rfl := Library.ok_inj (read.symm.trans readNew)
  have inside : slot.val < old.val.length := by
    have := (List.getElem?_eq_some_iff.1 here).1
    have size' : new.val.length = old.val.length := size
    omega
  obtain ⟨e, was⟩ : ∃ e, old.val[slot.val]? = some e := ⟨_, List.getElem?_eq_getElem inside⟩
  obtain ⟨e', there, same_⟩ := each _ e was
  obtain rfl := Option.some.inj (here.symm.trans there)
  have pending : entry'.pending = e.pending := by
    rcases same_ with rfl | ⟨_, none_ | ⟨_, same_⟩⟩
    · rfl
    · exact absurd none_ stands
    · exact same_
  refine ⟨old, e, readOld, was, pending, fun row at_ _ => ?_⟩
  obtain ⟨deferred, now⟩ := added.some_ slot row at_
  exact ⟨_, now, rfl, rfl, fun _ held => held⟩

/-- The place `send_room` takes says it, on a row whose own checks are plain. -/
theorem udpSplitEnds_made {table : UdpSocks} {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS} {row : Socket U P} {to_ : sockets.udp.UdpTo} {len place : Usize}
    {loc rem : addresses.Address} {check : SourceCheck} (plain : UdpRowPlain row)
    (found : udpSplitEnds udp table st row to_ len = ok (.Ok (loc, rem, check))) :
    UdpRoomMade row ⟨to_, place, len, udpFromZero check⟩ := by
  obtain ⟨srcPort, dstPort, rfl, family, _, given, sourced, source⟩ := udpSplitEnds_source found
  obtain ⟨zero, _, _⟩ := udpSplitEnds_unspecified plain found
  refine ⟨srcPort, dstPort, fun a named => ?_, ?_, fun marked => ?_⟩
  · have is_ : a = loc := by
      have named_ : to_.local ≠ none ∨ row.address ≠ none := by
        rcases named with h | ⟨_, h⟩ <;> [exact .inl fun none_ => nomatch h.symm.trans none_; exact .inr fun none_ => nomatch h.symm.trans none_]
      obtain rfl := sourced.kept named_
      cases source with
      | inCall asked =>
        rcases named with h | ⟨h, _⟩ <;> rw [asked] at h <;> [exact (Option.some.inj h).symm; cases h]
      | bound asked own =>
        rcases named with h | ⟨_, h⟩ <;> [(rw [asked] at h; cases h); exact Option.some.inj (h.symm.trans own)]
      | wildcard asked own =>
        rcases named with h | ⟨_, h⟩ <;> [(rw [asked] at h; cases h); (rw [own] at h; cases h)]
    rw [is_]; exact family
  · obtain ⟨given, sourced, found⟩ := udpEndsFrom_inv found
    change udpNonzero to_.remote.address
    rw [← sourced.remote]
    unfold sockets.udp_calls.ends_of at found
    split at found
    · cases Library.ok_inj found
    cases remote : given.remote.address <;> simp only [remote, lift, Std.bind_ok, uncurry_apply_pair] at found <;> split at found
    · cases Library.ok_inj found
    · rename_i nonzero; simpa [udpNonzero] using nonzero
    · cases Library.ok_inj found
    · rename_i nonzero
      have nz : core.num.U128.from_be_bytes _ ≠ 0#u128 := (by simpa using nonzero : _ ∧ _).1
      simpa [udpNonzero] using nz
  · have is_ : check = .Unspecified := by
      cases check <;> first | rfl | cases marked
    obtain ⟨held, asked⟩ := zero.mp is_
    exact ⟨held, _, asked, _, rfl, by
      apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide⟩

/-- `send_room`, whatever it answers. -/
theorem UdpSendRoomCall.rooms_made {before after : UdpSocks} {handle : sockets.UdpHandle} {len : Usize}
    {to_ : sockets.udp.UdpTo} {written : Slice U8} {answer : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS} (call : UdpSendRoomCall udp before st handle len to_ written answer after) (entriesLaw : EntriesLaw udp)
    (plain : ∀ i row, (rowsOf udp).row before.udp.rows i = ok (some row) → UdpRowPlain row)
    (rooms : UdpRoomsMade udp before) : UdpRoomsMade udp after := by
  cases call with
  | invalidHandle | noRow => exact rooms
  | ends _ _ _ kept | unheld _ _ _ _ _ kept | full _ _ _ _ kept =>
    exact rooms.steady entriesLaw
      (.of_rows (by rw [kept.frame]) (by rw [kept.frame]) (by rw [kept.frame])
        ⟨kept.rows.count, fun i row h => ⟨row, (kept.rows.rows i).trans h, .refl _⟩,
          fun i h => (kept.rows.rows i).trans h, fun i row h held => ⟨row, (kept.rows.rows i).trans h, held⟩⟩
          (by rw [kept.frame]; exact ⟨rfl, rfl⟩))
  | room selected found _ _ _ _ rows entries =>
    have found := udpSendEnds_taken found
    exact rooms.slot ⟨entries, rows.other⟩ fun _ =>
      ⟨_, rows.wrote, (udpSplitEnds_made (plain _ _ rows.read) found).kept ⟨rfl, rfl, fun _ held => held⟩⟩

/-- `send_written` gives up the place of its own entry, whatever it answers, and the others
stay. -/
theorem UdpSendWrittenCall.rooms_made {before after : UdpSocks} {handle : sockets.UdpHandle}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS} {answer : core.result.Result Unit sockets.udp.UdpSendError}
    (call : UdpSendWrittenCall udp before st handle answer after) (rooms : UdpRoomsMade udp before) :
    UdpRoomsMade udp after := by
  have none_ : ∀ entry, (udpEntryReserved entry sockets.udp.Pending.NONE).pending.len = core.num.Usize.MAX := by
    intro entry; simp only [udpEntryReserved, sockets.udp.Pending.NONE]
  cases call with
  | invalidHandle => exact rooms
  | noRoom _ _ entries frame | noRow _ _ _ entries frame =>
    exact rooms.slot ⟨entries, fun _ _ => by rw [frame]⟩ fun stands => absurd (none_ _) stands
  | moved _ _ _ _ _ rows entries | refused _ _ _ _ _ rows entries =>
    exact rooms.slot ⟨entries, fun j _ => rows.rows j⟩ fun stands => absurd (none_ _) stands
  | queued _ _ _ _ _ rows entries =>
    exact rooms.slot ⟨entries, rows.other⟩ fun stands => absurd (none_ _) stands

/-- `send_slice` gives up the place of its own entry, whatever it answers, and the others
stay. -/
theorem udpSockets_send_slice_rooms (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result Unit sockets.udp.UdpSendError} (rooms : UdpRoomsMade udp before)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp before st handle data to_ = ok (answer, after)) :
    UdpRoomsMade udp after := by
  cases udpSockets_send_slice_gives_up storage entriesLaw ran with
  | invalidHandle _ same_ => rw [same_]; exact rooms
  | named _ entries rows => exact rooms.slot ⟨entries, rows⟩ fun stands => absurd rfl stands

/-- A call on the whole table: the form for each step of a poll. -/
theorem UdpRoomsMade.aged {before after : UdpSocks} (rooms : UdpRoomsMade udp before) (entriesLaw : EntriesLaw udp)
    (aged : UdpTableAged udp before after) : UdpRoomsMade udp after := rooms.steady entriesLaw aged.steady

#print axioms UdpSendRoomCall.rooms_made
#print axioms UdpRoomsMade.aged

end StackGlue.Poll
