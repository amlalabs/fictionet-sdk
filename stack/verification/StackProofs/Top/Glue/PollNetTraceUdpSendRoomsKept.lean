import StackProofs.Top.Glue.PollNetTraceUdpSendMade
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapSend
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeFrame

/-! # What keeps the standing reservations

A reservation names its socket's row and reads only whether that row is bound. So:
- a native call on the UDP layer alone, with the entries as they are, keeps them when every
  bound row stays there with its port (`UdpPortsKept`, `UdpRoomsMade.layer`). Every layer
  call a poll makes does: `UdpRowsAged.portsKept` over the lemmas `udp…_aged`;
- a call on the whole table keeps them when it is `UdpTableAged`, as each step of a poll
  is (`UdpRoomsMade.aged`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- Every bound row of `before` is in `after`, with its port. -/
def UdpPortsKept {UM U P Rows Addr : Type} (mem : memory.Memory UM U P Rows Addr) (before after : Rows) : Prop :=
  ∀ i row, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i = ok (some row) → row.port ≠ 0#u16 →
    ∃ next, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok (some next) ∧ next.port = row.port

theorem UdpPortsKept.refl {UM U P Rows Addr : Type} (mem : memory.Memory UM U P Rows Addr) (rows : Rows) :
    UdpPortsKept mem rows rows := fun _ row read _ => ⟨row, read, rfl⟩

theorem UdpPortsKept.trans {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {a b c : Rows}
    (first : UdpPortsKept mem a b) (second : UdpPortsKept mem b c) : UdpPortsKept mem a c := by
  intro i row read bound
  obtain ⟨mid, there, port⟩ := first i row read bound
  obtain ⟨last, now, port'⟩ := second i mid there (by rw [port]; exact bound)
  exact ⟨last, now, port'.trans port⟩

theorem UdpRowsAged.portsKept {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {before after : Rows}
    (aged : UdpRowsAged mem before after) : UdpPortsKept mem before after := by
  intro i row read _
  obtain ⟨next, now, one⟩ := aged.some_ i row read
  exact ⟨next, now, one.port⟩

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

theorem UdpRoomMade.same_port {row next : Socket U P} {pending : sockets.udp.Pending} (made : UdpRoomMade row pending)
    (port : next.port = row.port) : UdpRoomMade next pending :=
  ⟨by rw [port]; exact made.srcPort, made.dstPort, made.family, made.remote, made.check⟩

theorem UdpRoomsMade.steady {before after : UdpSocks} (rooms : UdpRoomsMade udp before) (entriesLaw : EntriesLaw udp)
    (steady : UdpTableSteady udp before after) : UdpRoomsMade udp after := by
  intro new slot entry' read here stands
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
  obtain ⟨row, at_, made, boots⟩ := rooms old slot e readOld was (by rw [← pending]; exact stands)
  obtain ⟨next, now, aged⟩ := steady.some_ slot row at_
  exact ⟨next, now, by rw [pending]; exact made.same_port (aged.bound made.srcPort).1,
    by rw [pending]; exact boots⟩

/-- One entry and its row were written: what its reservation says is asked of it alone. -/
theorem UdpRoomsMade.slot {before after : UdpSocks} (rooms : UdpRoomsMade udp before) {at_ : Usize}
    {entry next : sockets.UdpEntry} (wrote : UdpSlotWritten udp at_ entry next before after)
    (own : next.pending.len ≠ core.num.Usize.MAX →
      ∃ row, (memOf udp).fictionet_corelayerRowsSelf_RowsSocketInst.row after.udp.rows at_ = ok (some row) ∧ UdpRoomMade row next.pending ∧
        (next.pending.source = .Unspecified → (memOf udp).BOOTSTRAP = ok .Acquiring)) :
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

/-- What `send_room` reserves says it, on a row whose own checks are plain. -/
theorem udpSplitEnds_made {table : UdpSocks} {row : Socket U P} {to_ : sockets.udp.UdpTo} {len place : Usize}
    {loc rem : addresses.Address} {check : SourceCheck} (plain : UdpRowPlain row)
    (found : udpSplitEnds udp table row to_ len = ok (.Ok (loc, rem, check))) :
    UdpRoomMade row ⟨loc, rem, to_.remote.port, check, place, len⟩ := by
  obtain ⟨srcPort, dstPort, rfl, family, _, source⟩ := udpSplitEnds_source found
  have kept : ∀ a, udpKeptCheck row a = .Unchecked ∨ udpKeptCheck row a = .Held := by
    intro a; cases a <;> [exact plain.1; exact plain.2]
  refine ⟨srcPort, dstPort, family, ?_, ?_⟩
  · unfold udpSplitEnds sockets.udp_calls.ends_of at found
    split at found
    · cases Library.ok_inj found
    cases remote : to_.remote.address <;> simp only [remote, lift, Std.bind_ok, uncurry_apply_pair] at found <;> split at found
    · cases Library.ok_inj found
    · rename_i nonzero; simpa [udpNonzero] using nonzero
    · cases Library.ok_inj found
    · rename_i nonzero
      have nz : core.num.U128.from_be_bytes _ ≠ 0#u128 := (by simpa using nonzero : _ ∧ _).1
      simpa [udpNonzero] using nz
  · have two : check = .Unchecked ∨ (∃ a, check = udpKeptCheck row a) → check = .Unchecked ∨ check = .Held ∨
        check = .Unspecified ∧ UdpUnspecified4 loc := by
      rintro (h | ⟨a, is_⟩)
      · exact .inl h
      rcases kept a with h | h
      · exact .inl (is_.trans h)
      · exact .inr (.inl (is_.trans h))
    cases source with
    | bound _ _ checked | wildcard _ _ _ checked => exact two (.inr ⟨_, checked⟩)
    | inCall asked checked =>
      -- The row's check when the address is the row's, and no check otherwise.
      have last : ∀ {bound : Bool} {r : Result SourceCheck}, (bound = true → r = ok (udpKeptCheck row loc)) →
          (bound = false → r = ok .Unchecked) → r = ok check → check = .Unchecked ∨ ∃ a, check = udpKeptCheck row a := by
        intro bound r yes no ran
        cases bound with
        | false => exact .inl (Library.ok_inj (ran.symm.trans (no rfl)))
        | true => exact .inr ⟨_, Library.ok_inj (ran.symm.trans (yes rfl))⟩
      unfold Socket.source_of at checked
      obtain ⟨b, _, checked⟩ := Library.bind_ok_inv checked
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at checked
        obtain ⟨bound, _, checked⟩ := Library.bind_ok_inv checked
        exact two (last (bound := bound) (fun h => by rw [h]; cases loc <;> rfl) (fun h => by rw [h]; rfl) checked)
      | true =>
        simp only [↓reduceIte] at checked
        obtain ⟨b1, named, checked⟩ := Library.bind_ok_inv checked
        cases b1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at checked
          obtain ⟨bound, _, checked⟩ := Library.bind_ok_inv checked
          exact two (last (bound := bound) (fun h => by rw [h]; cases loc <;> rfl) (fun h => by rw [h]; rfl) checked)
        | true =>
          have unspecified_ : check = .Unspecified := by
            simp only [↓reduceIte] at checked
            exact (Library.ok_inj checked).symm
          clear checked
          cases loc with
          | V6 a => cases Library.ok_inj named
          | V4 a =>
            simp only [lift, Std.bind_ok] at named
            split at named
            · rename_i zero; exact .inr (.inr ⟨unspecified_, a, rfl, zero⟩)
            · cases Library.ok_inj named

/-- `send_room`, whatever it answers. -/
theorem UdpSendRoomCall.rooms_made {before after : UdpSocks} {handle : sockets.UdpHandle} {len : Usize}
    {to_ : sockets.udp.UdpTo} {written : Slice U8} {answer : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS} (call : UdpSendRoomCall udp before st handle len to_ written answer after) (entriesLaw : EntriesLaw udp)
    (plain : UdpRowsPlain udp before) (rooms : UdpRoomsMade udp before) : UdpRoomsMade udp after := by
  cases call with
  | invalidHandle | noRow => exact rooms
  | ends _ _ _ kept | unheld _ _ _ _ _ kept | full _ _ _ _ kept =>
    exact rooms.steady entriesLaw
      (.of_rows (by rw [kept.frame]) (by rw [kept.frame]) (by rw [kept.frame])
        ⟨kept.rows.count, fun i row h => ⟨row, (kept.rows.rows i).trans h, .refl _⟩,
          fun i h => (kept.rows.rows i).trans h⟩ (by rw [kept.frame]; exact ⟨rfl, rfl⟩))
  | room selected found _ _ _ _ rows entries =>
    have found := udpSendEnds_taken found
    exact rooms.slot ⟨entries, rows.other⟩ fun _ =>
      ⟨_, rows.wrote, (udpSplitEnds_made (plain _ _ rows.read).1 found).same_port rfl,
        fun is_ => (plain _ _ rows.read).2 ((udpSplitEnds_unspecified (plain _ _ rows.read).1 found).1.mp is_).1⟩

/-- A call on the layer alone: the form for parts B1 and B2, and for `pull` in G. -/
theorem UdpRoomsMade.layer {table : UdpSocks} {u : Udp UM U P Rows Addr} (rooms : UdpRoomsMade udp table)
    (ports : UdpPortsKept (memOf udp) table.udp.rows u.rows) : UdpRoomsMade udp { table with udp := u } := by
  intro es slot entry read here stands
  obtain ⟨row, at_, made, boots⟩ := rooms es slot entry read here stands
  obtain ⟨next, now, port⟩ := ports slot row at_ made.srcPort
  exact ⟨next, now, made.same_port port, boots⟩

/-- A call on the whole table: the form for each step of a poll. -/
theorem UdpRoomsMade.aged {before after : UdpSocks} (rooms : UdpRoomsMade udp before) (entriesLaw : EntriesLaw udp)
    (aged : UdpTableAged udp before after) : UdpRoomsMade udp after := rooms.steady entriesLaw aged.steady

#print axioms UdpSendRoomCall.rooms_made
#print axioms UdpRoomsMade.layer
#print axioms UdpRoomsMade.aged

end StackGlue.Poll
