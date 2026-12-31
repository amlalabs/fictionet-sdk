import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.TcpFreePlaces

/-! # When a place for a TCP socket is made

New memory past the places on record is that of a new socket: a place that a socket left is on record. `add_tcp` takes the first
free row and grows the table only when there is none (`StandsWith.new_place`), so a new place comes only behind places that are all
taken. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {before after : p.State}
  {call : PublicCall p before after} {m next : PublicModel p} {seen : List (PublicObservation p)}
  {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program}
  {r : Records} {step : Step} {h : sockets.TcpHandle} {added : p.Sockets} {buffers : sockets.layout.TcpBuffers}

/-- Where a row takes its memory at an open, the walk stops at the first free row: that has none. -/
theorem StandsWith.first_free (stands : StandsWith o s n before m g r) (gives : p.tcp.AT_OPEN = ok true) {at_ : Usize}
    (looked : sockets.tcp.TcpSockets.free_row p.tcp before.sockets.tcp ⟨0#usize, 0#usize⟩ = ok (some at_)) (i : Usize)
    (first : i.val < at_.val) : sockets.tcp.TcpSockets.free p.tcp before.sockets.tcp i = ok false := by
  have laws := p.storage.tcpLayer
  obtain ⟨rows, es, counted, read, length, -⟩ := stands.table.seated.sized
  have counted := (StackEffect.tcpSockets_rows_eq before.sockets.tcp).trans counted
  obtain ⟨_, again, suits⟩ := StackEffect.tcpSockets_free_row_spec laws counted read ⟨0#usize, 0#usize⟩
  cases Library.ok_inj (looked.symm.trans again)
  obtain ⟨_, again, inside⟩ := suits.inside
  cases Library.ok_inj (counted.symm.trans again)
  generalize number : i.val = k
  induction k using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    obtain ⟨yes, free, whether⟩ := StackEffect.tcpSockets_free_iff (table := before.sockets.tcp) (at_ := i) read
    cases yes with
    | false => exact free
    | true =>
      obtain ⟨_, here, unused, -⟩ := whether.mp rfl
      have none_ := stands.freeBare gives i fun used => by
        obtain ⟨_, again, inUse⟩ := used es read
        cases here.symm.trans again
        exact inUse unused
      obtain ⟨sizes, small⟩ := stands.reached.tcp_place_sizes stands.table.seated read here
      obtain ⟨_, _, _, _, there⟩ := stands.table.seated.row es read i _ here
      rw [show TcpProtoSpec.HostCalls.rowPlaces _ before.sockets.tcp.host.rows i.val = _ from
        TcpTop.row_places_unnumbered stands.reached.tcp.1 there] at sizes small
      simp only [TcpProtoSpec.HostCalls.RowPlaces.HasMemory, not_or] at none_
      have zero {a : Usize} (none_ : ¬ a > 0#usize) : a = 0#usize := UScalar.eq_of_val_eq (Nat.le_zero.mp (Nat.le_of_not_lt none_))
      rw [zero none_.1, zero none_.2.1] at sizes small
      have := StackEffect.tcpSockets_free_row_first counted (first.trans inside)
        (fun j _ => StackEffect.tcpSockets_buffer_sizes_returns laws j) sizes small
        (fun j lower => ih j.val (number ▸ lower) j (lower.trans first) rfl) free
      cases Library.ok_inj (looked.symm.trans this)
      exact (Nat.lt_irrefl _ first).elim

/-- Every place before that of a new socket is taken. -/
theorem StandsWith.taken_before (stands : StandsWith o s n before m g r) (gives : p.tcp.AT_OPEN = ok true)
    (add : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets buffers = ok (.Ok h, added)) {row : U32}
    (lower : row.val < h.row.val) :
    TcpPlaceTaken g row := by
  have laws := p.storage.tcpLayer
  have sized := stands.table.seated.sized
  obtain ⟨_, _, looked, -⟩ := StackEffect.add_tcp_taken laws p.storage.tcpMemory p.storage.tcpEntries sized add
  obtain ⟨rows, es, counted, read, length, -⟩ := sized
  have counted := (StackEffect.tcpSockets_rows_eq before.sockets.tcp).trans counted
  have lower : (UScalar.cast .Usize row : Usize).val < (UScalar.cast .Usize h.row : Usize).val := by
    rwa [u32_cast_usize_val, u32_cast_usize_val]
  generalize is : some (UScalar.cast .Usize h.row) = found at looked
  cases looked with
  | kept keeps => cases Library.ok_inj (keeps.symm.trans gives)
  | full => cases is
  | free _ _ looked _ fitted =>
    cases fitted.row is.symm
    obtain ⟨_, again, suits⟩ := StackEffect.tcpSockets_free_row_spec laws counted read ⟨0#usize, 0#usize⟩
    cases Library.ok_inj (looked.symm.trans again)
    obtain ⟨_, again, inside⟩ := suits.inside
    cases Library.ok_inj (counted.symm.trans again)
    refine (stands.taken_or_free read (by rw [← u32_cast_usize_val row, length]; exact lower.trans inside)).resolve_right
      fun free => ?_
    cases Library.ok_inj (free.symm.trans (stands.first_free gives looked _ lower))
  | made _ again looked _ _ fitted =>
    cases fitted.row is.symm
    cases Library.ok_inj (counted.symm.trans again)
    obtain ⟨_, again, none_⟩ := StackEffect.tcpSockets_free_row_spec laws counted read ⟨0#usize, 0#usize⟩
    cases Library.ok_inj (looked.symm.trans again)
    have inside : row.val < es.length := by rwa [← u32_cast_usize_val row, length]
    refine (stands.taken_or_free read inside).resolve_right fun free => ?_
    obtain ⟨sizes, small⟩ := stands.place_sizes read inside
    exact none_ _ ⟨⟨_, counted, lower⟩, free, _, sizes, Nat.zero_le _, Nat.zero_le _, small⟩

/-- A new socket past the places on record has the next one, and they are all taken. -/
theorem StandsWith.new_place (stands : StandsWith o s n before m g r) (gives : p.tcp.AT_OPEN = ok true)
    (add : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets buffers = ok (.Ok h, added))
    (past : tcpPlacesNow s r ≤ h.row.val) :
    h.row.val = tcpPlacesNow s r ∧ ∀ row : U32, row.val < tcpPlacesNow s r → TcpPlaceTaken g row := by
  refine ⟨past.antisymm' (Nat.le_of_not_lt fun more => ?_), fun row inside => stands.taken_before gives add (inside.trans_le past)⟩
  have is : (UScalar.ofNatCore (tcpPlacesNow s r) (more.trans h.row.hBounds) : U32).val = tcpPlacesNow s r :=
    UScalar.ofNatCore_val_eq _
  exact (stands.taken_inside (stands.taken_before gives add (is.trans_lt more))).ne is

/-- The new TCP socket of a call came from `add_tcp`. -/
theorem _root_.StackGlue.Poll.PublicCall.new_tcp_added (call : PublicCall p before after)
    (new : (shownBy call).newTcp = some h) :
    ∃ buffers added, sockets.SocketSet.add_tcp p.tcp p.udp before.sockets buffers = ok (.Ok h, added) ∧
      shownBy call = .tcpAdd buffers (.Ok h) := by
  cases call <;> try cases new
  case addTcp answer _ ran =>
    cases answer <;> cases new
    exact ⟨_, _, ran, rfl⟩

/-- **`CallShows.tcpPlaces` for a call on one socket.** -/
theorem CallRan.makesTcpPlace (c : CallRan o s n call m next seen entries calls items g r step)
    {told : Program} (tells : TellsOne o s r (recordsSeen seen items) g told step) :
    MakesTcpPlace s r (recordsSeen seen items) g told step.call := by
  have stands := c.stood.with_
  have ⟨start, fits⟩ := tcpPlacesNow_le.mp (le_refl (tcpPlacesNow s r))
  have from_ {e} (member : e ∈ (recordsSeen seen items).tcpLog) {slot memory} (fitted : e.fitted slot = some memory) :
      slot < tcpPlacesNow s r ∨ p.tcp.AT_OPEN = ok true ∧ ∃ h, (shownBy call).newTcp = some h ∧ h.row.val = slot := by
    obtain ⟨gives, memory⟩ := c.saw.memory_from stands.reached c.ordered.valid.follows c.there stands.table.seated.sized
      (stands.reached.tcpTableKept stands.table call).seated member fitted
    cases memory with
    | fresh made row => exact .inr ⟨gives, _, made, row⟩
    | gone left row =>
      exact .inl (row ▸ stands.taken_inside (.inl ⟨_, (tells.gone_tcp (c.ran.shown.said ▸ left)).1, rfl⟩))
    | left _ read here leaving =>
      obtain ⟨_, _, _, again, length, most⟩ := stands.table.seated.sized
      cases Library.ok_inj (read.symm.trans again)
      have inside := (List.getElem?_eq_some_iff.mp here).1.trans_eq length
      have is : (UScalar.ofNatCore slot (inside.trans_le most) : U32).val = slot := UScalar.ofNatCore_val_eq _
      obtain ⟨x, had, row, -⟩ := stands.program.leaving _ _ ⟨_, read, is.symm ▸ here⟩ leaving
      exact .inl (is ▸ stands.taken_inside (.inr (.inl ⟨x, had, row⟩)))
  by_cases same : tcpPlacesNow s (r.and (recordsSeen seen items)) ≤ tcpPlacesNow s r
  · exact .inl (same.antisymm tcpPlacesNow_mono)
  obtain ⟨gives, h, made, past⟩ : p.tcp.AT_OPEN = ok true ∧ ∃ h, (shownBy call).newTcp = some h ∧ tcpPlacesNow s r ≤ h.row.val := by
    by_contra none_
    refine same (tcpPlacesNow_le.mpr ⟨start, fun e member slot memory fitted => ?_⟩)
    rcases List.mem_append.mp member with old | new
    · exact fits e old slot memory fitted
    · exact (from_ new fitted).elim id fun ⟨gives, h, made, row⟩ =>
        Nat.lt_of_not_le fun past => none_ ⟨gives, h, made, row ▸ past⟩
  obtain ⟨_, _, add, called⟩ := call.new_tcp_added made
  obtain ⟨is, taken⟩ := stands.new_place gives add past
  have grown : tcpPlacesNow s (r.and (recordsSeen seen items)) = h.row.val + 1 :=
    Nat.le_antisymm (tcpPlacesNow_le.mpr ⟨start.trans (is ▸ Nat.le_succ _), fun e member slot memory fitted => by
      rcases List.mem_append.mp member with old | new
      · exact (fits e old slot memory fitted).trans (is ▸ Nat.lt_succ_self _)
      · rcases from_ new fitted with inside | ⟨-, _, again, rfl⟩
        · exact inside.trans (is ▸ Nat.lt_succ_self _)
        · cases made.symm.trans again
          exact Nat.lt_succ_self _⟩) (is ▸ Nat.lt_of_not_le same)
  have tells := tells.1
  rw [c.ran.shown.said, called] at tells ⊢
  obtain ⟨-, -, -, -, _, -, rfl⟩ := tells
  refine .inr ⟨Nat.lt_of_not_le same, ⟨[h.row], rfl, fun row inside => ?_⟩, grown.symm⟩
  rcases (Nat.lt_succ_iff.mp (grown ▸ inside)).lt_or_eq with lower | here
  · exact .inl (taken row (is ▸ lower))
  · exact .inr (List.mem_singleton.mpr (UScalar.eq_of_val_eq here))

end StackAccept
