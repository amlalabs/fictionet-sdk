import StackProofs.Top.Accept.ProgramOf
import StackProofs.Top.Accept.TellsNames
import StackProofs.Top.Accept.UdpBoundCall
import StackProofs.Top.Accept.UdpNamesCall

/-! # A row of UDP is bound to the address and the port the program knows

`UdpNamesHeld state g`: the row of each UDP socket the program holds is bound to the address and the port the
ledger has for it, and every other row is bound to nothing. Every public call keeps it, by what the call told
(`UdpNamesHeld.step`).

When the network is made it holds by `UdpNamesHeld.start` (UdpNamesStart.lean).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

structure UdpNamesHeld (state : p.State) (g : Program) : Prop where
  held : ∀ h ∈ g.udps, ∀ slot : Usize, slot.val = h.row.val →
    udpNames state slot = ok (g.bound h, (g.port h).elim 0#u16 Prod.snd)
  free : ∀ slot : Usize, (∀ h ∈ g.udps, slot.val ≠ h.row.val) → udpNames state slot = ok (none, 0#u16)
  /-- No socket is bound to port 0. -/
  nonzero : ∀ h slot port, g.port h = some (slot, port) → port ≠ 0#u16

/-- Two UDP sockets the program holds are not in one row. -/
theorem ProgramOf.udp_row_unique {o : Offsets} {s : Settings} {state : p.State} {g : Program} {r : Records}
    (program : ProgramOf o s state g r) {h k : sockets.UdpHandle} (one : h ∈ g.udps) (two : k ∈ g.udps)
    (row : h.row.val = k.row.val) : h = k := by
  obtain ⟨e, -, ⟨es, read, here⟩, tag⟩ := (program.udps h).mp one
  obtain ⟨e', -, ⟨es', read', here'⟩, tag'⟩ := (program.udps k).mp two
  cases Library.ok_inj (read.symm.trans read')
  rw [row] at here
  cases here.symm.trans here'
  cases h; cases k
  cases tag.symm.trans tag'
  cases UScalar.eq_of_val_eq row
  rfl

variable {before after : p.State} {o : Offsets} {s : Settings} {g told : Program} {r r' more : Records} {one : Step}
  {tcpNow : Nat}

theorem UdpNamesHeld.same (held : UdpNamesHeld before g) (rows : udpNames after = udpNames before)
    (ledger : g.SameUdpNames told) : UdpNamesHeld after told := by
  obtain ⟨udps, port, bound, -⟩ := ledger
  constructor
  · rw [rows, udps, port, bound]; exact held.held
  · rw [rows, udps]; exact held.free
  · rw [port]; exact held.nonzero

/-- A bind of the socket `h` that was taken. -/
theorem UdpNamesHeld.bound (held : UdpNamesHeld before g) (program : ProgramOf o s before g r)
    {h : sockets.UdpHandle} (has : h ∈ g.udps) {slot slot' : Usize} (row : slot.val = h.row.val)
    {address : Option addresses.Address} {port : U16} (nonzero : port ≠ 0#u16)
    (rows : udpNames after = Function.update (udpNames before) slot (ok (address, port))) :
    UdpNamesHeld after { g with port := put g.port h (some (slot', port)), bound := put g.bound h address } where
  held := by
    intro k mine i at_
    by_cases same : k = h
    · subst same
      obtain rfl := UScalar.eq_of_val_eq (at_.trans row.symm)
      simp [rows, put]
    · have apart : i ≠ slot := by
        rintro rfl
        exact same (program.udp_row_unique mine has (at_.symm.trans row))
      simpa [rows, put, same, apart] using held.held k mine i at_
  free := by
    intro i none_
    have apart : i ≠ slot := by rintro rfl; exact none_ h has row
    simpa [rows, apart] using held.free i none_
  nonzero := by
    intro k at_ q bound
    by_cases same : k = h
    · simp only [put, same, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at bound
      exact bound.2 ▸ nonzero
    · simp only [put, same, ↓reduceIte] at bound
      exact held.nonzero k at_ q bound

/-- The row that a handle selects is bound to what the program knows of it. -/
theorem UdpNamesHeld.selected (names : UdpNamesHeld before g) (program : ProgramOf o s before g r)
    {h : sockets.UdpHandle} (minted : h.tag ≠ 0#u64) {slot : Usize}
    (found : sockets.udp.UdpSockets.row_of p.udp before.sockets.udp h = ok (.Ok slot)) :
    udpNames before slot = ok (g.bound h, (g.port h).elim 0#u16 Prod.snd) := by
  obtain ⟨_, _, read, _⟩ := p.storage.udpEntries before.sockets.udp.entries
  obtain ⟨e, at_⟩ := udpSplitEntryAt_of_row_of read found
  obtain ⟨entries, read, here⟩ := at_.read
  exact names.held h ((program.udps h).mpr
    ⟨e, minted, ⟨entries, read, by rw [← at_.row]; exact here⟩, at_.tag⟩) slot at_.row

/-- A close of the socket `h`. -/
theorem UdpNamesHeld.closed (held : UdpNamesHeld before g) (program : ProgramOf o s before g r)
    {h : sockets.UdpHandle} (has : h ∈ g.udps) {slot : Usize} (row : slot.val = h.row.val)
    (rows : udpNames after = Function.update (udpNames before) slot (ok (none, 0#u16))) :
    UdpNamesHeld after (g.withoutUdp h) where
  held := by
    intro k mine i at_
    obtain ⟨mine, other⟩ : k ∈ g.udps ∧ k ≠ h := by simpa [Program.withoutUdp] using mine
    have apart : i ≠ slot := by
      rintro rfl
      exact other (program.udp_row_unique mine has (at_.symm.trans row))
    simpa [rows, Program.withoutUdp, put, other, apart] using held.held k mine i at_
  free := by
    intro i none_
    by_cases here : i = slot
    · subst here; simp [rows]
    · rw [rows, Function.update_of_ne here]
      refine held.free i fun k mine at_ => ?_
      by_cases same : k = h
      · subst same; exact here (UScalar.eq_of_val_eq (at_.trans row.symm))
      · exact none_ k (by simpa [Program.withoutUdp] using ⟨mine, same⟩) at_
  nonzero := by
    intro k at_ q bound
    by_cases same : k = h
    · simp [Program.withoutUdp, put, same] at bound
    · simp only [Program.withoutUdp, put, same, ↓reduceIte] at bound
      exact held.nonzero k at_ q bound

/-- A socket `h` in a row that held none. -/
theorem UdpNamesHeld.added (held : UdpNamesHeld before g) {h : sockets.UdpHandle}
    (free : ∀ k ∈ g.udps, k.row ≠ h.row) (rows : udpNames after = udpNames before) :
    UdpNamesHeld after { g.withoutUdp h with udps := h :: g.udps, udpRows := h.row :: g.udpRows } where
  held := by
    intro k mine i at_
    rw [rows]
    by_cases same : k = h
    · subst same
      simpa [Program.withoutUdp, put] using
        held.free i fun k' mine' at' => free k' mine' (UScalar.eq_of_val_eq (at'.symm.trans at_))
    · simpa [Program.withoutUdp, put, same] using held.held k ((List.mem_cons.mp mine).resolve_left same) i at_
  free := fun i none_ => by rw [rows]; exact held.free i fun k mine => none_ k (List.mem_cons_of_mem h mine)
  nonzero := by
    intro k at_ q bound
    by_cases same : k = h
    · simp [Program.withoutUdp, put, same] at bound
    · simp only [Program.withoutUdp, put, same, ↓reduceIte] at bound
      exact held.nonzero k at_ q bound

/-- The text's step of the ledger leaves the names. -/
theorem UdpNamesHeld.told_after (held : UdpNamesHeld after told) :
    UdpNamesHeld after (told.after o s one r' more tcpNow) := { held with }

/-- **After every public call.** -/
theorem UdpNamesHeld.step {m next : PublicModel p} {seen : List (PublicObservation p)} {items : List UdpItem}
    {call : PublicCall p before after} (held : UdpNamesHeld before g) (reached : PublicReached p before m)
    (program : ProgramOf o s before g r) (saw : call.Saw m next seen)
    (read : UdpItemsOf (PublicObservation.udps seen) items) (shown : StepOf call one)
    (tells : TellsOne o s r (recordsSeen seen items) g told one) :
    UdpNamesHeld after (told.after o s one r' more tcpNow) := by
  have rows := PublicCall.udp_names reached call
  have said := shown.said
  rw [← said] at rows
  refine UdpNamesHeld.told_after ?_
  cases renamed : renames one.call with
  | false =>
    refine held.same ?_ (tells.sameUdpNames renamed)
    generalize one.call = shown at rows renamed
    split at rows <;> first | exact rows | cases renamed
  | true =>
    have udp := tells.2.1
    rcases renames_cases renamed with ⟨_, h, is⟩ | ⟨h, at_, is⟩ | ⟨h, is⟩ <;> rw [is] at rows udp said
    · obtain ⟨-, -, -, free, -, _, -, rfl⟩ := udp
      exact { held.added free rows with }
    · obtain ⟨-, has, -, port, _, -, calls, nonzero, -, -, rfl⟩ := udp
      obtain ⟨slot, port', row, ⟨_, _, _, table, bound⟩, rows⟩ := rows
      cases call <;> cases said
      obtain ⟨_, _, table', slot', _, _, -, row', ⟨_, bound'⟩, calls'⟩ := udpBind_calls saw read
      obtain rfl := table.unique table'
      obtain rfl : slot' = slot := UScalar.eq_of_val_eq (row'.trans row.symm)
      cases (Prod.mk.inj (Library.ok_inj (bound.symm.trans bound'))).1
      cases calls.symm.trans calls'
      exact held.bound program has row nonzero rows
    · obtain ⟨-, has, rfl, -⟩ := udp
      obtain ⟨_, row, rows⟩ := rows
      exact held.closed program has row rows

#print axioms UdpNamesHeld.step

end StackAccept
