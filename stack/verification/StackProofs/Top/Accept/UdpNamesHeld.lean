import StackProofs.Top.Accept.ProgramOf
import StackProofs.Top.Accept.TellsNames
import StackProofs.Top.Accept.UdpNamesCall

/-! # A row of UDP is bound to the address and the port the program knows

`UdpNamesHeld state g`: the row of each UDP socket the program holds is bound to the address and the port the
ledger has for it, and every other row is bound to nothing. Every public call but a bind that is taken keeps
it by what the call told (`UdpNamesHeld.step_unbound`). A bind that is taken keeps it when the ledger has the port the
layer answered (`UdpNamesHeld.step_bound`).

NOT here: that it holds when the network is made; that the port in what a bind told (`TellsUdp`, `.udpBind`) is the one the layer answered. No case of
`PublicCall.Saw` names a bind's record on this base.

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

variable {before after : p.State} {o : Offsets} {s : Settings} {g told : Program} {r r' more : Records} {step : Step}
  {tcpNow : Nat}

theorem UdpNamesHeld.same (held : UdpNamesHeld before g) (rows : udpNames after = udpNames before)
    (ledger : g.SameUdpNames told) : UdpNamesHeld after told := by
  obtain ⟨udps, port, bound⟩ := ledger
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
    UdpNamesHeld after (told.after o s step r' more tcpNow) := held.same rfl ⟨rfl, rfl, rfl⟩

/-- **After every public call** but a bind that is taken. -/
theorem UdpNamesHeld.step_unbound {m : PublicModel p} {call : PublicCall p before after} (held : UdpNamesHeld before g)
    (reached : PublicReached p before m) (program : ProgramOf o s before g r) (shown : StepOf call step)
    (tells : Tells o s r' more g told step) (notBound : ∀ h at_ u, step.call ≠ .udpBind h at_ (.Ok u)) :
    UdpNamesHeld after (told.after o s step r' more tcpNow) := by
  have rows := PublicCall.udp_names reached call
  rw [← shown.said] at rows
  refine UdpNamesHeld.told_after ?_
  cases renamed : renames step.call with
  | false =>
    refine held.same ?_ (tells.sameUdpNames renamed)
    split at rows <;> first | exact rows | simp_all [renames]
  | true =>
    have udp := tells.2.1
    rcases renames_cases renamed with ⟨h, said⟩ | ⟨h, at_, said⟩ | ⟨h, said⟩
    · rw [said] at rows udp
      obtain ⟨-, -, -, free, -, rfl⟩ := udp
      exact held.added free rows
    · exact absurd said (notBound h at_ ())
    · rw [said] at rows udp
      obtain ⟨-, has, rfl, -⟩ := udp
      obtain ⟨_, row, rows⟩ := rows
      exact held.closed program has row rows

/-- After a bind that is taken, with the port the layer answered. -/
theorem UdpNamesHeld.step_bound {m : PublicModel p} {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64}
    {at_ : sockets.ListenEndpoint} {table : p.UdpTable}
    {ran : sockets.udp_calls.UdpSockets.bind p.udp before.sockets.udp handle at_ = ok (.Ok (), table)}
    (held : UdpNamesHeld before g) (reached : PublicReached p before m) (program : ProgramOf o s before g r)
    (has : handle ∈ g.udps) :
    ∃ (slot : Usize) (port : fictionet_interface_datagrams_with_ports.ReceivePort), slot.val = handle.row.val ∧
      (∃ next, fictionet_layer_udp.Udp.bind_at (udpMemOf p.udp) before.sockets.udp.udp slot
        { address := at_.address, port := at_.port, remote := none } = ok (.Bound port, next)) ∧
      ∀ slot', UdpNamesHeld (before.withUdp table) (Program.after o s
        { g with port := put g.port handle (some (slot', port.port)), bound := put g.bound handle at_.address }
        step r' more tcpNow) := by
  obtain ⟨slot, port, row, ⟨next, bound⟩, rows⟩ :=
    PublicCall.udp_names reached (.bindUdp handle minted at_ (.Ok ()) table ran)
  exact ⟨slot, port, row, ⟨next, bound⟩, fun _ =>
    (held.bound program has row (UdpLayerTop.bind_at_port _ bound).1 rows).told_after⟩

#print axioms UdpNamesHeld.step_unbound
#print axioms UdpNamesHeld.step_bound

end StackAccept
