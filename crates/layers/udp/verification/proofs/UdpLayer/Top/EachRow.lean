import UdpLayer.Inv.Sim

/-! # What a call does to each row

`EachRow mem E table after`: `after` has as many rows as `table`, a socket exactly where `table` has one, and `E` holds
of each socket before and after. It is read off any run: of one row written back (`EachRow.write`), and of a native loop
over the rows (`EachRow.of_loop`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- Each socket of `table` is in `after` at its row, `E` of the socket before and the one after. -/
structure EachRow (E : Socket M P → Socket M P → Prop) (table after : R) : Prop where
  count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count after = mem.fictionet_corelayerRowsSelf_RowsSocketInst.count table
  none_ : ∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table i = ok none →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok none
  some_ : ∀ i old, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table i = ok (some old) →
    ∃ new, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok (some new) ∧ E old new

variable {mem} {E : Socket M P → Socket M P → Prop} {a b c : R}

theorem EachRow.refl (same_ : ∀ sock, E sock sock) (table : R) : EachRow mem E table table :=
  ⟨rfl, fun _ read => read, fun _ sock read => ⟨sock, read, same_ sock⟩⟩

theorem EachRow.mono {E' : Socket M P → Socket M P → Prop} (each : EachRow mem E a b) (weaker : ∀ x y, E x y → E' x y) :
    EachRow mem E' a b :=
  ⟨each.count, each.none_, fun i old read =>
    have ⟨new, read, here⟩ := each.some_ i old read
    ⟨new, read, weaker _ _ here⟩⟩

theorem EachRow.trans (joins : ∀ {x y z}, E x y → E y z → E x z) (first : EachRow mem E a b) (second : EachRow mem E b c) :
    EachRow mem E a c where
  count := second.count.trans first.count
  none_ i read := second.none_ i (first.none_ i read)
  some_ i old read :=
    have ⟨_, read, here⟩ := first.some_ i old read
    have ⟨new, read, here'⟩ := second.some_ i _ read
    ⟨new, read, joins here here'⟩

/-- The socket a row held before, where it holds one after. -/
theorem EachRow.back (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (each : EachRow mem E a b) {i : Usize}
    {new : Socket M P} (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row b i = ok (some new)) :
    ∃ old, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row a i = ok (some old) ∧ E old new := by
  obtain ⟨slot, _, access⟩ := laws.law.agree a i
  cases slot with
  | none => cases Library.ok_inj ((each.none_ i access.row).symm.trans read)
  | some old =>
    obtain ⟨_, now_, here⟩ := each.some_ i old access.row
    obtain rfl := Option.some.inj (Library.ok_inj (now_.symm.trans read))
    exact ⟨old, access.row, here⟩

/-- One row is written back, with a socket exactly where it had one. -/
theorem EachRow.write (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (same_ : ∀ sock, E sock sock) {at_ : Usize}
    {slot slot' : Option (Socket M P)} {back : Option (Socket M P) → R}
    (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut a at_ = ok (slot, back)) (edited : Option.Rel E slot slot') :
    EachRow mem E a (back slot') := by
  cases edited with
  | none => rw [laws.none_back _ _ _ row]; exact .refl same_ a
  | @some old new here =>
    obtain ⟨_, _, access⟩ := laws.law.agree a at_
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj (access.row_mut.symm.trans row)
    obtain ⟨count, rows⟩ := laws.law.write _ _ _ _ row new
    refine ⟨count, fun i read => ?_, fun i sock read => ?_⟩ <;> rw [rows] <;> split
    · next is => cases Library.ok_inj ((is ▸ access.row).symm.trans read)
    · exact read
    · next is =>
      obtain rfl := Option.some.inj (Library.ok_inj ((is ▸ access.row).symm.trans read))
      exact ⟨new, rfl, here⟩
    · exact ⟨sock, read, same_ sock⟩

/-- A loop over the first `n` rows, by what a run of it from one row does: it ends, or it goes on from the next row. -/
theorem EachRow.of_run {α : Type} (joins : ∀ {x y z}, E x y → E y z → E x z) {n : Usize} {rows : α → R}
    {loop : R → Usize → Result α} (step : ∀ {table at_ out}, loop table at_ = ok out → EachRow mem E table (rows out) ∨
      ∃ mid next, at_ < n ∧ EachRow mem E table mid ∧ at_ + 1#usize = ok next ∧ loop mid next = ok out)
    {table : R} {at_ : Usize} {out : α} (run : loop table at_ = ok out) : EachRow mem E table (rows out) := by
  rcases step run with ended | ⟨mid, next, inside, first, advance, rest⟩
  · exact ended
  · have := Counted.uscalar_add_ok advance
    exact first.trans joins (of_run joins step rest)
termination_by n.val - at_.val
decreasing_by scalar_tac

/-- A loop over the first `n` rows, each of whose steps does it. -/
theorem EachRow.of_loop (same_ : ∀ sock, E sock sock) (joins : ∀ {x y z}, E x y → E y z → E x z) {n : Usize}
    {loop : R → Usize → Result R} (stop : ∀ table at_, ¬ at_ < n → loop table at_ = ok table)
    (step : ∀ table at_ after, at_ < n → loop table at_ = ok after →
      ∃ mid next, EachRow mem E table mid ∧ at_ + 1#usize = ok next ∧ loop mid next = ok after)
    {table : R} {at_ : Usize} {after : R} (run : loop table at_ = ok after) : EachRow mem E table after :=
  .of_run (E := E) joins (rows := id) (fun {table at_ after} run => by
    by_cases inside : at_ < n
    · obtain ⟨mid, next, first, advance, rest⟩ := step table at_ after inside run
      exact .inr ⟨mid, next, inside, first, advance, rest⟩
    · cases Library.ok_inj ((stop table at_ inside).symm.trans run)
      exact .inl (.refl same_ table)) run

end UdpLayerSim
