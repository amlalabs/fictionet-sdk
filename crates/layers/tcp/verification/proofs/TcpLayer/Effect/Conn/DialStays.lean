import FictionetLayerTcp

/-! # A step leaves a dial its number

A dial is a row opened actively. It gets its number once (`Isn.Seated`), and until the row is opened anew no step takes the
number away, changes it, or changes the ends it was chosen for. Only a row opened passively listens. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- How a row was opened, whether it has its number, the number, the time it was chosen at and the ends. -/
abbrev Numbering : Type := conn.Opened × conn.Isn × U64 × U64 × conn.Ends

abbrev numbering {B E : Type} (row : conn.Conn B E) : Numbering :=
  (row.incarnation.opened, row.incarnation.isn, row.incarnation.send.iss, row.incarnation.isn_chosen_at, row.incarnation.ends)

/-- What `DialStays` reads of a row. -/
abbrev dialOf {B E : Type} (row : conn.Conn B E) : conn.State × Numbering := (row.incarnation.state, numbering row)

/-- `next` was opened as `row` was. If it is a dial, `row` listened, or `next` does not and the number that `row` had
stays. -/
structure DialStays (next row : conn.State × Numbering) : Prop where
  opened : next.2.1 = row.2.1
  dialed : next.2.1 = .Active → row.1 = .Listen ∨ next.1 ≠ .Listen ∧ (row.2.2.1 = .Seated → next.2 = row.2)

namespace DialStays

variable {last next row : conn.State × Numbering}

/-- A step that keeps the state and the numbering. -/
theorem of_same (state : next.1 = row.1) (same : next.2 = row.2) : DialStays next row :=
  ⟨congrArg (·.1) same, fun _ => or_iff_not_imp_left.mpr fun quiet => ⟨state ▸ quiet, fun _ => same⟩⟩

theorem refl (row : conn.State × Numbering) : DialStays row row := .of_same rfl rfl

theorem trans (late : DialStays last next) (early : DialStays next row) : DialStays last row where
  opened := late.opened.trans early.opened
  dialed active := by
    have was := early.dialed (late.opened ▸ active)
    rcases late.dialed active with listens | ⟨quiet, same⟩
    · exact was.imp_right fun still => (still.1 listens).elim
    · refine was.imp_right fun ⟨_, kept⟩ => ⟨quiet, fun seated => ?_⟩
      have still := kept seated
      exact (same ((congrArg (·.2.1) still).trans seated)).trans still

/-- A step of a row opened passively. -/
theorem of_passive (opened : next.2.1 = row.2.1) (passive : row.2.1 = .Passive) : DialStays next row :=
  ⟨opened, fun active => (nomatch active.symm.trans (opened.trans passive))⟩

/-- A step of a row in LISTEN. -/
theorem of_listen (opened : next.2.1 = row.2.1) (listens : row.1 = .Listen) : DialStays next row :=
  ⟨opened, fun _ => .inl listens⟩

/-- A step that chooses the number of a row that has none. -/
theorem of_due (opened : next.2.1 = row.2.1) (state : next.1 = row.1) (due : row.2.2.1 = .Due) : DialStays next row :=
  ⟨opened, fun _ => or_iff_not_imp_left.mpr fun quiet =>
    ⟨state ▸ quiet, fun seated => (nomatch due.symm.trans seated)⟩⟩

/-- A step to another state than LISTEN. -/
theorem of_quiet (opened : next.2.1 = row.2.1) (quiet : next.1 ≠ .Listen) (same : row.2.2.1 = .Seated → next.2 = row.2) :
    DialStays next row :=
  ⟨opened, fun _ => .inr ⟨quiet, same⟩⟩

end DialStays

/-- `DialStays` of a row written out whose numbering is as it was. -/
macro "keeps_dial" : tactic =>
  `(tactic| first
    | exact TcpEffect.DialStays.refl _
    | exact TcpEffect.DialStays.of_same (by assumption) rfl
    | (refine TcpEffect.DialStays.of_quiet rfl ?_ fun _ => rfl; simp_all))

end TcpEffect
