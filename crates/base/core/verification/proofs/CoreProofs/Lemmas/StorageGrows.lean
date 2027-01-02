import Library
import StorageLaws

/-! # The law of a storage that grows

`SliceLawful` (`StorageLaws.lean`) is the law of a storage read and written in place. A storage that may become longer keeps
this one too. `Records` is the law of a record of what its memory refused. Over any requests and writes every two records gain the
same (`Reaches.same_gain`), so `refusals` reads one. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Machines.Storage

/-- A request that the memory refused: `asked` values, where there were `had`. -/
structure Refusal where
  had : Nat
  asked : Nat

/-- `more x len` asks for `len` values where there are fewer. It always answers, all or nothing: there are as many, the values
of `x` the first of them, or the storage reads as before. -/
def GrowLawful {X T : Type} (r : core.convert.AsRef X (Slice T)) (more : X → Usize → Result X) : Prop :=
  ∀ x len s, core.convert.AsRef.as_ref r x = ok s → s.length < len.val →
    ∃ x' s', more x len = ok x' ∧ core.convert.AsRef.as_ref r x' = ok s' ∧ (len.val ≤ s'.length ∧ s.val <+: s'.val ∨ s' = s)

/-- The law of every storage that may ask for more (`grows`): whether it may is one answer, and if it may, it answers. -/
def GrowsLawful {X T : Type} (grows : Result Bool) (r : core.convert.AsRef X (Slice T)) (more : X → Usize → Result X) : Prop :=
  ∃ whether, grows = ok whether ∧ (whether = true → GrowLawful r more)

/-- `record` has every request that the memory of the storage refused, in order, and nothing else. -/
structure Records {X T : Type} (r : core.convert.AsRef X (Slice T)) (m : core.convert.AsMut X (Slice T))
    (more : X → Usize → Result X) (record : X → List Refusal) : Prop where
  /-- A request after which there are too few was refused. -/
  asked : ∀ {x x' len s s'}, core.convert.AsRef.as_ref r x = ok s → s.length < len.val → more x len = ok x' →
    core.convert.AsRef.as_ref r x' = ok s' → record x' = record x ++ if len.val ≤ s'.length then [] else [⟨s.length, len.val⟩]
  /-- Values written in place are no refusal. -/
  written : ∀ {x s back}, core.convert.AsMut.as_mut m x = ok (s, back) → ∀ written : Slice T, written.length = s.length →
    record (back written) = record x

/-- From one storage to another by requests and by values written in place. -/
inductive Reaches {X T : Type} (r : core.convert.AsRef X (Slice T)) (m : core.convert.AsMut X (Slice T))
    (more : X → Usize → Result X) (x : X) : X → Prop
  | here : Reaches r m more x x
  | asks {y z len s s'} (first : Reaches r m more x y) (read : core.convert.AsRef.as_ref r y = ok s) (few : s.length < len.val)
      (run : more y len = ok z) (read' : core.convert.AsRef.as_ref r z = ok s') : Reaches r m more x z
  | writes {y s back} (first : Reaches r m more x y) (lent : core.convert.AsMut.as_mut m y = ok (s, back)) (written : Slice T)
      (length : written.length = s.length) : Reaches r m more x (back written)

/-- **Every two records gain the same**, over any requests and writes. -/
theorem Reaches.same_gain {X T : Type} {r : core.convert.AsRef X (Slice T)} {m : core.convert.AsMut X (Slice T)}
    {more : X → Usize → Result X} {x y : X} (reaches : Reaches r m more x y) {one two : X → List Refusal}
    (is : Records r m more one) (is' : Records r m more two) : ∃ no, one y = one x ++ no ∧ two y = two x ++ no := by
  induction reaches with
  | here => exact ⟨[], (List.append_nil _).symm, (List.append_nil _).symm⟩
  | asks _ read few run read' ih =>
    obtain ⟨_, gain, gain'⟩ := ih
    exact ⟨_, by rw [is.asked read few run read', gain, List.append_assoc], by rw [is'.asked read few run read', gain', List.append_assoc]⟩
  | writes _ lent written length ih => exact is.written lent written length ▸ is'.written lent written length ▸ ih

/-- There is a record of what the memory of the storage refused, if it grows (`grows`). -/
def Recorded {X T : Type} (grows : Result Bool) (r : core.convert.AsRef X (Slice T)) (m : core.convert.AsMut X (Slice T))
    (more : X → Usize → Result X) : Prop := grows = ok true → ∃ record, Records r m more record

open scoped Classical in
/-- What one record of the storage has, any there is: the requests that its memory refused so far, in order. None where it never
grows (`grows`) or where there is no record. -/
noncomputable def refusals {X T : Type} (grows : Result Bool) (r : core.convert.AsRef X (Slice T))
    (m : core.convert.AsMut X (Slice T)) (more : X → Usize → Result X) (x : X) : List Refusal :=
  if records : grows = ok true ∧ ∃ record, Records r m more record then records.2.choose x else []

theorem refusals_records {X T : Type} {r : core.convert.AsRef X (Slice T)} {m : core.convert.AsMut X (Slice T)}
    {more : X → Usize → Result X} (records : ∃ record, Records r m more record) :
    Records r m more (refusals (ok true) r m more) := by
  rw [show refusals (ok true) r m more = records.choose from funext fun _ => dite_eq_left ⟨rfl, records⟩]
  exact records.choose_spec

/-- The storage stays as long as it is: `grows` is the constant that says whether it may ask for more. -/
def NeverGrows (grows : Result Bool) : Prop := grows = ok false

theorem NeverGrows.refusals {X T : Type} {grows : Result Bool} (never : NeverGrows grows) {r : core.convert.AsRef X (Slice T)}
    {m : core.convert.AsMut X (Slice T)} {more : X → Usize → Result X} (x : X) : refusals grows r m more x = [] :=
  dite_eq_right fun records => Bool.false_ne_true (Library.ok_inj (never.symm.trans records.1))

theorem NeverGrows.recorded {X T : Type} {grows : Result Bool} (never : NeverGrows grows) {r : core.convert.AsRef X (Slice T)}
    {m : core.convert.AsMut X (Slice T)} {more : X → Usize → Result X} : Recorded grows r m more :=
  fun yes => nomatch Library.ok_inj (never.symm.trans yes)

end Machines.Storage
