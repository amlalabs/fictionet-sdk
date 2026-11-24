module

public import RttSpec

@[expose] public section

namespace RttFacts

theorem check_raw (cfg : RttSpec.Tcp.Config) :
    (RttSpec.Tcp.Config.check cfg).map Subtype.val =
      if cfg.Valid then some cfg else none := by
  by_cases valid : cfg.Valid <;> simp [RttSpec.Tcp.Config.check, valid]

theorem expire_eq (cfg : RttSpec.Tcp.Config.Checked) (before : RttSpec.FiniteTcp.State) (syn : Bool) :
    RttSpec.FiniteTcp.expire cfg before syn =
      { before with
        rto := min RttSpec.clockLimit (match cfg.val.maximum with
          | none => max cfg.val.minimum (2 * before.rto)
          | some cap => min cap (max cfg.val.minimum (2 * before.rto)))
        backoffs := min 2 (before.backoffs + 1)
        shortSynTimeout := before.shortSynTimeout || (syn && decide (cfg.val.initialRto < 3000)) } := by
  have casts (n : Nat) : 2 * (n : Rat) = ((2*n : Nat) : Rat) := by simp [Rat.natCast_mul]
  simp only [RttSpec.FiniteTcp.expire, casts, RttSpec.Tcp.timeout_nat]
  rfl

def selectedAt (rows : List (Option RttSpec.Tcp.Sample)) (index : Option Nat) : List RttSpec.Tcp.Sample :=
  (index.bind (fun i => rows[i]?.join)).toList

theorem first_selection (rows : List (Option RttSpec.Tcp.Sample)) :
    RttSpec.Tcp.Selection (rows.filterMap id)
      (selectedAt rows (rows.findIdx? (fun row => row.any (fun observation => decide observation.Eligible)))) := by
  induction rows with
  | nil => simp [selectedAt, RttSpec.Tcp.Selection]
  | cons row tail ih =>
    have shift (index : Option Nat) : selectedAt (row :: tail) (index.map (· + 1)) = selectedAt tail index := by
      cases index <;> simp [selectedAt]
    cases row with
    | none => simpa [List.findIdx?_cons, shift] using ih
    | some observation =>
      by_cases eligible : observation.Eligible
      · simp [List.findIdx?_cons, selectedAt, RttSpec.Tcp.Selection, eligible]
      · simp only [List.findIdx?_cons, Option.any_some, decide_eq_false eligible,
          Bool.false_eq_true, ↓reduceIte, shift]
        simp only [List.filterMap_cons, id_eq]
        constructor
        · intro kept member
          obtain ⟨source, valid⟩ := ih.1 kept member
          exact ⟨by simp [source], valid⟩
        · intro available
          apply ih.2
          rcases available with ⟨candidate, member, valid⟩
          simp only [List.mem_cons] at member
          rcases member with same | member
          · exact False.elim (eligible (same ▸ valid))
          · exact ⟨candidate, member, valid⟩

end RttFacts
