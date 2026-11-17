import Initial

open Aeneas Aeneas.Std Result
open fictionet_engine_modbus

namespace ModbusOpened

open ModbusInitial

/-- Admission accepts exactly a fresh handle (at or above `admittedNext`,
which for the last `u64` handle is `2^64`) when a table row is vacant
[TCP 4.2.1.1]. A refused admission changes nothing. A successful one
records the handle in the first vacant row and makes it the newest, so
`admittedNext` becomes one past it. -/
theorem opened_spec {C : Usize} (s : Connections C) (connection : Connection) :
    ∃ accepted next, Connections.opened s connection = ok (accepted, next) ∧
      (accepted = true ↔ admittedNext s ≤ connection.id.val ∧
        (s.rows.rows.val.findIdx? Option.isNone).isSome) ∧
      (accepted = false → next = s) ∧
      (accepted = true →
        next.newest = some connection.id ∧
        admittedNext next = connection.id.val + 1 ∧
        ∃ j, s.rows.rows.val.findIdx? Option.isNone = some j ∧
          next.rows.rows.val =
            s.rows.rows.val.set j (some (connection.id, connection))) := by
  obtain ⟨r, t, ht, hrow⟩ := TableProofs.insert_spec s.rows connection.id connection
  -- a fresh handle: the insertion decides
  have fresh : admittedNext s ≤ connection.id.val →
      Connections.opened s connection = (do
        let (r, t) ← ok (r, t)
        match r with
        | core.result.Result.Ok _ => ok (true, { newest := some connection.id, rows := t })
        | core.result.Result.Err _ =>
          ok (false, ({ newest := s.newest, rows := t } : Connections C))) := by
    intro h
    unfold admittedNext at h
    cases hn : s.newest with
    | none => simp [Connections.opened, hn, ht]; cases r <;> rfl
    | some newest =>
      simp only [hn] at h
      have hlt : newest < connection.id := (UScalar.lt_equiv newest connection.id).mpr (by omega)
      simp [Connections.opened, hn, hlt, ht]; cases r <;> rfl
  by_cases hf : admittedNext s ≤ connection.id.val
  · rw [fresh hf]
    simp only [bind_ok]
    cases hv : s.rows.rows.val.findIdx? Option.isNone with
    | none =>
      obtain ⟨hr, he⟩ := by simpa only [hv] using hrow
      subst hr he
      refine ⟨false, s, rfl, by simp, by simp, by simp⟩
    | some j =>
      obtain ⟨i, hi, hr, hrows⟩ := by simpa only [hv] using hrow
      subst hr
      refine ⟨true, { newest := some connection.id, rows := t }, rfl, ?_, by simp, ?_⟩
      · simp only [true_iff, Option.isSome_some, and_true]
        exact hf
      · intro _
        exact ⟨rfl, rfl, j, rfl, hrows⟩
  · refine ⟨false, s, ?_, ?_, by simp, by simp⟩
    · unfold admittedNext at hf
      cases hn : s.newest with
      | none => simp only [hn] at hf; omega
      | some newest =>
        simp only [hn] at hf
        have hlt : ¬ newest < connection.id := fun h =>
          hf (by have := (UScalar.lt_equiv newest connection.id).mp h; omega)
        cases s
        simp_all [Connections.opened]
    · simp only [Bool.false_eq_true, false_iff, not_and]
      exact fun h => absurd h hf

#print axioms opened_spec

end ModbusOpened
