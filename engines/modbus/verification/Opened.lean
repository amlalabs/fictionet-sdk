import Initial

open Aeneas Aeneas.Std Result
open fictionet_engine_modbus

namespace ModbusOpened

/-- A refused admission changes nothing. A successful admission records the
fresh handle in one vacant table row and advances the high-water mark. -/
theorem opened_spec {C : Usize} (s : Connections C)
    (connection : Connection) :
    ∃ accepted next, Connections.opened s connection = ok (accepted, next) ∧
      (accepted = false → next = s) ∧
      (accepted = true →
        s.next_connection.val ≤ connection.id.val ∧
        next.next_connection.val = connection.id.val + 1 ∧
        ∃ j, s.rows.rows.val.findIdx? Option.isNone = some j ∧
          next.rows.rows.val =
            s.rows.rows.val.set j (some (connection.id, connection))) := by
  unfold Connections.opened
  by_cases hlow : connection.id < s.next_connection
  · refine ⟨false, s, by simp [hlow], by simp, ?_⟩
    simp
  · have hge : s.next_connection.val ≤ connection.id.val := by
      have hn : ¬ connection.id.val < s.next_connection.val :=
        fun h' => hlow ((UScalar.lt_equiv connection.id s.next_connection).mpr h')
      omega
    simp only [hlow, ↓reduceIte]
    by_cases hmax : connection.id = core.num.U64.MAX
    · refine ⟨false, s, by simp [hmax], by simp, ?_⟩
      simp
    · simp only [hmax, ↓reduceIte]
      obtain ⟨r, t, ht, hrow⟩ := TableProofs.insert_spec s.rows connection.id connection
      simp only [ht, bind_ok]
      cases hv : s.rows.rows.val.findIdx? Option.isNone with
      | none =>
        obtain ⟨hr, he⟩ := by simpa only [hv] using hrow
        refine ⟨false, s, ?_, by simp, by simp⟩
        simp only [hr, he]
        rfl
      | some j =>
        obtain ⟨i, hi, hr, hrows⟩ := by simpa only [hv] using hrow
        have hbound : connection.id.val + 1 ≤ U64.max := by
          have hmaxval : core.num.U64.MAX.val = U64.max := by
            simp [core.num.U64.MAX, U64.rMax, U64.max_eq]
          have hneq : connection.id.val ≠ U64.max := by
            intro heq
            apply hmax
            apply UScalar.eq_of_val_eq
            rw [hmaxval]
            exact heq
          have hv : connection.id.val ≤ U64.max := by scalar_tac
          omega
        obtain ⟨nextId, hn, hnv⟩ := TableProofs.ok_of_spec
          (U64.add_spec (x := connection.id) (y := 1#u64) (by simpa using hbound))
        refine ⟨true, { s with next_connection := nextId, rows := t }, ?_, by simp, ?_⟩
        · simp only [hr, hn, bind_ok]
          rfl
        · intro _
          exact ⟨hge, by simpa using hnv, ⟨j, rfl, hrows⟩⟩

#print axioms opened_spec

end ModbusOpened
