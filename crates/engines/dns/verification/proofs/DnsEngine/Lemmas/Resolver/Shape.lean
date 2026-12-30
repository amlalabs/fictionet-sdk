import DnsEngine.Record.Resolver.Shape

/-! # Changing one row keeps the shape -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {r : resolver.Resolver M L S T C R D P} {t t' : Tables}

/-- Of a table with `width` places for each row, only those of the row at `slot` changed. -/
def OnlyOwn {α : Type} (slot width : Nat) (was now : List α) : Prop :=
  now.length = was.length ∧
    ∀ j, j < slot * width ∨ slot * width + width ≤ j → now[j]? = was[j]?

theorem OnlyOwn.refl {α : Type} {slot width : Nat} {rows : List α} :
    OnlyOwn slot width rows rows := ⟨rfl, fun _ _ => rfl⟩

/-- It is enough to know the places that are not among its first `n`, and that those are there. -/
theorem OnlyOwn.of_part {α : Type} {slot width n : Nat} {was now : List α} (few : n ≤ width)
    (inside : ((now.drop (slot * width)).take n).length = n)
    (outside : ∀ j, j < slot * width ∨ slot * width + n ≤ j → now[j]? = was[j]?)
    (room : slot * width + n ≤ was.length) : OnlyOwn slot width was now := by
  refine ⟨?_, fun j out => outside j (by omega)⟩
  simp only [List.length_take, List.length_drop] at inside
  refine le_antisymm ?_ (le_of_not_gt fun less => ?_)
  · exact List.getElem?_eq_none_iff.mp
      ((outside was.length (by omega)).trans (List.getElem?_eq_none le_rfl))
  · have := (outside now.length (by omega)).symm.trans (List.getElem?_eq_none le_rfl)
    exact absurd (List.getElem?_eq_none_iff.mp this) (by omega)

/-- The first `n` places of another row are as they were. -/
theorem OnlyOwn.other {α : Type} {slot width other n : Nat} {was now : List α}
    (own : OnlyOwn slot width was now) (apart : other ≠ slot) (few : n ≤ width) :
    (now.drop (other * width)).take n = (was.drop (other * width)).take n := by
  refine List.ext_getElem? fun j => ?_
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · refine own.2 _ ?_
    rcases Nat.lt_or_gt_of_ne apart with low | high
    · have := Nat.mul_le_mul_right width low
      rw [Nat.succ_mul] at this; omega
    · have := Nat.mul_le_mul_right width high
      rw [Nat.succ_mul] at this; omega
  · rfl

/-- The shape reads only the clock and the settings of a resolver. -/
theorem Shape.of_same {r' : resolver.Resolver M L S T C R D P} (shape : Shape r t)
    (same : (r'.settings, r'.opened, r'.now, r'.oldest) = (r.settings, r.opened, r.now, r.oldest)) :
    Shape r' t := by
  obtain ⟨⟩ := r
  obtain ⟨⟩ := r'
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same
  exact { shape with }

/-- Another row at `slot`, with other servers and queries in its places, keeps the shape when
it fits. -/
theorem Shape.row (shape : Shape r t) {slot : Usize} {after : lookup.LookupRow}
    (lookups : t'.lookups.val = t.lookups.val.set slot.val after)
    (servers : OnlyOwn slot.val r.settings.servers.val t.servers.val t'.servers.val)
    (attempts : OnlyOwn slot.val r.settings.work.val t.attempts.val t'.attempts.val)
    (roundTrips : t'.roundTrips = t.roundTrips)
    (fits : RowFits r.settings r.now after (t'.serversOf r.settings slot after)
      (t'.attemptsOf r.settings slot after)) : Shape r t' where
  settings := shape.settings
  now := shape.now
  servers := by simp [servers.1, lookups, shape.servers]
  attempts := by simp [attempts.1, lookups, shape.attempts]
  oldest := roundTrips ▸ shape.oldest
  means := roundTrips ▸ shape.means
  rows other row at_ := by
    by_cases same : other = slot
    · subst same
      have inside := (List.getElem?_eq_some_iff.mp at_).1
      simp only [lookups, List.length_set] at inside
      rw [lookups, List.getElem?_set_self inside] at at_
      exact Option.some.inj at_ ▸ fits
    · have apart : other.val ≠ slot.val := fun h => same (UScalar.eq_of_val_eq h)
      rw [lookups, List.getElem?_set_ne apart.symm] at at_
      have was := shape.rows other row at_
      rw [Tables.serversOf, Tables.attemptsOf, servers.other apart was.servers,
        attempts.other apart (by have := was.work; omega)]
      exact was

end DnsResolver
