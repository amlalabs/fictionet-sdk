import DnsEngine.Record.Resolver.Held

/-! # A call that changes one lookup changes only what the tables hold at its slot -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r r' : resolver.Resolver M L S T C R D P} {t t' : Tables} {slot : Usize}
  {row after : lookup.LookupRow}

/-- The first `n` places of a row are as they were, when only places of another row are not. -/
theorem other_places {α : Type} {slot width other n : Nat} {was now : List α}
    (outside : ∀ j, j < slot * width ∨ slot * width + width ≤ j → now[j]? = was[j]?)
    (apart : other ≠ slot) (few : n ≤ width) :
    (now.drop (other * width)).take n = (was.drop (other * width)).take n := by
  refine List.ext_getElem? fun j => ?_
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · refine outside _ ?_
    rcases Nat.lt_or_gt_of_ne apart with low | high
    · have := Nat.mul_le_mul_right width low
      rw [Nat.succ_mul] at this; omega
    · have := Nat.mul_le_mul_right width high
      rw [Nat.succ_mul] at this; omega
  · rfl

/-- Each row fits in its own places, as `Shape` says. -/
abbrev RowsFit (r : resolver.Resolver M L S T C R D P) (t : Tables) : Prop :=
  ∀ (slot : Usize) row, t.lookups.val[slot.val]? = some row →
    RowFits r.settings r.now row (t.serversOf r.settings slot row)
      (t.attemptsOf r.settings slot row)

/-- Another row at `slot`, and other places only of that row. -/
theorem only_at (rows : RowsFit r t) (inside : slot.val < t.lookups.val.length)
    (lookups : t'.lookups.val = t.lookups.val.set slot.val after)
    (servers : ∀ j, j < slot.val * r.settings.servers.val ∨
      slot.val * r.settings.servers.val + r.settings.servers.val ≤ j →
        t'.servers.val[j]? = t.servers.val[j]?)
    (attempts : ∀ j, j < slot.val * r.settings.work.val ∨
      slot.val * r.settings.work.val + r.settings.work.val ≤ j →
        t'.attempts.val[j]? = t.attempts.val[j]?) :
    OnlyAt r.settings t t' slot
      ⟨after, t'.serversOf r.settings slot after, t'.attemptsOf r.settings slot after⟩ := by
  refine ⟨by simp [Tables.held, lookups, List.getElem?_set_self inside], fun other apart => ?_⟩
  have apart : other.val ≠ slot.val := fun same => apart (UScalar.eq_of_val_eq same)
  simp only [Tables.held, lookups, List.getElem?_set_ne apart.symm]
  cases at_ : t.lookups.val[other.val]? with
  | none => rfl
  | some row =>
    have fits := rows other row at_
    have few : row.attempts.val ≤ r.settings.work.val := by have := fits.work; omega
    simp only [Option.map_some, Tables.serversOf, Tables.attemptsOf,
      other_places servers apart fits.servers,
      other_places attempts apart few]

namespace Changes

theorem onlyAt (c : Changes mem r r' t t' slot row after) (rows : RowsFit r t)
    {servers : List lookup.ServerRow} {attempts : List lookup.Attempt}
    (servers_ : t'.serversOf r.settings slot row = servers)
    (attempts_ : t'.attemptsOf r.settings slot after = attempts) :
    OnlyAt r.settings t t' slot ⟨after, servers, attempts⟩ := by
  have room : t'.serversOf r.settings slot after = t'.serversOf r.settings slot row := by
    rw [Tables.serversOf, c.room]; rfl
  rw [← servers_, ← attempts_, ← room]
  exact only_at rows (List.getElem?_eq_some_iff.mp c.before).1 c.lookups
    (fun j out => c.servers j (by have := (rows slot row c.before).servers; omega)) c.attempts

/-- Only the row is another now, and it counts its servers and queries as before. -/
theorem onlyRow (c : Changes mem r r' t t' slot row after) (rows : RowsFit r t)
    (servers : t'.servers = t.servers) (attempts : t'.attempts = t.attempts)
    (count : after.attempts = row.attempts) :
    OnlyAt r.settings t t' slot
      ⟨after, t.serversOf r.settings slot row, t.attemptsOf r.settings slot row⟩ :=
  c.onlyAt rows (by simp [Tables.serversOf, servers]) (by simp [Tables.attemptsOf, attempts, count])

theorem keeps (c : Changes mem r r' t t' slot row after) :
    Keeps r r' t t' ∧ r'.now = r.now ∧ r'.draw = r.draw ∧ t'.connections = t.connections := by
  obtain ⟨_, _, _, rfl⟩ := c.rest
  obtain ⟨_, _, _, rfl⟩ := c.tablesRest
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

end Changes

end DnsResolver
