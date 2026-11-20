import Http1Refines.Contracts

/-!
# A wake that is set while nothing is enabled is in the future

`Http1Machine.wake_later : Contract.WakeLater ε`. The machine's wake is the
end of the wait for 100 or the idle timeout, when the rule either enables has
room. A deadline that has come is that rule enabled, so with nothing enabled
the wake is after the machine's clock.
-/

namespace Http1Machine

open Machines Aeneas Aeneas.Std
open HttpSpec

set_option autoImplicit false

variable {ε : Type}

/-- A deadline that is a moment of the caller's clock is that moment. -/
theorem clockOf_some {d : Nat} {t : U64} (h : clockOf d = some t) : t.val = d := by
  unfold clockOf at h
  split at h
  · rename_i small
    obtain rfl := Option.some.inj h
    show (BitVec.ofNat 64 d).toNat = d
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt small
  · cases h

/-- The end of the wait for 100 is the deadline the message being written
holds. -/
theorem waitClock_some {a : Conn ε} {t : U64} (h : waitClock a = some t) :
    ∃ w, a.core.write = .body w ∧ w.waiting = some t.val := by
  unfold waitClock at h
  split at h
  · rename_i w e
    cases q : w.waiting with
    | none => rw [q] at h; cases h
    | some d =>
      rw [q] at h
      exact ⟨w, e, by rw [clockOf_some h]; exact q⟩
  · cases h

/-- The idle timeout is set only while the connection still writes and may
close by a local choice, and is the configured time after the last
activity. -/
theorem idleClock_some {P : Setup ε} {a : Conn ε} {t : U64} (h : idleClock P a = some t) :
    a.core.write ≠ .ended ∧ MayCloseLocally a.core ∧
      ∃ d, P.cfg.idleTimeout = some d ∧ t.val = a.core.lastActivity + d := by
  unfold idleClock at h
  split at h
  · cases h
  · rename_i open_
    have both : a.core.write ≠ .ended ∧ MayCloseLocally a.core := by
      refine ⟨fun e => open_ (Or.inl e), ?_⟩
      exact Classical.byContradiction fun n => open_ (Or.inr n)
    cases q : P.cfg.idleTimeout with
    | none => rw [q] at h; cases h
    | some d =>
      rw [q] at h
      exact ⟨both.1, both.2, d, rfl, clockOf_some h⟩

theorem wake_later (ε : Type) : Contract.WakeLater ε := by
  intro a t _ idle set
  unfold wake at set
  simp only [idle, ↓reduceIte] at set
  split at set
  · rename_i ready
    obtain ⟨live, room⟩ := ready
    have open_ : a.reader.below ≠ .failed := fun failed =>
      idle ⟨.failed, live, failed, by
        obtain ⟨user, wire⟩ := room
        exact ⟨user, by omega⟩⟩
    have own : Own a.setup a := ⟨live, open_, room⟩
    rcases earliest_or (waitClock a) (idleClock a.setup a) with e | e
    · rw [e] at set
      obtain ⟨w, writing, waiting⟩ := waitClock_some set
      exact Nat.lt_of_not_le fun due => idle ⟨.tick, own, w, t.val, writing, waiting, due⟩
    · rw [e] at set
      obtain ⟨writes, may, d, timeout, at_⟩ := idleClock_some set
      refine Nat.lt_of_not_le fun due => idle ⟨.drive, own, Or.inr ⟨⟨d, timeout, ?_⟩, writes, may⟩⟩
      rw [← at_]
      exact due
  · cases set

#print axioms wake_later

end Http1Machine
