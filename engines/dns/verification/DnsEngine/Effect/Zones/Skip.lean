import FictionetEngineDns
import Library
import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Effect.Lib.Bind

/-! # `zones::skip`, the one place proofs read it

`skip x a n` steps over the first `n` labels of the name at `a`: each step
reads the length octet with `message::octet` (`0` past the end) and moves
past the label. `Skip x n here k r` is that walk from `here` with `k` labels
skipped; `skip_effect` is the only proof that reads the loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Zones

/-- The walk of `skip` over `n` labels from `here`, `k` already skipped. -/
inductive Skip (x : Slice Std.U8) (n : Std.Usize) : Std.Usize → Std.Usize → Std.Usize → Prop
  /-- All `n` labels skipped: the walk answers where it is. -/
  | done {here k : Std.Usize} (enough : n.val ≤ k.val) : Skip x n here k here
  /-- One more label: its length octet `tag`, and the walk goes on after it. -/
  | label {here next k k' r : Std.Usize} {tag : Std.U8} (fewer : k.val < n.val)
      (read : message.octet x here = ok tag) (skip : next.val = here.val + tag.val + 1)
      (counted : k'.val = k.val + 1) (rest : Skip x n next k' r) : Skip x n here k r

private theorem loop_iff (x : Slice Std.U8) (n : Std.Usize) :
    ∀ (m : Nat) (k : Std.Usize), n.val - k.val = m →
      ∀ here r, zones.skip_loop x n here k = ok r ↔ Skip x n here k r := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro k hm here r
  unfold zones.skip_loop
  by_cases hlt : k < n
  · simp only [hlt, ↓reduceIte]
    constructor
    · intro e
      obtain ⟨tag, htag, e⟩ := Library.bind_eq_ok.mp e
      simp only [lift, bind_ok] at e
      obtain ⟨i2, hi2, e⟩ := Library.bind_eq_ok.mp e
      obtain ⟨next, hnext, e⟩ := Library.bind_eq_ok.mp e
      obtain ⟨k', hk, e⟩ := Library.bind_eq_ok.mp e
      have hi2v := (Library.add_iff _ _ _).mp hi2
      have hnv := (Library.add_iff _ _ _).mp hnext
      have hkv := (Library.add_iff _ _ _).mp hk
      have hcast : (UScalar.cast .Usize tag).val = tag.val := by scalar_tac
      exact .label (by scalar_tac) htag (by simp at hi2v; omega) (by simpa using hkv)
        ((ih (n.val - k'.val) (by simp at hkv; scalar_tac) k' rfl next r).mp e)
    · intro w
      cases w with
      | done enough => exact absurd enough (by scalar_tac)
      | @label _ next _ k' _ tag _ read skip counted rest =>
        rw [read, bind_ok]
        simp only [lift, bind_ok]
        have hcast : (UScalar.cast .Usize tag).val = tag.val := by scalar_tac
        obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec
          (x := UScalar.cast .Usize tag) (y := 1#usize) (by scalar_tac))
        rw [Library.bind_eq_ok]
        refine ⟨i2, hi2, ?_⟩
        rw [Library.bind_eq_ok]
        refine ⟨next, (Library.add_iff _ _ _).mpr (by simp at hi2v; omega), ?_⟩
        rw [Library.bind_eq_ok]
        refine ⟨k', (Library.add_iff _ _ _).mpr (by simpa using counted), ?_⟩
        exact (ih (n.val - k'.val) (by scalar_tac) k' rfl next r).mpr rest
  · simp only [hlt, ↓reduceIte, ok.injEq]
    have hout : n.val ≤ k.val := by scalar_tac
    constructor
    · intro e; subst e; exact .done hout
    · intro w
      cases w with
      | done _ => rfl
      | label fewer _ _ _ _ => exact absurd fewer (by omega)

/-- The effect lemma of `zones::skip`: it answers `r` exactly when the walk
over `n` labels from `a`, none skipped yet, does. -/
theorem skip_effect (x : Slice Std.U8) (a n r : Std.Usize) :
    zones.skip x a n = ok r ↔ Skip x n a 0#usize r :=
  loop_iff x n _ 0#usize rfl a r

end DnsEffect.Zones
