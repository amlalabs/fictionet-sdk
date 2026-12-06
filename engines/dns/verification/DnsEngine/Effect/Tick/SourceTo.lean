import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind
import CoreProofs.Lemmas.Loop.For

/-! # `Config::source_to`, the one place proofs read it

`source_to remote wanted` answers the first configured source (index below
`source_count`) that `fits` the server `remote` with wanted source address
`wanted`, or `source_count` when none does. `source_to_effect` states a run
as `SourceToRun`; this file is the only proof that unfolds
`tick.Config.source_to` or its loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib Loop

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Tick

variable {P X : Usize}

/-- Source `i` is passed over: past the sources array, or it does not fit. -/
inductive SourceToSkip (c : Config P X) (remote : Endpoint) (wanted : Address) (i : Usize) :
    Prop
  | far (past : ¬ i.val < P.val)
  | misfit {e : Endpoint} (read : Array.index_usize c.sources i = ok e)
      (fit : tick.fits e remote wanted = ok false)

/-- What a run of `source_to` answered: the first source that fits, or
`source_count` when every source is passed over. -/
inductive SourceToRun (c : Config P X) (remote : Endpoint) (wanted : Address) : Usize → Prop
  | found {i : Usize} {e : Endpoint} (below : i.val < c.source_count.val)
      (read : Array.index_usize c.sources i = ok e) (fit : tick.fits e remote wanted = ok true)
      (before : ∀ j : Usize, j.val < i.val → SourceToSkip c remote wanted j) :
      SourceToRun c remote wanted i
  | none (all : ∀ j : Usize, j.val < c.source_count.val → SourceToSkip c remote wanted j) :
      SourceToRun c remote wanted c.source_count

/-- Source `i` hits: it reads and fits. -/
private inductive SourceToHit (c : Config P X) (remote : Endpoint) (wanted : Address) :
    Usize → Usize → Prop
  | mk {i : Usize} {e : Endpoint} (read : Array.index_usize c.sources i = ok e)
      (fit : tick.fits e remote wanted = ok true) : SourceToHit c remote wanted i i

/-- Once a source is found, the loop keeps it to the end. -/
private theorem source_to_loop_kept (a : Std.Array Endpoint P) (found : Usize) (remote : Endpoint)
    (wanted : Address) (found1 : Usize) (hne : found1 ≠ found) :
    ∀ k start, found.val - start.val = k →
      tick.Config.source_to_loop a found remote wanted found1 start = ok found1 := by
  intro k
  induction k with
  | zero =>
    intro start hk
    have hn : ¬ start < found := by scalar_tac
    unfold tick.Config.source_to_loop
    simp only [hn, ↓reduceIte]
  | succ k ih =>
    intro start hk
    have hl : start < found := by scalar_tac
    obtain ⟨i1, inc, hv⟩ := loopIndex_next start found (by scalar_tac)
    unfold tick.Config.source_to_loop
    simp only [hl, ↓reduceIte, hne, decide_false, Bool.and_false, Bool.false_eq_true, bind_ok,
      inc]
    exact ih i1 (by omega)

private theorem source_to_loop_iff (c : Config P X) (remote : Endpoint) (wanted : Address)
    (start r : Usize) :
    tick.Config.source_to_loop c.sources c.source_count remote wanted c.source_count start =
        ok r ↔
      LoopFirst c.source_count (SourceToSkip c remote wanted) (SourceToHit c remote wanted)
        c.source_count start r := by
  apply loopSearch_iff
    (fun i => tick.Config.source_to_loop c.sources c.source_count remote wanted c.source_count i)
  · intro i r hge
    have hn : ¬ i < c.source_count := by scalar_tac
    conv_lhs => unfold tick.Config.source_to_loop
    simp only [hn, ↓reduceIte]
    exact ⟨fun h => (ok_inj h).symm, fun h => by rw [h]⟩
  · intro i i1 r hlt inc
    have hl : i < c.source_count := by scalar_tac
    have hne : i ≠ c.source_count := fun h => by rw [h] at hlt; omega
    have kept := source_to_loop_kept c.sources c.source_count remote wanted i hne
      (c.source_count.val - i1.val) i1 rfl
    conv_lhs => unfold tick.Config.source_to_loop
    simp only [hl, ↓reduceIte]
    by_cases hP : i < P
    · obtain ⟨e, he⟩ := loopIndex_ok c.sources i (by scalar_tac)
      simp only [hP, decide_true, Bool.true_and, Bool.and_true, ↓reduceIte, he, bind_ok]
      constructor
      · intro h
        obtain ⟨found2, hf2, h⟩ := bind_ok_inv h
        obtain ⟨b, hb, hf2⟩ := bind_ok_inv hf2
        rw [inc, bind_ok] at h
        cases b with
        | true =>
          simp only [↓reduceIte] at hf2
          rw [← ok_inj hf2, kept] at h
          rw [← ok_inj h]
          exact Or.inl (.mk he hb)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hf2
          rw [← ok_inj hf2] at h
          exact Or.inr ⟨.misfit he hb, h⟩
      · rintro (hit | ⟨sk, h⟩)
        · cases hit with
          | mk read fit =>
            rw [he] at read; cases ok_inj read
            simp only [fit, ↓reduceIte, bind_ok, inc, kept]
        · cases sk with
          | far past => exact absurd (by scalar_tac) past
          | misfit read fit =>
            rw [he] at read; cases ok_inj read
            simp only [fit, Bool.false_eq_true, ↓reduceIte, bind_ok, inc]
            exact h
    · simp only [hP, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok, inc]
      constructor
      · intro h; exact Or.inr ⟨.far (by scalar_tac), h⟩
      · rintro (hit | ⟨-, h⟩)
        · cases hit with
          | mk read => exact absurd (by have := loopIndex_lt read; scalar_tac) hP
        · exact h

/-- The effect lemma of `Config::source_to`. -/
theorem source_to_effect (c : Config P X) (remote : Endpoint) (wanted : Address) (r : Usize) :
    tick.Config.source_to c remote wanted = ok r ↔ SourceToRun c remote wanted r := by
  unfold tick.Config.source_to
  rw [source_to_loop_iff]
  constructor
  · intro h
    cases h with
    | hit _ below before hit =>
      cases hit with
      | mk read fit => exact .found below read fit (fun j hj => before j (Nat.zero_le _) hj)
    | none all => exact .none (fun j hj => all j (Nat.zero_le _) hj)
  · intro run
    cases run with
    | found below read fit before =>
      exact .hit (Nat.zero_le _) below (fun j _ hj => before j hj) (.mk read fit)
    | none all => exact .none (fun j _ hj => all j hj)

/-- The answer is at most `source_count`. -/
theorem SourceToRun.le {c : Config P X} {remote : Endpoint} {wanted : Address} {r : Usize}
    (run : SourceToRun c remote wanted r) : r.val ≤ c.source_count.val := by
  cases run with
  | found below => exact Nat.le_of_lt below
  | none => exact le_refl _

end DnsEffect.Tick
