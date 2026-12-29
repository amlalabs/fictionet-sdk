import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind
import CoreProofs.Lemmas.Loop.For
import Endpoints.Core

/-! # `Config::source_for`, the one place proofs read it

`source_for` answers the first configured source (index below
`source_count`) of the same address family as `remote`, or `source_count`
when there is none. `source_for_effect` states a run as `SourceForRun`.

This file is the only one that unfolds `tick.Config.source_for`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib Loop
open fictionet_core.addresses
open EndpointsProofs (isV4)

set_option autoImplicit false

namespace DnsEffect.Tick

variable {P X : Usize}

/-- Source `i` is passed over: past the sources array, or of the other
address family. -/
inductive SourceForSkip (c : Config P X) (remote : Endpoint) (i : Usize) : Prop
  | far (past : ¬ i.val < P.val)
  | other {e : Endpoint} (read : Array.index_usize c.sources i = ok e)
      (family : isV4 e.address ≠ isV4 remote.address)

/-- What a run of `source_for` answered: the first source of `remote`'s
family, or `source_count` when every source is passed over. -/
inductive SourceForRun (c : Config P X) (remote : Endpoint) : Usize → Prop
  | found {i : Usize} {e : Endpoint} (below : i.val < c.source_count.val)
      (read : Array.index_usize c.sources i = ok e)
      (family : isV4 e.address = isV4 remote.address)
      (before : ∀ j : Usize, j.val < i.val → SourceForSkip c remote j) :
      SourceForRun c remote i
  | none (all : ∀ j : Usize, j.val < c.source_count.val → SourceForSkip c remote j) :
      SourceForRun c remote c.source_count

/-- Source `i` hits: it reads and is of `remote`'s family. -/
private inductive SourceForHit (c : Config P X) (remote : Endpoint) : Usize → Usize → Prop
  | mk {i : Usize} {e : Endpoint} (read : Array.index_usize c.sources i = ok e)
      (family : isV4 e.address = isV4 remote.address) : SourceForHit c remote i i

private theorem source_for_loop_iff (c : Config P X) (remote : Endpoint) (start r : Usize) :
    tick.Config.source_for_loop c remote start = ok r ↔
      LoopFirst c.source_count (SourceForSkip c remote) (SourceForHit c remote)
        c.source_count start r := by
  apply loopSearch_iff (fun i => tick.Config.source_for_loop c remote i)
  · intro i r hge
    have hn : ¬ i < c.source_count := by scalar_tac
    conv_lhs => unfold tick.Config.source_for_loop
    simp only [hn, ↓reduceIte]
    exact ⟨fun h => (ok_inj h).symm, fun h => by rw [h]⟩
  · intro i i1 r hlt inc
    have hl : i < c.source_count := by scalar_tac
    conv_lhs => unfold tick.Config.source_for_loop
    simp only [hl, ↓reduceIte]
    by_cases hP : i < P
    · obtain ⟨e, he⟩ := loopIndex_ok c.sources i (by scalar_tac)
      simp only [hP, ↓reduceIte, he, bind_ok, EndpointsProofs.is_v4_spec]
      by_cases hw : isV4 e.address = isV4 remote.address
      · simp only [hw, ↓reduceIte]
        constructor
        · intro h; rw [← ok_inj h]; exact Or.inl (.mk he hw)
        · rintro (hit | ⟨sk, -⟩)
          · cases hit; rfl
          · cases sk with
            | far past => exact absurd (by scalar_tac) past
            | other read family => rw [he] at read; cases ok_inj read; exact absurd hw family
      · simp only [hw, ↓reduceIte, inc, bind_ok]
        constructor
        · intro h; exact Or.inr ⟨.other he hw, h⟩
        · rintro (hit | ⟨-, h⟩)
          · cases hit with
            | mk read family => rw [he] at read; cases ok_inj read; exact absurd family hw
          · exact h
    · simp only [hP, ↓reduceIte, inc, bind_ok]
      constructor
      · intro h; exact Or.inr ⟨.far (by scalar_tac), h⟩
      · rintro (hit | ⟨-, h⟩)
        · cases hit with
          | mk read => exact absurd (by have := loopIndex_lt read; scalar_tac) hP
        · exact h

/-- The effect lemma of `Config::source_for`. -/
theorem source_for_effect (c : Config P X) (remote : Endpoint) (r : Usize) :
    tick.Config.source_for c remote = ok r ↔ SourceForRun c remote r := by
  unfold tick.Config.source_for
  rw [source_for_loop_iff]
  constructor
  · intro h
    cases h with
    | hit _ below before hit =>
      cases hit with
      | mk read family => exact .found below read family (fun j hj => before j (Nat.zero_le _) hj)
    | none all => exact .none (fun j hj => all j (Nat.zero_le _) hj)
  · intro run
    cases run with
    | found below read family before =>
      exact .hit (Nat.zero_le _) below (fun j _ hj => before j hj) (.mk read family)
    | none all => exact .none (fun j _ hj => all j hj)

/-- The answer is at most `source_count`. -/
theorem SourceForRun.le {c : Config P X} {remote : Endpoint} {r : Usize}
    (run : SourceForRun c remote r) : r.val ≤ c.source_count.val := by
  cases run with
  | found below => exact Nat.le_of_lt below
  | none => exact le_refl _

end DnsEffect.Tick
