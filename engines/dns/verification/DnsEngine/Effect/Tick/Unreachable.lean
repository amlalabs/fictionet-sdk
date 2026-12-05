import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.L3Loop

/-! # `Config::unreachable`, the one place proofs read it

`unreachable request` is the mask of the request's servers (the first 64)
that no configured source reaches: bit `j` is set when `source_to` finds no
source for server `j` and its wanted source address. It folds over the
servers; `unreachable_effect` states a run as `UnreachableRun`, the fold's
iterations (`LoopFold`) with one `UnreachableStep` per server; this file is
the only proof that unfolds `tick.Config.unreachable` or its loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Tick

variable {S P X : Usize}

/-- What server `j` does to the mask. -/
inductive UnreachableStep (c : Config P X) (request : Lookup S) : Usize → U64 → U64 → Prop
  /-- Past the server table or the 64 bits: kept. -/
  | far {j : Usize} {mask : U64} (past : ¬ (j.val < S.val ∧ j.val < 64)) :
      UnreachableStep c request j mask mask
  /-- A source reaches the server: kept. -/
  | reach {j : Usize} {mask : U64} {wanted : Address} {remote : Endpoint} {src : Usize}
      (small : j.val < 64) (want : Array.index_usize request.sources j = ok wanted)
      (toward : Array.index_usize request.servers j = ok remote)
      (source : tick.Config.source_to c remote wanted = ok src)
      (below : src.val < c.source_count.val) : UnreachableStep c request j mask mask
  /-- No source reaches the server: its bit is set. -/
  | unreach {j : Usize} {mask : U64} {wanted : Address} {remote : Endpoint} {src : Usize}
      {bit : U64} (small : j.val < 64) (want : Array.index_usize request.sources j = ok wanted)
      (toward : Array.index_usize request.servers j = ok remote)
      (source : tick.Config.source_to c remote wanted = ok src)
      (past : c.source_count.val ≤ src.val) (shift : (1#u64 <<< j) = ok bit) :
      UnreachableStep c request j mask (mask ||| bit)

/-- What a run of `unreachable` answered: the fold over the request's
servers from the empty mask. -/
inductive UnreachableRun (c : Config P X) (request : Lookup S) : U64 → Prop
  | run {n : Usize} {r : U64} (count : lookup.server_count request = ok n)
      (steps : LoopFold n (UnreachableStep c request) 0#usize 0#u64 r) : UnreachableRun c request r

private theorem unreachable_loop_iff (c : Config P X) (request : Lookup S) (n start : Usize)
    (mask r : U64) :
    tick.Config.unreachable_loop c request n mask start = ok r ↔
      LoopFold n (UnreachableStep c request) start mask r := by
  apply loopFold_iff (fun mask i => tick.Config.unreachable_loop c request n mask i)
  · intro mask i r hge
    have hn : ¬ i < n := by scalar_tac
    conv_lhs => unfold tick.Config.unreachable_loop
    simp only [hn, ↓reduceIte]
    exact ⟨fun h => (ok_inj h).symm, fun h => by rw [h]⟩
  · intro mask i i1 r hlt inc
    have hl : i < n := by scalar_tac
    conv_lhs => unfold tick.Config.unreachable_loop
    simp only [hl, ↓reduceIte]
    by_cases hcs : i.val < S.val ∧ i.val < 64
    · have h1 : i < S := by scalar_tac
      have h2 : i < 64#usize := by scalar_tac
      simp only [h1, h2, decide_true, Bool.and_self, ↓reduceIte]
      constructor
      · intro h
        obtain ⟨⟨c1, rest⟩, hp, h⟩ := bind_ok_inv h
        obtain ⟨wanted, want, hp⟩ := bind_ok_inv hp
        obtain ⟨remote, toward, hp⟩ := bind_ok_inv hp
        obtain ⟨src, source, hp⟩ := bind_ok_inv hp
        obtain ⟨m1, hm1, hp⟩ := bind_ok_inv hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hp)
        simp only [uncurry_apply_pair, inc, bind_ok] at h
        by_cases hge : src >= c.source_count
        · simp only [hge, ↓reduceIte] at hm1
          obtain ⟨bit, shift, hm1⟩ := bind_ok_inv hm1
          rw [← ok_inj hm1] at h
          exact ⟨_, .unreach hcs.2 want toward source (by scalar_tac) shift, h⟩
        · simp only [hge, ↓reduceIte] at hm1
          rw [← ok_inj hm1] at h
          exact ⟨_, .reach hcs.2 want toward source (by scalar_tac), h⟩
      · rintro ⟨mask', st, h⟩
        cases st with
        | far past => exact absurd hcs past
        | @reach _ _ src small want toward source below =>
          have hge : ¬ src >= c.source_count := by scalar_tac
          simp only [want, toward, bind_ok]
          rw [source, bind_ok]
          simp only [hge, ↓reduceIte, bind_ok, uncurry_apply_pair, inc]
          exact h
        | @unreach _ _ src _ small want toward source past shift =>
          have hge : src >= c.source_count := by scalar_tac
          simp only [want, toward, bind_ok]
          rw [source, bind_ok]
          simp only [hge, ↓reduceIte, shift, bind_ok, uncurry_apply_pair, inc]
          exact h
    · have hb : (decide (i < S) && decide (i < 64#usize)) = false := by
        rw [Bool.and_eq_false_iff]
        by_cases h1 : i.val < S.val
        · right; apply decide_eq_false; intro h; exact hcs ⟨h1, by scalar_tac⟩
        · left; apply decide_eq_false; intro h; exact h1 (by scalar_tac)
      simp only [hb, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, inc]
      constructor
      · intro h; exact ⟨_, .far hcs, h⟩
      · rintro ⟨mask', st, h⟩
        cases st with
        | far => exact h
        | reach small _ toward =>
          exact absurd ⟨by have := loopIndex_lt toward; scalar_tac, small⟩ hcs
        | unreach small _ toward =>
          exact absurd ⟨by have := loopIndex_lt toward; scalar_tac, small⟩ hcs

/-- The effect lemma of `Config::unreachable`. -/
theorem unreachable_effect (c : Config P X) (request : Lookup S) (r : U64) :
    tick.Config.unreachable c request = ok r ↔ UnreachableRun c request r := by
  unfold tick.Config.unreachable
  constructor
  · intro h
    obtain ⟨n, count, h⟩ := bind_ok_inv h
    exact .run count ((unreachable_loop_iff c request n 0#usize 0#u64 r).mp h)
  · intro run
    cases run with
    | run count steps =>
      rw [count, bind_ok]
      exact (unreachable_loop_iff c request _ 0#usize 0#u64 r).mpr steps

end DnsEffect.Tick
