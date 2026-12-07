import FictionetEngineDns.Groups.responder_rate_same_prefix_loop
import CoreProofs.Lemmas.Loop.For
import Library

/-! # `rate::same_prefix`, the one place proofs read it

`same_prefix` compares two 16-byte prefixes byte by byte, stopping at the first
mismatch with `false` and answering `true` when all 16 bytes match.
`same_prefix_effect` states its run via `LoopFirst` (`loopSearch_iff`), and
`same_prefix_eq` states the resulting exact `Bool` equality. This file is the
only one that unfolds `responder.rate.same_prefix` or names
`responder.rate.same_prefix_loop`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns Loop

set_option autoImplicit false

namespace DnsEffect.Responder.Rate

/-- Byte `i` of `a` and `b` match. -/
inductive SamePrefixSkip (a b : Array Std.U8 16#usize) (i : Std.Usize) : Prop
  | mk {x y : Std.U8}
      (read_a : Array.index_usize a i = ok x)
      (read_b : Array.index_usize b i = ok y)
      (same : x = y) :
      SamePrefixSkip a b i

/-- Byte `i` of `a` and `b` differ, returning `false`. -/
inductive SamePrefixHit (a b : Array Std.U8 16#usize) : Std.Usize → Bool → Prop
  | diff {i : Std.Usize} {x y : Std.U8}
      (read_a : Array.index_usize a i = ok x)
      (read_b : Array.index_usize b i = ok y)
      (neq : x ≠ y) :
      SamePrefixHit a b i false

private theorem same_prefix_loop_iff (a b : Array Std.U8 16#usize) (start : Std.Usize) (r : Bool) :
    responder.rate.same_prefix_loop a b start = ok r ↔
      LoopFirst 16#usize (SamePrefixSkip a b) (SamePrefixHit a b) true start r := by
  apply loopSearch_iff (fun i => responder.rate.same_prefix_loop a b i)
  · intro i r hge
    have hn : ¬ i < 16#usize := by scalar_tac
    conv_lhs => unfold responder.rate.same_prefix_loop
    simp only [hn, ↓reduceIte]
    exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩
  · intro i i1 r hlt inc
    have hl : i < 16#usize := by scalar_tac
    conv_lhs => unfold responder.rate.same_prefix_loop
    simp only [hl, ↓reduceIte]
    constructor
    · intro h
      obtain ⟨x, hx, h⟩ := Library.bind_ok_inv h
      obtain ⟨y, hy, h⟩ := Library.bind_ok_inv h
      by_cases hne : x ≠ y
      · simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte] at h
        rw [← Library.ok_inj h]
        exact Or.inl (.diff hx hy hne)
      · have heq : x = y := Classical.byContradiction hne
        simp only [bne_iff_ne, ne_eq, heq, not_true_eq_false, ↓reduceIte, inc, bind_ok] at h
        exact Or.inr ⟨.mk hx hy heq, h⟩
    · rintro (hit | ⟨sk, rest⟩)
      · cases hit with
        | diff read_a read_b neq =>
          simp only [read_a, read_b, bind_ok, bne_iff_ne, ne_eq, neq, not_false_eq_true, ↓reduceIte]
      · cases sk with
        | mk read_a read_b same =>
          simp only [read_a, read_b, bind_ok, bne_iff_ne, ne_eq, same, not_true_eq_false,
            ↓reduceIte, inc, rest]

/-- The effect lemma of `rate::same_prefix`. -/
theorem same_prefix_effect (a b : Array Std.U8 16#usize) (r : Bool) :
    responder.rate.same_prefix a b = ok r ↔
      LoopFirst 16#usize (SamePrefixSkip a b) (SamePrefixHit a b) true 0#usize r :=
  same_prefix_loop_iff a b 0#usize r

/-- `rate::same_prefix` decides exact equality of the two 16-byte arrays. -/
theorem same_prefix_eq (a b : Array Std.U8 16#usize) :
    responder.rate.same_prefix a b = ok (decide (a = b)) := by
  by_cases hab : a = b
  · subst hab
    simp only [decide_true]
    rw [same_prefix_effect]
    refine .none (fun j _ hlt => ?_)
    obtain ⟨x, hx⟩ := loopIndex_ok a j hlt
    exact .mk hx hx rfl
  · simp only [hab, decide_false]
    have hne : ∃ k : Nat, k < 16 ∧ a.val[k]? ≠ b.val[k]? := by
      by_contra hall
      push Not at hall
      apply hab
      have hval : a.val = b.val := by
        apply List.ext_getElem
        · rw [a.property, b.property]
        · intro k hk1 hk2
          have hk16 : k < 16 := by have := a.property; scalar_tac
          have h := hall k hk16
          rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] at h
          exact Option.some.inj h
      exact Std.Array.ext a b hval
    let P : Nat → Prop := fun k => k < 16 ∧ a.val[k]? ≠ b.val[k]?
    have hex : ∃ k, P k := hne
    classical
    let k0 := Nat.find hex
    have hk0 : P k0 := Nat.find_spec hex
    have hk0_min : ∀ m, m < k0 → ¬ P m := fun m hm => Nat.find_min hex hm
    let i0 : Std.Usize := UScalar.ofNat k0 (by scalar_tac)
    have hi0_val : i0.val = k0 := by simp [i0]
    have hi0_lt : i0.val < (16#usize : Std.Usize).val := by rw [hi0_val]; exact hk0.1
    obtain ⟨x, hx⟩ := loopIndex_ok a i0 hi0_lt
    obtain ⟨y, hy⟩ := loopIndex_ok b i0 hi0_lt
    have hxy : x ≠ y := by
      intro heq
      subst heq
      obtain ⟨h1, hx'⟩ := loopIndex_get hx
      obtain ⟨h2, hy'⟩ := loopIndex_get hy
      apply hk0.2
      rw [← hi0_val]
      have hl1 : i0.val < a.val.length := by rw [a.property]; exact h1
      have hl2 : i0.val < b.val.length := by rw [b.property]; exact h2
      rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2, ← hx', ← hy']
    rw [same_prefix_effect]
    refine .hit (i := i0) (by simp) hi0_lt (fun j _ hj => ?_) (.diff hx hy hxy)
    have hj_lt : j.val < (16#usize : Std.Usize).val := by omega
    obtain ⟨u, hu⟩ := loopIndex_ok a j hj_lt
    obtain ⟨v, hv⟩ := loopIndex_ok b j hj_lt
    have huv : u = v := by
      have hnp := hk0_min j.val (by omega)
      have hj16 : j.val < 16 := by scalar_tac
      have heq_opt : a.val[j.val]? = b.val[j.val]? := by
        by_contra hne_opt
        exact hnp ⟨hj16, hne_opt⟩
      obtain ⟨h1, hu'⟩ := loopIndex_get hu
      obtain ⟨h2, hv'⟩ := loopIndex_get hv
      have hl1 : j.val < a.val.length := by rw [a.property]; exact h1
      have hl2 : j.val < b.val.length := by rw [b.property]; exact h2
      rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2] at heq_opt
      rw [hu', hv']
      exact Option.some.inj heq_opt
    exact .mk hu hv huv

end DnsEffect.Responder.Rate
