module

public import FictionetCore
public import FictionetNetwork
public import NetworkSpec

@[expose] public section

/-! # The route lookup

Theorems about the Aeneas translation of `network/src/lookup.rs`, one per
translated function. A tree is the list of its nodes; `walk nodes x d` is
the node reached from the root by the first `d` bits of the 128-bit value
`x`, or `none` where the path leaves the tree. `find` returns the port of
the deepest node with one on the path (`best`).
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core

namespace NetLookup

abbrev Node := fictionet_network.lookup.Node

/-- Bit `i` of a 128-bit value, counting from its first bit. -/
def bitOf (x i : Nat) : Nat := x / 2 ^ (127 - i) % 2

/-- The child of node `n` after bit `b`, 0 when there is none. -/
def child (nodes : List Node) (n b : Nat) : Nat :=
  match nodes[n]? with
  | some nd => ((nd.next.val[b]?).map (·.val)).getD 0
  | none => 0

/-- The port of node `n`. -/
def portAt (nodes : List Node) (n : Nat) : Option Nat :=
  (nodes[n]?).bind (fun nd => nd.port.map (·.val))

/-- The node the first `d` bits of `x` lead to. -/
def walk (nodes : List Node) (x : Nat) : Nat → Option Nat
  | 0 => some 0
  | d + 1 => (walk nodes x d).bind fun n =>
      if child nodes n (bitOf x d) = 0 then none else some (child nodes n (bitOf x d))

/-- The port of the deepest node with one among the first `d` steps. -/
def best (nodes : List Node) (x : Nat) : Nat → Option Nat
  | 0 => portAt nodes 0
  | d + 1 =>
    match walk nodes x (d + 1) with
    | some n =>
      match portAt nodes n with
      | some p => some p
      | none => best nodes x d
    | none => best nodes x d

/-- Every child is a node of the tree, and there is a root. -/
def WellFormed (nodes : List Node) : Prop :=
  0 < nodes.length ∧ ∀ n b, n < nodes.length → child nodes n b < nodes.length

theorem walk_lt (nodes : List Node) (x : Nat) (hw : WellFormed nodes) :
    ∀ d n, walk nodes x d = some n → n < nodes.length := by
  intro d
  induction d with
  | zero => intro n h; simp [walk] at h; subst h; exact hw.1
  | succ d ih =>
    intro n h
    simp only [walk, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, h⟩ := h
    split at h
    · simp at h
    · simp at h; subst h; exact hw.2 m _ (ih m hm)

theorem best_of_none (nodes : List Node) (x : Nat) :
    ∀ k d, walk nodes x d = none → best nodes x (d + k) = best nodes x d := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro d h
    have hn : walk nodes x (d + k + 1) = none := by
      clear ih
      induction k with
      | zero => simp [walk, h]
      | succ k ih2 =>
        show walk nodes x ((d + k + 1) + 1) = none
        rw [walk, ih2]; rfl
    rw [show d + (k + 1) = (d + k) + 1 by omega]
    simp only [best, hn]
    exact ih d h

/-! ## One theorem per translated function -/

theorem bit_spec (aligned : U128) (at' : U32) (h : at'.val < 128) :
    fictionet_network.lookup.bit aligned at' ⦃ b => b.val = bitOf aligned.val at'.val ∧ b.val < 2 ⦄ := by
  unfold fictionet_network.lookup.bit
  step as ⟨i, hi⟩
  step as ⟨i1, hi1, _⟩
  step as ⟨i2, hi2, _⟩
  have hv : i2.val = aligned.val / 2 ^ (127 - at'.val) % 2 := by
    rw [hi2, UScalar.val_and, hi1, hi]
    simp only [Nat.shiftRight_eq_div_pow]
    have : (1#u128).val = 2 ^ 1 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  have hlt : i2.val < 2 := by rw [hv]; omega
  have hc : (UScalar.cast UScalarTy.Usize i2).val = i2.val := by
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have := System.Platform.numBits_eq
    rcases this with h | h <;> simp [UScalarTy.numBits, h] <;> omega
  rw [hc, hv]
  exact ⟨rfl, by omega⟩

theorem deeper_spec (b p : Option Usize) :
    fictionet_network.lookup.deeper b p = ok (match p with | some _ => p | none => b) := by
  unfold fictionet_network.lookup.deeper; cases p <;> rfl

theorem find_loop_spec (nodes : Slice Node) (aligned : U128) (width : U32) (hw : WellFormed nodes.val)
    (hwidth : width.val ≤ 128) :
    ∀ (k : Nat) (node : Usize) (b : Option Usize) (at' : U32), width.val - at'.val = k →
      at'.val ≤ width.val → walk nodes.val aligned.val at'.val = some node.val →
      b.map (·.val) = best nodes.val aligned.val at'.val →
      fictionet_network.lookup.find_loop nodes aligned width node b at' ⦃ r =>
        r.map (·.val) = best nodes.val aligned.val width.val ⦄ := by
  intro k
  induction k with
  | zero =>
    intro node b at' hk hle hwalk hb
    have he : at'.val = width.val := by omega
    rw [fictionet_network.lookup.find_loop, loop]
    simp only [fictionet_network.lookup.find_loop.body]
    have hc : ¬ at' < width := by scalar_tac
    simp only [hc, ↓reduceIte, bind_ok, spec_ok]
    rw [hb, he]
  | succ k ih =>
    intro node b at' hk hle hwalk hb
    have hc : at' < width := by scalar_tac
    rw [fictionet_network.lookup.find_loop, loop]
    simp only [fictionet_network.lookup.find_loop.body, hc, ↓reduceIte]
    have hnode := walk_lt nodes.val aligned.val hw _ _ hwalk
    step with bit_spec aligned at' (by scalar_tac) as ⟨i, hi, hi2⟩
    step as ⟨n, hn⟩
    have hlen2 : n.next.val.length = 2 := by simp
    step as ⟨c, hcv⟩
    have hchild : c.val = child nodes.val node.val (bitOf aligned.val at'.val) := by
      simp [child, List.getElem?_eq_getElem hnode, ← hn, hcv, ← hi,
        List.getElem?_eq_getElem (show i.val < n.next.val.length by omega)]
    have hstep : walk nodes.val aligned.val (at'.val + 1) =
        if c.val = 0 then none else some c.val := by
      simp [walk, hwalk, hchild]
    by_cases h0 : c = 0#usize
    · have hz : c.val = 0 := by rw [h0]; rfl
      simp only [h0, ↓reduceIte, bind_ok, spec_ok]
      rw [hb]
      have hnone : walk nodes.val aligned.val (at'.val + 1) = none := by simp [hstep, hz]
      have := best_of_none nodes.val aligned.val (width.val - (at'.val + 1)) (at'.val + 1) hnone
      rw [show at'.val + 1 + (width.val - (at'.val + 1)) = width.val by omega] at this
      rw [this]
      simp [best, hnone]
    · have hz : c.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      simp only [h0, ↓reduceIte]
      have hclt : c.val < nodes.val.length := by
        rw [hchild]; exact hw.2 _ _ hnode
      step as ⟨n1, hn1⟩
      rw [deeper_spec]
      simp only [bind_ok]
      step as ⟨at1, hat1⟩
      change fictionet_network.lookup.find_loop nodes aligned width c _ at1 ⦃ r =>
        r.map (·.val) = best nodes.val aligned.val width.val ⦄
      apply ih c _ at1 (by omega) (by omega)
      · rw [hat1, hstep]; simp [hz]
      · rw [hat1]
        simp only [best, hstep, hz, ↓reduceIte, portAt, List.getElem?_eq_getElem hclt,
          Option.bind_some, ← hn1]
        cases hp : n1.port <;> simp [hb]

theorem find_spec (nodes : Slice Node) (aligned : U128) (width : U32) (hw : WellFormed nodes.val)
    (hwidth : width.val ≤ 128) :
    fictionet_network.lookup.find nodes aligned width ⦃ r => r.map (·.val) = best nodes.val aligned.val width.val ⦄ := by
  unfold fictionet_network.lookup.find
  step as ⟨n, hn⟩
  apply find_loop_spec nodes aligned width hw hwidth _ 0#usize n.port 0#u32 rfl (by simp) (by simp [walk])
  simp [best, portAt, List.getElem?_eq_getElem hw.1, ← hn]

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  unfold alloc.vec.Vec.deref; exact Slice.from_val _ _

/-- `u128::from` on a `u32` is the zero-extending cast `as u128`. -/
theorem from_u32 (x : U32) : core.convert.num.FromU128U32.from x = UScalar.cast .U128 x := rfl

/-- `u32::from` on a `u8` is the zero-extending cast `as u32`. -/
theorem from_u8 (x : U8) : core.convert.num.FromU32U8.from x = UScalar.cast .U32 x := rfl

/-- An IPv4 address sits in the top 32 bits of the 128-bit value the trees
read; an IPv6 address fills it. -/
def aligned : fictionet_core.addresses.Address → Nat
  | .V4 v => v.val * 2 ^ 96
  | .V6 v => v.val

theorem port_for_spec (r : fictionet_network.lookup.Routing) (wanted : fictionet_core.addresses.Address)
    (h4 : WellFormed r.v4.val) (h6 : WellFormed r.v6.val) :
    fictionet_network.lookup.Routing.port_for r wanted ⦃ p => p.map (·.val) =
      match wanted with
      | .V4 _ => best r.v4.val (aligned wanted) 32
      | .V6 _ => best r.v6.val (aligned wanted) 128 ⦄ := by
  unfold fictionet_network.lookup.Routing.port_for
  cases wanted with
  | V4 v =>
    simp only [from_u32]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1, _⟩
    have hv : i1.val = v.val * 2 ^ 96 := by
      rw [hi1, hi]
      simp only [U32.cast_U128_val_eq, Nat.shiftLeft_eq]
      have := v.hBounds
      apply Nat.mod_eq_of_lt
      simp only [U128.size] at *
      scalar_tac
    step with find_spec (alloc.vec.Vec.deref r.v4) i1 32#u32 (by rw [deref_val]; exact h4) (by simp) as ⟨p, hp⟩
    rw [deref_val] at hp
    rw [hp, hv]; rfl
  | V6 v =>
    simp only
    step with find_spec (alloc.vec.Vec.deref r.v6) v 128#u32 (by rw [deref_val]; exact h6) (by simp) as ⟨p, hp⟩
    rw [deref_val] at hp
    rw [hp]; rfl

theorem leaf_wellFormed : WellFormed [fictionet_network.lookup.LEAF] := by
  refine ⟨by simp, fun n b hn => ?_⟩
  simp only [List.length_singleton] at hn
  simp [child, show n = 0 by omega, fictionet_network.lookup.LEAF, Array.repeat]
  rcases b with _ | _ | b <;> simp

theorem new_spec :
    fictionet_network.lookup.Routing.new ⦃ r => r.added.val = [] ∧ r.v4.val = [fictionet_network.lookup.LEAF] ∧
      r.v6.val = [fictionet_network.lookup.LEAF] ⦄ := by
  unfold fictionet_network.lookup.Routing.new
  step as ⟨v4, hv4⟩
  simp [hv4]

#print axioms find_spec
#print axioms port_for_spec
#print axioms new_spec

end NetLookup
