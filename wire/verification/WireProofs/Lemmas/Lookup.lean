module

public import FictionetCore
public import FictionetNetwork
public import NetworkSpec
public import WireProofs.Lemmas.Basic

@[expose] public section

/-! # The route lookup

Theorems about the Aeneas translation of `network/src/lookup.rs`, one per
translated function. A tree is the first `len` nodes of its memory; `walk nodes x d` is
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

/-- The tree is the first `len` nodes: there is a root, they are in the
memory, and every child of one of them is one of them. -/
def WellFormed (nodes : List Node) (len : Nat) : Prop :=
  0 < len ∧ len ≤ nodes.length ∧ ∀ n b, n < len → child nodes n b < len

theorem walk_lt {nodes : List Node} {len : Nat} (x : Nat) (hw : WellFormed nodes len) :
    ∀ d n, walk nodes x d = some n → n < len := by
  intro d
  induction d with
  | zero => intro n h; simp [walk] at h; subst h; exact hw.1
  | succ d ih =>
    intro n h
    simp only [walk, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, h⟩ := h
    split at h
    · simp at h
    · simp at h; subst h; exact hw.2.2 m _ (ih m hm)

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

theorem find_loop_spec (nodes : Slice Node) {len : Nat} (aligned : U128) (width : U32)
    (hw : WellFormed nodes.val len)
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
    have hnode := Nat.lt_of_lt_of_le (walk_lt aligned.val hw _ _ hwalk) hw.2.1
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
        rw [hchild]
        exact Nat.lt_of_lt_of_le (hw.2.2 _ _ (walk_lt aligned.val hw _ _ hwalk)) hw.2.1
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

theorem find_spec (nodes : Slice Node) {len : Nat} (aligned : U128) (width : U32)
    (hw : WellFormed nodes.val len)
    (hwidth : width.val ≤ 128) :
    fictionet_network.lookup.find nodes aligned width ⦃ r => r.map (·.val) = best nodes.val aligned.val width.val ⦄ := by
  unfold fictionet_network.lookup.find
  step as ⟨n, hn⟩
  apply find_loop_spec nodes aligned width hw hwidth _ 0#usize n.port 0#u32 rfl (by simp) (by simp [walk])
  simp [best, portAt, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hw.1 hw.2.1), ← hn]

/-- `u32::from` on a `u8` is the zero-extending cast `as u32`. -/
theorem from_u8 (x : U8) : core.convert.num.FromU32U8.from x = UScalar.cast .U32 x := rfl

/-- An IPv4 address sits in the top 32 bits of the 128-bit value the trees
read; an IPv6 address fills it. -/
def aligned : fictionet_core.addresses.Address → Nat
  | .V4 v => (core.num.U32.from_be_bytes v).val * 2 ^ 96
  | .V6 v => (core.num.U128.from_be_bytes v).val

theorem aligned_spec (a : fictionet_core.addresses.Address) :
    fictionet_network.lookup.aligned a ⦃ x => x.val = aligned a ⦄ := by
  unfold fictionet_network.lookup.aligned
  cases a with
  | V4 v =>
    simp only [lift, bind_ok]
    step as ⟨i1, hi1, _⟩
    rw [hi1]
    simp only [U32.cast_U128_val_eq, Nat.shiftLeft_eq, aligned]
    have := (core.num.U32.from_be_bytes v).hBounds
    apply Nat.mod_eq_of_lt
    simp only [U128.size] at *
    scalar_tac
  | V6 v => simp [aligned]

/-- The bits of an address of each family. -/
def widthOf : fictionet_core.addresses.Address → Nat
  | .V4 _ => 32
  | .V6 _ => 128

abbrev Routing := fictionet_network.lookup.Routing
  (Slice (fictionet_core.addresses.Prefix × Usize)) (Slice Node)

/-- The tree of an address's family. -/
def treeOf (r : Routing) : fictionet_core.addresses.Address → List Node
  | .V4 _ => r.v4.val
  | .V6 _ => r.v6.val

theorem port_for_spec (r : Routing) (wanted : fictionet_core.addresses.Address)
    (h4 : WellFormed r.v4.val r.v4_len.val) (h6 : WellFormed r.v6.val r.v6_len.val) :
    fictionet_network.lookup.Routing.port_for (NetBasic.asRef _) (NetBasic.asMut _)
      (NetBasic.asRef _) (NetBasic.asMut _) r wanted ⦃ p => p.map (·.val) =
      best (treeOf r wanted) (aligned wanted) (widthOf wanted) ⦄ := by
  unfold fictionet_network.lookup.Routing.port_for
  cases wanted with
  | V4 v =>
    simp only [NetBasic.asRef_ok, bind_ok, fictionet_network.lookup.width, lift]
    step with aligned_spec as ⟨x, hx⟩
    step with find_spec r.v4 x (core.convert.num.FromU32U8.from 32#u8) h4
      (by simp [core.convert.num.FromU32U8.from]; decide) as ⟨p, hp⟩
    rw [hp, hx]
    rfl
  | V6 v =>
    simp only [NetBasic.asRef_ok, bind_ok, fictionet_network.lookup.width, lift]
    step with aligned_spec as ⟨x, hx⟩
    step with find_spec r.v6 x (core.convert.num.FromU32U8.from 128#u8) h6
      (by simp [core.convert.num.FromU32U8.from]; decide) as ⟨p, hp⟩
    rw [hp, hx]
    rfl

#print axioms find_spec
#print axioms port_for_spec

end NetLookup
