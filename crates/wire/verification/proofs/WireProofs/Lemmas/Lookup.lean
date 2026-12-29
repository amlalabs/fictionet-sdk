module

public import FictionetCore
public import FictionetWire
public import NetworkSpec
public import WireProofs.Lemmas.Basic

@[expose] public section

/-! # Pure route-lookup definitions and lemmas

Pure definitions and lemmas for the route lookup in `network/src/lookup.rs`:
`Node`, `bitOf`, `child`, `portAt`, `walk`, `best`, `WellFormed`, `aligned`,
`widthOf`, `Routing`, and `treeOf`. Effect lemmas for the translated lookup
functions live in `WireProofs.Effect.Lookup`.
-/

open Aeneas Aeneas.Std
open fictionet_core

namespace NetLookup

abbrev Node := fictionet_wire.lookup.Node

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

/-- `u32::from` on a `u8` is the zero-extending cast `as u32`. -/
theorem from_u8 (x : U8) : core.convert.num.FromU32U8.from x = UScalar.cast .U32 x := rfl

/-- An IPv4 address sits in the top 32 bits of the 128-bit value the trees
read; an IPv6 address fills it. -/
def aligned : fictionet_core.addresses.Address → Nat
  | .V4 v => (core.num.U32.from_be_bytes v).val * 2 ^ 96
  | .V6 v => (core.num.U128.from_be_bytes v).val

/-- The bits of an address of each family. -/
def widthOf : fictionet_core.addresses.Address → Nat
  | .V4 _ => 32
  | .V6 _ => 128

abbrev Routing := fictionet_wire.lookup.Routing
  (Slice (fictionet_core.addresses.Cidr × Usize)) (Slice Node) (Slice Node)

/-- The tree of an address's family. -/
def treeOf (r : Routing) : fictionet_core.addresses.Address → List Node
  | .V4 _ => r.v4.val
  | .V6 _ => r.v6.val

end NetLookup
