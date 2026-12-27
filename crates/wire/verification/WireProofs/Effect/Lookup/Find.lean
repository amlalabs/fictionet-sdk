module

public import WireProofs.Lemmas.Lookup
import all FictionetNetwork.Groups.lookup_Node_LEAF
import all FictionetNetwork.Groups.lookup_Routing_port_for
import all FictionetNetwork.Groups.lookup_aligned
import all FictionetNetwork.Groups.lookup_bit
import all FictionetNetwork.Groups.lookup_deeper
import all FictionetNetwork.Groups.lookup_find_loop_body
import all FictionetNetwork.Groups.lookup_width

@[expose] public section

/-! # Effect lemmas for route lookup (`bit`, `deeper`, `find`, `aligned`, `port_for`)

Effect lemmas for the read side of `network/src/lookup.rs`, plus the leaf
accessor equations `leaf_child` and `leaf_port`.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core

namespace NetLookup

theorem leaf_next_get (i : Nat) :
    ((fictionet_network.lookup.Node.LEAF.next.val[i]?).map (·.val)).getD 0 = 0 := by
  simp only [fictionet_network.lookup.Node.LEAF, Array.repeat]
  rcases i with _ | _ | i <;> simp

theorem leaf_port_eq : fictionet_network.lookup.Node.LEAF.port = none := by
  simp [fictionet_network.lookup.Node.LEAF]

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
    (hw : WellFormed nodes.val len) (hwidth : width.val ≤ 128) :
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
    (hw : WellFormed nodes.val len) (hwidth : width.val ≤ 128) :
    fictionet_network.lookup.find nodes aligned width ⦃ r =>
      r.map (·.val) = best nodes.val aligned.val width.val ⦄ := by
  unfold fictionet_network.lookup.find
  step as ⟨n, hn⟩
  apply find_loop_spec nodes aligned width hw hwidth _ 0#usize n.port 0#u32 rfl (by simp)
    (by simp [walk])
  simp [best, portAt, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hw.1 hw.2.1), ← hn]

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

end NetLookup
