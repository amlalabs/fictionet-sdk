import IpLayer.Lemmas.V6.Base.WalkChainEqWalkAux
import IpLayer.Lemmas.V6.Field.DecodeFieldUnrecognized
import Ipv6Walk.Constants

/-! # IP layer proofs: V6 Field

the upper-layer search and the host rules' walk pass the headers the decoder's walk passes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6
open scoped Classical

section
open fictionet_proto_ip

/-- The upper-layer search goes on past an options or Routing header. -/
theorem chainUpperBy_past_extension {p : Slice U8} {bd : ipv6.Bounds} {nx n' : U8} {a a' : Usize}
    (hE : bd.end.val ≤ p.length) (hcext_v : nx.val = nhHopByHop ∨ nx.val = nhDestination ∨ nx.val = nhRouting)
    (ext : Ipv6Walk.ExtensionProps Ipv6Walk.C p bd nx n' a a') :
    chainUpperBy true nx.val a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) =
      chainUpperBy true n'.val a'.val (Ipv6Walk.seg (wire p.val) a'.val bd.end.val) := by
  have hE' : bd.end.val ≤ (wire p.val).length := by rw [wire_length]; exact hE
  have hseglen : (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length = bd.end.val - a.val :=
    Ipv6Walk.seg_length _ _ _ hE'
  have hseg_b : ∀ k, a.val + k < bd.end.val → byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) k = byteAt (wire p.val) (a.val + k) :=
    fun k hk => by rw [Ipv6Walk.byteAt_seg _ _ _ _]; simp [hk]
  have hnext_vals : a'.val = a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1)) ∧ n'.val = byteAt (wire p.val) a.val :=
    ⟨ext.next_at, ext.next_eq⟩
  have hle' := ext.inside
  have hfit_s : 8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1 ≤ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length := by
    rw [hseg_b 1 (by omega), hseglen]; omega
  have hdrop_s : (Ipv6Walk.seg (wire p.val) a.val bd.end.val).drop (8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) =
      Ipv6Walk.seg (wire p.val) a'.val bd.end.val := by
    rw [Ipv6Walk.seg_drop, hseg_b 1 (by omega), ← hnext_vals.1]
  have hb0_s : byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 0 = n'.val := by
    rw [hseg_b 0 (by omega), Nat.add_zero, hnext_vals.2]
  rw [chainUpperBy.eq_def]
  have h1 : ¬ (nx.val = nhNoNext ∨ nx.val = 50) := by rcases hcext_v with h | h | h <;> rw [h] <;> decide
  have h2 : nx.val = nhHopByHop ∨ nx.val = nhRouting ∨ nx.val = nhDestination ∨ nx.val = nhFragment ∨ nx.val = nhAuth := by
    rcases hcext_v with h | h | h <;> simp [h]
  have hnf : ¬ (nx.val = nhFragment ∧ be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 / 8 ≠ 0) := by
    intro ⟨h, _⟩; rcases hcext_v with h0 | h0 | h0 <;> (rw [h0] at h; cases h)
  have hnah : ¬ (true = false ∧ nx.val = nhAuth ∧ (extSize nx.val (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) < 12 ∨
      extSize nx.val (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) % 8 ≠ 0)) := by
    intro ⟨h, _⟩; cases h
  have hsz_e : extSize nx.val (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) =
      8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1 := by
    unfold extSize; rcases hcext_v with h | h | h <;> simp [h, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth]
  rw [v6_if_f h1, v6_if_t h2, v6_if_f (by omega : ¬ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length < 2),
    v6_if_f hnf, v6_if_f hnah, hsz_e, v6_dif_t hfit_s, hb0_s, hdrop_s,
    show a.val + (8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) = a'.val by
      rw [hseg_b 1 (by omega)]; exact hnext_vals.1.symm]
/-- The upper-layer search goes on past the Fragment header of a first fragment. -/
theorem chainUpperBy_past_fragment {p : Slice U8} {bd : ipv6.Bounds} {a at_f : Usize} (hE : bd.end.val ≤ p.length)
    (whole : Ipv6Walk.FragEndProps Ipv6Walk.C p bd a at_f) (ho0 : be16 (wire p.val) (a.val + 2) / 8 = 0) :
    chainUpperBy true nhFragment a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) =
      chainUpperBy true (byteAt (wire p.val) a.val) (a.val + 8) (Ipv6Walk.seg (wire p.val) (a.val + 8) bd.end.val) := by
  have hE' : bd.end.val ≤ (wire p.val).length := by rw [wire_length]; exact hE
  have hseglen : (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length = bd.end.val - a.val :=
    Ipv6Walk.seg_length _ _ _ hE'
  have hseg_b : ∀ k, a.val + k < bd.end.val → byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) k = byteAt (wire p.val) (a.val + k) :=
    fun k hk => by rw [Ipv6Walk.byteAt_seg _ _ _ _]; simp [hk]
  have ha8 := whole.header_fits
  have hbe2_s : be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 = be16 (wire p.val) (a.val + 2) := by
    rw [Ipv6Walk.be16_eq, Ipv6Walk.be16_eq, hseg_b 2 (by omega), hseg_b 3 (by omega)]
  have hb0_s : byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 0 = byteAt (wire p.val) a.val := by
    rw [hseg_b 0 (by omega), Nat.add_zero]
  have hdrop8 : (Ipv6Walk.seg (wire p.val) a.val bd.end.val).drop 8 = Ipv6Walk.seg (wire p.val) (a.val + 8) bd.end.val :=
    Ipv6Walk.seg_drop (wire p.val) a.val bd.end.val 8
  rw [chainUpperBy.eq_def]
  have hsz8 : extSize nhFragment (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) = 8 := rfl
  have hbe2_0 : be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 / 8 = 0 := by rw [hbe2_s]; exact ho0
  rw [v6_if_f (by decide : ¬ (nhFragment = nhNoNext ∨ nhFragment = 50)),
    v6_if_t (by simp : nhFragment = nhHopByHop ∨ nhFragment = nhRouting ∨ nhFragment = nhDestination ∨ nhFragment = nhFragment ∨ nhFragment = nhAuth),
    v6_if_f (by omega : ¬ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length < 2),
    v6_if_f (fun h : nhFragment = nhFragment ∧ be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 / 8 ≠ 0 => h.2 hbe2_0),
    v6_if_f (fun h : true = false ∧ nhFragment = nhAuth ∧ (extSize nhFragment (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) < 12 ∨ extSize nhFragment (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) % 8 ≠ 0) => by cases h.1),
    hsz8,
    v6_dif_t (by omega : 8 ≤ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length),
    hb0_s, hdrop8]

/-- The upper-layer search passes the headers the walk passes. -/
theorem chainUpperBy_passes {p : Slice U8} {bd : ipv6.Bounds} (hE : bd.end.val ≤ p.length)
    {nx m : U8} {a b f named : Usize} {first last : Bool}
    (way : Ipv6Walk.Passes Ipv6Walk.C p bd nx a f first m b named last) :
    chainUpperBy true nx.val a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) =
      chainUpperBy true m.val b.val (Ipv6Walk.seg (wire p.val) b.val bd.end.val) := by
  induction way with
  | here => rfl
  | extension kind ext _ ih => exact (chainUpperBy_past_extension hE (kind.imp_left And.left) ext).trans ih
  | atomic kind atom _ ih => rw [kind]; exact (chainUpperBy_past_atomic hE atom).trans ih

/-- A step past an extension header, against the receiver's options walk. -/
private theorem walk_match_frag_options (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (p : Slice U8) (bd : ipv6.Bounds) (hbd_le : bd.end.val ≤ p.length)
    (hbd_base : bd.base.val = v6PayloadLength (wire p.val)) (nx n' : U8) (a a' : Usize)
    (ext : Ipv6Walk.ExtensionProps Ipv6Walk.C p bd nx n' a a') (kind : nx.val ≠ nhRouting) :
    options (hostOf c e4 e6 g4 g6) (wire p.val) (multicast6 (destination6 (wire p.val))) (decide (nx.val = nhHopByHop))
      (8 + 8 * byteAt (wire p.val) (a.val + 1) - 2) (a.val + 2) (a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1))) = .ok := by
  have inside := ext.inside
  have pass := ext.options_pass kind
  have hlim := ext.options_limit kind
  have next : a'.val = a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1)) := ext.next_at
  rw [next] at inside pass hlim
  exact (walkOptions_ok_iff_options_ok c e4 e6 g4 g6 (wire p.val) (multicast6 (destination6 (wire p.val)))
    _ a.val bd.base.val hbd_base (8 + 8 * byteAt (wire p.val) (a.val + 1) - 2) (a.val + 2)
    (a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1))) (by rw [wire_length]; show _ ≤ p.length; omega) (by omega) (by omega)).mp ⟨pass, hlim⟩

/-- The host rules' walk passes the headers the decoder's walk passes, and stops at the same Fragment header. -/
theorem walk_follows (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (p : Slice U8) (bd : ipv6.Bounds) (at_f : Usize)
    (hno_mj : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧ v6ValidJumboField (wire p.val) = none))
    (hbd_le : bd.end.val ≤ p.length)
    (hbd_pay : bd.payload.val = v6PacketPayloadLength (wire p.val))
    (hbd_base : bd.base.val = v6PayloadLength (wire p.val))
    (hlim_eq : bd.end.val = limit6 (wire p.val))
    {nx m : U8} {a b f named : Usize} {fst last : Bool}
    (way : Ipv6Walk.Passes Ipv6Walk.C p bd nx a f fst m b named last) :
    ∀ fuel : Nat, m.val = nhFragment → Ipv6Walk.FragEndProps Ipv6Walk.C p bd b at_f →
      bd.end.val - a.val < fuel → (fst = true → nx.val = v6NextHeader (wire p.val) ∧ a.val = 40) →
      walk (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val)) (multicast6 (destination6 (wire p.val)))
        fuel nx.val a.val f.val fst = .fragment at_f.val named.val := by
  induction way with
  | @here nx a f fst =>
    intro fuel h44' whole hfl _
    obtain ⟨rfl, hpl65', ha8', hna', _, _, hz0'⟩ := whole
    change ¬ (be16 (wire p.val) (at_f.val + 2) / 8 = 0 ∧ ¬ be16 (wire p.val) (at_f.val + 2) % 2 = 1) at hna'
    cases fuel with
    | zero => omega
    | succ fl =>
      rw [walk]
      change nx.val = 44 at h44'
      have hpl_le' : ¬ payloadLength6 (wire p.val) > 65535 := by unfold payloadLength6; rw [← hbd_pay]; omega
      have hlim_ge' : ¬ limit6 (wire p.val) < at_f.val + 8 := by omega
      have hnot_0hbh : ¬ (be16 (wire p.val) (at_f.val + 2) / 8 = 0 ∧ byteAt (wire p.val) at_f.val = 0) :=
        fun ⟨ho0, h0⟩ => (hz0' ho0).1 h0
      have hnot_at : ¬ (be16 (wire p.val) (at_f.val + 2) / 8 = 0 ∧ be16 (wire p.val) (at_f.val + 2) % 2 = 0) :=
        fun ⟨ho0, hm0⟩ => hna' ⟨ho0, by omega⟩
      rw [h44', v6_if_f (by decide : ¬ (44 : Nat) = 59),
        v6_if_f (fun h : (44 : Nat) = 0 ∧ fst = false => by cases h.1),
        v6_if_t rfl, v6_if_f hpl_le', v6_if_f hlim_ge', v6_if_f hnot_0hbh, v6_if_f hnot_at]
  | @extension nx n' m a a' b f named fst last kind ext _ ih =>
    intro fuel hm whole hfl hfst
    have on : a'.val = a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1)) := ext.next_at
    have within := ext.inside
    cases fuel with
    | zero => omega
    | succ fl =>
      have hrec := ih fl hm whole (by omega) (fun h => by cases h)
      rw [walk]
      rcases kind with ⟨h0, hfst_t⟩ | h60 | h43
      · have h0' : nx.val = 0 := h0
        have hmj_f : (true && (0 == 0) && (v6PayloadLength (wire p.val) == 0) && (validJumbo6 (wire p.val)).isNone) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          by_cases hpl0 : v6PayloadLength (wire p.val) = 0
          · right
            cases hvj : validJumbo6 (wire p.val) with
            | none => exfalso; exact hno_mj ⟨hpl0, by rw [← (hfst hfst_t).1, h0']; rfl, by simp [validJumbo6] at hvj; exact hvj⟩
            | some _ => rfl
          · left; right; exact hpl0
        have pass := walk_match_frag_options c e4 e6 g4 g6 p bd hbd_le hbd_base nx n' a a' ext (by rw [h0']; decide)
        rw [h0', show decide ((0 : Nat) = nhHopByHop) = true from rfl] at pass
        have next : a'.val = a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1)) := ext.next_at
        have named : n'.val = byteAt (wire p.val) a.val := ext.next_eq
        have hext_step := And.intro next (And.intro named pass)
        have inside := ext.inside
        rw [h0', hfst_t, v6_if_f (by decide : ¬ (0 : Nat) = 59),
          v6_if_f (by decide : ¬ ((0 : Nat) = 0 ∧ true = false)),
          v6_if_f (by decide : ¬ (0 : Nat) = 44),
          v6_if_t (Or.inl rfl : (0 : Nat) = 0 ∨ (0 : Nat) = 60 ∨ (0 : Nat) = 43)]; dsimp only
        rw [hmj_f, v6_if_f (by decide : ¬ false = true),
          v6_if_f (by omega : ¬ limit6 (wire p.val) < a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1))),
          v6_if_f (by decide : ¬ (0 : Nat) = 43), show ((0 : Nat) == 0) = true from rfl,
          hext_step.2.2, v6_if_f (by decide : ¬ false = true), ← hext_step.1, ← hext_step.2.1]
        exact hrec
      · have h60' : nx.val = 60 := h60
        have pass := walk_match_frag_options c e4 e6 g4 g6 p bd hbd_le hbd_base nx n' a a' ext (by rw [h60']; decide)
        rw [h60', show decide ((60 : Nat) = nhHopByHop) = false from rfl] at pass
        have next : a'.val = a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1)) := ext.next_at
        have named : n'.val = byteAt (wire p.val) a.val := ext.next_eq
        have hext_step := And.intro next (And.intro named pass)
        have inside := ext.inside
        rw [h60', v6_if_f (by decide : ¬ (60 : Nat) = 59),
          v6_if_f (fun h : (60 : Nat) = 0 ∧ fst = false => by cases h.1),
          v6_if_f (by decide : ¬ (60 : Nat) = 44),
          v6_if_t (Or.inr (Or.inl rfl) : (60 : Nat) = 0 ∨ (60 : Nat) = 60 ∨ (60 : Nat) = 43)]; dsimp only
        rw [show ((60 : Nat) == 0) = false from rfl, Bool.and_false, Bool.false_and, Bool.false_and,
          v6_if_f (by decide : ¬ false = true),
          v6_if_f (by omega : ¬ limit6 (wire p.val) < a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1))),
          v6_if_f (by decide : ¬ (60 : Nat) = 43), hext_step.2.2, v6_if_f (by decide : ¬ false = true),
          ← hext_step.1, ← hext_step.2.1]
        exact hrec
      · have h43' : nx.val = 43 := h43
        have next : a'.val = a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1)) := ext.next_at
        have named : n'.val = byteAt (wire p.val) a.val := ext.next_eq
        have unused : byteAt (wire p.val) (a.val + 3) = 0 := ext.no_segments h43'
        have hrt_step := And.intro next (And.intro named unused)
        have inside := ext.inside
        rw [h43', v6_if_f (by decide : ¬ (43 : Nat) = 59),
          v6_if_f (fun h : (43 : Nat) = 0 ∧ fst = false => by cases h.1),
          v6_if_f (by decide : ¬ (43 : Nat) = 44),
          v6_if_t (Or.inr (Or.inr rfl) : (43 : Nat) = 0 ∨ (43 : Nat) = 60 ∨ (43 : Nat) = 43)]; dsimp only
        rw [show ((43 : Nat) == 0) = false from rfl, Bool.and_false, Bool.false_and, Bool.false_and,
          v6_if_f (by decide : ¬ false = true),
          v6_if_f (by omega : ¬ limit6 (wire p.val) < a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1))),
          v6_if_t rfl, v6_if_t hrt_step.2.2, ← hrt_step.1, ← hrt_step.2.1]
        exact hrec
  | @atomic nx n' m a a' b f named fst last h44 atom _ ih =>
    intro fuel hm whole hfl hfst
    have on := atom.next_at
    have within := atom.header_fits
    cases fuel with
    | zero => omega
    | succ fl =>
      have hrec := ih fl hm whole (by omega) (fun h => by cases h)
      rw [walk]
      have h44' : nx.val = 44 := h44
      have hat_step := atom
      have hnext : n'.val = byteAt (wire p.val) a.val := hat_step.next_eq
      rw [h44', v6_if_f (by decide : ¬ (44 : Nat) = 59),
        v6_if_f (fun h : (44 : Nat) = 0 ∧ fst = false => by cases h.1),
        v6_if_t rfl,
        v6_if_f (by unfold payloadLength6; rw [← hbd_pay]; have := hat_step.payload_le; omega : ¬ payloadLength6 (wire p.val) > 65535),
        v6_if_f (by have := hat_step.header_fits; omega : ¬ limit6 (wire p.val) < a.val + 8),
        v6_if_f (fun h : be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ byteAt (wire p.val) a.val = 0 => hat_step.next_nonzero h.2),
        v6_if_t ⟨hat_step.offset_zero, hat_step.more_clear⟩,
        ← hat_step.next_at, ← hnext]
      exact hrec

end

end IpLayerV6
