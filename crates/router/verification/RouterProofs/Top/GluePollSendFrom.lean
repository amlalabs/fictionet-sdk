import RouterProofs.Top.GluePollPot

/-! # Outcome-aware amortized `send_from` for Glue D

Proves `piece_more_ge_48` (plain 20-byte IPv4 packets advance by at least 48
octets per non-final fragment on links with MTU ≥ 68) and
`send_from_slotPot_amortized` (paying for plain IPv4 fragmentation via
`fragPot 48 560 1`, option-bearing IPv4 fragmentation via `fragPot 8 760 1`,
IPv6 single-shot `wrap` via `K_wrap6`, and first-time `Link::want` via the
`is_asked` credit `K_want`). -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.interface RouterAccept
open Counted (Bounded)

open RouterProofs.Effect.Places (placesMem)

open RouterProofs.Effect.Interface (PlacesLink PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

private theorem send_from_pad_le {T : Type _} (link : fictionet_core.layer.Header T)
    (end_ len : Usize) (s4 : Slice U8)
    (hlen : len = core.cmp.impls.OrdUsize.max end_ link.least)
    (hle : s4.length ≤ len.val - end_.val) (hleast : link.least.val ≤ 64) :
    s4.length ≤ 64 := by
  have hmax : len.val = max end_.val link.least.val := by
    rw [hlen]; exact core.cmp.impls.OrdUsize.max_val end_ link.least
  omega

private theorem usize_and_not7_ge_48 (x : Usize) (h48 : 48 ≤ x.val) :
    48 ≤ (x &&& ~~~ 7#usize).val := by
  have hnb : 3 ≤ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
  have hlt : x.val < 2 ^ UScalarTy.Usize.numBits := x.hBounds
  have h7 : (7#usize).val = 7 := by scalar_tac
  have hnot : (~~~ 7#usize).val = 2 ^ UScalarTy.Usize.numBits - 1 - 7 := by
    show (~~~ (7#usize).bv).toNat = _
    rw [BitVec.toNat_not]
    change 2 ^ UScalarTy.Usize.numBits - 1 - (7#usize).val = _
    rw [h7]
  have heq : 2 ^ UScalarTy.Usize.numBits - 1 - 7 =
      (2 ^ (UScalarTy.Usize.numBits - 3) - 1) * 8 := by
    have hp : 2 ^ UScalarTy.Usize.numBits = 2 ^ (UScalarTy.Usize.numBits - 3) * 8 := by
      rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add, Nat.sub_add_cancel hnb]
    have hpos : 1 ≤ 2 ^ (UScalarTy.Usize.numBits - 3) := Nat.one_le_pow _ _ (by decide)
    omega
  have hsub : (x &&& ~~~ 7#usize).val = x.val - x.val % 8 := by
    rw [UScalar.val_and, hnot, heq]
    have hs : x.val - x.val % 8 = (x.val / 8) * 8 := by omega
    rw [hs]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    match i with
    | 0 =>
      have h1 : (2 ^ (UScalarTy.Usize.numBits - 3) - 1) * 8 / 2 ^ 0 % 2 = 0 := by omega
      have h2 : x.val / 8 * 8 / 2 ^ 0 % 2 = 0 := by omega
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, h1, h2]; simp
    | 1 =>
      have h1 : (2 ^ (UScalarTy.Usize.numBits - 3) - 1) * 8 / 2 ^ 1 % 2 = 0 := by omega
      have h2 : x.val / 8 * 8 / 2 ^ 1 % 2 = 0 := by omega
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, h1, h2]; simp
    | 2 =>
      have h1 : (2 ^ (UScalarTy.Usize.numBits - 3) - 1) * 8 / 2 ^ 2 % 2 = 0 := by omega
      have h2 : x.val / 8 * 8 / 2 ^ 2 % 2 = 0 := by omega
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, h1, h2]; simp
    | k + 3 =>
      have hpow : 2 ^ (k + 3) = 2 ^ k * 8 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
      have hdiv : ∀ m, (m * 8) / 2 ^ (k + 3) = m / 2 ^ k := fun m => by rw [hpow, Nat.mul_div_mul_right _ _ (by decide)]
      have hmask : ((2 ^ (UScalarTy.Usize.numBits - 3) - 1) * 8).testBit (k + 3) = decide (k < UScalarTy.Usize.numBits - 3) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv, ← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_two_pow_sub_one]
      have hrhs : (x.val / 8 * 8).testBit (k + 3) = x.val.testBit (k + 3) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv, Nat.div_div_eq_div_mul, Nat.mul_comm 8, ← hpow, ← Nat.testBit_eq_decide_div_mod_eq]
      rw [hmask, hrhs]
      by_cases hlti : k + 3 < UScalarTy.Usize.numBits
      · rw [decide_eq_true (by omega : k < UScalarTy.Usize.numBits - 3), Bool.and_true]
      · have hx0 : x.val.testBit (k + 3) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [decide_eq_false (by omega : ¬ k < UScalarTy.Usize.numBits - 3), hx0, Bool.and_false]
  omega

private theorem piece_more_ge_48 (octets : Slice U8) (sent : Usize) (mtu : U32) (p : cuts.Piece)
    (hp : cuts.piece octets sent mtu = ok p) (hmore : p.more = true)
    (hhdr20 : p.header.val = 20) (hmtu68 : 68 ≤ mtu.val) :
    48 ≤ p.data.val := by
  unfold cuts.piece at hp
  obtain ⟨b0, _, hp1⟩ := Library.bind_ok_inv hp
  obtain ⟨ver, _, hp2⟩ := Library.bind_ok_inv hp1
  obtain ⟨hdr, _, hp3⟩ := Library.bind_ok_inv hp2
  obtain ⟨_, _, hp4⟩ := Library.bind_ok_inv hp3
  obtain ⟨left, _, hp5⟩ := Library.bind_ok_inv hp4
  simp only [Std.lift, Std.bind_ok] at hp5
  by_cases hcond : ((ver = 4#u8) && (left > core.num.Usize.saturating_sub (UScalar.cast .Usize mtu) hdr)) = true
  · rw [ite_eq_left hcond] at hp5
    obtain rfl := Library.ok_inj hp5
    dsimp only at hhdr20 ⊢
    have hsat : (core.num.Usize.saturating_sub (UScalar.cast .Usize mtu) hdr).val =
        (UScalar.cast .Usize mtu : Usize).val - hdr.val :=
      Library.usize_saturating_sub_val _ _
    have hcast : (UScalar.cast .Usize mtu : Usize).val = mtu.val := U32.cast_Usize_val_eq mtu
    exact usize_and_not7_ge_48 _ (by omega)
  · rw [ite_eq_right hcond] at hp5
    obtain rfl := Library.ok_inj hp5
    exact absurd hmore hcond

private theorem sendFromFragFixedCost_v4_le :
    Counted.sendFromFragFixedCost Counted.cuts.piece.cost
      fictionet_layer_link.Counted.Link.advance.cost Work.Interface.placesHeaderCost
      96 415 64 ≤ 760 := by
  have hh := placesHeaderCost_le
  unfold Counted.sendFromFragFixedCost; cost_norm
  revert hh; generalize Work.Interface.placesHeaderCost = h; intro hh; omega

private theorem sendFromFragFixedCost_plain_le :
    Counted.sendFromFragFixedCost Counted.cuts.piece.cost
      fictionet_layer_link.Counted.Link.advance.cost Work.Interface.placesHeaderCost
      96 195 64 ≤ 560 := by
  have hh := placesHeaderCost_le
  unfold Counted.sendFromFragFixedCost; cost_norm
  revert hh; generalize Work.Interface.placesHeaderCost = h; intro hh; omega

private theorem piece_header_eq (octs : Slice U8) (sent : Usize) (mtu : U32) (piece : cuts.Piece)
    (hpos0 : 0 < octs.length) (hpiece : cuts.piece octs sent mtu = ok piece) :
    piece.header.val = if octs.val[0]!.val / 16 = 4 then (octs.val[0]!.val % 16) * 4 else 0 := by
  unfold cuts.piece at hpiece
  obtain ⟨b0, hb0, p1⟩ := Library.bind_ok_inv hpiece
  obtain ⟨ver, hver, p2⟩ := Library.bind_ok_inv p1
  have hverV : ver.val = octs.val[0]!.val / 16 := by
    obtain ⟨x, hx, hxe⟩ := Library.ok_of_spec (Slice.index_usize_spec octs 0#usize hpos0)
    obtain rfl := Library.ok_inj (hb0.symm.trans hx)
    obtain ⟨y, hy, hyv, _⟩ := Library.ok_of_spec
      (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
    obtain rfl := Library.ok_inj (hver.symm.trans hy)
    rw [hyv, hxe, ← getElem!_pos octs.val (0#usize).val hpos0,
      show (0#usize : Usize).val = 0 from rfl, Nat.shiftRight_eq_div_pow]; rfl
  by_cases hv : octs.val[0]!.val / 16 = 4
  · have hv4u : ver = 4#u8 := UScalar.eq_of_val_eq (by rw [hverV, hv]; rfl)
    rw [ite_eq_left hv4u] at p2
    obtain ⟨hl, hhl, p3⟩ := Library.bind_ok_inv p2
    obtain ⟨hl', hhl', hhlv, _⟩ := Library.ok_of_spec (Effect.Header.ipv4_header_len_spec octs hpos0)
    obtain rfl := Library.ok_inj (hhl.symm.trans hhl')
    obtain ⟨_, _, p4⟩ := Library.bind_ok_inv p3
    obtain ⟨_, _, p5⟩ := Library.bind_ok_inv p4
    simp only [Std.lift, Std.bind_ok] at p5
    split at p5 <;> (obtain rfl := Library.ok_inj p5; simp only [hv, ↓reduceIte]; exact hhlv)
  · have hne4u : ver ≠ 4#u8 := fun h => hv (by rw [← hverV, h]; rfl)
    rw [ite_eq_right hne4u, Std.bind_ok] at p2
    obtain ⟨_, _, p3⟩ := Library.bind_ok_inv p2
    obtain ⟨_, _, p4⟩ := Library.bind_ok_inv p3
    simp only [Std.lift, Std.bind_ok] at p4
    split at p4 <;> (obtain rfl := Library.ok_inj p4; simp only [hv, ↓reduceIte]; rfl)

private theorem add23_assoc (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 : Nat) :
    a0 + (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + (a11 + (a12 + (a13 + (a14 + (a15 + (a16 + (a17 + (a18 + (a19 + (a20 + (a21 + a22))))))))))))))))))))) =
    (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16 + a17 + a18 + a19 + a20 + a21) + a22 := by omega
private theorem frag_step_arith {P1 P0 len s0 s1 d rem1 rem0 costF cstep kw D : Nat}
    (hstep : P1 + costF ≤ P0) (hround : cstep ≤ costF + d) (hs1 : s1 = s0 + d) (hle : s0 + d ≤ len)
    (hrem1 : rem1 = len - s1) (hrem0 : rem0 = len - s0) :
    (P1 + rem1 * 1 + kw + D) + cstep ≤ P0 + rem0 * 1 + kw + D := by omega
private theorem loop_step_ended_arith {potNext pot0 drop cstep cs43 ns : Nat}
    (hstep : potNext + cstep ≤ pot0) (hih : cs43 + drop ≤ potNext + ns) : (cstep + cs43) + drop ≤ pot0 + ns := by omega
private theorem loop_step_wait_arith {pot1 potNext pot0 cstep cs43 ns : Nat}
    (hstep : potNext + cstep ≤ pot0) (h1 : pot1 ≤ potNext) (h2 : cs43 + pot1 ≤ potNext + ns) :
    pot1 ≤ pot0 ∧ (cstep + cs43) + pot1 ≤ pot0 + ns := by omega
private theorem outer_ended_arith {c0 c2 c6 c7 k2 drop pot ns cap : Nat}
    (h0 : c0 = 1) (h2 : c2 ≤ k2) (h7 : c7 = 0)
    (hns : 1 + k2 + ns ≤ cap) (hcost : c6 + drop ≤ pot + ns) :
    (c0 + (c2 + (c6 + c7))) + drop ≤ pot + cap := by omega
private theorem outer_wait_arith {c0 c2 c6 c7 k2 pot1 pot0 ns cap : Nat}
    (h0 : c0 = 1) (h2 : c2 ≤ k2) (h7 : c7 = 0)
    (hns : 1 + k2 + ns ≤ cap) (h1 : pot1 ≤ pot0) (h2c : c6 + pot1 ≤ pot0 + ns) :
    pot1 ≤ pot0 ∧ (c0 + (c2 + (c6 + c7))) + pot1 ≤ pot0 + cap := by omega
private theorem final_v4_arith {c21 P rem kw D ns costF : Nat}
    (h1F : costF ≤ P) (hbound : c21 ≤ costF + rem) : c21 + D ≤ (P + rem * 1 + kw + D) + ns := by omega
private theorem final_non4_arith {c21 kw6 len kw D ns : Nat}
    (hbound : c21 ≤ (760 + kw6) + len) : c21 + D ≤ ((760 + kw6) + len + kw + D) + ns := by omega
private theorem nosend_ended_arith {c frag kw drop ns : Nat} (h : c ≤ ns) :
    c + drop ≤ (frag + kw + drop) + ns := by omega
private theorem nosend_wait_arith {c pot ns : Nat} (h : c ≤ ns) :
    pot ≤ pot ∧ c + pot ≤ pot + ns := ⟨Nat.le_refl _, by omega⟩
private theorem later_ended_arith {c c20 frag kw drop ns : Nat}
    (h : c ≤ ns + c20) (hw : c20 ≤ kw) : c + drop ≤ (frag + kw + drop) + ns := by omega
private theorem later_wait_arith {c c20 frag kw drop ns : Nat}
    (h : c ≤ ns + c20) (hw : c20 ≤ kw) :
    frag + 0 + drop ≤ frag + kw + drop ∧ c + (frag + 0 + drop) ≤ (frag + kw + drop) + ns := by omega
private theorem send_from_prefix_le {c0 c2 c4 c6 c8 c10 c12 c14 c16 c18 k0 k2 k4 k8 k10 k16 k18 : Nat}
    (h0 : c0 ≤ k0) (h2 : c2 ≤ k2) (h4 : c4 ≤ k4) (h6 : c6 = 1) (h8 : c8 ≤ k8)
    (h10 : c10 ≤ k10) (h12 : c12 = 0) (h14 : c14 = 0) (h16 : c16 ≤ k16) (h18 : c18 ≤ k18) :
    ∀ tail, c0 + (c2 + (c4 + (c6 + (c8 + (c10 + (c12 + (c14 + (c16 + (c18 + tail))))))))) ≤
      (1 + k0 + k2 + k4 + k8 + k10 + k16 + k18) + tail := by intro tail; omega
private theorem frag_tail_le {lhs c20 c22 c24 c26 c28 c30 c32 c34 c36 c38 c39
    k0 k2 k4 k8 k10 k16 k18 kw kw6 kwb kpad khas F d rem : Nat}
    (hpre : lhs ≤ (1 + k0 + k2 + k4 + k8 + k10 + k16 + k18) +
      (c20 + (c22 + (c24 + (c26 + (c28 + (c30 + (c32 + (c34 + (c36 + (c38 + c39)))))))))))
    (h20 : c20 = 0) (h22 : c22 = 0) (h24 : c24 = 0) (h26 : c26 = 1) (h28 : c28 ≤ kw + kw6)
    (h30 : c30 = 0) (h32 : c32 ≤ kwb + d) (h34 : c34 = 0) (h36 : c36 ≤ 1 + kpad)
    (h38 : c38 = 1) (h39 : c39 = 0) (hd : d ≤ rem)
    (hF : 3 + k0 + k2 + k4 + k8 + k10 + k16 + k18 + kw + kwb + (1 + kpad) + khas ≤ F) :
    lhs ≤ (F + kw6) + rem := by omega
private theorem frag_round_le
    {c0 c2 c4 c6 c8 c10 c12 c14 c16 c18 c20 c22 c24 c26 c28 c30 c32 c34 c36 c38 c40 c42
     k0 k2 k4 k8 k10 k16 k18 kw kwb kpad khas F d : Nat}
    (h0 : c0 ≤ k0) (h2 : c2 ≤ k2) (h4 : c4 ≤ k4) (h6 : c6 = 1) (h8 : c8 ≤ k8)
    (h10 : c10 ≤ k10) (h12 : c12 = 0) (h14 : c14 = 0) (h16 : c16 ≤ k16) (h18 : c18 ≤ k18)
    (h20 : c20 = 0) (h22 : c22 = 0) (h24 : c24 = 0) (h26 : c26 = 1) (h28 : c28 ≤ kw)
    (h30 : c30 = 0) (h32 : c32 ≤ kwb + d) (h34 : c34 = 0) (h36 : c36 ≤ 1 + kpad)
    (h38 : c38 = 1) (h40 : c40 = 0) (h42 : c42 ≤ khas)
    (hF : 3 + k0 + k2 + k4 + k8 + k10 + k16 + k18 + kw + kwb + (1 + kpad) + khas ≤ F) :
    c0 + c2 + c4 + c6 + c8 + c10 + c12 + c14 + c16 + c18 +
      c20 + c22 + c24 + c26 + c28 + c30 + c32 + c34 + c36 + c38 + c40 + c42 ≤ F + d := by omega
private theorem nosend_none_le {c0 c2 c4 c5 k0 k2 k4 k8 k10 k16 k18 kdef kw kres kask krf : Nat}
    (h0 : c0 ≤ k0) (h2 : c2 ≤ k2) (h4 : c4 ≤ k4) (h5 : c5 = 0) :
    c0 + (c2 + (c4 + c5)) ≤ 2 + k0 + k2 + k4 + k8 + k10 + k16 + k18 + kdef + kw + kres + kask + krf := by omega
private theorem nosend_def_tail {lhs c20 c22 c24 c26 ca cc cd k0 k2 k4 k8 k10 k16 k18 kdef kw kres kask krf : Nat}
    (hpre : lhs ≤ (1 + k0 + k2 + k4 + k8 + k10 + k16 + k18) + (c20 + (c22 + (c24 + (c26 + (ca + (cc + cd)))))))
    (h20 : c20 = 0) (h22 : c22 = 0) (h24 : c24 = 0) (h26 : c26 = 1) (ha : ca = 0) (hc : cc ≤ kdef) (hd : cd = 0) :
    lhs ≤ 2 + k0 + k2 + k4 + k8 + k10 + k16 + k18 + kdef + kw + kres + kask + krf := by omega
private theorem nosend_later_false_tail {lhs c20 c22 c23 k0 k2 k4 k8 k10 k16 k18 kdef kw kres kask krf : Nat}
    (hpre : lhs ≤ (1 + k0 + k2 + k4 + k8 + k10 + k16 + k18) + (c20 + (c22 + c23)))
    (h22 : c22 ≤ kres) (h23 : c23 = 0) :
    lhs ≤ (2 + k0 + k2 + k4 + k8 + k10 + k16 + k18 + kdef + kw + kres + kask + krf) + c20 := by omega
private theorem nosend_later_true_tail {lhs c20 c22 ca cb k0 k2 k4 k8 k10 k16 k18 kdef kw kres kask krf : Nat}
    (hpre : lhs ≤ (1 + k0 + k2 + k4 + k8 + k10 + k16 + k18) + (c20 + (c22 + (ca + cb))))
    (h22 : c22 ≤ kres) (ha : ca ≤ kask) (hb : cb = 0) :
    lhs ≤ (2 + k0 + k2 + k4 + k8 + k10 + k16 + k18 + kdef + kw + kres + kask + krf) + c20 := by omega
private theorem nosend_never_b_tail {lhs c19 k0 k2 k4 k8 k10 k16 k18 kdef kw kres kask krf : Nat}
    (hpre : lhs ≤ (1 + k0 + k2 + k4 + k8 + k10 + k16 + k18) + c19) (h19 : c19 = 0) :
    lhs ≤ 2 + k0 + k2 + k4 + k8 + k10 + k16 + k18 + kdef + kw + kres + kask + krf := by omega
private theorem nosend_never_old_tail {lhs ct cm cs ce k0 k2 k4 k8 k10 k16 k18 kdef kw kres kask krf : Nat}
    (hpre : lhs ≤ (1 + k0 + k2 + k4 + k8 + k10 + k16 + k18) + (ct + (cm + (cs + ce))))
    (htm : ct + cm ≤ kask) (hs : cs = 0) (he : ce = 0) :
    lhs ≤ 2 + k0 + k2 + k4 + k8 + k10 + k16 + k18 + kdef + kw + kres + kask + krf := by omega
private theorem nosend_never_false_tail {lhs ct cm cs c20 c21 k0 k2 k4 k8 k10 k16 k18 kdef kw kres kask krf : Nat}
    (hpre : lhs ≤ (1 + k0 + k2 + k4 + k8 + k10 + k16 + k18) + (ct + (cm + (cs + (c20 + c21)))))
    (htm : ct + cm ≤ kask) (hs : cs = 0) (h20 : c20 ≤ krf) (h21 : c21 = 0) :
    lhs ≤ 2 + k0 + k2 + k4 + k8 + k10 + k16 + k18 + kdef + kw + kres + kask + krf := by omega
private theorem nosend_never_true_tail {lhs ct cm cs c20 ca cb k0 k2 k4 k8 k10 k16 k18 kdef kw kres kask krf : Nat}
    (hpre : lhs ≤ (1 + k0 + k2 + k4 + k8 + k10 + k16 + k18) + (ct + (cm + (cs + (c20 + (ca + cb))))))
    (htm : ct + cm ≤ kask) (hs : cs = 0) (h20 : c20 ≤ krf) (ha : ca = 0) (hb : cb = 0) :
    lhs ≤ 2 + k0 + k2 + k4 + k8 + k10 + k16 + k18 + kdef + kw + kres + kask + krf := by omega

private theorem send_from_ports_inv {Ports Routes D : Type} {MTU : Usize}
    {portRoom : room.Room Ports (Port (Recorded D))}
    {routeRoom : room.Room Routes RouteBy}
    {portsIn : Ports → List (Port (Recorded D))}
    (hPorts : Keeps portRoom portsIn)
    {t : table.Table Ports Routes} {port : Usize} {used : interface.Used (Recorded D)}
    {back : Option (interface.Used (Recorded D)) → table.Table Ports Routes}
    {t2 : Recorded D} {l2 : PlacesLink}
    (hpmNat : table.Table.port_mut portRoom routeRoom t port = ok (some used, back))
    (hpinv : ∀ p ∈ portsIn t.ports, PortInv MTU p)
    (hpextra : ∀ p ∈ portsIn t.ports, ∀ u, p.used = some u → ExtraSettleInv u.link)
    (hlinv2 : PlacesLinkInv l2) (hextra2 : ExtraSettleInv l2) :
    ∀ p ∈ portsIn (back (some { used with device := t2, link := l2 })).ports,
      ∀ u, p.used = some u →
        (u.device_mtu.val ≤ MTU.val ∧ PlacesLinkInv u.link) ∧ ExtraSettleInv u.link := by
  intro p hp u hu
  obtain ⟨slP, _, cur, _, _, hslVal, hatOk, hpm3, hpmB⟩ :=
    Table.port_mut_spec hPorts routeRoom t port (fun sl' => at_mut_len_ok sl' port)
  obtain ⟨hcur3, hb3⟩ := Library.ok_pair_inj (hpmNat.symm.trans hpm3)
  obtain ⟨c1, b1, hok1, _, hb1⟩ := Effect.Interface.at_mut_ok slP port
  obtain ⟨_, hb1Eq⟩ := Library.ok_pair_inj (hatOk.symm.trans hok1)
  rw [hb3, (hpmB _).1, hb1Eq] at hp
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
  by_cases hjp : j = port.val
  · subst hjp
    have h1 := (hb1 (some { used with device := t2, link := l2 })).2.1
    rw [hj] at h1
    cases hg : slP.val[port.val]? with
    | none => rw [hg] at h1; cases h1
    | some prt0 =>
      rw [hg] at h1; dsimp only [Option.map] at h1
      have hprt0 : (portsIn t.ports)[port.val]? = some prt0 := by rw [← hslVal]; exact hg
      cases hpu0 : prt0.used with
      | none => rw [hpu0] at h1; obtain rfl := Option.some.inj h1.symm; cases hu
      | some u0 =>
        rw [hpu0] at h1; dsimp only [Option.getD] at h1
        obtain rfl := Option.some.inj h1.symm
        dsimp only at hu; obtain rfl := Option.some.inj hu
        have hu0eq : u0 = used := by
          have : cur = (portsIn t.ports)[port.val]?.bind (·.used) := by
            obtain ⟨c2, _, hok2, hc2, _⟩ := Effect.Interface.at_mut_ok slP port
            have hcc := (Library.ok_pair_inj (hatOk.symm.trans hok2)).1
            rw [hcc, hc2, hslVal]
          rw [hprt0, Option.bind_some, hpu0] at this
          exact Option.some.inj (this.symm.trans hcur3.symm)
        have hpi0 := hpinv prt0 (List.mem_of_getElem? hprt0) u0 hpu0
        exact ⟨⟨hu0eq ▸ hpi0.1, hlinv2⟩, hextra2⟩
  · rw [(hb1 _).2.2 j hjp, hslVal] at hj
    exact ⟨hpinv p (List.mem_of_getElem? hj) u hu, hpextra p (List.mem_of_getElem? hj) u hu⟩

/-- Exact per-slot amortized bound on `Router::send_from_loop` (works for BOTH
waiting slots and `at_hand`), tracking `slotPot` decrease and frame-preservation
outside `at_`. -/
theorem send_from_slotPot_amortized {Ports Routes Slots R D : Type} {MTU : Usize}
    {portRoom : room.Room Ports (Port (Recorded D))}
    {routeRoom : room.Room Routes RouteBy}
    {slotRoom : room.Room Slots (memory.Slot MTU)}
    {portsIn : Ports → List (Port (Recorded D))}
    {slotsIn : Slots → List (memory.Slot MTU)}
    {slots : Slots} {rule : rules.Rule R}
    {driver : fictionet_stack.device.Device D}
    {K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b : Nat}
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (hFrame : PlacesFrameWorkContract K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b)
    (hPlaces : PollPlacesContract)
    {s s1 : router.Router Ports Routes Slots R} {at_ : Usize} {held : memory.Held}
    {res : router.Sent} {c : Nat} {sl0 : memory.Slot MTU}
    (hs : PollReachInv portsIn slotsIn slots s)
    (hat_lt : at_.val < (slotsIn s.queue.slots).length)
    (hsl0 : (slotsIn s.queue.slots)[at_.val]? = some sl0)
    (hsl0_held : sl0.held = held)
    (hsl0_len : sl0.len.val ≤ MTU.val)
    (hvalid : WaitingSlotValid sl0)
    {allowFresh : Bool}
    (hrun : (Counted.router.Router.send_from portRoom routeRoom slotRoom rule (recording driver)
      s at_ held allowFresh).run = ok ((res, s1), c)) :
    (∃ sl1, (slotsIn s1.queue.slots)[at_.val]? = some sl1 ∧
      s1.queue.first = s.queue.first ∧ s1.queue.last = s.queue.last ∧
      s1.queue.free = s.queue.free ∧ s1.queue.at_hand = s.queue.at_hand ∧
      (slotsIn s1.queue.slots).length = (slotsIn s.queue.slots).length ∧
      sl1.next = sl0.next ∧
      (∀ j : Nat, j ≠ at_.val → (slotsIn s1.queue.slots)[j]? = (slotsIn s.queue.slots)[j]?) ∧
      match res with
      | .Ended _ => c + Counted.sendWaitingDropCost ≤ slotPot K_wrap6 K_want4 K_want6 sl0 +
          (if held.is_asked = false ∧ allowFresh = false then 240 else 186)
      | .Waits | .Blocked =>
        slotPot K_wrap6 K_want4 K_want6 sl1 ≤ slotPot K_wrap6 K_want4 K_want6 sl0 ∧
        c + slotPot K_wrap6 K_want4 K_want6 sl1 ≤ slotPot K_wrap6 K_want4 K_want6 sl0 +
          (if held.is_asked = false ∧ allowFresh = false then 240 else 186)
      | .Ask =>
        sl1 = sl0 ∧
        slotPot K_wrap6 K_want4 K_want6 sl1 ≤ slotPot K_wrap6 K_want4 K_want6 sl0 ∧
        c + slotPot K_wrap6 K_want4 K_want6 sl1 ≤ slotPot K_wrap6 K_want4 K_want6 sl0 + 186) := by
  have hF_v4 := sendFromFragFixedCost_v4_le
  have hF_plain := sendFromFragFixedCost_plain_le
  have hNS0 : 1 + Counted.table.Table.now_ms.cost +
      Counted.sendFromNoSendCost Counted.cuts.piece.cost
        fictionet_layer_link.Counted.Link.advance.cost Work.Interface.placesHeaderCost
        0 Work.Interface.placesResolvingCost 12 ≤ 186 := by
    have hh := placesHeaderCost_le
    have hr := placesResolvingCost_le
    unfold Counted.sendFromNoSendCost; cost_norm; omega
  have hNS0_ask : 1 + Counted.table.Table.now_ms.cost +
      (Counted.sendFromNoSendCost Counted.cuts.piece.cost
        fictionet_layer_link.Counted.Link.advance.cost Work.Interface.placesHeaderCost
        0 Work.Interface.placesResolvingCost 12 + Work.Interface.placesResolvingCost) ≤ 240 := by
    have hr := placesResolvingCost_le; omega
  unfold Counted.router.Router.send_from at hrun
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 := pollRunTickInv h0
  obtain ⟨ms, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  have hc2 := (Counted.table.Table.now_ms.bounded portRoom routeRoom s.table).run_le h2
  cases hhop : held.hop with
  | Host =>
    rw [hhop] at h3
    obtain ⟨heq, hc3⟩ := pollRunPureInv h3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    refine ⟨sl0, hsl0, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_⟩
    have h186 : 186 ≤ (if held.is_asked = false ∧ allowFresh = false then 240 else 186) := by split <;> omega
    unfold slotPot; omega
  | Port port nh =>
    rw [hhop] at h3
    obtain ⟨⟨res1, t1, q1⟩, c6, c7, h6, h7, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
    obtain ⟨heq, hc7⟩ := pollRunPureInv h7
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    let nsBase := Counted.sendFromNoSendCost Counted.cuts.piece.cost
      fictionet_layer_link.Counted.Link.advance.cost Work.Interface.placesHeaderCost
      0 Work.Interface.placesResolvingCost 12
    let nsCap := nsBase + if held.is_asked = false ∧ allowFresh = false then Work.Interface.placesResolvingCost else 0
    have hloop : ∀ (t : table.Table Ports Routes) (q : queue.Queue Slots) (sent : Usize)
        (sl : memory.Slot MTU) (rL : router.Sent) (t' : table.Table Ports Routes)
        (q' : queue.Queue Slots) (cL : Nat),
        (∀ p ∈ portsIn t.ports, PortInv MTU p) →
        (∀ p ∈ portsIn t.ports, ∀ u, p.used = some u → ExtraSettleInv u.link) →
        (slotsIn q.slots).length = (slotsIn s.queue.slots).length →
        (slotsIn q.slots)[at_.val]? = some sl →
        sl.octets = sl0.octets → sl.len = sl0.len → sl.next = sl0.next →
        sl.held.sent = sent → sl.held.is_asked = held.is_asked →
        (sl0.octets.val[0]!.val / 16 = 4 → (sl0.octets.val[0]!.val % 16) * 4 + sent.val ≤ sl0.len.val) →
        (sl0.octets.val[0]!.val / 16 ≠ 4 → sent.val = 0) →
        (Counted.router.Router.send_from_loop portRoom routeRoom slotRoom (recording driver)
          t q at_ held.is_asked allowFresh s.table.now ms port nh sent).run = ok ((rL, t', q'), cL) →
        ∃ sl1, (slotsIn q'.slots)[at_.val]? = some sl1 ∧
          q'.first = q.first ∧ q'.last = q.last ∧ q'.free = q.free ∧ q'.at_hand = q.at_hand ∧
          (slotsIn q'.slots).length = (slotsIn q.slots).length ∧ sl1.next = sl.next ∧
          (∀ j : Nat, j ≠ at_.val → (slotsIn q'.slots)[j]? = (slotsIn q.slots)[j]?) ∧
          match rL with
          | .Ended _ =>
            cL + Counted.sendWaitingDropCost ≤ slotPot K_wrap6 K_want4 K_want6 sl + nsCap
          | .Waits | .Blocked =>
            slotPot K_wrap6 K_want4 K_want6 sl1 ≤ slotPot K_wrap6 K_want4 K_want6 sl ∧
            cL + slotPot K_wrap6 K_want4 K_want6 sl1 ≤ slotPot K_wrap6 K_want4 K_want6 sl + nsCap
          | .Ask =>
            sent = 0#usize ∧ sl1 = sl ∧
            slotPot K_wrap6 K_want4 K_want6 sl1 ≤ slotPot K_wrap6 K_want4 K_want6 sl ∧
            cL + slotPot K_wrap6 K_want4 K_want6 sl1 ≤ slotPot K_wrap6 K_want4 K_want6 sl + nsBase := by
      intro t q sent
      generalize hk : sl0.len.val - sent.val = k
      induction k using Nat.strong_induction_on generalizing t q sent with
      | _ k ih =>
        subst hk
        intro sl rL t' q' cL hpinv hpextra hqlen hget hso hslen hsnext hsent_eq hisa_eq hv4s hnon4s hrl
        rw [Counted.router.Router.send_from_loop.eq_def] at hrl
        obtain ⟨sA, cs0, cs1, hs0, hs1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrl
        have hcs0 := (Counted.queue.Queue.slot.bounded slotRoom q at_).run_le hs0
        have hsAeq : sA = sl := by
          have hnat := (Counted.queue.Queue.slot.erase slotRoom q at_ sA).mpr ⟨cs0, hs0⟩
          have hsp := Queue.slot_spec hSlots q at_ (by omega)
          have h1 := Library.ok_inj (hnat.symm.trans hsp)
          have h2 := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hget)
          exact h1.trans h2
        subst sA
        obtain ⟨octs, cs2, cs3, hs2, hs3, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs1
        have hcs2 := (Counted.memory.Slot.impl.octets.bounded sl).run_le hs2
        have hoctsNat := (Counted.memory.Slot.impl.octets.erase sl octs).mpr ⟨cs2, hs2⟩
        obtain ⟨octs0, hocts0, hoctsVal, hoctsLen⟩ := Effect.Memory.slot_octets_ok sl (hslen ▸ hsl0_len)
        obtain rfl := Library.ok_inj (hoctsNat.symm.trans hocts0)
        have hslenV : sl.len.val = sl0.len.val := congrArg UScalar.val hslen
        have hlenV : octs.length = sl0.len.val := by rw [hoctsLen, hslen]
        obtain ⟨⟨o, back⟩, cs4, cs5, hs4, hs5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs3
        have hcs4 := (Counted.table.Table.port_mut.bounded portRoom routeRoom t port).run_le hs4
        have hpmNat := (Counted.table.Table.port_mut.erase portRoom routeRoom t port (o, back)).mpr ⟨cs4, hs4⟩
        cases o with
        | none =>
          obtain ⟨heq, hcs5⟩ := pollRunPureInv hs5
          obtain ⟨rfl, heq2⟩ := Prod.mk.inj heq; obtain ⟨_, rfl⟩ := Prod.mk.inj heq2
          refine ⟨sl, hget, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_⟩
          unfold slotPot
          exact nosend_ended_arith (Nat.le_trans (nosend_none_le hcs0 hcs2 hcs4 hcs5) (Nat.le_add_right _ _))
        | some used =>
          obtain ⟨hlinkU, hextraU⟩ : PlacesLinkInv used.link ∧ ExtraSettleInv used.link := by
            obtain ⟨slP, _, cur, _, _, hslVal, hatOk, hpm2, _⟩ :=
              Table.port_mut_spec hPorts routeRoom t port (fun sl' => at_mut_len_ok sl' port)
            obtain ⟨hcurEq, _⟩ := Library.ok_pair_inj (hpmNat.symm.trans hpm2)
            obtain ⟨c1, _, hok1, hc1, _⟩ := Effect.Interface.at_mut_ok slP port
            obtain ⟨hc1Eq, _⟩ := Library.ok_pair_inj (hatOk.symm.trans hok1)
            have huEq : some used = ((portsIn t.ports)[port.val]?).bind (·.used) := by
              rw [hcurEq, hc1Eq, hc1, hslVal]
            cases hg : (portsIn t.ports)[port.val]? with
            | none => rw [hg] at huEq; cases huEq
            | some prt =>
              rw [hg, Option.bind_some] at huEq
              exact ⟨(hpinv prt (List.mem_of_getElem? hg) used huEq.symm).2,
                hpextra prt (List.mem_of_getElem? hg) used huEq.symm⟩
          obtain ⟨_, cs6, cs7, hs6, hs7, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs5
          have hcs6 := pollRunTickInv hs6
          obtain ⟨mtu, cs8, cs9, hs8, hs9, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs7
          have hcs8 := (Counted.interface.Used.mtu.bounded used nh).run_le hs8
          have hmtuNat := (Counted.interface.Used.mtu.erase used nh mtu).mpr ⟨cs8, hs8⟩
          obtain ⟨piece, cs10, cs11, hs10, hs11, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs9
          have hcs10 := (Counted.cuts.piece.bounded octs sent mtu).run_le hs10
          have hpieceNat := (Counted.cuts.piece.erase octs sent mtu piece).mpr ⟨cs10, hs10⟩
          have hpos0 : 0 < octs.length := by rw [hoctsLen, hslen]; exact hvalid.len_pos
          have hb0eq : octs.val[0]! = sl0.octets.val[0]! := by
            rw [hoctsVal, hso]; simp only [List.getElem!_eq_getElem?_getD]
            rw [List.getElem?_take_of_lt (by rw [← hoctsLen]; exact hpos0)]
          obtain ⟨piece0, hpiece0, hpPost⟩ := Cuts.piece_ok octs sent mtu hpos0
            (fun hv4 => by
              obtain ⟨hl, hhl, hhlv, _⟩ := Library.ok_of_spec (Effect.Header.ipv4_header_len_spec octs hpos0)
              refine ⟨hl, hhl, ?_⟩; rw [hhlv, hb0eq, hoctsLen, hslen]; exact hv4s (hb0eq ▸ hv4))
            (fun hne4 => by have := hnon4s (hb0eq ▸ hne4); omega)
          obtain rfl := Library.ok_inj (hpieceNat.symm.trans hpiece0)
          obtain ⟨i1, cs12, cs13, hs12, hs13, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs11
          have hcs12 := (pollRunLiftInv hs12).2
          obtain ⟨i2, cs14, cs15, hs14, hs15, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs13
          have hcs14 := (pollRunLiftInv hs14).2
          obtain ⟨l, cs16, cs17, hs16, hs17, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs15
          have hcs16 := (fictionet_layer_link.Counted.Link.advance.bounded placesMem used.link ms).run_le hs16
          have hlNat := (fictionet_layer_link.Counted.Link.advance.erase placesMem used.link ms l).mpr ⟨cs16, hs16⟩
          have hlinkL : PlacesLinkInv l := Effect.Interface.places_advance_inv hlinkU hlNat
          have hextraL : ExtraSettleInv l := places_advance_extra_inv hextraU hlNat
          obtain ⟨⟨s1h, l1⟩, cs18, cs19, hs18, hs19, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs17
          have hcs18 := (Work.Interface.places_header_work l { next_hop := nh, bytes := i2, tos := 0#u8 }
            hlinkL.neighbours_used_le hlinkL.broadcasts_len_le).run_le hs18
          have hhdrNat := (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header.erase
            placesMem l { next_hop := nh, bytes := i2, tos := 0#u8 } (s1h, l1)).mpr ⟨cs18, hs18⟩
          obtain ⟨s1h0, l10, hhdr0, hlinkL1, hextraL1, _, hwrap0⟩ :=
            hPlaces.header_wrap_ok l { next_hop := nh, bytes := i2, tos := 0#u8 } hlinkL hextraL
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hhdrNat.symm.trans hhdr0))
          have hpre := send_from_prefix_le hcs0 hcs2 hcs4 hcs6 hcs8 hcs10 hcs12 hcs14 hcs16 hcs18
          cases s1h with
          | Now link =>
            obtain ⟨_, hleast64, _⟩ := hwrap0 link rfl
            obtain ⟨i3, cs20, cs21, hs20, hs21, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs19
            have hcs20 := (pollRunLiftInv hs20).2
            obtain ⟨end_, cs22, cs23, hs22, hs23, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs21
            have hcs22 := (pollRunLiftInv hs22).2
            obtain ⟨len, cs24, cs25, hs24, hs25, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs23
            obtain ⟨hlenEq, hcs24⟩ := pollRunLiftInv hs24
            have hlenVal : len = core.cmp.impls.OrdUsize.max end_ link.least := (Library.ok_inj hlenEq).symm
            obtain ⟨⟨o1, tback⟩, cs26, cs27, hs26, hs27, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs25
            have hcs26 := (pollRunStorageInv hs26).2
            cases o1 with
            | none =>
              obtain ⟨_, ca, cb, ha, hb, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs27
              have hca := (pollRunLiftInv ha).2
              obtain ⟨l2, cc, cd, hc, hd, rfl⟩ := _root_.Counted.run_bind_inv_explicit hb
              have hcc := (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred.bounded
                placesMem l1 ms).run_le hc
              obtain ⟨heq, hcd⟩ := pollRunPureInv hd
              obtain ⟨rfl, heq2⟩ := Prod.mk.inj heq; obtain ⟨_, rfl⟩ := Prod.mk.inj heq2
              refine ⟨sl, hget, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_⟩
              exact nosend_wait_arith (Nat.le_trans (nosend_def_tail (hpre _) hcs20 hcs22 hcs24 hcs26 hca hcc hcd) (Nat.le_add_right _ _))
            | some out =>
              dsimp only at hs27
              split at hs27
              · obtain ⟨⟨l2, out1⟩, cs28, cs29, hs28, hs29, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs27
                have hcs28_v4 : ∀ a, nh = .V4 a → cs28 ≤ 96 := fun a ha => by
                  rw [ha] at hs28; exact (places_wrap_v4_work l1 ms a i2 out hlinkL1).run_le hs28
                have hcs28_any : cs28 ≤ 96 + K_wrap6 := by
                  cases nh with
                  | V4 a => have := hcs28_v4 a rfl; omega
                  | V6 a => have := (hFrame.wrap_v6_work l1 ms a i2 out hlinkL1).run_le hs28; omega
                obtain ⟨⟨s2, ib1⟩, cs30, cs31, hs30, hs31, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs29
                obtain ⟨hs2ok, hcs30⟩ := pollRunLiftInv hs30
                have hs2len : s2.length ≤ piece.header.val + piece.data.val := by
                  have h1 := (_root_.Counted.len_index_mut_range hs2ok).1
                  dsimp only at h1
                  have hi3v : i3.val = link.len.val + piece.header.val := Library.add_val (pollRunLiftInv hs20).1
                  have hendv : end_.val = i3.val + piece.data.val := Library.add_val (pollRunLiftInv hs22).1
                  omega
                obtain ⟨s3, cs32, cs33, hs32, hs33, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs31
                have hhdr_eq : piece.header.val =
                    if octs.val[0]!.val / 16 = 4 then (octs.val[0]!.val % 16) * 4 else 0 :=
                  piece_header_eq octs sent mtu piece hpos0 hpieceNat
                have hhdr60 : piece.header.val ≤ 60 := by
                  rw [hhdr_eq]; split
                  · have : octs.val[0]!.val % 16 < 16 := Nat.mod_lt _ (by decide); omega
                  · omega
                have hendP : Counted.EndOfRunProgress 60 :=
                  Counted.endOfRunProgress_of_spec (fun hdr j hb hlt => by
                    obtain ⟨e, he, h1, h2⟩ := Library.ok_of_spec
                      (Effect.Options.end_of_progress hdr j hlt (by scalar_tac))
                    exact ⟨e, he, h1, h2⟩)
                have hcs32_gen : cs32 ≤ 415 + piece.data.val := by
                  have hw := (Counted.cuts.write.work hendP octs piece s2 hhdr60).run_le hs32
                  omega
                have hcs32_plain : piece.header.val = 20 → cs32 ≤ 195 + piece.data.val := fun hh20 => by
                  have hw := (Counted.cuts.write.work hendP octs piece s2 hhdr60).run_le hs32
                  omega
                obtain ⟨⟨s4, ib2⟩, cs34, cs35, hs34, hs35, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs33
                obtain ⟨hs4ok, hcs34⟩ := pollRunLiftInv hs34
                have hs4len : s4.length ≤ 64 := by
                  have h1 := (_root_.Counted.len_index_mut_range hs4ok).1
                  dsimp only at h1
                  exact send_from_pad_le link end_ len s4 hlenVal (by omega) hleast64
                obtain ⟨s5, cs36, cs37, hs36, hs37, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs35
                have hcs36 : cs36 ≤ 1 + 64 := by
                  have hf := (Bounded.fill core.clone.CloneU8 s4 0#u8).run_le hs36; omega
                obtain ⟨t2, cs38, cs39, hs38, hs39, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs37
                have hcs38 := (pollRunStorageInv hs38).2
                cases hm : piece.more with
                | false =>
                  rw [hm] at hs39; simp only [Bool.false_eq_true, ↓reduceIte] at hs39
                  obtain ⟨heq, hcs39⟩ := pollRunPureInv hs39
                  obtain ⟨rfl, heq2⟩ := Prod.mk.inj heq; obtain ⟨_, rfl⟩ := Prod.mk.inj heq2
                  refine ⟨sl, hget, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_⟩
                  have hdata_le : piece.data.val ≤ sl.len.val - sent.val := by
                    have := hpPost.start_eq; have := hpPost.within; omega
                  unfold slotPot slotFragPot Counted.fragPot isPlainV4Slot isV4Slot
                  by_cases hv4 : sl.octets.val[0]!.val / 16 = 4
                  · obtain ⟨a4, ha4⟩ := hvalid.v4_hop_v4 (hso ▸ hv4) port nh
                      ((congrArg memory.Held.hop hsl0_held).trans hhop)
                    have hc28 := hcs28_v4 a4 ha4
                    by_cases hp20 : (sl.octets.val[0]!.val % 16) * 4 = 20
                    · simp only [hv4, hp20, and_self, decide_true, ↓reduceIte, hsent_eq]
                      have hph20 : piece.header.val = 20 := by
                        rw [hhdr_eq, hb0eq, ← hso]; simp only [hv4, hp20, ↓reduceIte]
                      have hcs32p := hcs32_plain hph20
                      have h1F : 560 ≤ ((sl.len.val - sent.val) / 48 + 1) * 560 := by
                        have := Nat.mul_le_mul_right 560 (Nat.le_add_left 1 ((sl.len.val - sent.val) / 48))
                        rwa [Nat.one_mul] at this
                      exact final_v4_arith h1F (frag_tail_le (kw := 96) (kw6 := 0) (hpre _) hcs20 hcs22 hcs24 hcs26
                        hc28 hcs30 hcs32p hcs34 hcs36 hcs38 hcs39 hdata_le hF_plain)
                    · simp only [hv4, hp20, and_false, decide_false, decide_true,
                        Bool.false_eq_true, ↓reduceIte, hsent_eq]
                      have h1F : 760 ≤ ((sl.len.val - sent.val) / 8 + 1) * 760 := by
                        have := Nat.mul_le_mul_right 760 (Nat.le_add_left 1 ((sl.len.val - sent.val) / 8))
                        rwa [Nat.one_mul] at this
                      exact final_v4_arith h1F (frag_tail_le (kw := 96) (kw6 := 0) (hpre _) hcs20 hcs22 hcs24 hcs26
                        hc28 hcs30 hcs32_gen hcs34 hcs36 hcs38 hcs39 hdata_le hF_v4)
                  · simp only [hv4, false_and, decide_false, Bool.false_eq_true, ↓reduceIte]
                    have hs0z : sent.val = 0 := hnon4s (hso ▸ hv4)
                    rw [hsent_eq, hs0z]; simp only [↓reduceIte]
                    exact final_non4_arith (frag_tail_le (hpre _) hcs20 hcs22 hcs24 hcs26
                      hcs28_any hcs30 hcs32_gen hcs34 hcs36 hcs38 hcs39 (by omega) hF_v4)
                | true =>
                  rw [hm] at hs39; simp only [↓reduceIte] at hs39
                  have hv4o : octs.val[0]!.val / 16 = 4 := hpPost.v4_more hm
                  have hv4s0 : sl0.octets.val[0]!.val / 16 = 4 := hb0eq ▸ hv4o
                  have hv4sl : sl.octets.val[0]!.val / 16 = 4 := hso.symm ▸ hv4s0
                  obtain ⟨a4, ha4⟩ := hvalid.v4_hop_v4 hv4s0 port nh
                    ((congrArg memory.Held.hop hsl0_held).trans hhop)
                  have hc28 := hcs28_v4 a4 ha4
                  have hmtu68 : 68 ≤ mtu.val := by
                    unfold interface.Used.mtu at hmtuNat; rw [ha4] at hmtuNat
                    obtain rfl := Library.ok_inj hmtuNat; exact hlinkU.device_mtu_min
                  have h8 : 8 ≤ piece.data.val := hpPost.more_pos hm (by omega)
                  have hsumLe : sent.val + piece.data.val ≤ sl0.len.val := by
                    have := hpPost.start_eq; have := hpPost.within; omega
                  obtain ⟨sent1, cs40, cs41, hs40, hs41, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs39
                  obtain ⟨hsent1ok, hcs40⟩ := pollRunLiftInv hs40
                  have hsent1v : sent1.val = sent.val + piece.data.val := Library.add_val hsent1ok
                  obtain ⟨q1, cs42, cs43, hs42, hs43, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs41
                  have hcs42 := (Counted.queue.Queue.has_sent.bounded slotRoom q at_ sent1).run_le hs42
                  have hhsNat := (Counted.queue.Queue.has_sent.erase slotRoom q at_ sent1 q1).mpr ⟨cs42, hs42⟩
                  obtain ⟨q1', hhs', hslots1, hfst1, hlst1, hfr1, hah1⟩ := Queue.has_sent_spec hSlots q at_ sent1 (by omega)
                  obtain rfl := Library.ok_inj (hhsNat.symm.trans hhs')
                  have hpinvBoth' : ∀ p ∈ portsIn (back (some { used with device := t2, link := l2 })).ports,
                      ∀ u, p.used = some u →
                        (u.device_mtu.val ≤ MTU.val ∧ PlacesLinkInv u.link) ∧ ExtraSettleInv u.link := by
                    obtain ⟨hlinv2, hextra2⟩ : PlacesLinkInv l2 ∧ ExtraSettleInv l2 := by
                      have hwrNat := (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap.erase
                        placesMem l1 ms { next_hop := nh, bytes := i2, tos := 0#u8 } out (l2, out1)).mpr ⟨cs28, hs28⟩
                      have hfitO : link.len.val + i2.val ≤ out.length ∧ link.least.val ≤ out.length := by
                        have hi1v : i1.val = piece.header.val + piece.data.val :=
                          Library.add_val (pollRunLiftInv hs12).1
                        have hi2v : i2.val = i1.val := by
                          have h := (pollRunLiftInv hs14).1
                          simp only [Std.lift, ok.injEq] at h
                          have hi1l : i1.val ≤ 65575 := by have := hpPost.start_eq; have := hpPost.within; have := hvalid.len_le_max; omega
                          rw [← h, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
                        have hi3v : i3.val = link.len.val + piece.header.val := Library.add_val (pollRunLiftInv hs20).1
                        have hendv : end_.val = i3.val + piece.data.val := Library.add_val (pollRunLiftInv hs22).1
                        rename_i hcondOut
                        have hlenOut : len.val ≤ out.length := by
                          have hge : len.val ≤ (Slice.len out).val := by scalar_tac
                          rw [Slice.len_val] at hge; exact hge
                        have hmax := core.cmp.impls.OrdUsize.max_val end_ link.least
                        rw [hlenVal] at hlenOut
                        exact ⟨by omega, by omega⟩
                      obtain ⟨l20, out10, hwr0, hlinv20, hextra20, _, _⟩ := (hwrap0 link rfl).2.2 ms out hfitO.1 hfitO.2
                      obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj (hwrNat.symm.trans hwr0))
                      exact ⟨hlinv20, hextra20⟩
                    exact send_from_ports_inv hPorts hpmNat hpinv hpextra hlinv2 hextra2
                  have hq1len : (slotsIn q1.slots).length = (slotsIn s.queue.slots).length := by
                    rw [hslots1, List.length_set, hqlen]
                  let sl_next : memory.Slot MTU := { sl with held := { sl.held with sent := sent1 } }
                  have hget1 : (slotsIn q1.slots)[at_.val]? = some sl_next := by
                    rw [hslots1, List.getElem?_set_self (by omega)]
                    have hge := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hget)
                    simp [sl_next, hge]
                  have hv4s1 : sl0.octets.val[0]!.val / 16 = 4 →
                      (sl0.octets.val[0]!.val % 16) * 4 + sent1.val ≤ sl0.len.val := by
                    intro _
                    have := hpPost.start_eq; have := hpPost.within
                    have hph : piece.header.val = (sl0.octets.val[0]!.val % 16) * 4 := by
                      rw [hhdr_eq, hb0eq]; simp only [hv4s0, ↓reduceIte]
                    omega
                  obtain ⟨sl1, hgetEnd, hfe, hle, hfre, hahe, hlene, hnexte, hothere, hcostIh⟩ :=
                    ih (sl0.len.val - sent1.val) (by omega)
                      (back (some { used with device := t2, link := l2 })) q1 sent1 rfl sl_next rL t' q' cs43
                      (fun p hp u hu => (hpinvBoth' p hp u hu).1)
                      (fun p hp u hu => (hpinvBoth' p hp u hu).2)
                      hq1len hget1 hso hslen hsnext rfl hisa_eq hv4s1 (fun hc => absurd hv4s0 hc) hs43
                  have hotherOut : ∀ j : Nat, j ≠ at_.val → (slotsIn q'.slots)[j]? = (slotsIn q.slots)[j]? := by
                    intro j hne
                    rw [hothere j hne, hslots1, List.getElem?_set_ne hne.symm]
                  have hstepCost : slotPot K_wrap6 K_want4 K_want6 sl_next +
                      (cs0 + cs2 + cs4 + cs6 + cs8 + cs10 + cs12 + cs14 + cs16 + cs18 +
                       cs20 + cs22 + cs24 + cs26 + cs28 + cs30 + cs32 + cs34 + cs36 + cs38 +
                       cs40 + cs42) ≤ slotPot K_wrap6 K_want4 K_want6 sl := by
                    by_cases hp20 : (sl.octets.val[0]!.val % 16) * 4 = 20
                    · have hph20 : piece.header.val = 20 := by
                        rw [hhdr_eq, hb0eq, ← hso]; simp only [hv4sl, hp20, ↓reduceIte]
                      have hcs32p := hcs32_plain hph20
                      have h48 := piece_more_ge_48 octs sent mtu piece hpieceNat hm hph20 hmtu68
                      have hqStep : (sl.len.val - sent1.val) / 48 + 1 ≤ (sl.len.val - sent.val) / 48 := by
                        have hle48 : sl.len.val - sent1.val + 48 ≤ sl.len.val - sent.val := by omega
                        have hd := Nat.div_le_div_right (c := 48) hle48
                        rwa [Nat.add_div_right _ (by decide)] at hd
                      have hmulQ : ((sl.len.val - sent1.val) / 48 + 1) * 560 + 560 ≤
                          ((sl.len.val - sent.val) / 48 + 1) * 560 := by
                        have := Nat.mul_le_mul_right 560 (Nat.add_le_add_right hqStep 1)
                        rwa [Nat.add_mul, Nat.one_mul] at this
                      have hround := frag_round_le hcs0 hcs2 hcs4 hcs6 hcs8 hcs10 hcs12 hcs14 hcs16
                        hcs18 hcs20 hcs22 hcs24 hcs26 hc28 hcs30 hcs32p hcs34 hcs36 hcs38 hcs40 hcs42 hF_plain
                      unfold slotPot slotFragPot Counted.fragPot isPlainV4Slot
                      simp only [sl_next, hv4sl, hp20, and_self, decide_true, ↓reduceIte, hsent_eq]
                      exact frag_step_arith hmulQ hround hsent1v (hslenV ▸ hsumLe) rfl rfl
                    · have hqStep : (sl.len.val - sent1.val) / 8 + 1 ≤ (sl.len.val - sent.val) / 8 := by
                        have hle8 : sl.len.val - sent1.val + 8 ≤ sl.len.val - sent.val := by omega
                        have hd := Nat.div_le_div_right (c := 8) hle8
                        rwa [Nat.add_div_right _ (by decide)] at hd
                      have hmulQ : ((sl.len.val - sent1.val) / 8 + 1) * 760 + 760 ≤
                          ((sl.len.val - sent.val) / 8 + 1) * 760 := by
                        have := Nat.mul_le_mul_right 760 (Nat.add_le_add_right hqStep 1)
                        rwa [Nat.add_mul, Nat.one_mul] at this
                      have hround := frag_round_le hcs0 hcs2 hcs4 hcs6 hcs8 hcs10 hcs12 hcs14 hcs16
                        hcs18 hcs20 hcs22 hcs24 hcs26 hc28 hcs30 hcs32_gen hcs34 hcs36 hcs38 hcs40 hcs42 hF_v4
                      unfold slotPot slotFragPot Counted.fragPot isPlainV4Slot isV4Slot
                      simp only [sl_next, hv4sl, hp20, and_false, decide_false, decide_true,
                        Bool.false_eq_true, ↓reduceIte, hsent_eq]
                      exact frag_step_arith hmulQ hround hsent1v (hslenV ▸ hsumLe) rfl rfl
                  refine ⟨sl1, hgetEnd, hfe.trans hfst1, hle.trans hlst1, hfre.trans hfr1, hahe.trans hah1,
                    hlene.trans (by rw [hslots1, List.length_set]), hnexte, hotherOut, ?_⟩
                  cases rL with
                  | Ended _ =>
                    dsimp only at hcostIh ⊢
                    rw [add23_assoc]
                    exact loop_step_ended_arith hstepCost hcostIh
                  | Waits | Blocked =>
                    dsimp only at hcostIh ⊢
                    rw [add23_assoc]
                    exact loop_step_wait_arith hstepCost hcostIh.1 hcostIh.2
                  | Ask =>
                    have h0v : (0#usize : Usize).val = 0 := rfl
                    exact absurd (congrArg UScalar.val hcostIh.1) (by omega)
              · obtain ⟨_, ca, cb, ha, hb, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs27
                have hca := (pollRunLiftInv ha).2
                obtain ⟨l2, cc, cd, hc, hd, rfl⟩ := _root_.Counted.run_bind_inv_explicit hb
                have hcc := (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred.bounded
                  placesMem l1 ms).run_le hc
                obtain ⟨heq, hcd⟩ := pollRunPureInv hd
                obtain ⟨rfl, heq2⟩ := Prod.mk.inj heq; obtain ⟨_, rfl⟩ := Prod.mk.inj heq2
                refine ⟨sl, hget, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_⟩
                exact nosend_wait_arith (Nat.le_trans (nosend_def_tail (hpre _) hcs20 hcs22 hcs24 hcs26 hca hcc hcd) (Nat.le_add_right _ _))
          | Later =>
            have hwant_of : ∀ (l2 : PlacesLink) (cs20 : Nat),
                held.is_asked = false →
                (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
                  placesMem l1 ms { next_hop := nh, bytes := i2, tos := 0#u8 }).run = ok (l2, cs20) →
                PlacesLinkInv l2 ∧ cs20 ≤ (if isV4Slot sl then K_want4 else max K_want4 K_want6) := by
              intro l2 cs20 _ hwRun
              have hlinv2 : PlacesLinkInv l2 := by
                have hwNat := (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want.erase
                  placesMem l1 ms { next_hop := nh, bytes := i2, tos := 0#u8 } l2).mpr ⟨cs20, hwRun⟩
                obtain ⟨l20, hw0, hlinv20, _, _⟩ :=
                  hPlaces.want_ok l1 ms { next_hop := nh, bytes := i2, tos := 0#u8 } hlinkL1 hextraL1
                obtain rfl := Library.ok_inj (hwNat.symm.trans hw0); exact hlinv20
              refine ⟨hlinv2, ?_⟩
              cases hnhC : nh with
              | V4 a4 =>
                rw [hnhC] at hwRun
                have hle := (hFrame.want_v4_work l1 ms a4 i2 hlinkL1).run_le hwRun
                split <;> omega
              | V6 a6 =>
                rw [hnhC] at hwRun
                have hle := (hFrame.want_v6_work l1 ms a6 i2 hlinkL1).run_le hwRun
                have hnot4 : isV4Slot sl = false := by
                  unfold isV4Slot; simp only [decide_eq_false_iff_not]
                  intro hv4s
                  have hv40 : sl0.octets.val[0]!.val / 16 = 4 := by rw [← hso]; exact hv4s
                  obtain ⟨a4, ha4⟩ := hvalid.v4_hop_v4 hv40 port nh
                    ((congrArg memory.Held.hop hsl0_held).trans hhop)
                  rw [ha4] at hnhC; cases hnhC
                rw [hnot4]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
            have htail : ∀ (l2 : PlacesLink) (csW csEx cs21 : Nat),
                PlacesLinkInv l2 →
                csW ≤ (if held.is_asked then 0 else if isV4Slot sl then K_want4 else max K_want4 K_want6) →
                csEx ≤ (if held.is_asked = false ∧ allowFresh = false then Work.Interface.placesResolvingCost else 0) →
                (counted_do
                  let b1 ← fictionet_layer_link.Counted.Link.resolving placesMem l2 nh
                  if b1 then
                    let q1 ← Counted.queue.Queue.is_asked slotRoom q at_
                    let t1 := back (some { used with link := l2 })
                    _root_.Counted.C.pure (router.Sent.Waits, t1, q1)
                  else
                    let t1 := back (some { used with link := l2 })
                    _root_.Counted.C.pure (router.Sent.Ended table.End.Full, t1, q)).run = ok ((rL, t', q'), cs21) →
                ∃ sl1, (slotsIn q'.slots)[at_.val]? = some sl1 ∧
                  q'.first = q.first ∧ q'.last = q.last ∧ q'.free = q.free ∧ q'.at_hand = q.at_hand ∧
                  (slotsIn q'.slots).length = (slotsIn q.slots).length ∧ sl1.next = sl.next ∧
                  (∀ j : Nat, j ≠ at_.val → (slotsIn q'.slots)[j]? = (slotsIn q.slots)[j]?) ∧
                  ((rL = .Ended .Full ∧
                    (cs0 + (cs2 + (cs4 + (cs6 + (cs8 + (cs10 + (cs12 + (cs14 + (cs16 + (cs18 + (csEx + (csW + cs21)))))))))))) +
                      Counted.sendWaitingDropCost ≤ slotPot K_wrap6 K_want4 K_want6 sl + nsCap) ∨
                   (rL = .Waits ∧
                    slotPot K_wrap6 K_want4 K_want6 sl1 ≤ slotPot K_wrap6 K_want4 K_want6 sl ∧
                    (cs0 + (cs2 + (cs4 + (cs6 + (cs8 + (cs10 + (cs12 + (cs14 + (cs16 + (cs18 + (csEx + (csW + cs21)))))))))))) +
                      slotPot K_wrap6 K_want4 K_want6 sl1 ≤ slotPot K_wrap6 K_want4 K_want6 sl + nsCap)) := by
              intro l2 csW csEx cs21 hlinkL2 hwantC hExC htailRun
              obtain ⟨b1, cs22, cs23, hs22, hs23, rfl⟩ := _root_.Counted.run_bind_inv_explicit htailRun
              have hcs22 := (Work.Interface.places_resolving_work l2 nh hlinkL2.neighbours_used_le).run_le hs22
              cases b1 with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hs23
                obtain ⟨heq, hcs23⟩ := pollRunPureInv hs23
                obtain ⟨rfl, heq2⟩ := Prod.mk.inj heq; obtain ⟨_, rfl⟩ := Prod.mk.inj heq2
                refine ⟨sl, hget, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, Or.inl ⟨rfl, ?_⟩⟩
                unfold slotPot; rw [hisa_eq]
                have hbase : cs0 + (cs2 + (cs4 + (cs6 + (cs8 + (cs10 + (cs12 + (cs14 + (cs16 + (cs18 + (csW + (cs22 + cs23))))))))))) ≤ nsBase + csW :=
                  nosend_later_false_tail (hpre (csW + (cs22 + cs23))) hcs22 hcs23
                exact later_ended_arith (by dsimp only [nsCap, nsBase] at hbase ⊢; omega) hwantC
              | true =>
                simp only [↓reduceIte] at hs23
                obtain ⟨q1, ca, cb, ha, hb, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs23
                have hca := (Counted.queue.Queue.is_asked.bounded slotRoom q at_).run_le ha
                have hiaNat := (Counted.queue.Queue.is_asked.erase slotRoom q at_ q1).mpr ⟨ca, ha⟩
                obtain ⟨q1', hia', hslots1, hfst1, hlst1, hfr1, hah1⟩ := Queue.is_asked_spec hSlots q at_ (by omega)
                obtain rfl := Library.ok_inj (hiaNat.symm.trans hia')
                obtain ⟨heq, hcb⟩ := pollRunPureInv hb
                obtain ⟨rfl, heq2⟩ := Prod.mk.inj heq; obtain ⟨_, rfl⟩ := Prod.mk.inj heq2
                let sl1 : memory.Slot MTU := { sl with held := { sl.held with is_asked := true } }
                have hget1 : (slotsIn q'.slots)[at_.val]? = some sl1 := by
                  rw [hslots1, List.getElem?_set_self (by omega)]
                  have hge := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hget)
                  simp [sl1, hge]
                refine ⟨sl1, hget1, hfst1, hlst1, hfr1, hah1, by rw [hslots1, List.length_set], rfl,
                  fun j hne => by rw [hslots1, List.getElem?_set_ne hne.symm], Or.inr ⟨rfl, ?_⟩⟩
                have hfragEq : slotFragPot K_wrap6 sl1 = slotFragPot K_wrap6 sl := rfl
                unfold slotPot; rw [hfragEq]; simp only [sl1, ↓reduceIte, hisa_eq]
                have hbase : cs0 + (cs2 + (cs4 + (cs6 + (cs8 + (cs10 + (cs12 + (cs14 + (cs16 + (cs18 + (csW + (cs22 + (ca + cb)))))))))))) ≤ nsBase + csW :=
                  nosend_later_true_tail (hpre (csW + (cs22 + (ca + cb)))) hcs22 hca hcb
                exact later_wait_arith (by dsimp only [nsCap, nsBase] at hbase ⊢; omega) hwantC
            cases hb : held.is_asked with
            | true =>
              rw [hb] at hs19; simp only [↓reduceIte] at hs19
              obtain ⟨sl1, h1, h2, h3, h4, h5, h6, h7, h8, hres⟩ :=
                htail l1 0 0 cs19 hlinkL1 (Nat.zero_le _) (Nat.zero_le _) hs19
              refine ⟨sl1, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
              rcases hres with ⟨rfl, h⟩ | ⟨rfl, ha, h⟩
              · rw [Nat.zero_add, Nat.zero_add] at h; exact h
              · rw [Nat.zero_add, Nat.zero_add] at h; exact ⟨ha, h⟩
            | false =>
              rw [hb] at hs19; simp only [Bool.false_eq_true, ↓reduceIte] at hs19
              cases haf : allowFresh with
              | true =>
                rw [haf] at hs19; simp only [↓reduceIte] at hs19
                obtain ⟨l2, cs20, cs21, hs20, hs21, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs19
                obtain ⟨hlinkL2, hwc⟩ := hwant_of l2 cs20 hb hs20
                obtain ⟨sl1, h1, h2, h3, h4, h5, h6, h7, h8, hres⟩ :=
                  htail l2 cs20 0 cs21 hlinkL2 (by simp [hb, hwc]) (Nat.zero_le _) hs21
                refine ⟨sl1, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
                rcases hres with ⟨rfl, h⟩ | ⟨rfl, ha, h⟩
                · rw [Nat.zero_add] at h; exact h
                · rw [Nat.zero_add] at h; exact ⟨ha, h⟩
              | false =>
                rw [haf] at hs19; simp only [Bool.false_eq_true, ↓reduceIte] at hs19
                by_cases hsent0 : sent = 0#usize
                · rw [ite_eq_left hsent0] at hs19
                  obtain ⟨b0, cs20a, cs20b, hs20a, hs20b, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs19
                  have hcs20a := (Work.Interface.places_resolving_work l1 nh hlinkL1.neighbours_used_le).run_le hs20a
                  cases b0 with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hs20b
                    obtain ⟨heq, hcs20b⟩ := pollRunPureInv hs20b
                    obtain ⟨rfl, heq2⟩ := Prod.mk.inj heq; obtain ⟨_, rfl⟩ := Prod.mk.inj heq2
                    refine ⟨sl, hget, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, hsent0, rfl, ?_⟩
                    have hbase : cs0 + (cs2 + (cs4 + (cs6 + (cs8 + (cs10 + (cs12 + (cs14 + (cs16 + (cs18 + (0 + (cs20a + cs20b))))))))))) ≤ nsBase + 0 :=
                      nosend_later_false_tail (hpre (0 + (cs20a + cs20b))) hcs20a hcs20b
                    exact nosend_wait_arith (by omega)
                  | true =>
                    simp only [↓reduceIte] at hs20b
                    obtain ⟨l2, cs20, cs21, hs20, hs21, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs20b
                    obtain ⟨hlinkL2, hwc⟩ := hwant_of l2 cs20 hb hs20
                    obtain ⟨sl1, h1, h2, h3, h4, h5, h6, h7, h8, hres⟩ :=
                      htail l2 cs20 cs20a cs21 hlinkL2 (by simp [hb, hwc]) (by simp [hb, haf, hcs20a]) hs21
                    refine ⟨sl1, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
                    rcases hres with ⟨rfl, h⟩ | ⟨rfl, ha, h⟩
                    · exact h
                    · exact ⟨ha, h⟩
                · rw [ite_eq_right hsent0] at hs19
                  obtain ⟨l2, cs20, cs21, hs20, hs21, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs19
                  obtain ⟨hlinkL2, hwc⟩ := hwant_of l2 cs20 hb hs20
                  obtain ⟨sl1, h1, h2, h3, h4, h5, h6, h7, h8, hres⟩ :=
                    htail l2 cs20 0 cs21 hlinkL2 (by simp [hb, hwc]) (Nat.zero_le _) hs21
                  refine ⟨sl1, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
                  rcases hres with ⟨rfl, h⟩ | ⟨rfl, ha, h⟩
                  · rw [Nat.zero_add] at h; exact h
                  · rw [Nat.zero_add] at h; exact ⟨ha, h⟩
          | Never _ =>
            cases ha : held.is_asked with
            | true =>
              simp only [ha, ↓reduceIte] at hs19
              obtain ⟨heq, hcs19⟩ := pollRunPureInv hs19
              obtain ⟨rfl, heq2⟩ := Prod.mk.inj heq; obtain ⟨_, rfl⟩ := Prod.mk.inj heq2
              refine ⟨sl, hget, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_⟩
              unfold slotPot
              exact nosend_ended_arith (Nat.le_trans (nosend_never_b_tail (hpre _) hcs19) (Nat.le_add_right _ _))
            | false =>
              simp only [ha, Bool.false_eq_true, ↓reduceIte] at hs19
              obtain ⟨i3, ct, c19a, ht, h19a, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs19
              have hct := (fictionet_stack.Counted.time.Instant.total_micros.bounded sl.time).run_le ht
              obtain ⟨i4, cm, c19b, hm, h19b, rfl⟩ := _root_.Counted.run_bind_inv_explicit h19a
              have hcm := (fictionet_core.Counted.clock.micros_to_ms.bounded i3).run_le hm
              obtain ⟨i5, cs, c19c, hs, h19c, rfl⟩ := _root_.Counted.run_bind_inv_explicit h19b
              have hcs := (pollRunLiftInv hs).2
              have htm_le : ct + cm ≤ Counted.queue.Queue.is_asked.cost := by
                have h1 : fictionet_stack.Counted.time.Instant.total_micros.cost = 1 := rfl
                have h2 : fictionet_core.Counted.clock.micros_to_ms.cost = 1 := rfl
                have h3 : Counted.queue.Queue.is_asked.cost = 2 := rfl
                omega
              by_cases hlt : ms < i5
              · rw [ite_eq_left hlt] at h19c
                obtain ⟨b1, cs20, cs21, hs20, hs21, rfl⟩ := _root_.Counted.run_bind_inv_explicit h19c
                have hcs20 := (Work.Interface.places_resolution_failed_work l1 nh).run_le hs20
                cases b1 with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hs21
                  obtain ⟨heq, hcs21⟩ := pollRunPureInv hs21
                  obtain ⟨rfl, heq2⟩ := Prod.mk.inj heq; obtain ⟨_, rfl⟩ := Prod.mk.inj heq2
                  refine ⟨sl, hget, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_⟩
                  unfold slotPot
                  exact nosend_ended_arith (Nat.le_trans (nosend_never_false_tail (hpre _) htm_le hcs hcs20 hcs21) (Nat.le_add_right _ _))
                | true =>
                  simp only [↓reduceIte] at hs21
                  obtain ⟨_, ca, cb, ha, hb, rfl⟩ := _root_.Counted.run_bind_inv_explicit hs21
                  have hca := (pollRunLiftInv ha).2
                  obtain ⟨heq, hcb⟩ := pollRunPureInv hb
                  obtain ⟨rfl, heq2⟩ := Prod.mk.inj heq; obtain ⟨_, rfl⟩ := Prod.mk.inj heq2
                  refine ⟨sl, hget, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_⟩
                  exact nosend_wait_arith (Nat.le_trans (nosend_never_true_tail (hpre _) htm_le hcs hcs20 hca hcb) (Nat.le_add_right _ _))
              · rw [ite_eq_right hlt] at h19c
                obtain ⟨heq, hce⟩ := pollRunPureInv h19c
                obtain ⟨rfl, heq2⟩ := Prod.mk.inj heq; obtain ⟨_, rfl⟩ := Prod.mk.inj heq2
                refine ⟨sl, hget, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_⟩
                unfold slotPot
                exact nosend_ended_arith (Nat.le_trans (nosend_never_old_tail (hpre _) htm_le hcs hce) (Nat.le_add_right _ _))
    obtain ⟨sl1, hget1, hfe, hle, hfre, hahe, hlene, hnexte, hothere, hcost⟩ :=
      hloop s.table s.queue held.sent sl0 res t1 q1 c6 hs.base.ports_inv hs.extra_link rfl hsl0 rfl rfl rfl
        (congrArg memory.Held.sent hsl0_held) (congrArg memory.Held.is_asked hsl0_held)
        (fun hv4 => by rw [← hsl0_held]; exact (hvalid.v4_valid hv4).2)
        (fun hne4 => by rw [← hsl0_held]; exact hvalid.non4_sent hne4) h6
    refine ⟨sl1, hget1, hfe, hle, hfre, hahe, hlene, hnexte, hothere, ?_⟩
    have hNS_cap : 1 + Counted.table.Table.now_ms.cost + nsCap ≤
        (if held.is_asked = false ∧ allowFresh = false then 240 else 186) := by
      dsimp only [nsCap, nsBase]
      split
      · exact hNS0_ask
      · simpa only [Nat.add_zero] using hNS0
    cases res with
    | Ended _ => dsimp only at hcost ⊢; exact outer_ended_arith hc0 hc2 hc7 hNS_cap hcost
    | Waits | Blocked => dsimp only at hcost ⊢; exact outer_wait_arith hc0 hc2 hc7 hNS_cap hcost.1 hcost.2
    | Ask =>
      dsimp only at hcost ⊢
      exact ⟨hcost.2.1, outer_wait_arith hc0 hc2 hc7 hNS0 hcost.2.2.1 hcost.2.2.2⟩

end RouterProofs.Top
