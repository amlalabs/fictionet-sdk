import IpLayer.Lemmas.V4.Base

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4

open scoped Classical

/-! ## `v4.reverse_source_route`, `v4.send_echo_with_route`, and `v4.echo` -/

private theorem reverse_source_route_loop0_spec (opts : Slice U8) (hopts_len : opts.length ≤ 40) :
    ∀ (n : Nat) (pos : Usize), opts.length - pos.val ≤ n →
      ∀ (fp : Usize) (fk : U8) (fl : Usize) (dn : Bool),
        (dn = true → v4.reverse_source_route_loop0 opts pos fp fk fl true = ok (fp, fk, fl)) ∧
        (dn = false →
          (frameIpv4Options (20 + pos.val) ((wire opts.val).drop pos.val)).error = none →
          v4.reverse_source_route_loop0 opts pos fp fk fl false ⦃ res =>
            let items := (frameIpv4Options (20 + pos.val) ((wire opts.val).drop pos.val)).items
            match items.find? (fun x => match x.2 with | .tlv t _ _ => t = 131 ∨ t = 137 | _ => false) with
            | none => res = (fp, fk, fl)
            | some (p, .tlv t len d) =>
                res.1.val = p - 20 ∧ 20 ≤ p ∧ res.1.val < opts.length ∧
                res.2.1.val = t ∧ res.2.2.val = len ∧ 2 ≤ len ∧ res.1.val + len ≤ opts.length ∧
                d = ((wire opts.val).drop (res.1.val + 2)).take (len - 2)
            | some (_, .single _) => False ⦄) := by
  intro n
  induction n with
  | zero =>
    intro pos hle fp fk fl dn
    refine ⟨fun _ => by rw [v4.reverse_source_route_loop0]; simp, fun _ _ => ?_⟩
    rw [v4.reverse_source_route_loop0]
    have hge : ¬ (pos < Slice.len opts) := by scalar_tac
    simp only [hge, Bool.false_and, ↓reduceIte, WP.spec_ok]
    have hdrop : (wire opts.val).drop pos.val = [] := by
      rw [List.drop_eq_nil_iff, wire_length]; simpa [Slice.length] using (by omega : opts.length ≤ pos.val)
    rw [hdrop]; simp [frameIpv4Options]
  | succ n ih =>
    intro pos hle fp fk fl dn
    refine ⟨fun _ => by rw [v4.reverse_source_route_loop0]; simp, fun _ herr => ?_⟩
    rw [v4.reverse_source_route_loop0]
    by_cases hlt : pos < Slice.len opts
    · simp only [hlt, Bool.not_false, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true, ↓reduceIte]
      have hpos_lt : pos.val < opts.length := by scalar_tac
      have hpos_vl : pos.val < opts.val.length := by simpa [Slice.length] using hpos_lt
      have hdrop_cons : (wire opts.val).drop pos.val =
          UInt8.ofBitVec (opts.val[pos.val]'hpos_vl).bv :: (wire opts.val).drop (pos.val + 1) := by
        rw [List.drop_eq_getElem_cons (by rw [wire_length]; exact hpos_vl)]; simp [wire]
      step with Slice.index_usize_spec opts pos hpos_lt as ⟨kind, hkind⟩
      have hk_b : (UInt8.ofBitVec (opts.val[pos.val]'hpos_vl).bv).toNat = kind.val := by
        rw [← hkind]; rfl
      by_cases hk0 : kind = 0#u8
      · simp only [hk0, ↓reduceIte]
        rw [v4.reverse_source_route_loop0]; simp only [not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        have h0 : (UInt8.ofBitVec (opts.val[pos.val]'hpos_vl).bv).toNat = 0 := by rw [hk_b, hk0]; rfl
        rw [hdrop_cons, Ipv4Options.frame0 _ _ _ h0]; simp [List.find?]
      · simp only [hk0, ↓reduceIte]
        have hk0v : (UInt8.ofBitVec (opts.val[pos.val]'hpos_vl).bv).toNat ≠ 0 := by
          rw [hk_b]; intro h; exact hk0 (UScalar.eq_of_val_eq h)
        by_cases hk1 : kind = 1#u8
        · simp only [hk1, ↓reduceIte]
          have h1 : (UInt8.ofBitVec (opts.val[pos.val]'hpos_vl).bv).toNat = 1 := by rw [hk_b, hk1]; rfl
          step as ⟨pos1, hpos1⟩
          rw [hdrop_cons, Ipv4Options.frame1 _ _ _ h1] at herr ⊢
          have hpos1_eq : 20 + pos.val + 1 = 20 + pos1.val := by omega
          rw [hpos1_eq, ← hpos1] at herr ⊢
          simpa [List.find?_cons] using (ih pos1 (by omega) fp fk fl false).2 rfl herr
        · simp only [hk1, ↓reduceIte]
          have hk1v : (UInt8.ofBitVec (opts.val[pos.val]'hpos_vl).bv).toNat ≠ 1 := by
            rw [hk_b]; intro h; exact hk1 (UScalar.eq_of_val_eq h)
          step as ⟨p1, hp1⟩
          by_cases hge1 : p1 >= Slice.len opts
          · exfalso
            have hnil : (wire opts.val).drop (pos.val + 1) = [] := by
              rw [List.drop_eq_nil_iff, wire_length]; scalar_tac
            rw [hdrop_cons, hnil] at herr
            exact Ipv4Options.frame_short _ _ hk0v hk1v herr
          · simp only [hge1, ↓reduceIte]
            have hp1_lt : p1.val < opts.length := by scalar_tac
            have hp1_vl : p1.val < opts.val.length := by simpa [Slice.length] using hp1_lt
            have hdrop1 : (wire opts.val).drop (pos.val + 1) =
                UInt8.ofBitVec (opts.val[p1.val]'hp1_vl).bv :: (wire opts.val).drop (pos.val + 2) := by
              rw [show pos.val + 1 = p1.val by omega, List.drop_eq_getElem_cons (by rw [wire_length]; exact hp1_vl)]
              simp [wire, show p1.val + 1 = pos.val + 2 by omega]
            obtain ⟨lb, hlb_op, hlb⟩ := slice_idx_ok opts p1 p1.val rfl hp1_lt
            rw [hlb_op, bind_ok]
            simp only [lift, bind_ok]
            let lenU : Usize := UScalar.cast .Usize lb
            have hlen_val : lenU.val = lb.val := U8.cast_Usize_val_eq lb
            have hlb_b : (UInt8.ofBitVec (opts.val[p1.val]'hp1_vl).bv).toNat = lenU.val := by
              rw [hlen_val, ← hlb]; rfl
            have hlen_lt256 : lenU.val < 256 := by rw [hlen_val]; exact u8_lt lb
            have hsum_le : pos.val + lenU.val ≤ Usize.max := by
              have : pos.val + lenU.val < 40 + 256 := by omega
              scalar_tac
            obtain ⟨p_end, hp_end_op, hp_end⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := lenU) hsum_le)
            rw [hp_end_op, bind_ok]
            by_cases hbad : ((lenU < 2#usize) || (p_end > Slice.len opts)) = true
            · exfalso
              have hbad' : lenU.val < 2 ∨ opts.length < pos.val + lenU.val := by
                rw [Bool.or_eq_true] at hbad; rcases hbad with h1 | h2 <;> [left; right] <;> scalar_tac
              have hbad_f : (UInt8.ofBitVec (opts.val[p1.val]'hp1_vl).bv).toNat < 2 ∨
                  ((wire opts.val).drop (pos.val + 2)).length < (UInt8.ofBitVec (opts.val[p1.val]'hp1_vl).bv).toNat - 2 := by
                rw [hlb_b, List.length_drop, wire_length]; simp only [Slice.length] at hbad'; omega
              rw [hdrop_cons, hdrop1] at herr
              exact Ipv4Options.frame_bad _ _ _ _ hk0v hk1v hbad_f herr
            · have hbad_f : ((lenU < 2#usize) || (p_end > Slice.len opts)) = false := Bool.eq_false_iff.mpr hbad
              rw [hbad_f]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Bool.or_eq_true, not_or] at hbad
              have hlen2 : 2 ≤ lenU.val := by
                by_contra h; exact hbad.1 (by scalar_tac)
              have hend_le : pos.val + lenU.val ≤ opts.length := by
                by_contra h; exact hbad.2 (by scalar_tac)
              have hfit : ¬ ((UInt8.ofBitVec (opts.val[p1.val]'hp1_vl).bv).toNat < 2 ∨
                  (UInt8.ofBitVec (opts.val[p1.val]'hp1_vl).bv).toNat - 2 > ((wire opts.val).drop (pos.val + 2)).length) := by
                rw [hlb_b, List.length_drop, wire_length]; simp only [Slice.length] at hend_le; omega
              rw [hdrop_cons, hdrop1, Ipv4Options.frame_tlv _ _ _ _ hk0v hk1v hfit] at herr ⊢
              by_cases hsr : ((kind = 131#u8) || (kind = 137#u8)) = true
              · simp only [hsr, ↓reduceIte]
                rw [v4.reverse_source_route_loop0]; simp only [not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                have hsr_v : kind.val = 131 ∨ kind.val = 137 := by
                  simp only [Bool.or_eq_true, decide_eq_true_eq] at hsr
                  rcases hsr with h | h <;> [left; right] <;> (rw [h]; rfl)
                have hpred : (decide (kind.val = 131 ∨ kind.val = 137)) = true := decide_eq_true hsr_v
                simp only [List.find?_cons, hk_b, hpred, ↓reduceIte]
                rw [hlb_b]
                exact ⟨by omega, by omega, hpos_lt, trivial, rfl, hlen2, hend_le, trivial⟩
              · simp only [hsr, Bool.false_eq_true, ↓reduceIte]
                have hnsr : ¬ (kind.val = 131 ∨ kind.val = 137) := by
                  rintro (h | h)
                  · exact hsr (by simp [UScalar.eq_of_val_eq (by rw [h]; rfl : kind.val = (131#u8 : U8).val)])
                  · exact hsr (by simp [UScalar.eq_of_val_eq (by rw [h]; rfl : kind.val = (137#u8 : U8).val)])
                have hdrop_next : ((wire opts.val).drop (pos.val + 2)).drop (lenU.val - 2) =
                    (wire opts.val).drop p_end.val := by
                  rw [List.drop_drop]; congr 1; omega
                have hpos_next : 20 + pos.val + lenU.val = 20 + p_end.val := by omega
                rw [hlb_b, hdrop_next, hpos_next] at herr ⊢
                simp only [List.find?_cons, hk_b, decide_eq_false hnsr]
                exact (ih p_end (by omega) fp fk fl false).2 rfl herr
    · simp only [hlt, Bool.not_false, Bool.false_and, ↓reduceIte, WP.spec_ok]
      have hdrop : (wire opts.val).drop pos.val = [] := by
        rw [List.drop_eq_nil_iff, wire_length]; scalar_tac
      rw [hdrop]; simp [frameIpv4Options]

private theorem reverse_source_route_loop1_spec (opts : Slice U8) (fp count_all : Usize)
    (hcnt : count_all.val ≤ 9) (hbound : fp.val + 3 + count_all.val * 4 ≤ opts.length) :
    ∀ (n : Nat) (k : Usize) (hops : Std.Array U32 9#usize), count_all.val - k.val ≤ n →
      ∀ (hkle : k.val ≤ count_all.val),
      (∀ j (hj : j < k.val), (hops.val[j]'(by have h9 : hops.val.length = 9 := hops.property.trans (by rfl); omega)).val = be32 (wire opts.val) (fp.val + 3 + j * 4)) →
      v4.reverse_source_route_loop1 opts fp hops count_all k ⦃ res =>
        ∀ j (hj : j < count_all.val), (res.val[j]'(by have h9 : res.val.length = 9 := res.property.trans (by rfl); omega)).val = be32 (wire opts.val) (fp.val + 3 + j * 4) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k hops hk hkle hprev
    rw [v4.reverse_source_route_loop1]
    have hge : ¬ (k < count_all) := by scalar_tac
    simp only [hge, ↓reduceIte, WP.spec_ok]
    intro j hj; exact hprev j (by omega)
  | succ n ih =>
    intro k hops hk hkle hprev
    rw [v4.reverse_source_route_loop1]
    by_cases hlt : k < count_all
    · simp only [hlt, ↓reduceIte]
      have hkv : k.val < count_all.val := by scalar_tac
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨off, hoff⟩
      have hoff_eq : off.val = fp.val + 3 + k.val * 4 := by omega
      obtain ⟨b0, hb0_op, hb0⟩ := slice_idx_ok opts off off.val rfl (by omega)
      rw [hb0_op, bind_ok]
      step as ⟨o1, ho1⟩
      obtain ⟨b1, hb1_op, hb1⟩ := slice_idx_ok opts o1 o1.val rfl (by omega)
      rw [hb1_op, bind_ok]
      step as ⟨o2, ho2⟩
      obtain ⟨b2, hb2_op, hb2⟩ := slice_idx_ok opts o2 o2.val rfl (by omega)
      rw [hb2_op, bind_ok]
      step as ⟨o3, ho3⟩
      obtain ⟨b3, hb3_op, hb3⟩ := slice_idx_ok opts o3 o3.val rfl (by omega)
      rw [hb3_op, bind_ok]
      simp only [lift, bind_ok]
      let v : U32 := core.num.U32.from_be_bytes (Array.make 4#usize [b0, b1, b2, b3])
      have hv_eq : v.val = be32 (wire opts.val) (fp.val + 3 + k.val * 4) := by
        have h1 := u32_from_be_bytes_val (Array.make 4#usize [b0, b1, b2, b3])
        change v.val = _ at h1; rw [h1, Array.make_val]; unfold be32 beNat
        rw [show List.range 4 = [0, 1, 2, 3] from rfl]
        have hbw : ∀ t (ht : t < opts.length), byteAt (wire opts.val) t = (opts.val[t]'(by simpa [Slice.length] using ht)).val := by
          intro t ht; rw [byteAt_wire opts.val t (by simpa [Slice.length] using ht)]
        simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
        rw [hbw (fp.val + 3 + k.val * 4) (by omega),
            hbw (fp.val + 3 + k.val * 4 + 1) (by omega),
            hbw (fp.val + 3 + k.val * 4 + 2) (by omega),
            hbw (fp.val + 3 + k.val * 4 + 3) (by omega)]
        have hidx : ∀ (i j : Nat) (hi : i < opts.val.length) (hj : j < opts.val.length), i = j → opts.val[i]'hi = opts.val[j]'hj :=
          fun _ _ _ _ h => by subst h; rfl
        have hg0 : opts.val[fp.val + 3 + k.val * 4]'(by simp only [Slice.length] at hbound; omega) = b0 := by
          rw [hb0]; exact hidx _ _ _ _ hoff_eq.symm
        have hg1 : opts.val[fp.val + 3 + k.val * 4 + 1]'(by simp only [Slice.length] at hbound; omega) = b1 := by
          rw [hb1]; exact hidx _ _ _ _ (by omega)
        have hg2 : opts.val[fp.val + 3 + k.val * 4 + 2]'(by simp only [Slice.length] at hbound; omega) = b2 := by
          rw [hb2]; exact hidx _ _ _ _ (by omega)
        have hg3 : opts.val[fp.val + 3 + k.val * 4 + 3]'(by simp only [Slice.length] at hbound; omega) = b3 := by
          rw [hb3]; exact hidx _ _ _ _ (by omega)
        rw [hg0, hg1, hg2, hg3]
        simp only [byteAt, wire, List.map_cons, List.map_nil,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some,
          UInt8.toNat_ofBitVec, UScalar.bv_toNat]
      step with Array.update_spec hops k v (by scalar_tac) as ⟨a, ha⟩
      step as ⟨k1, hk1⟩
      apply ih k1 a (by omega) (by omega)
      intro j hj
      have ha_v : a.val = hops.val.set k.val (core.num.U32.from_be_bytes (Array.make 4#usize [b0, b1, b2, b3])) := by
        simp [ha, Array.set]
      have hget_a : (a.val[j]'(by have h9 : a.val.length = 9 := a.property.trans (by rfl); omega)) =
          (hops.val.set k.val (core.num.U32.from_be_bytes (Array.make 4#usize [b0, b1, b2, b3])))[j]'(by rw [← ha_v]; have h9 : a.val.length = 9 := a.property.trans (by rfl); omega) := by
        simp [ha_v]
      rw [hget_a]
      by_cases hjk : j = k.val
      · subst hjk; rw [List.getElem_set_self]; exact hv_eq
      · rw [List.getElem_set_ne (Ne.symm hjk)]; exact hprev j (by omega)
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hge : count_all.val ≤ k.val := by scalar_tac
      intro j hj; exact hprev j (by omega)

private theorem reverse_source_route_loop2_spec (hops : Std.Array U32 9#usize) (start n_gw : Usize)
    (hsum : start.val + n_gw.val ≤ 9) (hpos : 1 ≤ n_gw.val) :
    ∀ (n : Nat) (r : Usize) (rev : Std.Array U32 9#usize), (n_gw.val - 1) - r.val ≤ n →
      ∀ (hle : r.val ≤ n_gw.val - 1),
      (∀ j (hj : j < r.val), (rev.val[j]'(by have h9 : rev.val.length = 9 := rev.property.trans (by rfl); omega)) = (hops.val[start.val + n_gw.val - 2 - j]'(by have h9 : hops.val.length = 9 := hops.property.trans (by rfl); omega))) →
      v4.reverse_source_route_loop2 hops start n_gw rev r ⦃ res =>
        ∀ j (hj : j < n_gw.val - 1), (res.val[j]'(by have h9 : res.val.length = 9 := res.property.trans (by rfl); omega)) = (hops.val[start.val + n_gw.val - 2 - j]'(by have h9 : hops.val.length = 9 := hops.property.trans (by rfl); omega)) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro r rev hr hle hprev
    rw [v4.reverse_source_route_loop2]
    step as ⟨i, hi⟩
    have hge : ¬ (i < n_gw) := by scalar_tac
    simp only [hge, ↓reduceIte, WP.spec_ok]
    intro j hj; exact hprev j (by omega)
  | succ n ih =>
    intro r rev hr hle hprev
    rw [v4.reverse_source_route_loop2]
    step as ⟨i, hi⟩
    by_cases hlt : i < n_gw
    · simp only [hlt, ↓reduceIte]
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step with Array.index_usize_spec hops i3 (by scalar_tac) as ⟨hv, hhv⟩
      step with Array.update_spec rev r hv (by scalar_tac) as ⟨a, ha⟩
      apply ih i a (by scalar_tac) (by scalar_tac)
      intro j hj
      have ha_v : a.val = rev.val.set r.val hv := by simp [ha, Array.set]
      have hget_a : (a.val[j]'(by have h9 : a.val.length = 9 := a.property.trans (by rfl); omega)) =
          (rev.val.set r.val hv)[j]'(by rw [← ha_v]; have h9 : a.val.length = 9 := a.property.trans (by rfl); omega) := by
        simp [ha_v]
      rw [hget_a]
      by_cases hjr : j = r.val
      · subst hjr; rw [List.getElem_set_self, hhv]; congr 1; omega
      · rw [List.getElem_set_ne (Ne.symm hjr)]; exact hprev j (by scalar_tac)
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      intro j hj; exact hprev j (by scalar_tac)

private theorem find_source_route_interpret (items : List (Nat × RawOption))
    (os : List (Nat × Ipv4Option)) (hi : interpretAll items = .ok os) :
    (match items.find? (fun x => match x.2 with | .tlv t _ _ => t = 131 ∨ t = 137 | _ => false) with
     | none => (os.map Prod.snd).find? Ipv4Option.isSourceRoute = none
     | some (p, .tlv t len d) =>
         (t = 131 ∨ t = 137) ∧ ipv4OptionErrors p (.tlv t len d) = [] ∧
         (os.map Prod.snd).find? Ipv4Option.isSourceRoute =
           some (if t = 131 then .looseSourceRoute (byteAt d 0) (addrList (d.drop 1))
                 else .strictSourceRoute (byteAt d 0) (addrList (d.drop 1)))
     | some (_, .single _) => False) := by
  induction items generalizing os with
  | nil => simp [interpretAll] at hi; subst hi; rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, r⟩
    unfold interpretAll at hi; simp only [Bind.bind, Except.bind] at hi
    cases h1 : interpretIpv4Option p r with
    | error _ => rw [h1] at hi; cases hi
    | ok o =>
      rw [h1] at hi
      cases h2 : interpretAll tl with
      | error _ => rw [h2] at hi; cases hi
      | ok rest =>
        rw [h2] at hi; simp only [Pure.pure, Except.pure, Except.ok.injEq] at hi; subst os
        have hok : ipv4OptionErrors p r = [] ∧ o = decodeIpv4Option r := by
          unfold interpretIpv4Option at h1
          cases he : ipv4OptionErrors p r with
          | nil => rw [he] at h1; injection h1 with ho; exact ⟨rfl, ho.symm⟩
          | cons _ _ => rw [he] at h1; cases h1
        cases r with
        | single k =>
          have hns : o.isSourceRoute = false := by
            rw [hok.2]; cases k <;> rfl
          simpa [List.find?_cons, hns] using ih rest h2
        | tlv t len d =>
          by_cases hsr : t = 131 ∨ t = 137
          · have ho_eq : o = if t = 131 then .looseSourceRoute (byteAt d 0) (addrList (d.drop 1))
                else .strictSourceRoute (byteAt d 0) (addrList (d.drop 1)) := by
              rw [hok.2]; unfold decodeIpv4Option
              rcases hsr with rfl | rfl <;> simp
            have hiss : o.isSourceRoute = true := by
              rw [ho_eq]; rcases hsr with rfl | rfl <;> rfl
            simp only [List.find?_cons, List.map_cons, decide_eq_true hsr, hiss]
            exact ⟨hsr, hok.1, by rw [ho_eq]⟩
          · have hns : o.isSourceRoute = false := by
              rw [hok.2]; unfold decodeIpv4Option
              by_cases h130 : t = 130 ∧ len = 11; · simp [h130, Ipv4Option.isSourceRoute]
              by_cases h136 : t = 136 ∧ len = 4; · simp [h130, h136, Ipv4Option.isSourceRoute]
              by_cases h148 : t = 148; · simp [h130, h136, h148, Ipv4Option.isSourceRoute]
              by_cases h68 : t = 68; · simp [h130, h136, h148, h68, Ipv4Option.isSourceRoute]
              by_cases h7 : t = 7
              · simp [h130, h136, h148, h68, h7, show t ≠ 131 by omega, show t ≠ 137 by omega, Ipv4Option.isSourceRoute]
              · simp [h130, h136, h148, h68, h7, show t ≠ 131 by omega, show t ≠ 137 by omega, Ipv4Option.isSourceRoute]
            simp only [List.find?_cons, List.map_cons, decide_eq_false hsr, hns]
            exact ih rest h2

private theorem returnSourceRoute_of_rev
    (src h0v dst : U32) (hops1 rev1 rev2 : Std.Array U32 9#usize)
    (n_all st n_gw : Nat)
    (hn_all_le9 : n_all ≤ 9) (hn_pos : 1 ≤ n_all) (hngw_pos : 1 ≤ n_gw)
    (hst_val : st = if h0v = src then 1 else 0)
    (hst_sum : st + n_gw = n_all)
    (hh0v : h0v = hops1.val[0]'(by have h9 : hops1.val.length = 9 := hops1.property.trans (by rfl); omega))
    (hdst : dst = hops1.val[n_all - 1]'(by have h9 : hops1.val.length = 9 := hops1.property.trans (by rfl); omega))
    (hrev1 : ∀ j (hj : j < n_gw - 1), rev1.val[j]'(by have h9 : rev1.val.length = 9 := rev1.property.trans (by rfl); omega) =
      hops1.val[st + n_gw - 2 - j]'(by have h9 : hops1.val.length = 9 := hops1.property.trans (by rfl); omega))
    (hrev2_v : rev2.val = rev1.val.set (n_gw - 1) src) :
    ReturnSourceRoute src.bv ((hops1.val.take n_all).map UScalar.bv) dst.bv
      ((rev2.val.take n_gw).map UScalar.bv) := by
  have h9_hops : hops1.val.length = 9 := hops1.property.trans (by rfl)
  have h9_r1 : rev1.val.length = 9 := rev1.property.trans (by rfl)
  have h9_r2 : rev2.val.length = 9 := rev2.property.trans (by rfl)
  have hcons : (hops1.val.take n_all).map UScalar.bv =
      h0v.bv :: ((hops1.val.take n_all).drop 1).map UScalar.bv := by
    rw [← List.map_cons]; congr 1
    have h1 : 0 < (hops1.val.take n_all).length := by rw [List.length_take, h9_hops]; omega
    conv_lhs => rw [← List.drop_zero (l := hops1.val.take n_all), List.drop_eq_getElem_cons h1, List.getElem_take, ← hh0v]
  have hgw_rev : (((hops1.val.take n_all).drop st).map UScalar.bv).reverse =
      dst.bv :: (((rev2.val.take n_gw).map UScalar.bv).take (n_gw - 1)) := by
    apply List.ext_getElem
    · simp [h9_hops, h9_r2]; omega
    · intro j hj1 hj2
      rw [List.getElem_reverse]
      cases j with
      | zero =>
        simp only [List.length_map, List.length_drop, List.length_take, List.getElem_cons_zero,
          List.getElem_map, List.getElem_drop, List.getElem_take]
        rw [hdst]; congr 1; congr 1
        rw [h9_hops, Nat.min_eq_left hn_all_le9]; omega
      | succ j' =>
        simp only [List.length_map, List.length_drop, List.length_take, List.getElem_cons_succ,
          List.getElem_take, List.getElem_map, List.getElem_drop]
        have hj'_lt : j' < n_gw - 1 := by simp [h9_r2] at hj2; omega
        have hget_r2 : rev2.val[j']'(by omega) = (rev1.val.set (n_gw - 1) src)[j']'(by rw [← hrev2_v]; omega) := by
          simp [hrev2_v]
        rw [hget_r2, List.getElem_set_ne (by omega), hrev1 j' hj'_lt]
        congr 1; congr 1
        rw [h9_hops, Nat.min_eq_left hn_all_le9]; omega
  have hfin : dst.bv = dst.bv ∧ (rev2.val.take n_gw).map UScalar.bv =
      ((rev2.val.take n_gw).map UScalar.bv).take (n_gw - 1) ++ ([src.bv] : List (BitVec UScalarTy.U32.numBits)) := by
    refine ⟨rfl, ?_⟩
    apply List.ext_getElem
    · simp [h9_r2]; omega
    · intro j hj1 hj2
      by_cases hlt : j < n_gw - 1
      · rw [List.getElem_append_left (by simp [h9_r2]; omega)]
        simp [List.getElem_take, List.getElem_map]
      · have hj_eq : j = n_gw - 1 := by simp [h9_r2] at hj1; omega
        subst hj_eq
        rw [List.getElem_append_right (by simp [h9_r2])]
        simp only [List.length_take, List.length_map, List.getElem_take, List.getElem_map]
        have : min (n_gw - 1) (min n_gw rev2.val.length) = n_gw - 1 := by rw [h9_r2]; omega
        simp only [this, Nat.sub_self, List.getElem_cons_zero]
        have hget_r2 : rev2.val[n_gw - 1]'(by omega) = (rev1.val.set (n_gw - 1) src)[n_gw - 1]'(by rw [← hrev2_v]; omega) := by
          simp [hrev2_v]
        rw [hget_r2, List.getElem_set_self]
  unfold ReturnSourceRoute; dsimp only
  rw [hcons]
  by_cases he : h0v = src
  · have hst1 : st = 1 := by simp [hst_val, he]
    have hbv : h0v.bv = src.bv := congrArg UScalar.bv he
    simp only [hbv, ↓reduceIte]
    rw [hst1] at hgw_rev; rw [hgw_rev]; exact hfin
  · have hst0 : st = 0 := by simp [hst_val, he]
    have hne_bv : h0v.bv ≠ src.bv := fun h => he (UScalar.eq_of_val_eq (by simpa [UScalar.bv_toNat] using congrArg BitVec.toNat h))
    simp only [hne_bv, ↓reduceIte, ← hcons]
    rw [hst0, List.drop_zero] at hgw_rev; rw [hgw_rev]; exact hfin

theorem reverse_source_route_spec (w : List UInt8) (hw : WellFormed4 w) (hclean : Clean4 w)
    (d_m : Ipv4Datagram) (hdm : ipv4Meaning w = some d_m)
    (src : U32) (hsrc : src.val = v4Src w)
    (opts : Slice U8) (hopts : wire opts.val = slice w 20 (v4HeaderLen w - 20)) :
    v4.reverse_source_route src opts ⦃ res =>
      match res with
      | none =>
          v4ReplyTarget d_m = src.bv ∧
          (∀ out : Ipv4Datagram, out.header.dst = src.bv → ReturnRouteRule d_m out)
      | some (opt_kind, dst, hops, count) =>
          (opt_kind = 131#u8 ∨ opt_kind = 137#u8) ∧
          1 ≤ count.val ∧ count.val ≤ 9 ∧
          v4ReplyTarget d_m = dst.bv ∧
          (let route' := (hops.val.take count.val).map UScalar.bv
           ∀ out : Ipv4Datagram, out.header.dst = dst.bv →
             (if opt_kind = 131#u8 then Ipv4Option.looseSourceRoute 4 route'
              else Ipv4Option.strictSourceRoute 4 route') ∈ out.header.options →
             ReturnRouteRule d_m out) ⦄ := by
  have hopts_len : opts.length ≤ 40 := by
    have : opts.length = (wire opts.val).length := by rw [wire_length]
    rw [this, hopts]; unfold slice; simp only [List.length_take, List.length_drop]
    unfold v4HeaderLen; have : v4Ihl w < 16 := by unfold v4Ihl; omega
    omega
  have hsrc_dm : d_m.header.src = src.bv := by
    unfold ipv4Meaning at hdm; dsimp only at hdm
    split at hdm
    · split at hdm
      · cases hdm; exact BitVec.eq_of_toNat_eq (by simp [← hsrc, Nat.mod_eq_of_lt (u32_lt src)])
      · cases hdm
    · cases hdm
  obtain ⟨herr_opt, hall_opt⟩ := (options_fault_none_iff w hw).mp hclean
  rw [← hopts] at herr_opt hall_opt
  have hos_ex : ∃ os, interpretAll (frameIpv4Options 20 (wire opts.val)).items = .ok os ∧
      d_m.header.options = os.map Prod.snd := by
    unfold ipv4Meaning at hdm; dsimp only at hdm
    rw [← hopts] at hdm
    split at hdm
    · cases hi : interpretAll (frameIpv4Options 20 (wire opts.val)).items with
      | error _ => rw [hi] at hdm; cases hdm
      | ok os => rw [hi] at hdm; injection hdm with hd; subst hd; exact ⟨os, rfl, rfl⟩
    · cases hdm
  obtain ⟨os, hos, hd_opts⟩ := hos_ex
  have hfind_int := find_source_route_interpret _ os hos
  unfold v4.reverse_source_route
  dsimp only
  have hloop0 := (reverse_source_route_loop0_spec opts hopts_len opts.length 0#usize (by simp)
    (Slice.len opts) 0#u8 0#usize false).2 rfl (by simpa using herr_opt)
  obtain ⟨⟨fp1, fk, fl⟩, hloop0_op, h0⟩ := ok_of_spec hloop0
  rw [hloop0_op, bind_ok]
  change (if ((fp1 >= Slice.len opts) || (fl < 3#usize)) = true then ok none else _) ⦃ _ ⦄
  simp only [show (0#usize : Usize).val = 0 from rfl, Nat.add_zero, List.drop_zero] at h0
  cases hfi : (frameIpv4Options 20 (wire opts.val)).items.find?
      (fun x => match x.2 with | .tlv t _ _ => t = 131 ∨ t = 137 | _ => false) with
  | none =>
    rw [hfi] at h0 hfind_int
    injection h0 with hfp1 hrest; injection hrest with hfk hfl
    subst hfp1; subst hfk; subst hfl
    have hcond : ((Slice.len opts >= Slice.len opts) || (0#usize < 3#usize)) = true := by
      simp [show Slice.len opts >= Slice.len opts by scalar_tac]
    rw [hcond]; simp only [↓reduceIte, WP.spec_ok]
    refine ⟨by unfold v4ReplyTarget; rw [hd_opts, hfind_int, hsrc_dm],
      fun out hout => by unfold ReturnRouteRule; rw [hd_opts, hfind_int, hsrc_dm]; exact hout⟩
  | some pair =>
    rcases pair with ⟨p, r⟩
    cases r with
    | single _ => rw [hfi] at h0; exact False.elim h0
    | tlv t len d =>
      rw [hfi] at h0 hfind_int
      obtain ⟨hfp1_eq, hp20, hfp1_lt, hfk_eq, hfl_eq, hlen2, hfp1_len, hd_eq⟩ := h0
      obtain ⟨ht_sr, hopterr, hos_find⟩ := hfind_int
      have hmem_raw : (p, RawOption.tlv t len d) ∈ (frameIpv4Options 20 (wire opts.val)).items :=
        List.mem_of_find?_eq_some hfi
      have hopen_f := (hall_opt p (.tlv t len d) hmem_raw).2
      have hlen_ge3_mod : len ≥ 3 ∧ (len - 3) % 4 = 0 := by
        unfold ipv4OptionErrors at hopterr; dsimp only at hopterr
        rcases ht_sr with rfl | rfl <;>
          (simp only [show (131 : Nat) ≠ 68 by decide, show (137 : Nat) ≠ 68 by decide,
             show (131 : Nat) = 131 ∨ (131 : Nat) = 137 ∨ (131 : Nat) = 7 by decide,
             show (137 : Nat) = 131 ∨ (137 : Nat) = 137 ∨ (137 : Nat) = 7 by decide,
             ↓reduceIte] at hopterr;
           by_cases hlt3 : len < 3
           · simp [hlt3] at hopterr
           · simp only [hlt3, ↓reduceIte, List.append_eq_nil_iff] at hopterr
             exact ⟨by omega, by by_contra hne; simp [hne] at hopterr⟩)
      have hd_len : d.length = len - 2 := by
        rw [hd_eq, List.length_take, List.length_drop, wire_length]; simp only [Slice.length] at hfp1_len; omega
      have hroute_len : routeLen (addrList (d.drop 1)) = len := by
        unfold routeLen addrList; simp only [List.length_map, List.length_range, List.length_drop, hd_len]; omega
      have hptr_gt : byteAt d 0 > routeLen (addrList (d.drop 1)) := by
        unfold Ipv4Options.openRoute at hopen_f
        rcases ht_sr with rfl | rfl <;> (simp only [true_or, or_true, true_and, decide_eq_false_iff_not, not_le] at hopen_f; omega)
      have hnot_bad : ((fp1 >= Slice.len opts) || (fl < 3#usize)) = false :=
        Bool.eq_false_iff.mpr (by
          rw [ne_eq, Bool.or_eq_true, not_or]
          constructor
          · intro h; have : opts.length ≤ fp1.val := by scalar_tac
            omega
          · intro h; have : fl.val < 3 := by scalar_tac
            omega)
      rw [hnot_bad]; simp only [Bool.false_eq_true, ↓reduceIte]
      step as ⟨i1, hi1⟩
      step as ⟨n_all, hn_all⟩
      have hn_all_eq : n_all.val = (len - 3) / 4 := by omega
      have hn_all_le9 : n_all.val ≤ 9 := by omega
      have hal_len : (addrList (d.drop 1)).length = n_all.val := by
        unfold addrList; simp only [List.length_map, List.length_range, List.length_drop, hd_len]; omega
      by_cases hn0 : n_all = 0#usize
      · simp only [hn0, ↓reduceIte]
        rw [WP.spec_ok]
        have hal_nil : addrList (d.drop 1) = [] := List.eq_nil_of_length_eq_zero (by rw [hal_len, hn0]; rfl)
        constructor
        · unfold v4ReplyTarget; rw [hd_opts, hos_find, hsrc_dm]
          rcases ht_sr with rfl | rfl <;> (simp only [↓reduceIte, show ¬ (137 : Nat) = 131 by decide]; rw [hal_nil]; rfl)
        · intro out hout
          unfold ReturnRouteRule; rw [hd_opts, hos_find, hsrc_dm]
          rcases ht_sr with rfl | rfl <;>
            (simp only [↓reduceIte, show ¬ (137 : Nat) = 131 by decide]
             exact ⟨hptr_gt, src.bv, [],
               by unfold ReturnSourceRoute; rw [hal_nil]; exact ⟨rfl, rfl⟩, hout, Or.inl rfl⟩)
      · simp only [hn0, ↓reduceIte]
        have hn_pos : 1 ≤ n_all.val := by
          have : n_all.val ≠ 0 := fun h => hn0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
          omega
        have hnot_gt9 : ¬ (n_all > 9#usize) := by scalar_tac
        simp only [hnot_gt9, ↓reduceIte, bind_ok]
        have hbound1 : fp1.val + 3 + n_all.val * 4 ≤ opts.length := by omega
        have hloop1 := reverse_source_route_loop1_spec opts fp1 n_all hn_all_le9 hbound1
          n_all.val 0#usize (Array.repeat 9#usize 0#u32) (by simp) (by simp) (fun _ h => by simp at h)
        apply WP.spec_bind hloop1
        intro hops1 hhops1
        have hhops_al : (hops1.val.take n_all.val).map UScalar.bv = addrList (d.drop 1) := by
          apply List.ext_getElem
          · rw [List.length_map, List.length_take, hal_len]
            have h9 : hops1.val.length = 9 := hops1.property.trans (by rfl)
            omega
          · intro j hj1 hj2
            simp only [List.getElem_map, List.getElem_take, addrList, List.getElem_range]
            apply BitVec.eq_of_toNat_eq
            rw [UScalar.bv_toNat, hhops1 j (by simp at hj1; omega)]
            change be32 (wire opts.val) (fp1.val + 3 + j * 4) = be32 (d.drop 1) (4 * j) % 2 ^ 32
            rw [show 4 * j = j * 4 by omega]
            have hlt : be32 (d.drop 1) (j * 4) < 2 ^ 32 := IpLayerWire.beNat_lt _ _ 4
            rw [Nat.mod_eq_of_lt hlt]
            have hj_lt : j < n_all.val := by simp at hj1; omega
            have hbe_eq : be32 (wire opts.val) (fp1.val + 3 + j * 4) = be32 (d.drop 1) (j * 4) := by
              unfold be32 beNat
              -- Both read bytes `fp1 + 3 + j*4 + k` for `k < 4`:
              have hba_eq : ∀ k < 4, byteAt (wire opts.val) (fp1.val + 3 + j * 4 + k) =
                  byteAt (d.drop 1) (j * 4 + k) := by
                intro k hk
                rw [hd_eq]; unfold byteAt
                rw [List.getElem?_drop, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
                congr 1; congr 1; congr 1; omega
              rw [show List.range 4 = [0, 1, 2, 3] from rfl]
              simp only [List.foldl_cons, List.foldl_nil, hba_eq 0 (by omega), hba_eq 1 (by omega),
                hba_eq 2 (by omega), hba_eq 3 (by omega)]
            exact hbe_eq
        step with Array.index_usize_spec hops1 0#usize (by simp) as ⟨h0v, hh0v⟩
        simp only [lift, bind_ok]
        let stU : Usize := core.convert.num.FromUsizeBool.from (h0v = src)
        have hstU_val : stU.val = if h0v = src then 1 else 0 := by
          dsimp only [stU]; by_cases he : h0v = src <;> simp [core.convert.num.FromUsizeBool.from, he]
        obtain ⟨n_gw, hn_gw_op, hn_gw⟩ := ok_of_spec (Usize.sub_spec (x := n_all) (y := stU) (by rw [hstU_val]; split_ifs <;> omega))
        rw [show n_all - core.convert.num.FromUsizeBool.from (decide (h0v = src)) = ok n_gw from hn_gw_op, bind_ok]
        have hngw_val : n_gw.val = n_all.val - stU.val := by omega
        by_cases hngw0 : n_gw = 0#usize
        · simp only [hngw0, ↓reduceIte, WP.spec_ok]
          -- `n_all = 1` and `h0v = src`, so `addrList (d.drop 1) = [src.bv]`!
          have hn1 : n_all.val = 1 ∧ h0v = src := by
            have : n_gw.val = 0 := by rw [hngw0]; rfl
            by_cases he : h0v = src
            · simp only [he, ↓reduceIte] at hstU_val; exact ⟨by omega, he⟩
            · simp only [he, ↓reduceIte] at hstU_val; omega
          have hal_sing : addrList (d.drop 1) = [src.bv] := by
            rw [← hhops_al, hn1.1]
            have htk1 : hops1.val.take 1 = [hops1.val[0]'(by simp)] := by
              apply List.ext_getElem
              · simp
              · intro j hj1 hj2; simp at hj1; subst hj1; simp
            rw [htk1, List.map_singleton, ← hh0v, hn1.2]
          constructor
          · unfold v4ReplyTarget; rw [hd_opts, hos_find, hsrc_dm]
            rcases ht_sr with rfl | rfl <;> (simp only [↓reduceIte, show ¬ (137 : Nat) = 131 by decide]; rw [hal_sing]; rfl)
          · intro out hout
            unfold ReturnRouteRule; rw [hd_opts, hos_find, hsrc_dm]
            rcases ht_sr with rfl | rfl <;>
              (simp only [↓reduceIte, show ¬ (137 : Nat) = 131 by decide]
               exact ⟨hptr_gt, src.bv, [],
                 by unfold ReturnSourceRoute; rw [hal_sing]; simp, hout, Or.inl rfl⟩)
        · simp only [hngw0, ↓reduceIte]
          have hngw_pos : 1 ≤ n_gw.val := by
            have : n_gw.val ≠ 0 := fun h => hngw0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
            omega
          have hst_sum : stU.val + n_gw.val = n_all.val := by
            rw [hstU_val] at hngw_val ⊢; split_ifs at hngw_val ⊢ <;> omega
          have h9_hops : hops1.val.length = 9 := hops1.property.trans (by rfl)
          obtain ⟨i3, hi3_op, hi3⟩ := ok_of_spec (Usize.add_spec (x := stU) (y := n_gw) (by
            have : stU.val + n_gw.val ≤ 9 := by omega
            scalar_tac))
          rw [show stU + n_gw = ok i3 from hi3_op, bind_ok]
          obtain ⟨i4, hi4_op, hi4⟩ := ok_of_spec (Usize.sub_spec (x := i3) (y := 1#usize) (by change 1 ≤ i3.val; omega))
          rw [show i3 - 1#usize = ok i4 from hi4_op, bind_ok]
          step with Array.index_usize_spec hops1 i4 (by scalar_tac) as ⟨dst, hdst⟩
          have hloop2 := reverse_source_route_loop2_spec hops1 stU n_gw (by omega) hngw_pos
            (n_gw.val - 1) 0#usize (Array.repeat 9#usize 0#u32) (by simp) (by simp) (fun _ h => by simp at h)
          apply WP.spec_bind hloop2
          intro rev1 hrev1
          step as ⟨i5, hi5⟩
          step with Array.update_spec rev1 i5 src (by scalar_tac) as ⟨rev2, hrev2⟩
          have hfk_or : fk = 131#u8 ∨ fk = 137#u8 := by
            rcases ht_sr with rfl | rfl
            · left; exact UScalar.eq_of_val_eq hfk_eq
            · right; exact UScalar.eq_of_val_eq hfk_eq
          -- Relate `gateways` to `hops1[stU .. n_all]`!
          have hlast_eq : (addrList (d.drop 1)).reverse.head? = some dst.bv := by
            rw [← hhops_al, ← List.getLast?_eq_head?_reverse]
            have hne : (hops1.val.take n_all.val).map UScalar.bv ≠ [] := by
              intro h; have := congrArg List.length h; simp [h9_hops] at this; omega
            rw [List.getLast?_eq_some_getLast hne]
            congr 1
            rw [List.getLast_eq_getElem]
            simp only [List.length_map, List.length_take, List.getElem_map, List.getElem_take]
            rw [hdst]; congr 1; congr 1
            have : min n_all.val hops1.val.length = n_all.val := Nat.min_eq_left (by omega)
            have := hi4.1; change i4.val = i3.val - 1 at this
            omega
          have hv4rt : v4ReplyTarget d_m = dst.bv := by
            unfold v4ReplyTarget; rw [hd_opts, hos_find]
            cases hrev_l : (addrList (d.drop 1)).reverse with
            | nil => rw [hrev_l] at hlast_eq; cases hlast_eq
            | cons hp tl =>
              rw [hrev_l] at hlast_eq; injection hlast_eq with hhp
              rcases ht_sr with rfl | rfl <;>
                (simp only [↓reduceIte, show ¬ (137 : Nat) = 131 by decide]; rw [hrev_l]; exact hhp)
          have hret_sr : ReturnSourceRoute src.bv (addrList (d.drop 1)) dst.bv
              ((rev2.val.take n_gw.val).map UScalar.bv) := by
            rw [← hhops_al]
            exact returnSourceRoute_of_rev src h0v dst hops1 rev1 rev2 n_all.val stU.val n_gw.val
              hn_all_le9 hn_pos hngw_pos hstU_val hst_sum hh0v
              (by rw [hdst]; congr 1; have := hi4.1; change i4.val = i3.val - 1 at this; omega)
              hrev1 (by simp [hrev2, Array.set, hi5])
          refine ⟨hfk_or, hngw_pos, by omega, hv4rt, fun out hout hmem => ?_⟩
          unfold ReturnRouteRule; rw [hd_opts, hos_find, hsrc_dm]
          rcases ht_sr with rfl | rfl
          · have hfk131 : fk = 131#u8 := UScalar.eq_of_val_eq hfk_eq
            simp only [hfk131, ↓reduceIte] at hmem
            exact ⟨hptr_gt, dst.bv, (rev2.val.take n_gw.val).map UScalar.bv, hret_sr, hout, Or.inr hmem⟩
          · have hfk137 : fk = 137#u8 := UScalar.eq_of_val_eq hfk_eq
            simp only [hfk137, show ¬ (137#u8 : U8) = 131#u8 by decide, ↓reduceIte] at hmem
            exact ⟨hptr_gt, dst.bv, (rev2.val.take n_gw.val).map UScalar.bv, hret_sr, hout, Or.inr hmem⟩

def routeHopsBytes (hops : List U32) : List U8 :=
  (hops.map (fun x => (core.num.U32.to_be_bytes x).val)).flatten

theorem routeHopsBytes_len (hops : List U32) : (routeHopsBytes hops).length = hops.length * 4 := by
  induction hops with
  | nil => rfl
  | cons a tl ih =>
    simp only [routeHopsBytes, List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    have h4 : (core.num.U32.to_be_bytes a).val.length = 4 := by simp
    change (core.num.U32.to_be_bytes a).val.length + (routeHopsBytes tl).length = (tl.length + 1) * 4
    omega

theorem routeHopsBytes_addrList (hops : List U32) :
    addrList (wire (routeHopsBytes hops)) = hops.map UScalar.bv := by
  induction hops with
  | nil => simp [routeHopsBytes, addrList]
  | cons a tl ih =>
    have ha4 : (wire (core.num.U32.to_be_bytes a).val).length = 4 := by
      rw [u32_to_be_bytes_wire]; simp [natBytes]
    have hcat : wire (routeHopsBytes (a :: tl)) =
        wire (core.num.U32.to_be_bytes a).val ++ wire (routeHopsBytes tl) := by
      simp [routeHopsBytes, wire]
    rw [hcat]
    apply List.ext_getElem
    · unfold addrList
      simp only [List.length_map, List.length_range, List.length_append, ha4, wire_length,
        routeHopsBytes_len, List.length_cons]
      omega
    · intro i hi1 hi2
      cases i with
      | zero =>
        simp only [addrList, List.getElem_map, List.getElem_range, Nat.mul_zero, List.getElem_cons_zero]
        apply BitVec.eq_of_toNat_eq
        rw [UScalar.bv_toNat, BitVec.toNat_ofNat]
        have hlt : be32 (wire (core.num.U32.to_be_bytes a).val ++ wire (routeHopsBytes tl)) 0 < 2 ^ 32 :=
          IpLayerWire.beNat_lt _ _ 4
        rw [Nat.mod_eq_of_lt hlt]
        have hba : ∀ k < 4, byteAt (wire (core.num.U32.to_be_bytes a).val ++ wire (routeHopsBytes tl)) k =
            byteAt (natBytes 4 a.val) k := by
          intro k hk
          rw [byteAt_append_left _ _ k (by omega), u32_to_be_bytes_wire]
        unfold be32 beNat; rw [show List.range 4 = [0, 1, 2, 3] from rfl]
        simp only [List.foldl_cons, List.foldl_nil, hba 0 (by omega), hba 1 (by omega),
          hba 2 (by omega), hba 3 (by omega)]
        have := beNat_natBytes 4 a.val
        unfold beNat at this; rw [show List.range 4 = [0, 1, 2, 3] from rfl] at this
        simp only [List.foldl_cons, List.foldl_nil] at this
        rw [this, show (256 ^ 4 : Nat) = 2 ^ 32 from rfl, Nat.mod_eq_of_lt (u32_lt a)]
      | succ j =>
        simp only [addrList, List.getElem_map, List.getElem_range, List.getElem_cons_succ]
        have hj : j < (addrList (wire (routeHopsBytes tl))).length := by
          rw [ih]; simpa using hi2
        have hjt : j < tl.length := by simp at hi2; omega
        have hget : (addrList (wire (routeHopsBytes tl)))[j]'hj = tl[j].bv := by
          have heq' := congrArg (fun l => l[j]?) ih
          rw [List.getElem?_eq_getElem hj, List.getElem?_map, List.getElem?_eq_getElem hjt] at heq'
          exact Option.some.inj heq'
        have hget_val : (addrList (wire (routeHopsBytes tl)))[j]'hj =
            BitVec.ofNat 32 (be32 (wire (routeHopsBytes tl)) (4 * j)) := by
          simp [addrList]
        trans BitVec.ofNat 32 (be32 (wire (routeHopsBytes tl)) (4 * j))
        swap
        · rw [← hget_val]; exact hget
        apply congrArg (BitVec.ofNat 32); unfold be32 beNat; rw [show List.range 4 = [0, 1, 2, 3] from rfl]
        have hba : ∀ k < 4, byteAt (wire (core.num.U32.to_be_bytes a).val ++ wire (routeHopsBytes tl)) (4 * (j + 1) + k) =
            byteAt (wire (routeHopsBytes tl)) (4 * j + k) := by
          intro k hk
          unfold byteAt; rw [List.getElem?_append_right (by rw [ha4]; omega), ha4, show 4 * (j + 1) + k - 4 = 4 * j + k by omega]
        simp only [List.foldl_cons, List.foldl_nil, hba 0 (by omega), hba 1 (by omega),
          hba 2 (by omega), hba 3 (by omega)]

theorem routeOpts_frame_and_encodes (opt_kind : U8) (hk_sr : opt_kind = 131#u8 ∨ opt_kind = 137#u8)
    (hops : List U32) (hpos : 1 ≤ hops.length) (hle9 : hops.length ≤ 9)
    (z0 z2 z3 z8 c0 c1 : U8) (s dd payload_u8 : List U8)
    (hs : s.length = 4) (hd : dd.length = 4)
    (O : List U8)
    (hO_eq : O = [opt_kind, UScalar.ofNat (3 + hops.length * 4) (by scalar_tac), 4#u8] ++ routeHopsBytes hops ++ [0#u8])
    (h0 : z0.val = 64 + (20 + O.length) / 4)
    (h2 : z2.val * 256 + z3.val = 20 + O.length + payload_u8.length)
    (hc : c0.val * 256 + c1.val =
      Wire.internetChecksum (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 0#u8 0#u8 s dd O)) :
    let H := Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O
    let b := wire H ++ wire payload_u8
    ∃ d, Ipv4Encodes d b ∧ ipv4Meaning b false true = some d ∧
      d.header.ihl.toNat = (20 + O.length) / 4 ∧
      d.header.totalLength.toNat = 20 + O.length + payload_u8.length ∧
      d.header.tos.toNat = 0 ∧ d.header.identification.toNat = 0 ∧
      d.header.df = true ∧ d.header.mf = false ∧ d.header.fragmentOffset.toNat = 0 ∧
      d.header.ttl.toNat = z8.val ∧ d.header.protocol.toNat = 1 ∧
      d.header.src.toNat = beNat (wire s) 0 4 ∧ d.header.dst.toNat = beNat (wire dd) 0 4 ∧
      d.payload = wire payload_u8 ∧
      (if opt_kind = 131#u8 then Ipv4Option.looseSourceRoute 4 (hops.map UScalar.bv)
       else Ipv4Option.strictSourceRoute 4 (hops.map UScalar.bv)) ∈ d.header.options := by
  have hOlen : O.length = 4 + hops.length * 4 := by
    rw [hO_eq]; simp [routeHopsBytes_len]; omega
  have hO_wire : wire O =
      (UInt8.ofBitVec opt_kind.bv) :: (UInt8.ofNat (3 + hops.length * 4)) ::
      ((4 : UInt8) :: wire (routeHopsBytes hops) ++ [(0 : UInt8)]) := by
    rw [hO_eq]; simp only [wire, List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    congr 1; congr 1
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have hval : (UScalar.ofNat (ty := .U8) (3 + hops.length * 4) (by scalar_tac)).val = 3 + hops.length * 4 := rfl
    change (UInt8.ofBitVec (UScalar.ofNat (ty := .U8) (3 + hops.length * 4) _).bv).toNat = (UInt8.ofNat (3 + hops.length * 4)).toNat
    rw [UInt8.toNat_ofBitVec, UScalar.bv_toNat, hval, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hk_nat : (UInt8.ofBitVec opt_kind.bv).toNat = opt_kind.val := rfl
  have hlen_nat : (UInt8.ofNat (3 + hops.length * 4) : UInt8).toNat = 3 + hops.length * 4 := by
    rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hframe_eq : frameIpv4Options 20 (wire O) =
      { items := [(20, .tlv opt_kind.val (3 + hops.length * 4) ((4 : UInt8) :: wire (routeHopsBytes hops))),
                  (20 + (3 + hops.length * 4), .single 0)],
        error := none, padStart := 20 + (3 + hops.length * 4) + 1, padding := [] } := by
    rw [hO_wire]
    have hne0 : (UInt8.ofBitVec opt_kind.bv).toNat ≠ 0 := by rcases hk_sr with rfl | rfl <;> decide
    have hne1 : (UInt8.ofBitVec opt_kind.bv).toNat ≠ 1 := by rcases hk_sr with rfl | rfl <;> decide
    have hgood : ¬ ((UInt8.ofNat (3 + hops.length * 4) : UInt8).toNat < 2 ∨
        (UInt8.ofNat (3 + hops.length * 4) : UInt8).toNat - 2 >
        ((4 : UInt8) :: wire (routeHopsBytes hops) ++ [(0 : UInt8)]).length) := by
      rw [hlen_nat]; simp [wire_length, routeHopsBytes_len]; omega
    rw [Ipv4Options.frame_tlv 20 _ _ _ hne0 hne1 hgood]
    rw [hk_nat, hlen_nat]
    have htake : ((4 : UInt8) :: wire (routeHopsBytes hops) ++ [(0 : UInt8)]).take (3 + hops.length * 4 - 2) =
        (4 : UInt8) :: wire (routeHopsBytes hops) := by
      have hlen_l : ((4 : UInt8) :: wire (routeHopsBytes hops)).length = 3 + hops.length * 4 - 2 := by
        simp [wire_length, routeHopsBytes_len]; omega
      rw [show (4 : UInt8) :: wire (routeHopsBytes hops) ++ [(0 : UInt8)] =
          ((4 : UInt8) :: wire (routeHopsBytes hops)) ++ [(0 : UInt8)] from rfl]
      rw [← hlen_l, List.take_left]
    have hdrop : ((4 : UInt8) :: wire (routeHopsBytes hops) ++ [(0 : UInt8)]).drop (3 + hops.length * 4 - 2) = [(0 : UInt8)] := by
      have hlen_l : ((4 : UInt8) :: wire (routeHopsBytes hops)).length = 3 + hops.length * 4 - 2 := by
        simp [wire_length, routeHopsBytes_len]; omega
      rw [show (4 : UInt8) :: wire (routeHopsBytes hops) ++ [(0 : UInt8)] =
          ((4 : UInt8) :: wire (routeHopsBytes hops)) ++ [(0 : UInt8)] from rfl]
      rw [← hlen_l, List.drop_left]
    rw [htake, hdrop, Ipv4Options.frame0 _ _ _ rfl]
  have hwalk_ok : Ipv4Options.walkOk true false 0 (frameIpv4Options 20 (wire O)).items = true := by
    rw [hframe_eq]
    have htlv_ok : ipv4OptionErrors 20 (.tlv opt_kind.val (3 + hops.length * 4)
        ((4 : UInt8) :: wire (routeHopsBytes hops))) true true = [] := by
      unfold ipv4OptionErrors
      rcases hk_sr with rfl | rfl <;>
        simp only [show (131#u8 : U8).val = 131 by rfl, show (137#u8 : U8).val = 137 by rfl,
          show (131 : Nat) ≠ 68 by decide, show (137 : Nat) ≠ 68 by decide,
          show (131 : Nat) = 131 ∨ (131 : Nat) = 137 ∨ (131 : Nat) = 7 by decide,
          show (137 : Nat) = 131 ∨ (137 : Nat) = 137 ∨ (137 : Nat) = 7 by decide,
          show byteAt ((4 : UInt8) :: wire (routeHopsBytes hops)) 0 = 4 from rfl,
          show ¬ (3 + hops.length * 4 < 3) by omega,
          show ¬ ((3 + hops.length * 4 - 3) % 4 ≠ 0) by omega,
          show ¬ ((4 : Nat) < 4) by decide,
          show ¬ ((4 : Nat) ≥ 4 ∧ 4 ≤ 3 + hops.length * 4 ∧ 4 % 4 ≠ 0) by omega,
          show ¬ ((4 : Nat) ≥ 4 ∧ 4 ≤ 3 + hops.length * 4 ∧ 4 + 3 > 3 + hops.length * 4) by omega,
          true_or, or_true, ↓reduceIte, List.append_nil]
    rcases hk_sr with rfl | rfl
    · rw [show (131#u8 : U8).val = 131 from rfl] at htlv_ok ⊢
      simp only [Ipv4Options.walkOk, Ipv4Options.optErr, Ipv4Options.SecBadOpt, Ipv4Options.bitOf,
        Ipv4Options.onceBad, Ipv4Options.bitNum, htlv_ok, Bool.false_and, Bool.or_false,
        show ¬ (131 : Nat) = 130 by decide,
        show ipv4OptionErrors (20 + (3 + hops.length * 4)) (.single 0) true true = [] from rfl,
        false_and, or_false, ↓reduceIte]
      decide
    · rw [show (137#u8 : U8).val = 137 from rfl] at htlv_ok ⊢
      simp only [Ipv4Options.walkOk, Ipv4Options.optErr, Ipv4Options.SecBadOpt, Ipv4Options.bitOf,
        Ipv4Options.onceBad, Ipv4Options.bitNum, htlv_ok, Bool.false_and, Bool.or_false,
        show ¬ (137 : Nat) = 130 by decide,
        show ipv4OptionErrors (20 + (3 + hops.length * 4)) (.single 0) true true = [] from rfl,
        false_and, or_false, ↓reduceIte]
      decide
  obtain ⟨d, henc, htos, hid, _, hdf, hmf, hfo, httl, hpr, hsrc, hdst, hpay⟩ :=
    Ipv4Encode.encodes_of z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O
      (wire payload_u8) true false 0 hs hd (by omega) (by omega) h0
      (by simpa [wire_length] using h2) (by decide) (by omega) (fun h => by cases h)
      hc (by change (frameIpv4Options 20 (wire O)).error = none; rw [hframe_eq])
      (by change ∀ k < (frameIpv4Options 20 (wire O)).padding.length, _; rw [hframe_eq]; intro k hk; simp at hk)
      hwalk_ok
  have hmean_true : ipv4Meaning (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8) true = some d := by
    change ipv4Meaning (IpCodecWire.octets _ ++ wire payload_u8) true = some d
    exact henc.2.2.2.2
  have hhl_eq : v4HeaderLen (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8) = 20 + O.length := by
    unfold v4HeaderLen v4Ihl
    have hb0 : byteAt (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8) 0 = z0.val := by
      simp [Ipv4Encode.hdrList, byteAt, wire]
    rw [hb0, h0]; omega
  have htl_eq : v4TotalLength (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8) = 20 + O.length + payload_u8.length := by
    have h1 : v4TotalLength (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8) =
        (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8).length := henc.2.1.symm
    rw [h1]
    simp only [List.length_append, wire_length, Ipv4Encode.hdrList, List.length_cons, List.length_nil, hs, hd]
  have hslice_O : slice (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8) 20 (20 + O.length - 20) = wire O := by
    unfold slice
    have hpre20 : (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8).drop 20 =
        wire O ++ wire payload_u8 := by
      let pre := [z0, 0#u8, z2, z3, 0#u8, 0#u8, 64#u8, 0#u8, z8, 1#u8, c0, c1] ++ s ++ dd
      have hplen : (wire pre).length = 20 := by simp [pre, wire_length, hs, hd]
      have h1 : wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8 =
          wire pre ++ (wire O ++ wire payload_u8) := by
        simp [pre, Ipv4Encode.hdrList, wire, List.append_assoc]
      rw [h1, ← hplen, List.drop_left]
    rw [hpre20, Nat.add_sub_cancel_left]
    rw [show O.length = (wire O).length from (wire_length O).symm, List.take_left]
  have hint_eq : ∀ sendB : Bool,
      interpretAll (frameIpv4Options 20 (wire O)).items sendB true =
      .ok [(20, if opt_kind = 131#u8 then Ipv4Option.looseSourceRoute 4 (hops.map UScalar.bv)
                else Ipv4Option.strictSourceRoute 4 (hops.map UScalar.bv)),
           (20 + (3 + hops.length * 4), .endOfList)] := by
    intro sendB
    rw [hframe_eq]
    have htlv_ok : ipv4OptionErrors 20 (.tlv opt_kind.val (3 + hops.length * 4)
        ((4 : UInt8) :: wire (routeHopsBytes hops))) sendB true = [] := by
      unfold ipv4OptionErrors
      rcases hk_sr with rfl | rfl <;>
        simp only [show (131#u8 : U8).val = 131 by rfl, show (137#u8 : U8).val = 137 by rfl,
          show (131 : Nat) ≠ 68 by decide, show (137 : Nat) ≠ 68 by decide,
          show (131 : Nat) = 131 ∨ (131 : Nat) = 137 ∨ (131 : Nat) = 7 by decide,
          show (137 : Nat) = 131 ∨ (137 : Nat) = 137 ∨ (137 : Nat) = 7 by decide,
          show byteAt ((4 : UInt8) :: wire (routeHopsBytes hops)) 0 = 4 from rfl,
          show ¬ (3 + hops.length * 4 < 3) by omega,
          show ¬ ((3 + hops.length * 4 - 3) % 4 ≠ 0) by omega,
          show ¬ ((4 : Nat) < 4) by decide,
          show ¬ ((4 : Nat) ≥ 4 ∧ 4 ≤ 3 + hops.length * 4 ∧ 4 % 4 ≠ 0) by omega,
          show ¬ ((4 : Nat) ≥ 4 ∧ 4 ≤ 3 + hops.length * 4 ∧ 4 + 3 > 3 + hops.length * 4) by omega,
          true_or, or_true, ↓reduceIte, List.append_nil]
    have hdec : decodeIpv4Option (.tlv opt_kind.val (3 + hops.length * 4)
        ((4 : UInt8) :: wire (routeHopsBytes hops))) =
        (if opt_kind = 131#u8 then Ipv4Option.looseSourceRoute 4 (hops.map UScalar.bv)
         else Ipv4Option.strictSourceRoute 4 (hops.map UScalar.bv)) := by
      unfold decodeIpv4Option
      rcases hk_sr with rfl | rfl <;>
        simp [routeHopsBytes_addrList, show byteAt ((4 : UInt8) :: wire (routeHopsBytes hops)) 0 = 4 from rfl]
    simp only [interpretAll, interpretIpv4Option, htlv_ok, hdec,
      show ipv4OptionErrors (20 + (3 + hops.length * 4)) (.single 0) sendB true = [] from rfl,
      show decodeIpv4Option (.single 0) = .endOfList from rfl,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hmean_false : ipv4Meaning (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8) false true = some d := by
    rw [← hmean_true]
    unfold ipv4Meaning; dsimp only
    rw [hhl_eq, hslice_O, hint_eq false, hint_eq true]
  have hfields_extra : d.header.ihl.toNat = (20 + O.length) / 4 ∧
      d.header.totalLength.toNat = 20 + O.length + payload_u8.length ∧
      (if opt_kind = 131#u8 then Ipv4Option.looseSourceRoute 4 (hops.map UScalar.bv)
       else Ipv4Option.strictSourceRoute 4 (hops.map UScalar.bv)) ∈ d.header.options := by
    unfold ipv4Meaning at hmean_true; dsimp only at hmean_true
    rw [hhl_eq, htl_eq, hslice_O, hint_eq true] at hmean_true
    split at hmean_true
    · injection hmean_true with hd_eq; subst hd_eq
      refine ⟨?_, ?_, List.mem_cons_self⟩
      · simp only [BitVec.toNat_ofNat]
        have : v4Ihl (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8) = (20 + O.length) / 4 := by
          unfold v4HeaderLen at hhl_eq; omega
        rw [this]; exact Nat.mod_eq_of_lt (by omega)
      · simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := u8_lt z2; have := u8_lt z3; omega)
    · cases hmean_true
  exact ⟨d, henc, hmean_false, hfields_extra.1, hfields_extra.2.1, htos, hid, hdf, hmf, hfo,
    httl, hpr,
    by rw [hsrc]; rfl, by rw [hdst]; rfl, hpay.1, hfields_extra.2.2⟩

theorem send_echo_with_route_loop_spec (a : Std.Array U32 9#usize) (cnt : Usize)
    (hcnt : cnt.val ≤ 9) :
    ∀ (n : Nat) (k : Usize) (out : Slice U8), cnt.val - k.val ≤ n →
      23 + cnt.val * 4 ≤ out.length →
      v4.send_echo_with_route_loop a cnt out k ⦃ out' =>
        out'.length = out.length ∧
        out'.val.take (23 + k.val * 4) = out.val.take (23 + k.val * 4) ∧
        out'.val.drop (23 + cnt.val * 4) = out.val.drop (23 + cnt.val * 4) ∧
        out'.val.slice (23 + k.val * 4) (23 + cnt.val * 4) = routeHopsBytes ((a.val.take cnt.val).drop k.val) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k out hk hlen
    rw [v4.send_echo_with_route_loop]
    have hge : ¬ (k < cnt) := by scalar_tac
    simp only [hge, ↓reduceIte]
    rw [WP.spec_ok]
    have hkeq : k.val ≥ cnt.val := by scalar_tac
    have hdrop : (a.val.take cnt.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp; omega
    refine ⟨rfl, rfl, rfl, ?_⟩
    rw [hdrop]; unfold List.slice routeHopsBytes; simp [show 23 + cnt.val * 4 - (23 + k.val * 4) = 0 by omega]
  | succ n ih =>
    intro k out hk hlen
    rw [v4.send_echo_with_route_loop]
    by_cases hlt : k < cnt
    · simp only [hlt, ↓reduceIte]
      have hkv : k.val < cnt.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨off, hoff⟩
      step as ⟨i2, hi2⟩
      obtain ⟨⟨s, back⟩, hmut, hsv, hsl, hback⟩ := ok_of_spec (show
          core.slice.index.SliceIndexRangeUsizeSlice.index_mut
            { start := off, «end» := i2 } out ⦃ r =>
            r.1.val = out.val.slice off.val i2.val ∧ r.1.length = i2.val - off.val ∧
            ∀ s', (r.2 s').val = out.val.setSlice! off.val s'.val ⦄ by
        step as ⟨s, hs, hsl, hbk⟩; exact ⟨hs, hsl, fun s' => by rw [hbk s', Slice.setSlice!_val]⟩)
      rw [hmut, bind_ok]
      step with Array.index_usize_spec a k (by scalar_tac) as ⟨ak, hak⟩
      simp only [lift, bind_ok]
      obtain ⟨s2, hs2, hs2v⟩ := ok_of_spec (show
          core.slice.Slice.copy_from_slice core.marker.CopyU8 s (Array.to_slice (core.num.U32.to_be_bytes ak)) ⦃ s2 =>
            s2.val = (core.num.U32.to_be_bytes ak).val ⦄ by
        step as ⟨s2, hs2⟩; rw [hs2]; simp [Array.to_slice])
      rw [hs2, bind_ok]
      step as ⟨k1, hk1⟩
      let out1 := back s2
      have hout1_v : out1.val = out.val.setSlice! off.val (core.num.U32.to_be_bytes ak).val := by
        rw [hback, hs2v]
      have hout1_len : out1.length = out.length := by
        show out1.val.length = out.val.length; rw [hout1_v, List.length_setSlice!]
      have h4ak : (core.num.U32.to_be_bytes ak).val.length = 4 := by simp
      have htake1 : out1.val.take (23 + k.val * 4) = out.val.take (23 + k.val * 4) := by
        rw [hout1_v]; apply List.ext_getElem
        · simp [List.length_setSlice!]
        · intro j hj1 hj2
          rw [List.getElem_take, List.getElem_take]
          have hj_lt : j < off.val := by simp at hj1; omega
          have := List.setSlice!_getElem?_prefix out.val (core.num.U32.to_be_bytes ak).val off.val j hj_lt
          rw [List.getElem?_eq_getElem (by rw [List.length_setSlice!]; simp at hj1; omega),
              List.getElem?_eq_getElem (by simp at hj2; omega)] at this
          exact Option.some.inj this
      have hslice_ak : out1.val.slice (23 + k.val * 4) (23 + k1.val * 4) = (core.num.U32.to_be_bytes ak).val := by
        rw [hout1_v]; apply List.ext_getElem
        · simp [List.slice_length, List.length_setSlice!, h4ak]; simp only [Slice.length] at hlen; omega
        · intro j hj1 hj2
          have hj4 : j < 4 := by simpa [h4ak] using hj2
          have hget : (out.val.setSlice! off.val (core.num.U32.to_be_bytes ak).val)[off.val + j]? =
              (core.num.U32.to_be_bytes ak).val[j]? := by
            rw [List.setSlice!_getElem?_middle out.val (core.num.U32.to_be_bytes ak).val off.val (off.val + j)
              ⟨by omega, by omega, by simp only [Slice.length] at hlen; omega⟩]
            simp
          have h1 : (out.val.setSlice! off.val (core.num.U32.to_be_bytes ak).val).slice (23 + k.val * 4) (23 + k1.val * 4)
              = (out.val.setSlice! off.val (core.num.U32.to_be_bytes ak).val).slice off.val (off.val + 4) := by
            congr 1 <;> omega
          have hgs := List.getElem?_slice off.val (off.val + 4) j
            (out.val.setSlice! off.val (core.num.U32.to_be_bytes ak).val)
            ⟨by rw [List.length_setSlice!]; simp only [Slice.length] at hlen; omega, by omega⟩
          rw [← h1, List.getElem?_eq_getElem hj1] at hgs
          exact Option.some.inj (hgs.trans (hget.trans (List.getElem?_eq_getElem hj2)))
      have hdrop1 : out1.val.drop (23 + cnt.val * 4) = out.val.drop (23 + cnt.val * 4) := by
        rw [hout1_v]; apply List.ext_getElem
        · simp [List.length_setSlice!]
        · intro j hj1 hj2
          rw [List.getElem_drop, List.getElem_drop]
          have := List.setSlice!_getElem?_suffix out.val (core.num.U32.to_be_bytes ak).val off.val
            (23 + cnt.val * 4 + j) (by omega)
          rw [List.getElem?_eq_getElem (by rw [List.length_setSlice!]; simp at hj1; omega),
              List.getElem?_eq_getElem (by simp at hj2; omega)] at this
          exact Option.some.inj this
      apply WP.spec_mono (ih k1 out1 (by omega) (by rw [hout1_len]; exact hlen))
      intro out' ⟨hlen', htk', hdr', hsl'⟩
      refine ⟨hlen'.trans hout1_len, ?_, hdr'.trans hdrop1, ?_⟩
      · have : out'.val.take (23 + k.val * 4) = (out'.val.take (23 + k1.val * 4)).take (23 + k.val * 4) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [this, htk', List.take_take, Nat.min_eq_left (by omega), htake1]
      · have hsplit : out'.val.slice (23 + k.val * 4) (23 + cnt.val * 4) =
            out'.val.slice (23 + k.val * 4) (23 + k1.val * 4) ++ out'.val.slice (23 + k1.val * 4) (23 + cnt.val * 4) := by
          unfold List.slice
          have hk1_v : k1.val = k.val + 1 := by omega
          have h1 : out'.val.drop (23 + k.val * 4) =
              (out'.val.drop (23 + k.val * 4)).take (23 + k1.val * 4 - (23 + k.val * 4)) ++
              (out'.val.drop (23 + k.val * 4)).drop (23 + k1.val * 4 - (23 + k.val * 4)) :=
            (List.take_append_drop _ _).symm
          conv_lhs => rw [h1]
          rw [List.take_append, List.take_take, Nat.min_eq_right (by omega), List.drop_drop]
          have hl : ((out'.val.drop (23 + k.val * 4)).take (23 + k1.val * 4 - (23 + k.val * 4))).length =
              23 + k1.val * 4 - (23 + k.val * 4) := by
            rw [List.length_take, List.length_drop]; simp only [Slice.length] at hlen hlen' hout1_len; omega
          rw [hl]
          have hsub_eq : 23 + cnt.val * 4 - (23 + k.val * 4) - (23 + k1.val * 4 - (23 + k.val * 4)) =
              23 + cnt.val * 4 - (23 + k1.val * 4) := by omega
          have hadd_eq : 23 + k.val * 4 + (23 + k1.val * 4 - (23 + k.val * 4)) = 23 + k1.val * 4 := by omega
          rw [hsub_eq, hadd_eq]
        have hsl_head : out'.val.slice (23 + k.val * 4) (23 + k1.val * 4) = (core.num.U32.to_be_bytes ak).val := by
          rw [← hslice_ak]; unfold List.slice
          rw [show 23 + k1.val * 4 - (23 + k.val * 4) = 23 + k1.val * 4 - (23 + k.val * 4) from rfl,
              ← List.drop_take, ← List.drop_take, htk']
        have hdrop_a : (a.val.take cnt.val).drop k.val = ak :: (a.val.take cnt.val).drop k1.val := by
          have hklt_t : k.val < (a.val.take cnt.val).length := by simp; omega
          rw [List.drop_eq_getElem_cons hklt_t, List.getElem_take, ← hak, hk1]
        rw [hsplit, hsl_head, hsl', hdrop_a]
        simp [routeHopsBytes]
    · simp only [hlt, ↓reduceIte]
      rw [WP.spec_ok]
      have hge : cnt.val ≤ k.val := by scalar_tac
      have hdrop : (a.val.take cnt.val).drop k.val = [] := by
        rw [List.drop_eq_nil_iff, List.length_take]; simp; omega
      refine ⟨rfl, rfl, rfl, ?_⟩
      rw [hdrop]; unfold List.slice routeHopsBytes; simp [show 23 + cnt.val * 4 - (23 + k.val * 4) = 0 by omega]

/-- Pure ICMPv4 Echo Reply payload bytes (`Icmp4Encodes`). -/
theorem echo_reply_payload_exists (id sq : BitVec 16) (pay : Bytes) :
    ∃ m : List U8, m.length = 8 + pay.length ∧ Icmp4Encodes (.echoReply 0 id sq pay) (wire m) := by
  let raw : List U8 :=
    [0#u8, 0#u8, 0#u8, 0#u8,
     Wire.byte (id.toNat / 256), Wire.byte id.toNat,
     Wire.byte (sq.toNat / 256), Wire.byte sq.toNat] ++
    pay.map (fun b => (⟨b.toBitVec⟩ : U8))
  let csum : Nat := Wire.internetChecksum raw
  let m : List U8 :=
    [0#u8, 0#u8, Wire.byte (csum / 256), Wire.byte csum,
     Wire.byte (id.toNat / 256), Wire.byte id.toNat,
     Wire.byte (sq.toNat / 256), Wire.byte sq.toNat] ++
    pay.map (fun b => (⟨b.toBitVec⟩ : U8))
  refine ⟨m, by dsimp only [m]; simp; omega, ?_⟩
  have hdrop8 : (wire m).drop 8 = pay := by
    let hd8 : List U8 := [0#u8, 0#u8, Wire.byte (csum / 256), Wire.byte csum,
      Wire.byte (id.toNat / 256), Wire.byte id.toNat, Wire.byte (sq.toNat / 256), Wire.byte sq.toNat]
    have hhd_len : (wire hd8).length = 8 := by simp [hd8, wire]
    have h1 : wire m = wire hd8 ++ pay.map (fun b => UInt8.ofBitVec b.toBitVec) := by
      dsimp only [m, hd8]; simp only [wire, List.map_append, List.map_cons, List.map_nil, List.map_map,
        List.cons_append, List.nil_append]; rfl
    rw [h1, ← hhd_len, List.drop_left]
    exact List.map_id pay
  have hlen : (wire m).length = 8 + pay.length := by dsimp only [m]; simp [wire]; omega
  have hb0 : byteAt (wire m) 0 = 0 := rfl
  have hb1 : byteAt (wire m) 1 = 0 := rfl
  have hbe4 : be16 (wire m) 4 = id.toNat := by
    unfold be16 beNat; rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add,
      show byteAt (wire m) 4 = (Wire.byte (id.toNat / 256)).val from rfl,
      show byteAt (wire m) 5 = (Wire.byte id.toNat).val from rfl, Wire.byte_val]
    have := id.isLt; omega
  have hbe6 : be16 (wire m) 6 = sq.toNat := by
    unfold be16 beNat; rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add,
      show byteAt (wire m) 6 = (Wire.byte (sq.toNat / 256)).val from rfl,
      show byteAt (wire m) 7 = (Wire.byte sq.toNat).val from rfl, Wire.byte_val]
    have := sq.isLt; omega
  have hraw_eq : overwrite (wire m) 2 [0, 0] = wire raw := by
    simp [overwrite, m, raw, wire]
  have htoW : toWire (wire raw) = raw := by
    change toWire (IpCodecWire.octets raw) = raw
    exact IpCodecWire.toWire_octets raw
  have hwith : withChecksum (wire m) 2 = wire m := by
    unfold withChecksum
    rw [hraw_eq]; dsimp only; rw [htoW]
    have hnat2 : natBytes 2 csum = [UInt8.ofBitVec (Wire.byte (csum / 256)).bv, UInt8.ofBitVec (Wire.byte csum).bv] := by
      have hlt : csum < 65536 := by unfold csum Wire.internetChecksum; have := Wire.foldCarries_lt (Wire.onesSum raw); omega
      unfold natBytes; rw [show List.range 2 = [0, 1] from rfl]
      simp only [List.map_cons, List.map_nil]
      congr 1
      · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (UInt8.ofNat _).toNat = (UInt8.ofBitVec _).toNat
        simp only [Nat.reduceSub, Nat.pow_one, UInt8.toNat_ofNat', UInt8.toNat_ofBitVec, UScalar.bv_toNat, Wire.byte_val]
        omega
      · congr 1; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (UInt8.ofNat _).toNat = (UInt8.ofBitVec _).toNat
        simp only [Nat.reduceSub, Nat.pow_zero, Nat.div_one, UInt8.toNat_ofNat', UInt8.toNat_ofBitVec, UScalar.bv_toNat, Wire.byte_val]
        omega
    rw [show Wire.internetChecksum raw = csum from rfl, hnat2]
    simp [overwrite, m, raw, wire]
  have hcv : ChecksumVerifies (wire m) :=
    IcmpWrite.checksum_verifies_of_withChecksum (wire m) 2 rfl (by omega) hwith.symm
  have hmean_er : icmp4Meaning (wire m) = some (.echoReply 0 id sq pay) := by
    unfold icmp4Meaning icmpType icmpCode; dsimp only; rw [hb0, hb1]
    rw [show icmp4MinLength 0 = 8 by decide]
    simp only [show ¬ (wire m).length < 8 by omega, ↓reduceIte, hbe4, hbe6, hdrop8, Option.some.injEq]
    have hid_bv : BitVec.ofNat 16 id.toNat = id := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt id.isLt])
    have hsq_bv : BitVec.ofNat 16 sq.toNat = sq := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sq.isLt])
    rw [hid_bv, hsq_bv]; rfl
  have hunused : ∀ k ∈ icmp4UnusedOctets (icmpType (wire m)) (icmpCode (wire m)), byteAt (wire m) k = 0 := by
    intro k hk
    have : icmp4UnusedOctets (icmpType (wire m)) (icmpCode (wire m)) = [] := by
      unfold icmp4UnusedOctets icmpType icmpCode; rw [hb0, hb1]; rfl
    rw [this] at hk; cases hk
  refine ⟨?_, hmean_er, hwith.symm, hunused, trivial, trivial⟩
  · intro e he
    cases e with
    | truncated =>
      unfold Icmp4HasError icmpType at he; rw [hb0, hlen] at he
      rw [show icmp4MinLength 0 = 8 by decide] at he
      omega
    | badChecksum => exact he.2 hcv
    | trailingOctets => unfold Icmp4HasError icmp4FixedLength icmpType at he; rw [hb0] at he; simp at he
    | undefinedCode => unfold Icmp4HasError icmpType icmpCode icmp4CodeZeroTypes at he; rw [hb0, hb1] at he; simp at he
    | shortQuote => unfold Icmp4HasError icmpType at he; rw [hb0] at he; simp at he

/-- Pure witness `Ipv4Datagram` for a direct ICMPv4 Echo Reply (used when
`hop4For = none`, so `Answer4` takes its `owe = [] ∧ ¬ ∃ hop, FirstHop` branch). -/
theorem direct_echo_reply_witness (from_ to_ : U32) (ttl : U8)
    (id sq : BitVec 16) (pay : Bytes) (htot : 28 + pay.length ≤ 65535) :
    ∃ out b, Ipv4Encodes out b ∧ Ipv4Whole out ∧
      out.header.ihl.toNat = 5 ∧ out.header.totalLength.toNat = 28 + pay.length ∧
      out.header.tos.toNat = 0 ∧ out.header.ttl.toNat = ttl.val ∧
      out.header.protocol.toNat = 1 ∧ out.header.src = from_.bv ∧ out.header.dst = to_.bv ∧
      Icmp4Encodes (.echoReply 0 id sq pay) out.payload := by
  obtain ⟨m, hmlen, hmenc⟩ := echo_reply_payload_exists id sq pay
  let tot : Nat := 28 + pay.length
  let s : List U8 := (core.num.U32.to_be_bytes from_).val
  let dd : List U8 := (core.num.U32.to_be_bytes to_).val
  let H := Ipv4Encode.hdrList 69#u8 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 0#u8 0#u8 s dd []
  let csum : Nat := Wire.internetChecksum H
  have hcsum_lt : csum < 65536 := by unfold csum Wire.internetChecksum; have := Wire.foldCarries_lt (Wire.onesSum H); omega
  obtain ⟨d, henc, htos, _, _, _, hmf, hfo, httl, hpr, hsrc, hdst, hpay⟩ :=
    Ipv4Encode.encodes_of 69#u8 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 (Wire.byte (csum / 256)) (Wire.byte csum) s dd []
      (wire m) true false 0 (by simp [s]) (by simp [dd]) (by simp) (by simp) (by decide)
      (by simp only [Wire.byte_val, wire_length, hmlen, List.length_nil, Nat.add_zero]; dsimp only [tot]; omega)
      (by decide) (by omega) (fun h => by cases h)
      (by simp only [Wire.byte_val]; change (csum / 256) % 256 * 256 + csum % 256 = csum; omega)
      (by simp [frameIpv4Options]) (by intro k hk; simp [frameIpv4Options] at hk)
      (by simp [frameIpv4Options, Ipv4Options.walkOk])
  have hbe_s : beNat (wire s) 0 4 = from_.val := by
    simp only [s, u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt from_)
  have hbe_d : beNat (wire dd) 0 4 = to_.val := by
    simp only [dd, u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt to_)
  have hmf_f := Ipv4Write.meaning_fields henc.2.2.2.2
  let bout := wire (Ipv4Encode.hdrList 69#u8 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 (Wire.byte (csum / 256)) (Wire.byte csum) s dd []) ++ wire m
  have hihl5 : d.header.ihl.toNat = 5 := by
    rw [hmf_f.1, BitVec.toNat_ofNat]
    have : v4Ihl bout = 5 := by unfold v4Ihl bout; simp [Ipv4Encode.hdrList, byteAt, wire]; decide
    change v4Ihl bout % 2 ^ 4 = 5
    rw [this]
  have htl_eq : d.header.totalLength.toNat = 28 + pay.length := by
    rw [hmf_f.2.1, BitVec.toNat_ofNat]
    change v4TotalLength bout % 2 ^ 16 = 28 + pay.length
    have h1 : v4TotalLength bout = bout.length := henc.2.1.symm
    have hblen : bout.length = 28 + pay.length := by
      simp only [bout, List.length_append, wire_length, Ipv4Encode.hdrList, List.length_cons, List.length_nil,
        show s.length = 4 by simp [s], show dd.length = 4 by simp [dd], hmlen]
      omega
    rw [h1, hblen]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨d, bout, henc, ⟨hfo, hmf⟩, hihl5, htl_eq, htos, httl, hpr,
    BitVec.eq_of_toNat_eq (by rw [hsrc]; change beNat (wire s) 0 4 = from_.val; exact hbe_s),
    BitVec.eq_of_toNat_eq (by rw [hdst]; change beNat (wire dd) 0 4 = to_.val; exact hbe_d),
    by rw [hpay.1]; exact hmenc⟩

/-- Pure witness `Ipv4Datagram` for a source-routed ICMPv4 Echo Reply (used when
`hop4For = none`). -/
theorem route_echo_reply_witness (from_ : U32) (opt_kind : U8)
    (hk_sr : opt_kind = 131#u8 ∨ opt_kind = 137#u8) (dst : U32) (hops : List U32)
    (hpos : 1 ≤ hops.length) (hle9 : hops.length ≤ 9) (ttl : U8)
    (id sq : BitVec 16) (pay : Bytes) (htot : 20 + (4 + hops.length * 4) + 8 + pay.length ≤ 65535) :
    ∃ out b, Ipv4Encodes out b ∧ Ipv4Whole out ∧
      out.header.ihl.toNat = (20 + (4 + hops.length * 4)) / 4 ∧
      out.header.totalLength.toNat = 20 + (4 + hops.length * 4) + 8 + pay.length ∧
      out.header.tos.toNat = 0 ∧ out.header.ttl.toNat = ttl.val ∧
      out.header.protocol.toNat = 1 ∧ out.header.src = from_.bv ∧ out.header.dst = dst.bv ∧
      Icmp4Encodes (.echoReply 0 id sq pay) out.payload ∧
      (if opt_kind = 131#u8 then Ipv4Option.looseSourceRoute 4 (hops.map UScalar.bv)
       else Ipv4Option.strictSourceRoute 4 (hops.map UScalar.bv)) ∈ out.header.options := by
  obtain ⟨m, hmlen, hmenc⟩ := echo_reply_payload_exists id sq pay
  let O : List U8 := [opt_kind, UScalar.ofNat (3 + hops.length * 4) (by scalar_tac), 4#u8] ++ routeHopsBytes hops ++ [0#u8]
  have hOlen : O.length = 4 + hops.length * 4 := by simp [O, routeHopsBytes_len]; omega
  let tot : Nat := 20 + O.length + (8 + pay.length)
  let s : List U8 := (core.num.U32.to_be_bytes from_).val
  let dd : List U8 := (core.num.U32.to_be_bytes dst).val
  let z0 : U8 := UScalar.ofNat (64 + (20 + O.length) / 4) (by scalar_tac)
  let H := Ipv4Encode.hdrList z0 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 0#u8 0#u8 s dd O
  let csum : Nat := Wire.internetChecksum H
  have hcsum_lt : csum < 65536 := by unfold csum Wire.internetChecksum; have := Wire.foldCarries_lt (Wire.onesSum H); omega
  obtain ⟨d, henc, _, hihl, htl, htos, _, _, hmf, hfo, httl, hpr, hsrc, hdst, hpay, hopt_mem⟩ :=
    routeOpts_frame_and_encodes opt_kind hk_sr hops hpos hle9 z0 (Wire.byte (tot / 256)) (Wire.byte tot)
      ttl (Wire.byte (csum / 256)) (Wire.byte csum) s dd m (by simp [s]) (by simp [dd]) O rfl
      (by simp [z0]) (by simp only [Wire.byte_val, hmlen]; dsimp only [tot]; omega)
      (by simp only [Wire.byte_val]; change (csum / 256) % 256 * 256 + csum % 256 = csum; omega)
  have hbe_s : beNat (wire s) 0 4 = from_.val := by
    simp only [s, u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt from_)
  have hbe_d : beNat (wire dd) 0 4 = dst.val := by
    simp only [dd, u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt dst)
  exact ⟨d, _, henc, ⟨hfo, hmf⟩, by rw [hihl, hOlen], by rw [htl, hOlen, hmlen]; omega,
    htos, httl, hpr, BitVec.eq_of_toNat_eq (by rw [hsrc, hbe_s]; rfl),
    BitVec.eq_of_toNat_eq (by rw [hdst, hbe_d]; rfl), by rw [hpay]; exact hmenc, hopt_mem⟩


end IpLayerV4
