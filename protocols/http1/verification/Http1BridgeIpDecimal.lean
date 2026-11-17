import Http1BridgeIp

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1ChunkLine (specByte specBytes if_t if_f)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge

theorem specByte_val (b : U8) : (specByte b).toNat = b.val := by
  unfold specByte
  apply UInt8.toNat_ofNat_of_lt
  exact Wire.val_lt b

theorem digit_bounds (b : U8) (h : isDigit (specByte b) = true) :
    48 ≤ b.val ∧ b.val ≤ 57 := by
  simpa [isDigit, UInt8.le_iff_toNat_le, specByte_val] using h

/-- The three-digit value calculated by the translated decimal-octet reader. -/
def tri16 (a b c : U16) : U16 :=
  core.num.U16.wrapping_add
    (core.num.U16.wrapping_add
      (core.num.U16.wrapping_mul (core.num.U16.wrapping_sub a 48#u16) 100#u16)
      (core.num.U16.wrapping_mul (core.num.U16.wrapping_sub b 48#u16) 10#u16))
    (core.num.U16.wrapping_sub c 48#u16)

theorem tri16_val (a b c : U8) (ha : isDigit (specByte a) = true)
    (hb : isDigit (specByte b) = true) (hc : isDigit (specByte c) = true) :
    (tri16 (UScalar.cast .U16 a) (UScalar.cast .U16 b) (UScalar.cast .U16 c)).val =
      (a.val - 48) * 100 + (b.val - 48) * 10 + (c.val - 48) := by
  obtain ⟨ha1, ha2⟩ := digit_bounds a ha
  obtain ⟨hb1, hb2⟩ := digit_bounds b hb
  obtain ⟨hc1, hc2⟩ := digit_bounds c hc
  simp only [tri16, core.num.U16.wrapping_add_val_eq,
    core.num.U16.wrapping_mul_val_eq, core.num.U16.wrapping_sub_val_eq, cast16_val]
  norm_num [U16.size, U16.numBits]
  omega

theorem dec_octet_from_port (bytes : Slice U8) (frm e : Usize) (g rest : List U8)
    (hp : http1.uri.port bytes frm = ok e) (he : e.val = frm.val + g.length)
    (hd : bytes.val.drop frm.val = g ++ rest)
    (hg : g.all (fun b => isDigit (specByte b)) = true) :
    http1.uri.dec_octet bytes frm = ok (if decOctetB (specBytes g) then some e else none) := by
  have hcount : (core.num.Usize.wrapping_sub e frm).val = g.length := by
    rw [wsub_val _ _ (by omega), he]
    omega
  have hgs : (specBytes g).all isDigit = true := by simpa [specBytes] using hg
  rw [← decRunB_eq _ hgs]
  match g with
  | [] =>
    have hc : core.num.Usize.wrapping_sub e frm = 0#usize := by
      apply UScalar.eq_of_val_eq
      exact hcount
    simp only [http1.uri.dec_octet, hp, lift, bind_ok, hc]
    simp [specBytes, decRunB]
  | [a] =>
    have hc : core.num.Usize.wrapping_sub e frm = 1#usize := by
      apply UScalar.eq_of_val_eq
      exact hcount
    simp only [http1.uri.dec_octet, hp, lift, bind_ok, hc]
    simp [at_eq, specBytes, decRunB]
  | [a, b] =>
    have hc : core.num.Usize.wrapping_sub e frm = 2#usize := by
      apply UScalar.eq_of_val_eq
      exact hcount
    have ha : at16 bytes.val frm.val = UScalar.cast .U16 a := by
      have h := at16_drop bytes.val frm.val 0
      simpa only [Nat.add_zero, hd, List.cons_append, at16_cons_zero] using h
    simp only [http1.uri.dec_octet, hp, lift, bind_ok, hc]
    by_cases hz : a = 48#u8
    · subst a
      simp [at_eq, ha, specBytes, decRunB,
        specByte]
    · have hsz : specByte a ≠ 0x30 := by
        exact fun h => hz (Http1ChunkLine.specByte_inj h)
      simp [at_eq, ha, specBytes, decRunB,
        cast16_eq_iff, hz, hsz]
  | [a, b, c] =>
    have hc : core.num.Usize.wrapping_sub e frm = 3#usize := by
      apply UScalar.eq_of_val_eq
      exact hcount
    have ha : at16 bytes.val frm.val = UScalar.cast .U16 a := by
      have h := at16_drop bytes.val frm.val 0
      simpa only [Nat.add_zero, hd, List.cons_append, at16_cons_zero] using h
    simp only [http1.uri.dec_octet, hp, lift, bind_ok, hc]
    by_cases hz : a = 48#u8
    · subst a
      simp [at_eq, ha, specBytes, decRunB,
        specByte]
    · have hsz : specByte a ≠ 0x30 := by
        exact fun h => hz (Http1ChunkLine.specByte_inj h)
      have hlen : frm.val + 3 ≤ bytes.val.length := by
        have h := congrArg List.length hd
        simp only [List.length_drop, List.length_append, List.length_cons,
          List.length_nil] at h
        omega
      have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
      have h1 : (core.num.Usize.wrapping_add frm 1#usize).val = frm.val + 1 :=
        wadd_val _ _ (by simp; omega)
      have h2 : (core.num.Usize.wrapping_add frm 2#usize).val = frm.val + 2 :=
        wadd_val _ _ (by simp; omega)
      have hb : at16 bytes.val (frm.val + 1) = UScalar.cast .U16 b := by
        rw [at16_drop, hd]
        rfl
      have hcc : at16 bytes.val (frm.val + 2) = UScalar.cast .U16 c := by
        rw [at16_drop, hd]
        rfl
      simp only [List.all_cons, Bool.and_eq_true, List.all_nil, and_true] at hg
      have hval := tri16_val a b c hg.1 hg.2.1 hg.2.2
      simp only [at_eq, ha, h1, h2, hb, hcc, bind_ok,
        show ¬ (3#usize : Usize) = 0#usize from by decide,
        show ¬ (3#usize : Usize) > 3#usize from by decide,
        show (3#usize : Usize) > 1#usize from by decide,
        decide_false, decide_true, Bool.false_or, Bool.true_and, Bool.false_eq_true,
        decide_eq_true_eq, ↓reduceIte]
      change (if (UScalar.cast .U16 a : U16) = UScalar.cast .U16 48#u8 then ok none else
        if tri16 (UScalar.cast .U16 a) (UScalar.cast .U16 b) (UScalar.cast .U16 c) > 255#u16
        then ok none else ok (some e)) = _
      rw [if_f (fun h => hz (cast16_inj h))]
      simp only [specBytes, List.map_cons, List.map_nil, decRunB, specByte_val]
      by_cases hv : (a.val - 48) * 100 + (b.val - 48) * 10 + (c.val - 48) ≤ 255
      · have hv' : ¬ tri16 (UScalar.cast .U16 a) (UScalar.cast .U16 b)
            (UScalar.cast .U16 c) > 255#u16 := by
          change ¬ 255 < _
          rw [hval]
          omega
        simp [hv, hv', hsz]
      · have hv' : tri16 (UScalar.cast .U16 a) (UScalar.cast .U16 b)
            (UScalar.cast .U16 c) > 255#u16 := by
          change 255 < _
          rw [hval]
          omega
        simp [hv, hv']
  | a :: b :: c :: d :: tail =>
    have hc : core.num.Usize.wrapping_sub e frm > 3#usize := by
      change 3 < _
      rw [hcount]
      simp
    simp only [http1.uri.dec_octet, hp, lift, bind_ok]
    rw [show decide (core.num.Usize.wrapping_sub e frm > 3#usize) = true from
      decide_eq_true_eq.mpr hc]
    simp [specBytes, decRunB]

/-- The decimal-octet reader checks the whole maximal run of digits. It
returns its end exactly when that run satisfies the reference dec-octet. -/
theorem dec_octet_spec (bytes : Slice U8) (frm : Usize) :
    ∃ e, e.val = frm.val + ((specBytes (bytes.val.drop frm.val)).takeWhile isDigit).length ∧
      http1.uri.dec_octet bytes frm = ok
        (if decOctetB ((specBytes (bytes.val.drop frm.val)).takeWhile isDigit)
          then some e else none) := by
  obtain ⟨e, hp, he⟩ := port_spec bytes frm
  let g := (bytes.val.drop frm.val).takeWhile (fun b => isDigit (specByte b))
  let rest := (bytes.val.drop frm.val).dropWhile (fun b => isDigit (specByte b))
  have hmap : specBytes g = (specBytes (bytes.val.drop frm.val)).takeWhile isDigit := by
    simp only [g, specBytes, List.takeWhile_map, Function.comp_def]
  have hlength : g.length = ((specBytes (bytes.val.drop frm.val)).takeWhile isDigit).length := by
    rw [← hmap, Http1ChunkLine.specBytes_length]
  have hd : bytes.val.drop frm.val = g ++ rest := List.takeWhile_append_dropWhile.symm
  have hg : g.all (fun b => isDigit (specByte b)) = true := takeWhile_all _ _
  have hres := dec_octet_from_port bytes frm e g rest hp (by rw [hlength]; exact he) hd hg
  rw [hmap] at hres
  exact ⟨e, he, hres⟩

#print axioms tri16_val
#print axioms dec_octet_spec

end Http1Bridge
