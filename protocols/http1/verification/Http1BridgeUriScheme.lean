import Http1BridgeUri
import Http1BridgeIp

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1ChunkLine (specByte specBytes octet_specByte if_t if_f)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge

theorem scheme_char_spec (b : U8) :
    ((((isAlpha (specByte b) || isDigit (specByte b)) || decide (b = 43#u8)) ||
      decide (b = 45#u8)) || decide (b = 46#u8)) = isSchemeChar (specByte b) := by
  rw [← octet_specByte b]
  generalize specByte b = x
  simp only [specByte_octet]
  revert x
  decide +kernel

theorem scheme_loop_stop (bytes : Slice U8) (e : Usize) :
    http1.uri.scheme_loop bytes e false = ok e := by
  rw [http1.uri.scheme_loop]
  simp only [Bool.false_eq_true, ↓reduceIte]

theorem scheme_loop_spec (bytes : Slice U8) :
    ∀ (k : Nat) (e : Usize), bytes.val.length - e.val = k →
      ∃ r, http1.uri.scheme_loop bytes e true = ok r ∧
        r.val = e.val + ((specBytes (bytes.val.drop e.val)).takeWhile isSchemeChar).length := by
  intro k
  induction k with
  | zero =>
    intro e hk
    have hge : bytes.val.length ≤ e.val := by omega
    rw [http1.uri.scheme_loop]
    simp only [↓reduceIte, at_eq, at16_ge _ _ hge, bind_ok, Ip.lt256,
      Bool.false_eq_true, scheme_loop_stop]
    exact ⟨e, rfl, by rw [Ip.drop_ge _ _ hge]; rfl⟩
  | succ k ih =>
    intro e hk
    have hlt : e.val < bytes.val.length := by omega
    have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
    have h1 : (core.num.Usize.wrapping_add e 1#usize).val = e.val + 1 :=
      wadd_val _ _ (by simp; omega)
    rw [http1.uri.scheme_loop]
    simp only [↓reduceIte, at_eq, at16_lt _ _ hlt, bind_ok, cast16_lt,
      lift, cast8_cast16, is_alpha_spec, is_digit_spec, scheme_char_spec]
    rw [Ip.drop_lt _ _ hlt, List.takeWhile_cons]
    generalize isSchemeChar (specByte bytes.val[e.val]) = g
    cases g with
    | true =>
      simp only [↓reduceIte]
      obtain ⟨r, hr, hrv⟩ := ih (core.num.Usize.wrapping_add e 1#usize) (by rw [h1]; omega)
      refine ⟨r, hr, ?_⟩
      rw [hrv, h1, List.length_cons]
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, scheme_loop_stop]
      exact ⟨e, rfl, rfl⟩

/-- `scheme` reads initial ALPHA and the longest scheme-character run. -/
theorem scheme_spec (bytes : Slice U8) (frm : Usize) :
    ∃ r, http1.uri.scheme bytes frm = ok r ∧
      r.val = frm.val + schemeLen (sbFrom bytes frm) := by
  unfold http1.uri.scheme
  simp only [at_eq, bind_ok]
  by_cases hlt : frm.val < bytes.val.length
  · rw [at16_lt _ _ hlt]
    simp only [cast16_le, ↓reduceIte, lift,
      cast8_cast16, is_alpha_spec, bind_ok]
    rw [show sbFrom bytes frm = specBytes (bytes.val.drop frm.val) from rfl,
      Ip.drop_lt _ _ hlt, schemeLen]
    generalize ha : isAlpha (specByte bytes.val[frm.val]) = a
    cases a with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨frm, rfl, rfl⟩
    | true =>
      simp only [↓reduceIte]
      have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
      have h1 : (core.num.Usize.wrapping_add frm 1#usize).val = frm.val + 1 :=
        wadd_val _ _ (by simp; omega)
      obtain ⟨r, hr, hrv⟩ := scheme_loop_spec bytes _
        (core.num.Usize.wrapping_add frm 1#usize) rfl
      refine ⟨r, hr, ?_⟩
      rw [hrv, h1]
      omega
  · rw [at16_ge _ _ (by omega)]
    simp only [show (256#u16 : U16) > 255#u16 from by decide, ↓reduceIte]
    exact ⟨frm, rfl, by rw [show sbFrom bytes frm = specBytes (bytes.val.drop frm.val) from rfl,
      Ip.drop_ge _ _ (by omega)]; rfl⟩

#print axioms scheme_spec

end Http1Bridge
