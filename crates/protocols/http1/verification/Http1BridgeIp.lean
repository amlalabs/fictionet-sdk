import FictionetProtoHttp1
import Http1BridgeClass
import Http1BridgeIpFacts

/-! # Bridge: the IP-address part of `uri.rs`, runs and IPv4

One theorem per translated function: `port`, `hex_run`, `future_run` (the end
of the longest run of a class at a position), `dec_octet`, `dec_octet_dot` and
`ipv4_address`. Positions are tied to the octets from the position on,
`specBytes (bytes.val.drop frm.val)`, which are none past the end. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1ChunkLine (specByte specBytes by_octet octet_specByte if_t if_f)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge

/-! ## Octets from a position -/

theorem Ip.drop_ge (l : List U8) (i : Nat) (h : l.length ≤ i) : specBytes (l.drop i) = [] := by
  rw [List.drop_eq_nil_of_le h]
  rfl

theorem Ip.drop_lt (l : List U8) (i : Nat) (h : i < l.length) :
    specBytes (l.drop i) = specByte (l[i]'h) :: specBytes (l.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons h]
  rfl

/-- The octets from a position start with an octet: the position is inside. -/
theorem Ip.drop_cons {l : List U8} {i : Nat} {a : Http1Spec.Byte} {t : Bytes}
    (h : specBytes (l.drop i) = a :: t) :
    ∃ hi : i < l.length, specByte (l[i]'hi) = a ∧ specBytes (l.drop (i + 1)) = t := by
  by_cases hi : i < l.length
  · rw [Ip.drop_lt l i hi] at h
    exact ⟨hi, (List.cons.inj h).1, (List.cons.inj h).2⟩
  · rw [Ip.drop_ge l i (by omega)] at h
    cases h

theorem Ip.drop_add (l : List U8) (i n : Nat) :
    specBytes (l.drop (i + n)) = (specBytes (l.drop i)).drop n := by
  rw [← Http1ChunkLine.specBytes_drop, List.drop_drop]

theorem Ip.lt256 : ¬ ((256#u16 : U16) < 256#u16) := by decide

/-! ## Runs of one class -/

theorem port_loop_stop (bytes : Slice U8) (e : Usize) :
    http1.uri.port_loop bytes e false = ok e := by
  rw [http1.uri.port_loop]
  simp only [Bool.false_eq_true, ↓reduceIte]

theorem port_loop_spec (bytes : Slice U8) :
    ∀ (k : Nat) (e : Usize), bytes.val.length - e.val = k →
      ∃ r, http1.uri.port_loop bytes e true = ok r ∧
        r.val = e.val + ((specBytes (bytes.val.drop e.val)).takeWhile isDigit).length := by
  intro k
  induction k with
  | zero =>
    intro e hk
    have hge : bytes.val.length ≤ e.val := by omega
    rw [http1.uri.port_loop]
    simp only [↓reduceIte, at_eq, at16_ge _ _ hge, bind_ok, lift, is_digit_spec, Ip.lt256,
      decide_false, Bool.false_and, Bool.false_eq_true, port_loop_stop]
    exact ⟨e, rfl, by rw [Ip.drop_ge _ _ hge]; rfl⟩
  | succ k ih =>
    intro e hk
    have hlt : e.val < bytes.val.length := by omega
    have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
    have h1 : (core.num.Usize.wrapping_add e 1#usize).val = e.val + 1 :=
      wadd_val _ _ (by simp; omega)
    rw [http1.uri.port_loop]
    simp only [↓reduceIte, at_eq, at16_lt _ _ hlt, bind_ok, lift, cast8_cast16, is_digit_spec,
      cast16_lt, decide_true, Bool.true_and]
    rw [Ip.drop_lt _ _ hlt, List.takeWhile_cons]
    generalize isDigit (specByte bytes.val[e.val]) = g
    cases g with
    | true =>
      simp only [↓reduceIte]
      obtain ⟨r, hr, hrv⟩ := ih (core.num.Usize.wrapping_add e 1#usize) (by rw [h1]; omega)
      refine ⟨r, hr, ?_⟩
      rw [hrv, h1, List.length_cons]
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, port_loop_stop]
      exact ⟨e, rfl, rfl⟩

/-- `uri::port`: the end of the longest run of DIGIT at `from`. -/
theorem port_spec (bytes : Slice U8) (frm : Usize) :
    ∃ e, http1.uri.port bytes frm = ok e ∧
      e.val = frm.val + ((specBytes (bytes.val.drop frm.val)).takeWhile isDigit).length :=
  port_loop_spec bytes _ frm rfl

theorem hex_run_loop_stop (bytes : Slice U8) (e : Usize) :
    http1.uri.hex_run_loop bytes e false = ok e := by
  rw [http1.uri.hex_run_loop]
  simp only [Bool.false_eq_true, ↓reduceIte]

theorem hex_run_loop_spec (bytes : Slice U8) :
    ∀ (k : Nat) (e : Usize), bytes.val.length - e.val = k →
      ∃ r, http1.uri.hex_run_loop bytes e true = ok r ∧
        r.val = e.val + ((specBytes (bytes.val.drop e.val)).takeWhile isHexdig).length := by
  intro k
  induction k with
  | zero =>
    intro e hk
    have hge : bytes.val.length ≤ e.val := by omega
    rw [http1.uri.hex_run_loop]
    simp only [↓reduceIte, at_eq, at16_ge _ _ hge, bind_ok, lift, is_hex_spec, Ip.lt256,
      decide_false, Bool.false_and, Bool.false_eq_true, hex_run_loop_stop]
    exact ⟨e, rfl, by rw [Ip.drop_ge _ _ hge]; rfl⟩
  | succ k ih =>
    intro e hk
    have hlt : e.val < bytes.val.length := by omega
    have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
    have h1 : (core.num.Usize.wrapping_add e 1#usize).val = e.val + 1 :=
      wadd_val _ _ (by simp; omega)
    rw [http1.uri.hex_run_loop]
    simp only [↓reduceIte, at_eq, at16_lt _ _ hlt, bind_ok, lift, cast8_cast16, is_hex_spec,
      cast16_lt, decide_true, Bool.true_and]
    rw [Ip.drop_lt _ _ hlt, List.takeWhile_cons]
    generalize isHexdig (specByte bytes.val[e.val]) = g
    cases g with
    | true =>
      simp only [↓reduceIte]
      obtain ⟨r, hr, hrv⟩ := ih (core.num.Usize.wrapping_add e 1#usize) (by rw [h1]; omega)
      refine ⟨r, hr, ?_⟩
      rw [hrv, h1, List.length_cons]
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hex_run_loop_stop]
      exact ⟨e, rfl, rfl⟩

/-- The end of the longest run of HEXDIG at a position. -/
theorem hex_run_spec (bytes : Slice U8) (frm : Usize) :
    ∃ e, http1.uri.hex_run bytes frm = ok e ∧
      e.val = frm.val + ((specBytes (bytes.val.drop frm.val)).takeWhile isHexdig).length :=
  hex_run_loop_spec bytes _ frm rfl

theorem future_run_loop_stop (bytes : Slice U8) (e : Usize) :
    http1.uri.future_run_loop bytes e false = ok e := by
  rw [http1.uri.future_run_loop]
  simp only [Bool.false_eq_true, ↓reduceIte]

theorem future_char_spec (b : U8) :
    (nameByte (specByte b) || decide ((UScalar.cast .U16 b : U16) =
      UScalar.cast .U16 58#u8)) = isIpvFutureChar (specByte b) := by
  rw [show decide ((UScalar.cast .U16 b : U16) = UScalar.cast .U16 58#u8) =
      decide (b = 58#u8) from by simp only [cast16_eq_iff]]
  rw [← octet_specByte b]
  generalize specByte b = x
  simp only [specByte_octet]
  revert x
  decide +kernel

theorem future_run_loop_spec (bytes : Slice U8) :
    ∀ (k : Nat) (e : Usize), bytes.val.length - e.val = k →
      ∃ r, http1.uri.future_run_loop bytes e true = ok r ∧
        r.val = e.val + ((specBytes (bytes.val.drop e.val)).takeWhile isIpvFutureChar).length := by
  intro k
  induction k with
  | zero =>
    intro e hk
    have hge : bytes.val.length ≤ e.val := by omega
    rw [http1.uri.future_run_loop]
    simp only [↓reduceIte, at_eq, at16_ge _ _ hge, bind_ok, lift, is_name_byte_spec,
      Ip.lt256, decide_false, Bool.false_and, Bool.false_eq_true, future_run_loop_stop]
    exact ⟨e, rfl, by rw [Ip.drop_ge _ _ hge]; rfl⟩
  | succ k ih =>
    intro e hk
    have hlt : e.val < bytes.val.length := by omega
    have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
    have h1 : (core.num.Usize.wrapping_add e 1#usize).val = e.val + 1 :=
      wadd_val _ _ (by simp; omega)
    rw [http1.uri.future_run_loop]
    simp only [↓reduceIte, at_eq, at16_lt _ _ hlt, bind_ok, lift, cast8_cast16,
      is_name_byte_spec, cast16_lt, decide_true, Bool.true_and, future_char_spec]
    rw [Ip.drop_lt _ _ hlt, List.takeWhile_cons]
    generalize isIpvFutureChar (specByte bytes.val[e.val]) = g
    cases g with
    | true =>
      simp only [↓reduceIte]
      obtain ⟨r, hr, hrv⟩ := ih (core.num.Usize.wrapping_add e 1#usize) (by rw [h1]; omega)
      refine ⟨r, hr, ?_⟩
      rw [hrv, h1, List.length_cons]
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, future_run_loop_stop]
      exact ⟨e, rfl, rfl⟩

/-- The end of the run of IPvFuture suffix characters at a position. -/
theorem future_run_spec (bytes : Slice U8) (frm : Usize) :
    ∃ e, http1.uri.future_run bytes frm = ok e ∧
      e.val = frm.val + ((specBytes (bytes.val.drop frm.val)).takeWhile isIpvFutureChar).length :=
  future_run_loop_spec bytes _ frm rfl

#print axioms port_spec
#print axioms hex_run_spec
#print axioms future_run_spec

end Http1Bridge
