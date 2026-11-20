import FictionetProtoHttp1
import Http1BridgeClass
import Http1Reference.SendCheck

/-! # Bridge: `send.rs`, names and octet lists

One theorem per translated function of `protocols/http1/src/http1/send.rs`
that compares names or copies octets: the function returns `ok` on every
input, and its result is the reference function on the spec octets of the
slices (`sb`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes of_spec if_t if_f)

namespace Http1Bridge

/-! ## Checked arithmetic -/

theorem usize_add_ok (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z : Usize, x + y = ok z ∧ z.val = x.val + y.val :=
  of_spec (Usize.add_spec h)

/-! ## `same`: `ciEq` -/

theorem send_same_loop_false (a b : Slice U8) (i : Usize) :
    http1.send.same_loop a b i false = ok false := by
  rw [http1.send.same_loop]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem send_same_loop_spec (a b : Slice U8) (hl : a.val.length = b.val.length) :
    ∀ (k : Nat) (i : Usize), i.val ≤ a.val.length → a.val.length - i.val = k →
      http1.send.same_loop a b i true =
        ok (decide (Http1Spec.lowerBytes (specBytes (a.val.drop i.val)) =
          Http1Spec.lowerBytes (specBytes (b.val.drop i.val)))) := by
  intro k
  induction k with
  | zero =>
    intro i hi hk
    have hnot : decide (i < Slice.len a) = false := by
      rw [decide_eq_false_iff_not]
      intro hlt
      have : i.val < a.val.length := by simpa [Slice.len] using hlt
      omega
    rw [http1.send.same_loop]
    simp only [hnot, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    intro i hi hk
    have hmax : a.val.length ≤ Usize.max := by scalar_tac
    have hia : i.val < a.val.length := by omega
    have hib : i.val < b.val.length := by omega
    have hlt : decide (i < Slice.len a) = true := by
      rw [decide_eq_true_eq]
      change i.val < (Slice.len a).val
      simpa [Slice.len] using hia
    obtain ⟨j, hj, hjv0⟩ := usize_add_ok i 1#usize (by simp; omega)
    have hjv : j.val = i.val + 1 := by rw [hjv0]; simp
    obtain ⟨la, hla, hlav⟩ := lower_spec a.val[i.val]
    obtain ⟨lb, hlb, hlbv⟩ := lower_spec b.val[i.val]
    rw [http1.send.same_loop]
    simp only [hlt, Bool.and_self, ↓reduceIte, at_lt a i hia, at_lt b i hib, bind_ok, lift,
      cast8_cast16, hla, hlb, hj]
    rw [← List.getElem_cons_drop hia, ← List.getElem_cons_drop hib]
    have hcons : ∀ (x y : U8) (s t : List U8),
        (Http1Spec.lowerBytes (specBytes (x :: s)) = Http1Spec.lowerBytes (specBytes (y :: t))) ↔
          (Http1Spec.lowerByte (specByte x) = Http1Spec.lowerByte (specByte y) ∧
            Http1Spec.lowerBytes (specBytes s) = Http1Spec.lowerBytes (specBytes t)) := by
      intro x y s t
      simp [specBytes, Http1Spec.lowerBytes]
    by_cases heq : la = lb
    · have hc : decide (la = lb) = true := by simp [heq]
      rw [hc, ih j (by omega) (by omega), hjv]
      congr 1
      rw [decide_eq_decide]
      rw [hcons, ← hlav, ← hlbv, heq]
      simp
    · have hc : decide (la = lb) = false := by simp [heq]
      rw [hc, send_same_loop_false]
      congr 1
      symm
      rw [decide_eq_false_iff_not, hcons, ← hlav, ← hlbv]
      exact fun h => heq (Http1ChunkLine.specByte_inj h.1)

/-- `send::same`: case-insensitive equality of two names (`ciEq`). -/
theorem send_same_spec (a b : Slice U8) :
    http1.send.same a b = ok (Http1Spec.ciEq (sb a) (sb b)) := by
  unfold http1.send.same
  by_cases hl : a.val.length = b.val.length
  · have hne : ¬ (Slice.len a != Slice.len b) = true := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not]
      apply UScalar.eq_of_val_eq
      simpa [Slice.len] using hl
    simp only [hne]
    rw [send_same_loop_spec a b hl _ 0#usize (by simp) rfl]
    simp [Http1Spec.ciEq, Bool.beq_eq_decide_eq]
  · have hne : (Slice.len a != Slice.len b) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h
      have := congrArg UScalar.val h
      simp [Slice.len] at this
      exact hl this
    rw [if_t hne]
    congr 1
    symm
    rw [Http1Spec.ciEq, beq_eq_false_iff_ne]
    intro h
    have := congrArg List.length h
    simp [Http1Spec.lowerBytes, specBytes] at this
    exact hl this

/-- Closes `f (ciEq x L₁) … = f (ciEq x S₁) …` where each translated name
literal `Lᵢ` and spec name `Sᵢ` have the same lower case: the two sides are
split along their common shape down to `lowerBytes Lᵢ = lowerBytes Sᵢ`, which
is a closed fact. -/
macro "ci_names" : tactic =>
  `(tactic| (simp only [Http1Spec.ciEq]; repeat' (first | decide +kernel | congr 1)))

/-! ## `header_only`: `headerOnlyField` -/

/-- `send::header_only`: the fields RFC 9110 6.5.1 keeps out of trailers. -/
theorem header_only_spec (nm : Slice U8) :
    http1.send.header_only nm = ok (Http1Spec.headerOnlyField (sb nm)) := by
  unfold http1.send.header_only
  simp only [lift, send_same_spec, bind_ok]
  unfold Http1Spec.headerOnlyField
  ci_names

#print axioms send_same_spec
#print axioms header_only_spec

end Http1Bridge
