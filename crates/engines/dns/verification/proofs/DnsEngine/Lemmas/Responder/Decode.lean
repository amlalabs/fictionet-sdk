import Aeneas
import Dns.Facts.ProtoSpec

/-! # What `Dns.decode` keeps of a header

Facts about the spec's decoder, read in the octets the responder holds:

* `except_bind_ok`, `except_bind_ok3`: a bound decoding step that succeeded,
  its value named.
* `decodeQuestions_length`: `Dns.decodeQuestions` reads as many questions as
  it is asked for.
* `decode_header`: a message `Dns.decode` accepts has a whole header, the
  header the spec reads from its octets, and QDCOUNT questions.
* `be16_octets`, `octet_of`: the spec's `be16` and `octet` over the
  translation's octets. -/

open Aeneas Aeneas.Std

namespace DnsResponderOverflow

theorem except_bind_ok {ε α β : Type} {a : Except ε α} {f : α → Except ε β} {y : β}
    (h : (a >>= f) = .ok y) : ∃ x, a = .ok x ∧ f x = .ok y := by
  cases a with
  | error e => cases h
  | ok x => exact ⟨x, rfl, h⟩

/-- A bound decoding step that returns three values, read by name: the step
gave `(x1, x2, x3)` and the rest ran from there. -/
structure ExceptBound3 {ε α β γ δ : Type} (a : Except ε (α × β × γ)) (f : α × β × γ → Except ε δ) (y : δ)
    (x1 : α) (x2 : β) (x3 : γ) : Prop where
  run : a = .ok (x1, x2, x3)
  rest : f (x1, x2, x3) = .ok y

theorem except_bind_ok3 {ε α β γ δ : Type} {a : Except ε (α × β × γ)} {f : α × β × γ → Except ε δ} {y : δ}
    (h : (a >>= f) = .ok y) : ∃ x1 x2 x3, ExceptBound3 a f y x1 x2 x3 := by
  cases a with
  | error e => cases h
  | ok x => exact ⟨x.1, x.2.1, x.2.2, { run := rfl, rest := h }⟩

theorem decodeQuestions_length (msg : Dns.Bytes) :
    ∀ (k : Nat) (tbl : Dns.Table) (pos : Nat) (qs : List Dns.Question) (p : Nat) (t : Dns.Table),
      Dns.decodeQuestions msg k tbl pos = .ok (qs, p, t) → qs.length = k := by
  intro k
  induction k with
  | zero =>
    intro tbl pos qs p t h
    simp only [Dns.decodeQuestions, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | succ k ih =>
    intro tbl pos qs p t h
    simp only [Dns.decodeQuestions] at h
    obtain ⟨q, pos1, tbl1, hxb⟩ := except_bind_ok3 h
    have h := hxb.rest
    obtain ⟨qs1, pos2, tbl2, hxb⟩ := except_bind_ok3 h
    have h1 := hxb.run; have h := hxb.rest
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1, List.length_cons, ih _ _ _ _ _ h1]

/-- A message the decoder accepts, with either profile, has at least the 12 octets of a header, the
header the spec reads from its octets, and QDCOUNT questions. -/
theorem decode_header {opq : Bool} (msg : Dns.Bytes) (m : Dns.Message)
    (h : Dns.decodeWith opq msg = .ok m) :
    12 ≤ msg.length ∧ m.header = Dns.decodeHeader msg ∧ m.question.length = Dns.be16 msg 4 := by
  unfold Dns.decodeWith at h
  by_cases hl : msg.length < 12
  · rw [ite_eq_left hl] at h; cases h
  rw [ite_eq_right hl] at h
  refine ⟨by omega, ?_⟩
  obtain ⟨qs, p1, t1, hxb⟩ := except_bind_ok3 h
  have hq := hxb.run; have h := hxb.rest
  obtain ⟨an, p2, t2, hxb⟩ := except_bind_ok3 h
  have h := hxb.rest
  obtain ⟨an', -, h⟩ := except_bind_ok h
  obtain ⟨ns, p3, t3, hxb⟩ := except_bind_ok3 h
  have h := hxb.rest
  obtain ⟨ns', -, h⟩ := except_bind_ok h
  obtain ⟨ar, p4, t4, hxb⟩ := except_bind_ok3 h
  have h := hxb.rest
  by_cases ho : Dns.optCount ar > 1
  · simp [ho] at h; cases h
  simp only [ho, ↓reduceIte] at h
  by_cases hp : p4 ≠ msg.length
  · simp [hp] at h
  simp only [hp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨rfl, decodeQuestions_length msg _ _ _ _ _ _ hq⟩

theorem be16_octets (x : List U8) (i : Nat) (h : i + 2 ≤ x.length) :
    Dns.be16 (x.map (fun b : U8 => UInt8.ofBitVec b.bv)) i =
      (x[i]'(by omega)).val * 256 + (x[i + 1]'(by omega)).val := by
  have hi : i < x.length := by omega
  have hi1 : i + 1 < x.length := by omega
  have hslice : Dns.slice (x.map (fun b : U8 => UInt8.ofBitVec b.bv)) i 2 =
      [UInt8.ofBitVec (x[i]'hi).bv, UInt8.ofBitVec (x[i + 1]'hi1).bv] := by
    simp only [Dns.slice]
    rw [← List.map_drop, ← List.map_take, List.drop_eq_getElem_cons hi, List.take_succ_cons,
      List.drop_eq_getElem_cons hi1, List.take_succ_cons, List.take_zero]
    rfl
  rw [Dns.be16, hslice, Dns.beNat]
  simp [List.foldl]

theorem octet_of (x : List U8) (i : Nat) (h : i < x.length) :
    Dns.octet (x.map (fun b : U8 => UInt8.ofBitVec b.bv)) i = (x[i]'h).val := by
  simp [Dns.octet, List.getD, List.getElem?_map, List.getElem?_eq_getElem h]

end DnsResponderOverflow
