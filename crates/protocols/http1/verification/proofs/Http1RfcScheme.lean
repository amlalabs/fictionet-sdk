import Http1BridgeUriScheme

/-! # The scheme reader, against RFC 3986 3.1

`uri::scheme` (`crates/protocols/http1/src/http1/uri.rs`) returns where the octets
from `frm` stop being a scheme: it returns the end of the longest prefix
that is `scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )`, or `frm` when
no scheme starts there. `scheme_rfc` states that against `Http1Spec.scheme`
(RFC 3986 3.1). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1Spec Http1Spec.Ref

set_option autoImplicit false

namespace Http1Rfc

/-- Every octet `takeWhile` keeps is a scheme character. -/
theorem sc_takeWhile_all (t : Bytes) : (t.takeWhile isSchemeChar).all isSchemeChar = true := by
  induction t with
  | nil => simp
  | cons y ys ih =>
    cases hy : isSchemeChar y
    · simp [hy]
    · simp [hy, ih]

/-- The prefix of the length `takeWhile` keeps is that `takeWhile`. -/
theorem sc_take_takeWhile (t : Bytes) :
    t.take (t.takeWhile isSchemeChar).length = t.takeWhile isSchemeChar := by
  induction t with
  | nil => simp
  | cons y ys ih =>
    cases hy : isSchemeChar y
    · simp [hy]
    · simp [hy, List.take_succ_cons, ih]

/-- A prefix of scheme characters is no longer than the run of them. -/
theorem sc_length_le (t : Bytes) :
    ∀ j, j ≤ t.length → (t.take j).all isSchemeChar = true →
      j ≤ (t.takeWhile isSchemeChar).length := by
  induction t with
  | nil =>
    intro j hj _
    simp at hj
    simp [hj]
  | cons y ys ih =>
    intro j hj hall
    cases j with
    | zero => simp
    | succ j =>
      cases hy : isSchemeChar y
      · simp [List.take_succ_cons, hy] at hall
      · have hall' : (ys.take j).all isSchemeChar = true := by
          simpa [List.take_succ_cons, hy] using hall
        have hj' : j ≤ ys.length := by
          simp at hj
          omega
        have := ih j hj' hall'
        simp [hy]
        omega

/-- The scheme length the reader computes is the longest scheme prefix:
it is zero or a scheme, and no longer scheme prefix exists. -/
theorem schemeLen_spec (s : Bytes) :
    (Http1Bridge.schemeLen s = 0 ∨ scheme (s.take (Http1Bridge.schemeLen s))) ∧
      ∀ k, 0 < k → k ≤ s.length → scheme (s.take k) → k ≤ Http1Bridge.schemeLen s := by
  cases s with
  | nil =>
    refine ⟨Or.inl (by simp [Http1Bridge.schemeLen]), ?_⟩
    intro k hk hkl _
    simp at hkl
    omega
  | cons x t =>
    by_cases hx : isAlpha x = true
    · have hlen : Http1Bridge.schemeLen (x :: t) =
          1 + (t.takeWhile isSchemeChar).length := by
        simp [Http1Bridge.schemeLen, hx]
      rw [hlen]
      refine ⟨Or.inr ?_, ?_⟩
      · rw [Nat.add_comm, List.take_succ_cons]
        apply (scheme_iff _).mpr
        refine ⟨x, t.take (t.takeWhile isSchemeChar).length, rfl, hx, ?_⟩
        rw [sc_take_takeWhile]
        exact sc_takeWhile_all t
      · intro k hk hkl hP
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [List.take_succ_cons] at hP
        obtain ⟨y, r', heq, _, hr'⟩ := (scheme_iff _).mp hP
        injection heq with _ hrt
        subst hrt
        have hj : j ≤ t.length := by
          simp at hkl
          omega
        have := sc_length_le t j hj hr'
        omega
    · have hlen : Http1Bridge.schemeLen (x :: t) = 0 := by
        simp [Http1Bridge.schemeLen, hx]
      rw [hlen]
      refine ⟨Or.inl rfl, ?_⟩
      intro k hk hkl hP
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [List.take_succ_cons] at hP
      obtain ⟨y, r', heq, hy, _⟩ := (scheme_iff _).mp hP
      injection heq with hxy _
      subst hxy
      exact absurd hy hx

/-- RFC 3986 3.1, `uri::scheme` at `frm` (`scheme`): it returns where the
longest scheme that starts at `frm` ends, or `frm` when none starts there.
Its end is `frm` or the end of a prefix of the octets from `frm` that is a
`scheme`, and no longer prefix from `frm` is one. -/
theorem scheme_rfc (bytes : Slice U8) (frm : Usize) :
    ∃ r, http1.uri.scheme bytes frm = ok r ∧
      (r.val = frm.val ∨
        scheme (((bytes.val.drop frm.val).map (fun b : U8 => UInt8.ofNat b.val)).take
          (r.val - frm.val))) ∧
      ∀ k : Nat, 0 < k → k ≤ bytes.val.length - frm.val →
        scheme (((bytes.val.drop frm.val).map (fun b : U8 => UInt8.ofNat b.val)).take k) →
        k ≤ r.val - frm.val := by
  obtain ⟨r, hr, hrv⟩ := Http1Bridge.scheme_spec bytes frm
  have hmap : Http1Bridge.sbFrom bytes frm =
      (bytes.val.drop frm.val).map (fun b : U8 => UInt8.ofNat b.val) := rfl
  have hlen : (Http1Bridge.sbFrom bytes frm).length = bytes.val.length - frm.val := by
    simp [Http1Bridge.sbFrom, Http1ChunkLine.specBytes]
  obtain ⟨hA, hB⟩ := schemeLen_spec (Http1Bridge.sbFrom bytes frm)
  have hd : r.val - frm.val = Http1Bridge.schemeLen (Http1Bridge.sbFrom bytes frm) := by
    omega
  refine ⟨r, hr, ?_, ?_⟩
  · rcases hA with h0 | h1
    · left
      omega
    · right
      rw [← hmap, hd]
      exact h1
  · intro k hk hkl hP
    have hP' : scheme ((Http1Bridge.sbFrom bytes frm).take k) := by
      rw [hmap]
      exact hP
    have hk' := hB k hk (by rw [hlen]; exact hkl) hP'
    omega

/-! ## Witnesses for `scheme_rfc` -/

namespace SchemeWitness

/-- A slice holding `l`. -/
def slice (l : List U8) (h : l.length ≤ Usize.max) : Slice U8 :=
  ⟨_, Aeneas.Data.ListN.ListN.fromList l, h⟩

theorem slice_val (l : List U8) (h : l.length ≤ Usize.max) : (slice l h).val = l :=
  Aeneas.Data.ListN.ListN.from_to_inverse

/-- `http`: a scheme that is read in full. -/
def httpW : Slice U8 := slice [104#u8, 116#u8, 116#u8, 112#u8] (by simp; scalar_tac)

/-- `http` at offset 0 is a scheme of four octets. -/
theorem http_scheme :
    scheme (((httpW.val.drop (0#usize).val).map (fun b : U8 => UInt8.ofNat b.val)).take 4) := by
  rw [httpW, slice_val]
  exact (scheme_iff _).mpr ⟨UInt8.ofNat 104, [UInt8.ofNat 116, UInt8.ofNat 116, UInt8.ofNat 112],
    by decide, by decide, by decide⟩

end SchemeWitness

end Http1Rfc
