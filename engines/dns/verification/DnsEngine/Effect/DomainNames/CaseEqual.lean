import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.DomainNames.FoldCase

/-! # `fictionet_proto_domain_names::case_equal`, the one place proofs read it

`case_equal` compares two octet strings ignoring ASCII case (RFC 4343 3):
they have one length, and at each position the two octets fold
(`fold_case`) to one octet. Its value is `caseEqual`: whether the two
strings, folded, are equal. One pass of its loop (`case_equal_loop.body`)
is `CaseEqualBodyRun`; `case_equal_eq` and `case_equal_body_effect` are the
only proofs that unfold `case_equal` or name its loop. -/

open Aeneas Aeneas.Std Result fictionet_proto_domain_names DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.DomainNames

/-- Whether two octet strings are equal ignoring ASCII case. -/
def caseEqual (l r : Slice U8) : Bool := decide (l.val.map foldCase = r.val.map foldCase)

/-- What one pass of `case_equal`'s loop at position `p` did: past the end
of `left` it finishes with `true`; otherwise it reads the two octets at `p`
and finishes with `false` when they fold apart, or goes on at `p + 1`. -/
inductive CaseEqualBodyRun (l r : Slice U8) (p : Usize) : ControlFlow Usize Bool → Prop
  | finished (past : ¬ p < Slice.len l) : CaseEqualBodyRun l r p (ControlFlow.done true)
  | differ {a b : U8} (inside : p < Slice.len l) (left : Slice.index_usize l p = ok a)
      (right : Slice.index_usize r p = ok b) (apart : foldCase a ≠ foldCase b) :
      CaseEqualBodyRun l r p (ControlFlow.done false)
  | next {a b : U8} {p1 : Usize} (inside : p < Slice.len l) (left : Slice.index_usize l p = ok a)
      (right : Slice.index_usize r p = ok b) (same : foldCase a = foldCase b)
      (step : p + 1#usize = ok p1) :
      CaseEqualBodyRun l r p (ControlFlow.cont p1)

private theorem case_equal_body_of_run {l r : Slice U8} {p : Usize} {c : ControlFlow Usize Bool}
    (run : CaseEqualBodyRun l r p c) : case_equal_loop.body l r p = ok c := by
  cases run with
  | finished past =>
    unfold case_equal_loop.body
    simp only [past, ↓reduceIte]
  | @differ a b inside left right apart =>
    have hbne : (foldCase a != foldCase b) = true := by simpa [bne_iff_ne] using apart
    unfold case_equal_loop.body
    simp only [inside, ↓reduceIte, left, right, fold_case_eq, bind_ok, hbne]
  | next inside left right same step =>
    unfold case_equal_loop.body
    simp only [inside, ↓reduceIte, left, right, fold_case_eq, bind_ok, same, bne_self_eq_false,
      Bool.false_eq_true, step]

private theorem case_equal_run_of_body {l r : Slice U8} {p : Usize} {c : ControlFlow Usize Bool}
    (h : case_equal_loop.body l r p = ok c) : CaseEqualBodyRun l r p c := by
  unfold case_equal_loop.body at h
  by_cases inside : p < Slice.len l
  · simp only [inside, ↓reduceIte] at h
    obtain ⟨a, left, h⟩ := bind_ok_inv h
    obtain ⟨fa, hfa, h⟩ := bind_ok_inv h
    obtain ⟨b, right, h⟩ := bind_ok_inv h
    obtain ⟨fb, hfb, h⟩ := bind_ok_inv h
    rw [fold_case_eq] at hfa hfb
    have hfa' := (ok_inj hfa).symm
    have hfb' := (ok_inj hfb).symm
    subst hfa' hfb'
    by_cases same : foldCase a = foldCase b
    · simp only [same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨p1, step, h⟩ := bind_ok_inv h
      rw [← ok_inj h]
      exact .next inside left right same step
    · have hbne : (foldCase a != foldCase b) = true := by simpa [bne_iff_ne] using same
      simp only [hbne, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .differ inside left right same
  · simp only [inside, ↓reduceIte] at h
    rw [← ok_inj h]
    exact .finished inside

/-- The effect lemma of one pass of `case_equal`'s loop. -/
theorem case_equal_body_effect (l r : Slice U8) (p : Usize) (c : ControlFlow Usize Bool) :
    case_equal_loop.body l r p = ok c ↔ CaseEqualBodyRun l r p c :=
  ⟨case_equal_run_of_body, case_equal_body_of_run⟩

private theorem case_equal_index (s : Slice U8) (p : Usize) (h : p.val < s.val.length) :
    Slice.index_usize s p = ok (s.val[p.val]'h) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

/-- The loop of `case_equal`, on two strings of one length: from position
`p`, it compares the rest of the two strings folded. -/
private theorem case_equal_loop_eq (l r : Slice U8) (hlen : l.val.length = r.val.length) :
    ∀ (k : Nat) (p : Usize), p.val + k = l.val.length →
      case_equal_loop l r p =
        ok (decide ((l.val.drop p.val).map foldCase = (r.val.drop p.val).map foldCase)) := by
  intro k
  induction k with
  | zero =>
    intro p hp
    have past : ¬ p < Slice.len l := by scalar_tac
    have hl : l.val.drop p.val = [] := List.drop_eq_nil_of_le (by omega)
    have hr : r.val.drop p.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [case_equal_loop, loop, case_equal_body_of_run (.finished past)]
    simp [hl, hr]
  | succ k ih =>
    intro p hp
    have inside : p < Slice.len l := by scalar_tac
    have hla : p.val < l.val.length := by omega
    have hrb : p.val < r.val.length := by omega
    have left := case_equal_index l p hla
    have right := case_equal_index r p hrb
    rw [List.drop_eq_getElem_cons hla, List.drop_eq_getElem_cons hrb, List.map_cons,
      List.map_cons]
    by_cases same : foldCase (l.val[p.val]'hla) = foldCase (r.val[p.val]'hrb)
    · obtain ⟨p1, step, hp1⟩ : ∃ p1 : Usize, p + 1#usize = ok p1 ∧ p1.val = p.val + 1 := by
        have hs := UScalar.add_spec (x := p) (y := 1#usize) (by scalar_tac)
        revert hs
        cases p + 1#usize <;> simp_all
      have hnext := ih p1 (by omega)
      rw [hp1] at hnext
      rw [case_equal_loop, loop, case_equal_body_of_run (.next inside left right same step)]
      simp only [bind_ok, same, List.cons.injEq, true_and]
      exact hnext
    · rw [case_equal_loop, loop, case_equal_body_of_run (.differ inside left right same)]
      simp [same]

/-- The effect lemma of `case_equal`. -/
theorem case_equal_eq (l r : Slice U8) : case_equal l r = ok (caseEqual l r) := by
  unfold case_equal caseEqual
  by_cases hlen : l.val.length = r.val.length
  · have hsame : Slice.len l = Slice.len r := by
      apply UScalar.eq_of_val_eq; simp [hlen]
    simp only [hsame, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    simpa using case_equal_loop_eq l r hlen l.val.length 0#usize (by simp)
  · have hne : Slice.len l ≠ Slice.len r := by
      intro h; apply hlen; have := congrArg UScalar.val h; simpa using this
    have hbne : (Slice.len l != Slice.len r) = true := by simpa [bne_iff_ne] using hne
    simp only [hbne, ↓reduceIte]
    congr 1
    symm
    apply decide_eq_false
    intro h
    apply hlen
    simpa using congrArg List.length h

theorem caseEqual_iff (l r : Slice U8) :
    caseEqual l r = true ↔ l.val.map foldCase = r.val.map foldCase := by
  unfold caseEqual; simp

/-- Strings equal ignoring case have one length. -/
theorem caseEqual_length {l r : Slice U8} (h : caseEqual l r = true) :
    l.val.length = r.val.length := by
  simpa using congrArg List.length ((caseEqual_iff l r).mp h)

end DnsEffect.DomainNames
