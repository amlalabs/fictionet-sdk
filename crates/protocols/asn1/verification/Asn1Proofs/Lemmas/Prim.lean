import Asn1.Facts.ProtoSpec
import Asn1.Witnesses.Properties
import Library
import Asn1Proofs.Effect.Prim
import Asn1Proofs.Effect.Check
import Asn1Proofs.Lemmas.Header
import Asn1Proofs.Lemmas.PrimSpecs
import CharsetsProofs.Top.Repertoire

/-!
# The translated contents check meets X.690

`Check` is the contents check the translated `Value` parser runs on every
contents octet of a primitive element: `Check::step` feeds it octets and
stops at the first error, and `Check::finish` closes it. This file states
the check, for the DER rules, against `Asn1Spec.PrimDecodes` and
`Asn1Spec.PrimError`.
-/

open Aeneas Aeneas.Std Result fictionet_proto_asn1 Asn1Proofs.Effect

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Asn1Prim

open Classical

abbrev class_ne_universal := @class_ne_universal_effect
abbrev finish_number := @finish_number_effect

/-! ## Running the check over contents octets -/

/-- One octet as `Check::step` takes it: checked only while no error is
held, the result of `advance_byte` then held. -/
def stepF (s : asn1.Check) (b : U8) : Result asn1.Check :=
  match s.result with
  | .Ok () => do
    let (r, s') ← asn1.Check.advance_byte s b .Der
    ok { s' with result := r }
  | .Err _ => ok s

/-- The answer once the octets are in: the held error, or `finish`. -/
def finishF (s : asn1.Check) : Result (core.result.Result Unit asn1.Error) :=
  match s.result with
  | .Ok () => asn1.Check.finish s .Der
  | .Err e => ok (.Err e)

theorem fold_err (s : asn1.Check) (e : asn1.Error) (h : s.result = .Err e) :
    ∀ c : List U8, c.foldlM stepF s = ok s
  | [] => rfl
  | b :: c => by
    have hs : stepF s b = ok s := by simp [stepF, h]
    rw [List.foldlM_cons, hs, bind_tc_ok]
    exact fold_err s e h c

/-- The fold of `stepF`: either some octet is refused, and its error is
held, or none is and the invariant holds of the whole input. -/
theorem fold_run (inv : List U8 → asn1.Check → Prop) (bad : List U8 → U8 → Prop)
    (E : asn1.Error)
    (hstep : ∀ p s b, inv p s → s.result = .Ok () →
      (bad p b → ∃ s', stepF s b = ok s' ∧ s'.result = .Err E) ∧
      (¬ bad p b → ∃ s', stepF s b = ok s' ∧ s'.result = .Ok () ∧ inv (p ++ [b]) s')) :
    ∀ (c p : List U8) (s : asn1.Check), inv p s →
      s.result = .Ok () →
      ∃ s', c.foldlM stepF s = ok s' ∧
        (AllGood bad p c → s'.result = .Ok () ∧ inv (p ++ c) s') ∧
        (¬ AllGood bad p c → s'.result = .Err E) := by
  intro c
  induction c with
  | nil =>
    intro p s hi hr
    exact ⟨s, rfl, fun _ => ⟨hr, by simpa using hi⟩, fun h => absurd (allGood_nil bad p) h⟩
  | cons b c ih =>
    intro p s hi hr
    by_cases hb : bad p b
    · obtain ⟨s1, h1, hr1⟩ := (hstep p s b hi hr).1 hb
      refine ⟨s1, ?_, ?_, ?_⟩
      · rw [List.foldlM_cons, h1, bind_tc_ok]
        exact fold_err s1 E hr1 c
      · intro hg
        exact absurd hb ((allGood_cons bad p b c).1 hg).1
      · intro _
        exact hr1
    · obtain ⟨s1, h1, hr1, hi1⟩ := (hstep p s b hi hr).2 hb
      obtain ⟨s2, h2, hg2, hb2⟩ := ih (p ++ [b]) s1 hi1 hr1
      refine ⟨s2, ?_, ?_, ?_⟩
      · rw [List.foldlM_cons, h1, bind_tc_ok]
        exact h2
      · intro hg
        have := hg2 ((allGood_cons bad p b c).1 hg).2
        simpa [List.append_assoc] using this
      · intro hg
        exact hb2 (fun h => hg ((allGood_cons bad p b c).2 ⟨hb, h⟩))

/-- The whole run: `Check::new`, every octet, then the answer. -/
theorem run_eq (t : asn1.Tag) (c : List U8) (s0 : asn1.Check)
    (h0 : asn1.Check.new t = ok s0)
    (inv : List U8 → asn1.Check → Prop) (bad : List U8 → U8 → Prop) (E : asn1.Error)
    (hstep : ∀ p s b, inv p s → s.result = .Ok () →
      (bad p b → ∃ s', stepF s b = ok s' ∧ s'.result = .Err E) ∧
      (¬ bad p b → ∃ s', stepF s b = ok s' ∧ s'.result = .Ok () ∧ inv (p ++ [b]) s'))
    (hinit : inv [] s0) (hr0 : s0.result = .Ok ())
    (R : core.result.Result Unit asn1.Error)
    (hfin : AllGood bad [] c → ∀ s, inv c s → s.result = .Ok () →
      asn1.Check.finish s .Der = ok R) :
    (do let s ← asn1.Check.new t
        let s ← c.foldlM stepF s
        finishF s) = ok (if AllGood bad [] c then R else .Err E) := by
  obtain ⟨s', hf, hg, hb⟩ := fold_run inv bad E hstep c [] s0 hinit hr0
  simp only [h0, bind_tc_ok, bind_ok, hf]
  by_cases h : AllGood bad [] c
  · obtain ⟨hr, hi⟩ := hg h
    simp only [List.nil_append] at hi
    simp only [finishF, hr, h, ↓reduceIte]
    exact hfin h s' hi hr
  · simp only [finishF, hb h, h, ↓reduceIte]

/-! ## The state the simple types keep -/

/-- `usize` holds at least 32 bits. -/
theorem usize_max_ge : 4294967295 ≤ Usize.max := by scalar_tac

/-- What `Check` keeps of the octets `p` read so far: their count, which
stops at `usize::MAX`, the first and the last. -/
structure Base (t : asn1.Tag) (p : List U8) (s : asn1.Check) : Prop where
  tag : s.tag = t
  count : s.count.val = min p.length Usize.max
  first : ∀ x, p.head? = some x → s.first = x
  last : ∀ x, p.getLast? = some x → s.last = x

theorem base_init (t : asn1.Tag) (s0 : asn1.Check) (ht : s0.tag = t) (hc : s0.count = 0#usize) :
    Base t [] s0 :=
  ⟨ht, by simp [hc], by simp, by simp⟩

/-- `Base` after one more octet. -/
theorem base_snoc (t : asn1.Tag) (p : List U8) (s : asn1.Check) (b : U8) (n : Usize)
    (hb : Base t p s) (hn : n.val = min (s.count.val + 1) Usize.max) (s' : asn1.Check)
    (htag : s'.tag = s.tag) (hcount : s'.count = n)
    (hfirst : s'.first = if s.count.val = 0 then b else s.first) (hlast : s'.last = b) :
    Base t (p ++ [b]) s' := by
  refine ⟨by rw [htag, hb.tag], by
    rw [hcount, hn, hb.count, List.length_append, List.length_singleton]; omega, ?_, ?_⟩
  · intro x hx
    rw [hfirst]
    cases p with
    | nil => simp at hx; simp [hb.count, hx]
    | cons y p =>
      simp at hx
      have : s.count.val ≠ 0 := by
        have := usize_max_ge
        rw [hb.count, List.length_cons]; omega
      simp only [this, ↓reduceIte]
      exact hb.first x (by simp [hx])
  · intro x hx
    simp at hx
    rw [hlast, hx]

/-- `stepF` on a held-free state of a universal type, given what
`content_byte` does. -/
theorem stepF_univ (s : asn1.Check) (b : U8) (hr : s.result = .Ok ())
    (hcls : s.tag.class = .Universal) (r : core.result.Result Unit asn1.Error) (s1 : asn1.Check)
    (hc : asn1.Check.content_byte s b .Der = ok (r, s1)) :
    stepF s b = (match r with
      | .Ok () => do
        let s2 ← asn1.Check.finish_byte s1 b
        ok { s2 with result := .Ok () }
      | .Err e => ok { s1 with result := .Err e }) := by
  simp only [stepF, hr, advance_byte_univ_effect s b hcls r s1 hc]
  cases r with
  | Ok u => cases u; simp
  | Err e => simp

/-- Outcome of `stepF` when `content_byte` succeeds and preserves the base fields. -/
structure StepOkOut (t : asn1.Tag) (p : List U8) (s s1 : asn1.Check) (b : U8) where
  s' : asn1.Check
  stepEq : stepF s b = ok s'
  resOk : s'.result = .Ok ()
  base : Base t (p ++ [b]) s'
  contEq : s'.continued = s1.continued
  escEq : s'.escape = s1.escape
  digEq : s'.digits = s1.digits

/-- A step of a type whose contents check changes only its own fields. -/
theorem step_with (t : asn1.Tag) (p : List U8) (s : asn1.Check) (b : U8)
    (hb : Base t p s) (hr : s.result = .Ok ()) (hcls : t.class = .Universal)
    (r : core.result.Result Unit asn1.Error) (s1 : asn1.Check)
    (htag : s1.tag = s.tag) (hcount : s1.count = s.count) (hfirst : s1.first = s.first)
    (hlast : s1.last = s.last)
    (hc : asn1.Check.content_byte s b .Der = ok (r, s1)) :
    (∀ e, r = .Err e → ∃ s', stepF s b = ok s' ∧ s'.result = .Err e) ∧
      (r = .Ok () → Nonempty (StepOkOut t p s s1 b)) := by
  have hcls' : s.tag.class = .Universal := by rw [hb.tag]; exact hcls
  rw [stepF_univ s b hr hcls' r s1 hc]
  constructor
  · intro e he
    subst he
    exact ⟨_, rfl, rfl⟩
  · intro hr'
    subst hr'
    have hb1 : Base t p s1 :=
      ⟨by rw [htag, hb.tag], by rw [hcount, hb.count], fun x hx => by rw [hfirst]; exact hb.first x hx,
        fun x hx => by rw [hlast]; exact hb.last x hx⟩
    obtain ⟨n, hn, hfb⟩ := finish_byte_effect s1 b
    exact ⟨{
      s' := { { s1 with count := n, first := if s1.count.val = 0 then b else s1.first, last := b } with result := .Ok () }
      stepEq := by rw [stepF_univ s b hr hcls' (.Ok ()) s1 hc]; simp only [hfb, bind_tc_ok, bind_ok]
      resOk := rfl
      base := by refine base_snoc t p s1 b n hb1 hn _ ?_ ?_ ?_ ?_ <;> rfl
      contEq := rfl
      escEq := rfl
      digEq := rfl
    }⟩

/-- A step of a type whose contents check keeps no state of its own: the
check answers `r` and leaves the state as it was. -/
theorem step_stateless (t : asn1.Tag) (p : List U8) (s : asn1.Check) (b : U8)
    (hb : Base t p s) (hr : s.result = .Ok ()) (hcls : t.class = .Universal)
    (r : core.result.Result Unit asn1.Error)
    (hc : asn1.Check.content_byte s b .Der = ok (r, s)) :
    (∀ e, r = .Err e → ∃ s', stepF s b = ok s' ∧ s'.result = .Err e) ∧
      (r = .Ok () → Nonempty (StepOkOut t p s s b)) :=
  step_with t p s b hb hr hcls r s rfl rfl rfl rfl hc

/-- The run of a type whose contents check answers from the octet and from
what `Base` keeps, leaving the state as it was. -/
theorem run_stateless (t : asn1.Tag) (hcls : t.class = .Universal) (c : List U8)
    (bad : List U8 → U8 → Prop) (E : asn1.Error)
    (hcontent : ∀ p s b, Base t p s → s.result = .Ok () →
      (bad p b → asn1.Check.content_byte s b .Der = ok (.Err E, s)) ∧
      (¬ bad p b → asn1.Check.content_byte s b .Der = ok (.Ok (), s)))
    (R : core.result.Result Unit asn1.Error)
    (hfin : AllGood bad [] c → ∀ s, Base t c s → asn1.Check.finish s .Der = ok R) :
    (do let s ← asn1.Check.new t
        let s ← c.foldlM stepF s
        finishF s) = ok (if AllGood bad [] c then R else .Err E) := by
  obtain ⟨cn⟩ := check_new_effect t
  refine run_eq t c cn.s0 cn.call (Base t) bad E ?_ (base_init t cn.s0 cn.tagEq cn.countEq) cn.resultEq R
    (fun hg s hb _ => hfin hg s hb)
  intro p s b hb hr
  constructor
  · intro hbad
    exact (step_stateless t p s b hb hr hcls _ ((hcontent p s b hb hr).1 hbad)).1 E rfl
  · intro hbad
    obtain ⟨st⟩ := (step_stateless t p s b hb hr hcls _ ((hcontent p s b hb hr).2 hbad)).2 rfl
    exact ⟨st.s', st.stepEq, st.resOk, st.base⟩

/-- What a run answers, as the statements give it. -/
theorem answer (A B : Prop) [Decidable A] [Decidable B] (E : asn1.Error) :
    ((if A then (if B then .Ok () else .Err E) else .Err E :
        core.result.Result Unit asn1.Error) = .Ok () ↔ A ∧ B) ∧
      (∀ e, (if A then (if B then .Ok () else .Err E) else .Err E :
        core.result.Result Unit asn1.Error) = .Err e → e = E) := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

/-- The count `Base` keeps tells no octets and one octet apart from more. -/
theorem base_count_one (t : asn1.Tag) (p : List U8) (s : asn1.Check) (hb : Base t p s) :
    (s.count.val = 1 ↔ p.length = 1) ∧ (s.count.val = 0 ↔ p = []) := by
  have := usize_max_ge
  rw [hb.count, ← List.length_eq_zero_iff]
  omega

/-! ## Per-type runs -/

theorem boolean_run (t : asn1.Tag) (hcls : t.class = .Universal) (hn : t.number = 1#u32)
    (c : List U8) :
    (do let s ← asn1.Check.new t
        let s ← c.foldlM stepF s
        finishF s) =
      ok (if AllGood boolBad [] c then (if c.length = 1 then .Ok () else .Err .Boolean)
        else .Err .Boolean) := by
  refine run_stateless t hcls c boolBad .Boolean ?_ _ ?_
  · intro p s b hb _
    have hn' : s.tag.number = 1#u32 := by rw [hb.tag]; exact hn
    rw [content_boolean_effect s b hn', boolean_byte_der_effect]
    have hz := (base_count_one t p s hb).2
    constructor
    · intro hbad
      have : s.count.val ≠ 0 ∨ (b.val ≠ 0 ∧ b.val ≠ 255) := by
        rcases hbad with h | h
        · exact Or.inl (fun h0 => h (hz.1 h0))
        · exact Or.inr h
      simp only [this, ↓reduceIte, bind_tc_ok, bind_ok]
    · intro hbad
      have : ¬ (s.count.val ≠ 0 ∨ (b.val ≠ 0 ∧ b.val ≠ 255)) := by
        intro h; apply hbad
        rcases h with h | h
        · exact Or.inl (fun hp => h (hz.2 hp))
        · exact Or.inr h
      simp only [this, ↓reduceIte, bind_tc_ok, bind_ok]
  · intro _ s hb
    have hcls' : s.tag.class = .Universal := by rw [hb.tag]; exact hcls
    have hn' : s.tag.number = 1#u32 := by rw [hb.tag]; exact hn
    rw [finish_boolean_effect s hcls' hn', boolean_finish_effect]
    by_cases h1 : c.length = 1
    · have : s.count = 1#usize := by
        apply UScalar.eq_of_val_eq; rw [(base_count_one t c s hb).1.2 h1]; rfl
      simp [this, h1]
    · have : s.count ≠ 1#usize := fun h => h1 ((base_count_one t c s hb).1.1 (by rw [h]; rfl))
      simp [this, h1]

theorem integer_run (t : asn1.Tag) (hcls : t.class = .Universal) (hn : t.number = 2#u32 ∨
    t.number = 10#u32) (c : List U8) :
    (do let s ← asn1.Check.new t
        let s ← c.foldlM stepF s
        finishF s) =
      ok (if AllGood intBad [] c then (if c ≠ [] then .Ok () else .Err .Integer)
        else .Err .Integer) := by
  refine run_stateless t hcls c intBad .Integer ?_ _ ?_
  · intro p s b hb _
    have hcontent : asn1.Check.content_byte s b .Der =
        (do let r ← asn1.integer_byte s.count s.first b; ok (r, s)) := by
      rcases hn with hn | hn
      · exact content_integer_effect s b (by rw [hb.tag]; exact hn)
      · exact content_enumerated_effect s b (by rw [hb.tag]; exact hn)
    rw [hcontent, integer_byte_effect]
    constructor
    · rintro ⟨a, rfl, ha⟩
      have h1 : s.count.val = 1 := (base_count_one t [a] s hb).1.2 rfl
      have h2 : s.first = a := hb.first a rfl
      subst h2
      simp only [h1, ha, and_self, ↓reduceIte, bind_tc_ok, bind_ok]
    · intro hbad
      have : ¬ (s.count.val = 1 ∧ ((s.first.val = 0 ∧ b.val < 128) ∨
          (s.first.val = 255 ∧ 128 ≤ b.val))) := by
        rintro ⟨h1, h2⟩
        rw [(base_count_one t p s hb).1] at h1
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
        have : s.first = a := hb.first a rfl
        subst this
        exact hbad ⟨_, rfl, h2⟩
      simp only [this, ↓reduceIte, bind_tc_ok, bind_ok]
  · intro _ s hb
    have hcls' : s.tag.class = .Universal := by rw [hb.tag]; exact hcls
    have hfin : asn1.Check.finish s .Der = asn1.integer_finish s.count := by
      rcases hn with hn | hn
      · exact finish_integer_effect s hcls' (by rw [hb.tag]; exact hn)
      · exact finish_enumerated_effect s hcls' (by rw [hb.tag]; exact hn)
    rw [hfin, integer_finish_effect]
    by_cases h0 : c = []
    · have : s.count = 0#usize := by
        apply UScalar.eq_of_val_eq; rw [(base_count_one t c s hb).2.2 h0]; rfl
      simp [this, h0]
    · have : s.count ≠ 0#usize := fun h => h0 ((base_count_one t c s hb).2.1 (by rw [h]; rfl))
      simp [this, h0]

theorem octets_run (t : asn1.Tag) (hcls : t.class = .Universal) (hn : t.number = 4#u32)
    (c : List U8) :
    (do let s ← asn1.Check.new t
        let s ← c.foldlM stepF s
        finishF s) =
      ok (if AllGood (fun _ _ => False) [] c then (if True then .Ok () else .Err .Null)
        else .Err .Null) := by
  refine run_stateless t hcls c (fun _ _ => False) .Null ?_ _ ?_
  · intro p s b hb _
    exact ⟨fun h => h.elim, fun _ => content_octets_effect s b (by rw [hb.tag]; exact hn)⟩
  · intro _ s hb
    rw [finish_other_effect s (by rw [hb.tag]; exact hcls) 4#u32 (by rw [hb.tag]; exact hn) .octets]
    simp

theorem null_run (t : asn1.Tag) (hcls : t.class = .Universal) (hn : t.number = 5#u32)
    (c : List U8) :
    (do let s ← asn1.Check.new t
        let s ← c.foldlM stepF s
        finishF s) =
      ok (if AllGood (fun _ _ => True) [] c then (if True then .Ok () else .Err .Null)
        else .Err .Null) := by
  refine run_stateless t hcls c (fun _ _ => True) .Null ?_ _ ?_
  · intro p s b hb _
    exact ⟨fun _ => content_null_effect s b (by rw [hb.tag]; exact hn), fun h => absurd trivial h⟩
  · intro _ s hb
    rw [finish_other_effect s (by rw [hb.tag]; exact hcls) 5#u32 (by rw [hb.tag]; exact hn) .null]
    simp

/-- Restricted-character string tag numbers handled uniformly by `text_run`. -/
inductive TextTag : U32 → Prop where
  | numeric : TextTag 18#u32
  | printable : TextTag 19#u32
  | visible : TextTag 26#u32

theorem text_run (t : asn1.Tag) (hcls : t.class = .Universal) (P : Nat → Prop) [DecidablePred P]
    (n : U32) (hn : t.number = n) (hn' : TextTag n)
    (hpred : ∀ s b, s.tag = t → asn1.Check.content_byte s b .Der =
      ok (if P b.val then .Ok () else .Err .Charset, s))
    (c : List U8) :
    (do let s ← asn1.Check.new t
        let s ← c.foldlM stepF s
        finishF s) =
      ok (if AllGood (fun _ b => ¬ P b.val) [] c then (if True then .Ok () else .Err .Charset)
        else .Err .Charset) := by
  refine run_stateless t hcls c (fun _ b => ¬ P b.val) .Charset ?_ _ ?_
  · intro p s b hb _
    rw [hpred s b hb.tag]
    exact ⟨fun h => by simp [h], fun h => by simp at h; simp [h]⟩
  · intro _ s hb
    rw [finish_other_effect s (by rw [hb.tag]; exact hcls) n (by rw [hb.tag]; exact hn) (by
      cases hn' with
      | numeric => exact .numeric
      | printable => exact .printable
      | visible => exact .visible)]
    simp

theorem numeric_content (s : asn1.Check) (b : U8) (hn : s.tag.number = 18#u32) :
    asn1.Check.content_byte s b .Der =
      ok (if Charsets.IsNumeric b.val then .Ok () else .Err .Charset, s) := by
  rw [content_numeric_effect s b hn]
  simp only [lift, bind_tc_ok, bind_ok, CharsetsRepertoire.is_numeric_spec,
    core.convert.num.FromU32U8.from_val_eq, text_byte_effect, decide_eq_true_eq]

theorem printable_content (s : asn1.Check) (b : U8) (hn : s.tag.number = 19#u32) :
    asn1.Check.content_byte s b .Der =
      ok (if Charsets.IsPrintable b.val then .Ok () else .Err .Charset, s) := by
  rw [content_printable_effect s b hn]
  simp only [lift, bind_tc_ok, bind_ok, CharsetsRepertoire.is_printable_spec,
    core.convert.num.FromU32U8.from_val_eq, text_byte_effect, decide_eq_true_eq]

theorem visible_content (s : asn1.Check) (b : U8) (hn : s.tag.number = 26#u32) :
    asn1.Check.content_byte s b .Der =
      ok (if Charsets.IsVisible b.val then .Ok () else .Err .Charset, s) := by
  rw [content_visible_effect s b hn]
  simp only [lift, bind_tc_ok, bind_ok, CharsetsRepertoire.is_visible_spec,
    core.convert.num.FromU32U8.from_val_eq, text_byte_effect, decide_eq_true_eq]

theorem bits_run (t : asn1.Tag) (hcls : t.class = .Universal) (hn : t.number = 3#u32)
    (c : List U8) :
    (do let s ← asn1.Check.new t
        let s ← c.foldlM stepF s
        finishF s) =
      ok (if AllGood bitsBad [] c then (if BitsEnd c then .Ok () else .Err .Bits)
        else .Err .Bits) := by
  refine run_stateless t hcls c bitsBad .Bits ?_ _ ?_
  · intro p s b hb _
    rw [content_bits_effect s b (by rw [hb.tag]; exact hn), bits_byte_effect]
    have hz := (base_count_one t p s hb).2
    constructor
    · rintro ⟨hp, hb7⟩
      simp only [hz.2 hp, hb7, and_self, ↓reduceIte, bind_tc_ok, bind_ok]
    · intro hbad
      have : ¬ (s.count.val = 0 ∧ 7 < b.val) := fun ⟨h1, h2⟩ => hbad ⟨hz.1 h1, h2⟩
      simp only [this, ↓reduceIte, bind_tc_ok, bind_ok]
  · intro hg s hb
    have hcls' : s.tag.class = .Universal := by rw [hb.tag]; exact hcls
    rw [finish_bits_effect s hcls' (by rw [hb.tag]; exact hn)]
    match c, hg, hb with
    | [], _, hb =>
      have : s.count = 0#usize := by
        apply UScalar.eq_of_val_eq; rw [(base_count_one t [] s hb).2.2 rfl]; rfl
      have hend : ¬ BitsEnd [] := by rintro ⟨u, rest, he, _⟩; cases he
      rw [this, bits_finish_zero_effect]
      simp [hend]
    | x :: r, hg, hb =>
      have hx : x.val ≤ 7 := by
        have := ((allGood_cons bitsBad [] x r).1 hg).1
        simp only [bitsBad, true_and, not_lt] at this; exact this
      have hfirst : s.first = x := hb.first x rfl
      rw [hfirst, bits_finish_effect _ _ _ hx]
      have hc0 : s.count.val ≠ 0 := fun h => by
        have := (base_count_one t (x :: r) s hb).2.1 h; cases this
      congr 1
      by_cases hr : r = []
      · subst hr
        have hlast : s.last = x := hb.last x rfl
        have hc1 : s.count.val = 1 := (base_count_one t [x] s hb).1.2 rfl
        rw [hlast, hc1]
        by_cases h0 : x.val = 0
        · have hend : BitsEnd [x] := ⟨{ u := x, rest := [], eq := rfl, emptyZero := fun _ => h0, padZero := by simp }⟩
          simp [h0, hend]
        · have hend : ¬ BitsEnd [x] := by
            rintro ⟨be⟩
            have he := be.eq
            simp only [List.cons.injEq] at he
            have hu := he.1
            have hr' := he.2
            exact h0 (hu ▸ be.emptyZero hr'.symm)
          simp [h0, hend]
      · obtain ⟨l, hl⟩ : ∃ l, r.getLast? = some l := by
          cases h : r.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.mp h) hr
          | some l => exact ⟨l, rfl⟩
        have hlast : s.last = l := hb.last l (by rw [List.getLast?_cons, hl]; rfl)
        have hc1 : s.count.val ≠ 1 := fun h => by
          have := (base_count_one t (x :: r) s hb).1.1 h
          simp only [List.length_cons, Nat.add_eq_right] at this
          exact hr (List.length_eq_zero_iff.mp this)
        rw [hlast]
        by_cases hm : l.val % 2 ^ x.val = 0
        · have hend : BitsEnd (x :: r) := ⟨{
            u := x, rest := r, eq := rfl, emptyZero := fun h => absurd h hr
            padZero := fun l' hl' => by rw [hl] at hl'; cases hl'; exact hm
          }⟩
          simp [hend, hm, hc0, hc1]
        · have hend : ¬ BitsEnd (x :: r) := by
            rintro ⟨be⟩
            have he := be.eq
            simp only [List.cons.injEq] at he
            have hu := he.1
            have hr' := he.2
            exact hm (hu ▸ be.padZero l (hr' ▸ hl))
          simp [hend, hm, hc0, hc1]

theorem oid_run (t : asn1.Tag) (hcls : t.class = .Universal) (hn : t.number = 6#u32)
    (c : List U8) :
    (do let s ← asn1.Check.new t
        let s ← c.foldlM stepF s
        finishF s) =
      ok (if AllGood oidBad [] c then (if c ≠ [] ∧ ¬ Cont c then .Ok () else .Err .Oid)
        else .Err .Oid) := by
  obtain ⟨cn⟩ := check_new_effect t
  refine run_eq t c cn.s0 cn.call (fun p s => Base t p s ∧ (s.continued = true ↔ Cont p)) oidBad
    .Oid ?_ ⟨base_init t cn.s0 cn.tagEq cn.countEq, by simp [cn.continuedEq, cont_nil]⟩ cn.resultEq _ ?_
  · intro p s b ⟨hb, hk⟩ hr
    have hc' := content_oid_effect s b (by rw [hb.tag]; exact hn)
    rw [oid_byte_effect s b] at hc'
    constructor
    · rintro ⟨h128, hnc⟩
      have hkf : s.continued = false := by
        cases h : s.continued
        · rfl
        · exact absurd (hk.1 h) hnc
      have hcond : b.val = 128 ∧ s.continued = false := ⟨h128, hkf⟩
      simp only [hcond, and_self, ↓reduceIte] at hc'
      exact (step_stateless t p s b hb hr hcls _ hc').1 .Oid rfl
    · intro hbad
      have hcond : ¬ (b.val = 128 ∧ s.continued = false) := by
        rintro ⟨h1, h2⟩; apply hbad
        refine ⟨h1, fun hc => ?_⟩
        rw [← hk] at hc; rw [hc] at h2; cases h2
      simp only [hcond, ↓reduceIte] at hc'
      obtain ⟨st⟩ := (step_with t p s b hb hr hcls (.Ok ())
        { s with continued := decide (128 ≤ b.val) } rfl rfl rfl rfl hc').2 rfl
      exists st.s'
      refine ⟨st.stepEq, st.resOk, st.base, ?_⟩
      rw [st.contEq, cont_snoc]; simp
  · intro _ s ⟨hb, hk⟩ _
    have hcls' : s.tag.class = .Universal := by rw [hb.tag]; exact hcls
    rw [finish_oid_effect s hcls' (by rw [hb.tag]; exact hn), oid_finish_effect]
    by_cases h0 : c = []
    · have : s.count = 0#usize := by
        apply UScalar.eq_of_val_eq; rw [(base_count_one t c s hb).2.2 h0]; rfl
      simp [this, h0]
    · have : s.count ≠ 0#usize := fun h => h0 ((base_count_one t c s hb).2.1 (by rw [h]; rfl))
      by_cases h1 : Cont c
      · have : s.continued = true := hk.2 h1; simp [*]
      · have : s.continued = false := by
          cases h : s.continued
          · rfl
          · exact absurd (hk.1 h) h1
        simp [*]

theorem ia5_run (t : asn1.Tag) (hcls : t.class = .Universal) (hn : t.number = 22#u32)
    (c : List U8) :
    (do let s ← asn1.Check.new t
        let s ← c.foldlM stepF s
        finishF s) =
      ok (if AllGood ia5Bad [] c then (if True then .Ok () else .Err .Charset)
        else .Err .Charset) := by
  obtain ⟨cn⟩ := check_new_effect t
  refine run_eq t c cn.s0 cn.call
    (fun p s => Base t p s ∧ s.escape = esc (p.map (·.val))) ia5Bad
    .Charset ?_ ⟨base_init t cn.s0 cn.tagEq cn.countEq, by simp [cn.escapeEq, esc]⟩ cn.resultEq _ ?_
  · intro p s b ⟨hb, he⟩ hr
    have hc' := content_ia5_effect s b (by rw [hb.tag]; exact hn)
    rw [ia5_byte_effect] at hc'
    constructor
    · intro hbad
      have hcond : 128 ≤ b.val ∨ (s.escape = true ∧ 0x30 ≤ b.val ∧ b.val ≤ 0x7E) := by
        rw [he]; exact hbad
      simp only [hcond, ↓reduceIte] at hc'
      exact (step_stateless t p s b hb hr hcls _ hc').1 .Charset rfl
    · intro hbad
      have hcond : ¬ (128 ≤ b.val ∨ (s.escape = true ∧ 0x30 ≤ b.val ∧ b.val ≤ 0x7E)) := by
        rw [he]; exact hbad
      simp only [hcond, ↓reduceIte] at hc'
      obtain ⟨st⟩ := (step_with t p s b hb hr hcls (.Ok ())
        { s with escape := escStep s.escape b.val } rfl rfl rfl rfl hc').2 rfl
      exists st.s'
      refine ⟨st.stepEq, st.resOk, st.base, ?_⟩
      rw [st.escEq, he]; simp [esc, List.foldl_append]
  · intro _ s ⟨hb, _⟩ _
    rw [finish_other_effect s (by rw [hb.tag]; exact hcls) 22#u32 (by rw [hb.tag]; exact hn) .ia5]
    simp

/-! ## The top theorem -/

theorem kind_result (k : Asn1Spec.PrimKind) (c : List U8) (A B : Prop) [Decidable A]
    [Decidable B] (E : asn1.Error) (M : asn1.Error → Asn1Spec.Error → Prop)
    (hspec : (A ∧ B) ↔ ∃ v, Asn1Spec.PrimDecodes k (c.map fun b => UInt8.ofNat b.val) v)
    (hE : ∀ e', Asn1Spec.PrimError k (c.map fun b => UInt8.ofNat b.val) e' → M E e')
    (X : Result (core.result.Result Unit asn1.Error))
    (hX : X = ok (if A then (if B then .Ok () else .Err E) else .Err E)) :
    ∃ r, X = ok r ∧
      (r = .Ok () ↔ ∃ v, Asn1Spec.PrimDecodes k (c.map fun b => UInt8.ofNat b.val) v) ∧
      ∀ e, r = .Err e →
        ∃ e', Asn1Spec.PrimError k (c.map fun b => UInt8.ofNat b.val) e' ∧ M e e' := by
  refine ⟨_, hX, ?_, ?_⟩
  · rw [(answer A B E).1, hspec]
  · intro e he
    have hEe := (answer A B E).2 e he
    have hnot : ¬ ∃ v, Asn1Spec.PrimDecodes k (c.map fun b => UInt8.ofNat b.val) v := by
      rw [← hspec, ← (answer A B E).1, he]; simp
    obtain ⟨e', he'⟩ := Asn1Spec.primError_total k _ hnot
    exact ⟨e', he', hEe ▸ hE e' he'⟩

/-- X.690 8.2, 8.3, 8.4, 8.6, 8.7, 8.8, 8.19, 8.23 and 11.2.1, receiver
side, for the contents of a primitive DER encoding of BOOLEAN, INTEGER,
ENUMERATED, BIT STRING (of a type without named bits), OCTET STRING, NULL,
OBJECT IDENTIFIER, NumericString, PrintableString, IA5String and
VisibleString, of any length. The translated contents check, run as `Check::step` runs it (each
octet through `advance_byte` while no error is held) and closed with
`finish`, accepts exactly the contents `Asn1Spec.PrimDecodes` gives a value,
and when it refuses them its error names a rule `Asn1Spec.PrimError` says
the contents break. -/
theorem contents_decode_rfc (k : Asn1Spec.PrimKind)
    (hk : k = .boolean ∨ k = .integer ∨ k = .enumerated ∨ k = .bitString false ∨
      k = .octetString ∨ k = .null ∨ k = .oid ∨ k = .string .numeric ∨
      k = .string .printable ∨ k = .string .ia5 ∨ k = .string .visible)
    (t : asn1.Tag) (hcls : t.class = .Universal) (hnum : t.number.val = k.tagNumber)
    (c : List U8) :
    ∃ r, (do let s ← asn1.Check.new t
             let s ← c.foldlM (fun (s : asn1.Check) (b : U8) => match s.result with
               | .Ok () => do
                 let (r, s') ← asn1.Check.advance_byte s b .Der
                 ok { s' with result := r }
               | .Err _ => ok s) s
             match s.result with
             | .Ok () => asn1.Check.finish s .Der
             | .Err e => ok (.Err e)) = ok r ∧
      (r = .Ok () ↔ ∃ v, Asn1Spec.PrimDecodes k (c.map fun b => UInt8.ofNat b.val) v) ∧
      ∀ e, r = .Err e → ∃ e', Asn1Spec.PrimError k (c.map fun b => UInt8.ofNat b.val) e' ∧
        (match e with
         | .Boolean => e' = .invalidBoolean
         | .Integer => e' = .integerEmpty ∨ e' = .integerNotMinimal
         | .Null => e' = .nullNotEmpty
         | .Bits => e' = .bitStringEmpty ∨ e' = .bitStringUnusedTooLarge ∨
             e' = .bitStringUnusedInEmpty ∨ e' = .bitStringPaddingNotZero ∨
             e' = .bitStringTrailingZero
         | .Oid => e' = .oidEmpty ∨ e' = .oidTruncated ∨ e' = .oidSubidentifierNotMinimal
         | .Charset => e' = .invalidString
         | .Time => e' = .invalidTime
         | _ => False) := by
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact kind_result _ c _ _ .Boolean _ (boolean_spec c) (fun e' he' => he') _
      (boolean_run t hcls (UScalar.eq_of_val_eq hnum) c)
  · exact kind_result _ c _ _ .Integer _ (integer_spec c)
      (fun e' he' => by rcases he' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp) _
      (integer_run t hcls (Or.inl (UScalar.eq_of_val_eq hnum)) c)
  · exact kind_result _ c _ _ .Integer _ (enumerated_spec c)
      (fun e' he' => by rcases he' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp) _
      (integer_run t hcls (Or.inr (UScalar.eq_of_val_eq hnum)) c)
  · exact kind_result _ c _ _ .Bits _ (bits_spec c)
      (fun e' he' => by
        cases he' with
        | inl h => simp [h.2]
        | inr h =>
          cases h with
          | intro u hu =>
            cases hu with
            | intro rest hr =>
              rcases hr.2 with h1 | h2 | h3 | h4
              · simp [h1.2]
              · simp [h2.2.2]
              · cases h3 with | intro _ hlast => simp [hlast.2.2.2]
              · simp [h4.2.2.2]) _
      (bits_run t hcls (UScalar.eq_of_val_eq hnum) c)
  · exact kind_result _ c _ _ .Null _ (octets_spec c) (fun e' he' => he'.elim) _
      (octets_run t hcls (UScalar.eq_of_val_eq hnum) c)
  · exact kind_result _ c _ _ .Null _ (null_spec c) (fun e' he' => he') _
      (null_run t hcls (UScalar.eq_of_val_eq hnum) c)
  · exact kind_result _ c _ _ .Oid _ (oid_spec c)
      (fun e' he' => by
        rcases he' with h1 | h2 | h3
        · simp [h1.2]
        · cases h2 with | intro _ h2 => simp [h2.2.2]
        · cases h3 with | intro _ h3 =>
          cases h3 with | intro _ h3 =>
            cases h3.2 with | intro _ h3 => simp [h3.2]) _
      (oid_run t hcls (UScalar.eq_of_val_eq hnum) c)
  · exact kind_result _ c _ _ .Charset _
      (text_spec Charsets.IsNumeric .numeric (fun _ _ => Iff.rfl) (by decide) c)
      (fun e' he' => he') _
      (text_run t hcls Charsets.IsNumeric 18#u32 (UScalar.eq_of_val_eq hnum) .numeric
        (fun s b hs => numeric_content s b (by rw [hs]; exact UScalar.eq_of_val_eq hnum)) c)
  · exact kind_result _ c _ _ .Charset _
      (text_spec Charsets.IsPrintable .printable (fun _ _ => Iff.rfl) (by decide) c)
      (fun e' he' => he') _
      (text_run t hcls Charsets.IsPrintable 19#u32 (UScalar.eq_of_val_eq hnum) .printable
        (fun s b hs => printable_content s b (by rw [hs]; exact UScalar.eq_of_val_eq hnum)) c)
  · exact kind_result _ c _ _ .Charset _ (ia5_spec c) (fun e' he' => he') _
      (ia5_run t hcls (UScalar.eq_of_val_eq hnum) c)
  · exact kind_result _ c _ _ .Charset _
      (text_spec Charsets.IsVisible .visible (fun _ _ => Iff.rfl) (by decide) c)
      (fun e' he' => he') _
      (text_run t hcls Charsets.IsVisible 26#u32 (UScalar.eq_of_val_eq hnum) .visible
        (fun s b hs => visible_content s b (by rw [hs]; exact UScalar.eq_of_val_eq hnum)) c)

#print axioms contents_decode_rfc

end Asn1Prim
