import Asn1ProtoSpec
import Asn1Properties
import Library
import Asn1Header

/-!
# The translated contents check meets X.690

`Check` is the contents check the translated `Value` parser runs on every
contents octet of a primitive element: `Check::step` feeds it octets and
stops at the first error, and `Check::finish` closes it. This file states
the check, for the DER rules, against `Asn1Spec.PrimDecodes` and
`Asn1Spec.PrimError`.
-/

open Aeneas Aeneas.Std Result fictionet_proto_asn1

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Asn1Prim

open Classical

/-- Reduce a `match` on a scalar literal: the arms whose pattern differs
are refuted by evaluation. -/
macro "match_lit" : tactic => `(tactic| (split <;> first
  | (rename_i h; exact absurd h (by decide))
  | (rename_i h _; exact absurd h (by decide))
  | (rename_i h _ _; exact absurd h (by decide))
  | simp))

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

/-- No octet of `c`, read after `p`, is refused by `bad`. -/
def AllGood (bad : List U8 → U8 → Prop) (p c : List U8) : Prop :=
  ∀ q b r, c = q ++ b :: r → ¬ bad (p ++ q) b

theorem allGood_nil (bad : List U8 → U8 → Prop) (p : List U8) : AllGood bad p [] := by
  intro q b r h
  cases q <;> simp at h

theorem allGood_cons (bad : List U8 → U8 → Prop) (p : List U8) (b : U8) (c : List U8) :
    AllGood bad p (b :: c) ↔ ¬ bad p b ∧ AllGood bad (p ++ [b]) c := by
  constructor
  · intro h
    refine ⟨fun hb => h [] b c rfl (by simpa using hb), ?_⟩
    intro q b' r hc hbad
    exact h (b :: q) b' r (by simp [hc]) (by simpa [List.append_assoc] using hbad)
  · rintro ⟨hb, hc⟩ q b' r heq hbad
    cases q with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact hb (by simpa using hbad)
    | cons x q =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact hc q b' r rfl (by simpa [List.append_assoc] using hbad)

/-- With a refusal `bad` that depends only on the octet, no octet is
refused exactly when every octet passes. -/
theorem allGood_pointwise (P : U8 → Prop) (p c : List U8) :
    AllGood (fun _ b => ¬ P b) p c ↔ ∀ b, b ∈ c → P b := by
  constructor
  · intro h b hb
    obtain ⟨q, r, hq⟩ := List.append_of_mem hb
    exact Classical.byContradiction (h q b r hq)
  · intro h q b r hc hb
    exact hb (h b (by simp [hc]))

/-- The fold of `stepF`: either some octet is refused, and its error is
held, or none is and the invariant holds of the whole input. Inputs are at
most `N` octets. -/
theorem fold_run (N : Nat) (inv : List U8 → asn1.Check → Prop) (bad : List U8 → U8 → Prop)
    (E : asn1.Error)
    (hstep : ∀ p s b, p.length < N → inv p s → s.result = .Ok () →
      (bad p b → ∃ s', stepF s b = ok s' ∧ s'.result = .Err E) ∧
      (¬ bad p b → ∃ s', stepF s b = ok s' ∧ s'.result = .Ok () ∧ inv (p ++ [b]) s')) :
    ∀ (c p : List U8) (s : asn1.Check), p.length + c.length ≤ N → inv p s →
      s.result = .Ok () →
      ∃ s', c.foldlM stepF s = ok s' ∧
        (AllGood bad p c → s'.result = .Ok () ∧ inv (p ++ c) s') ∧
        (¬ AllGood bad p c → s'.result = .Err E) := by
  intro c
  induction c with
  | nil =>
    intro p s _ hi hr
    exact ⟨s, rfl, fun _ => ⟨hr, by simpa using hi⟩, fun h => absurd (allGood_nil bad p) h⟩
  | cons b c ih =>
    intro p s hN hi hr
    have hp : p.length < N := by simp at hN; omega
    by_cases hb : bad p b
    · obtain ⟨s1, h1, hr1⟩ := (hstep p s b hp hi hr).1 hb
      refine ⟨s1, ?_, ?_, ?_⟩
      · rw [List.foldlM_cons, h1, bind_tc_ok]
        exact fold_err s1 E hr1 c
      · intro hg
        exact absurd hb ((allGood_cons bad p b c).1 hg).1
      · intro _
        exact hr1
    · obtain ⟨s1, h1, hr1, hi1⟩ := (hstep p s b hp hi hr).2 hb
      obtain ⟨s2, h2, hg2, hb2⟩ := ih (p ++ [b]) s1 (by simp at hN ⊢; omega) hi1 hr1
      refine ⟨s2, ?_, ?_, ?_⟩
      · rw [List.foldlM_cons, h1, bind_tc_ok]
        exact h2
      · intro hg
        have := hg2 ((allGood_cons bad p b c).1 hg).2
        simpa [List.append_assoc] using this
      · intro hg
        exact hb2 (fun h => hg ((allGood_cons bad p b c).2 ⟨hb, h⟩))

/-- The whole run: `Check::new`, every octet, then the answer. -/
theorem run_eq (N : Nat) (t : asn1.Tag) (c : List U8) (hc : c.length ≤ N) (s0 : asn1.Check)
    (h0 : asn1.Check.new t = ok s0)
    (inv : List U8 → asn1.Check → Prop) (bad : List U8 → U8 → Prop) (E : asn1.Error)
    (hstep : ∀ p s b, p.length < N → inv p s → s.result = .Ok () →
      (bad p b → ∃ s', stepF s b = ok s' ∧ s'.result = .Err E) ∧
      (¬ bad p b → ∃ s', stepF s b = ok s' ∧ s'.result = .Ok () ∧ inv (p ++ [b]) s'))
    (hinit : inv [] s0) (hr0 : s0.result = .Ok ())
    (R : core.result.Result Unit asn1.Error)
    (hfin : AllGood bad [] c → ∀ s, inv c s → s.result = .Ok () →
      asn1.Check.finish s .Der = ok R) :
    (do let s ← asn1.Check.new t
        let s ← c.foldlM stepF s
        finishF s) = ok (if AllGood bad [] c then R else .Err E) := by
  obtain ⟨s', hf, hg, hb⟩ := fold_run N inv bad E hstep c [] s0 (by simpa using hc) hinit hr0
  simp only [h0, bind_tc_ok, bind_ok, hf]
  by_cases h : AllGood bad [] c
  · obtain ⟨hr, hi⟩ := hg h
    simp only [List.nil_append] at hi
    simp only [finishF, hr, h, ↓reduceIte]
    exact hfin h s' hi hr
  · simp only [finishF, hb h, h, ↓reduceIte]

/-! ## The state the simple types keep -/

/-- What `Check` keeps of the octets `p` read so far: their count, the
first and the last. -/
structure Base (t : asn1.Tag) (p : List U8) (s : asn1.Check) : Prop where
  tag : s.tag = t
  count : s.count.val = p.length
  first : ∀ x, p.head? = some x → s.first = x
  last : ∀ x, p.getLast? = some x → s.last = x

theorem new_eq (t : asn1.Tag) :
    ∃ s0, asn1.Check.new t = ok s0 ∧ s0.result = .Ok () ∧ s0.tag = t ∧ s0.count = 0#usize ∧
      s0.continued = false ∧ s0.escape = false ∧ s0.digits = 0#u8 := by
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem base_init (t : asn1.Tag) (s0 : asn1.Check) (ht : s0.tag = t) (hc : s0.count = 0#usize) :
    Base t [] s0 :=
  ⟨ht, by simp [hc], by simp, by simp⟩

theorem class_ne_universal :
    core.cmp.PartialEq.ne.trait_default asn1.Class.Insts.CoreCmpPartialEqClass
      asn1.Class.Universal asn1.Class.Universal = ok false := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    asn1.Class.Insts.CoreCmpPartialEqClass, asn1.Class.Insts.CoreCmpPartialEqClass.eq,
    asn1.Class.read_discriminant]

theorem finish_byte_ok (s : asn1.Check) (b : U8) (h : s.count.val < 1048576) :
    ∃ n : Usize, n.val = s.count.val + 1 ∧
      asn1.Check.finish_byte s b = ok (.Ok (),
        { s with count := n, first := if s.count.val = 0 then b else s.first, last := b }) := by
  have hadd := Usize.checked_add_bv_spec s.count 1#usize
  obtain ⟨n, hn, hv⟩ : ∃ n : Usize, Usize.checked_add s.count 1#usize = some n ∧
      n.val = s.count.val + 1 := by
    split at hadd
    · rename_i z hz
      exact ⟨z, hz, hadd.2.1⟩
    · have : 4294967295 ≤ Usize.max := by scalar_tac
      simp at hadd
      omega
  refine ⟨n, hv, ?_⟩
  have hz : (s.count = 0#usize) ↔ s.count.val = 0 := by
    constructor
    · intro h; simp [h]
    · intro h; scalar_tac
  simp only [asn1.Check.finish_byte, lift, hn, bind_tc_ok, core.option.Option.ok_or,
    Library.result_branch_ok]
  by_cases h0 : s.count.val = 0
  · have : s.count = 0#usize := hz.2 h0
    simp [this, h0, Library.result_branch_ok]
  · have : ¬ s.count = 0#usize := fun h => h0 (hz.1 h)
    simp [this, h0, Library.result_branch_ok]

/-- `Base` after one more octet. -/
theorem base_snoc (t : asn1.Tag) (p : List U8) (s : asn1.Check) (b : U8) (n : Usize)
    (hb : Base t p s) (hn : n.val = s.count.val + 1) (s' : asn1.Check)
    (htag : s'.tag = s.tag) (hcount : s'.count = n)
    (hfirst : s'.first = if s.count.val = 0 then b else s.first) (hlast : s'.last = b) :
    Base t (p ++ [b]) s' := by
  refine ⟨by rw [htag, hb.tag], by rw [hcount, hn, hb.count]; simp, ?_, ?_⟩
  · intro x hx
    rw [hfirst]
    cases p with
    | nil => simp at hx; simp [hb.count, hx]
    | cons y p =>
      simp at hx
      have : s.count.val ≠ 0 := by rw [hb.count]; simp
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
        let (r2, s2) ← asn1.Check.finish_byte s1 b
        ok { s2 with result := r2 }
      | .Err e => ok { s1 with result := .Err e }) := by
  cases r with
  | Ok u =>
    cases u
    simp [stepF, hr, asn1.Check.advance_byte, hcls, class_ne_universal, hc,
      Library.result_branch_ok]
  | Err e =>
    simp [stepF, hr, asn1.Check.advance_byte, hcls, class_ne_universal, hc,
      Library.result_branch_err, Library.result_residual_same]

/-- A step of a type whose contents check keeps no state of its own: the
check answers `r` and leaves the state as it was. -/
theorem step_stateless (t : asn1.Tag) (p : List U8) (s : asn1.Check) (b : U8)
    (hb : Base t p s) (hr : s.result = .Ok ()) (hcls : t.class = .Universal)
    (hlen : p.length < 1048576) (r : core.result.Result Unit asn1.Error)
    (hc : asn1.Check.content_byte s b .Der = ok (r, s)) :
    (∀ e, r = .Err e → ∃ s', stepF s b = ok s' ∧ s'.result = .Err e) ∧
      (r = .Ok () → ∃ s', stepF s b = ok s' ∧ s'.result = .Ok () ∧ Base t (p ++ [b]) s' ∧
        s'.continued = s.continued ∧ s'.escape = s.escape ∧ s'.digits = s.digits) := by
  have hcls' : s.tag.class = .Universal := by rw [hb.tag]; exact hcls
  rw [stepF_univ s b hr hcls' r s hc]
  constructor
  · intro e he
    subst he
    exact ⟨_, rfl, rfl⟩
  · intro hr'
    subst hr'
    obtain ⟨n, hn, hfb⟩ := finish_byte_ok s b (by rw [hb.count]; exact hlen)
    simp only [hfb, bind_tc_ok, bind_ok]
    exact ⟨_, rfl, rfl, by refine base_snoc t p s b n hb hn _ ?_ ?_ ?_ ?_ <;> rfl, rfl, rfl, rfl⟩

/-! ## Single octet checks -/

theorem boolean_byte_der (count : Usize) (b : U8) :
    asn1.boolean_byte count b .Der =
      ok (if count.val ≠ 0 ∨ (b.val ≠ 0 ∧ b.val ≠ 255) then .Err .Boolean else .Ok ()) := by
  have h1 : (count != 0#usize) = decide (count.val ≠ 0) := by
    by_cases h : count.val = 0
    · have : count = 0#usize := by scalar_tac
      simp [this, h]
    · have : count ≠ 0#usize := by intro e; subst e; simp at h
      simp [this, h]
  have h2 : (b != 0#u8) = decide (b.val ≠ 0) := by
    by_cases h : b.val = 0
    · have : b = 0#u8 := by scalar_tac
      simp [this, h]
    · have : b ≠ 0#u8 := by intro e; subst e; simp at h
      simp [this, h]
  have h3 : (b != 255#u8) = decide (b.val ≠ 255) := by
    by_cases h : b.val = 255
    · have : b = 255#u8 := by scalar_tac
      simp [this, h]
    · have : b ≠ 255#u8 := by intro e; subst e; simp at h
      simp [this, h]
  unfold asn1.boolean_byte
  rw [h1]
  by_cases hc : count.val ≠ 0
  · simp [hc]
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, h2, h3, false_or]
    by_cases hb : b.val ≠ 0 ∧ b.val ≠ 255
    · simp [hb]
    · simp only [hb, ↓reduceIte]
      simp only [not_and_or, ne_eq, not_not] at hb
      rcases hb with hb | hb <;> simp [hb]

theorem integer_byte_eq (count : Usize) (first b : U8) :
    asn1.integer_byte count first b =
      ok (if count.val = 1 ∧ ((first.val = 0 ∧ b.val < 128) ∨ (first.val = 255 ∧ 128 ≤ b.val))
        then .Err .Integer else .Ok ()) := by
  unfold asn1.integer_byte
  split_ifs <;> simp_all <;> scalar_tac

theorem bits_byte_eq (count : Usize) (b : U8) :
    asn1.bits_byte count b =
      ok (if count.val = 0 ∧ 7 < b.val then .Err .Bits else .Ok ()) := by
  unfold asn1.bits_byte
  by_cases h : count.val = 0 ∧ 7 < b.val
  · have : count = 0#usize ∧ b > 7#u8 := by constructor <;> scalar_tac
    simp [h, this]
  · have : ¬ (count = 0#usize ∧ b > 7#u8) := by
      intro ⟨h1, h2⟩; apply h; constructor <;> scalar_tac
    simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq, this, ↓reduceIte, h]

theorem text_byte_eq (a : Bool) :
    asn1.text_byte a = ok (if a then .Ok () else .Err .Charset) := by
  cases a <;> rfl

theorem numeric_eq (b : U8) :
    asn1.numeric b = ok (decide (Charsets.IsNumeric b.val)) := by
  unfold asn1.numeric Charsets.IsNumeric
  simp only [ok.injEq]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h; rcases h with ⟨h1, h2⟩ | h3
    · left; constructor <;> scalar_tac
    · right; scalar_tac
  · intro h; rcases h with ⟨h1, h2⟩ | h3
    · left; constructor <;> scalar_tac
    · right; scalar_tac

theorem visible_eq (b : U8) :
    asn1.visible b = ok (decide (Charsets.IsVisible b.val)) := by
  unfold asn1.visible Charsets.IsVisible
  simp only [ok.injEq]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro ⟨h1, h2⟩; constructor <;> scalar_tac
  · intro ⟨h1, h2⟩; constructor <;> scalar_tac

theorem printable_eq (b : U8) :
    asn1.printable b = ok (decide (Charsets.IsPrintable b.val)) := by
  unfold asn1.printable Charsets.IsPrintable
  simp only [ok.injEq]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons,
    List.not_mem_nil, or_false]
  have h := b.bv.isLt
  constructor
  · intro h; scalar_tac
  · intro h; scalar_tac

/-! ## Each type's step and end, from the tag number -/

section Tags
variable (s : asn1.Check) (b : U8)

theorem content_boolean (hn : s.tag.number = 1#u32) :
    asn1.Check.content_byte s b .Der =
      (do let r ← asn1.boolean_byte s.count b .Der; ok (r, s)) := by
  unfold asn1.Check.content_byte; rw [hn]; rfl

theorem content_integer (hn : s.tag.number = 2#u32) :
    asn1.Check.content_byte s b .Der =
      (do let r ← asn1.integer_byte s.count s.first b; ok (r, s)) := by
  unfold asn1.Check.content_byte; rw [hn]; rfl

theorem content_enumerated (hn : s.tag.number = 10#u32) :
    asn1.Check.content_byte s b .Der =
      (do let r ← asn1.integer_byte s.count s.first b; ok (r, s)) := by
  unfold asn1.Check.content_byte; rw [hn]; rfl

theorem content_bits (hn : s.tag.number = 3#u32) :
    asn1.Check.content_byte s b .Der =
      (do let r ← asn1.bits_byte s.count b; ok (r, s)) := by
  unfold asn1.Check.content_byte; rw [hn]; rfl

theorem content_octets (hn : s.tag.number = 4#u32) :
    asn1.Check.content_byte s b .Der = ok (.Ok (), s) := by
  unfold asn1.Check.content_byte; rw [hn]; rfl

theorem content_null (hn : s.tag.number = 5#u32) :
    asn1.Check.content_byte s b .Der = ok (.Err .Null, s) := by
  unfold asn1.Check.content_byte; rw [hn]; rfl

theorem content_numeric (hn : s.tag.number = 18#u32) :
    asn1.Check.content_byte s b .Der =
      (do let a ← asn1.numeric b; let r ← asn1.text_byte a; ok (r, s)) := by
  unfold asn1.Check.content_byte; rw [hn]; rfl

theorem content_printable (hn : s.tag.number = 19#u32) :
    asn1.Check.content_byte s b .Der =
      (do let a ← asn1.printable b; let r ← asn1.text_byte a; ok (r, s)) := by
  unfold asn1.Check.content_byte; rw [hn]; rfl

theorem content_visible (hn : s.tag.number = 26#u32) :
    asn1.Check.content_byte s b .Der =
      (do let a ← asn1.visible b; let r ← asn1.text_byte a; ok (r, s)) := by
  unfold asn1.Check.content_byte; rw [hn]; rfl

theorem content_oid (hn : s.tag.number = 6#u32) :
    asn1.Check.content_byte s b .Der = asn1.Check.oid_byte s b := by
  unfold asn1.Check.content_byte; rw [hn]; rfl

theorem content_ia5 (hn : s.tag.number = 22#u32) :
    asn1.Check.content_byte s b .Der = asn1.Check.ia5_byte s b := by
  unfold asn1.Check.content_byte; rw [hn]; rfl

variable (hcls : s.tag.class = .Universal)
include hcls

theorem finish_number :
    asn1.Check.finish s .Der = (match s.tag.number with
      | 1#uscalar => asn1.boolean_finish s.count
      | 2#uscalar => asn1.integer_finish s.count
      | 10#uscalar => asn1.integer_finish s.count
      | 3#uscalar => asn1.bits_finish s.count s.first s.last .Der
      | 6#uscalar => asn1.oid_finish s.count s.continued
      | 12#uscalar => asn1.text_finish (s.digits = 0#u8)
      | 28#uscalar => asn1.text_finish ((s.digits = 0#u8) && (¬ s.escape))
      | 30#uscalar => asn1.text_finish ((s.digits = 0#u8) && (¬ s.escape))
      | 23#uscalar => asn1.Check.time_finish s .Der
      | 24#uscalar => asn1.Check.time_finish s .Der
      | _ => ok (.Ok ())) := by
  simp only [asn1.Check.finish, hcls, class_ne_universal, bind_tc_ok, bind_ok,
    Bool.false_eq_true, ↓reduceIte]
  rfl

theorem finish_boolean (hn : s.tag.number = 1#u32) :
    asn1.Check.finish s .Der = asn1.boolean_finish s.count := by
  rw [finish_number s hcls, hn]; rfl

theorem finish_integer (hn : s.tag.number = 2#u32) :
    asn1.Check.finish s .Der = asn1.integer_finish s.count := by
  rw [finish_number s hcls, hn]; rfl

theorem finish_enumerated (hn : s.tag.number = 10#u32) :
    asn1.Check.finish s .Der = asn1.integer_finish s.count := by
  rw [finish_number s hcls, hn]; rfl

theorem finish_bits (hn : s.tag.number = 3#u32) :
    asn1.Check.finish s .Der = asn1.bits_finish s.count s.first s.last .Der := by
  rw [finish_number s hcls, hn]; rfl

theorem finish_oid (hn : s.tag.number = 6#u32) :
    asn1.Check.finish s .Der = asn1.oid_finish s.count s.continued := by
  rw [finish_number s hcls, hn]; rfl

theorem finish_other (n : U32) (hn : s.tag.number = n)
    (h : n = 4#u32 ∨ n = 5#u32 ∨ n = 18#u32 ∨ n = 19#u32 ∨ n = 22#u32 ∨ n = 26#u32) :
    asn1.Check.finish s .Der = ok (.Ok ()) := by
  rw [finish_number s hcls, hn]
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Tags

/-! ## Types whose check keeps no state of its own -/

/-- The run of a type whose contents check answers from the octet and from
what `Base` keeps, leaving the state as it was. -/
theorem run_stateless (t : asn1.Tag) (hcls : t.class = .Universal) (c : List U8)
    (hc : c.length ≤ 1048576) (bad : List U8 → U8 → Prop) (E : asn1.Error)
    (hcontent : ∀ p s b, Base t p s → s.result = .Ok () →
      (bad p b → asn1.Check.content_byte s b .Der = ok (.Err E, s)) ∧
      (¬ bad p b → asn1.Check.content_byte s b .Der = ok (.Ok (), s)))
    (R : core.result.Result Unit asn1.Error)
    (hfin : AllGood bad [] c → ∀ s, Base t c s → asn1.Check.finish s .Der = ok R) :
    (do let s ← asn1.Check.new t
        let s ← c.foldlM stepF s
        finishF s) = ok (if AllGood bad [] c then R else .Err E) := by
  obtain ⟨s0, h0, hr0, ht0, hc0, _, _, _⟩ := new_eq t
  refine run_eq 1048576 t c hc s0 h0 (Base t) bad E ?_ (base_init t s0 ht0 hc0) hr0 R
    (fun hg s hb _ => hfin hg s hb)
  intro p s b hp hb hr
  constructor
  · intro hbad
    exact (step_stateless t p s b hb hr hcls hp _ ((hcontent p s b hb hr).1 hbad)).1 E rfl
  · intro hbad
    obtain ⟨s', h1, h2, h3, _⟩ :=
      (step_stateless t p s b hb hr hcls hp _ ((hcontent p s b hb hr).2 hbad)).2 rfl
    exact ⟨s', h1, h2, h3⟩

/-- What a run answers, as the statements give it. -/
theorem answer (A B : Prop) [Decidable A] [Decidable B] (E : asn1.Error) :
    ((if A then (if B then .Ok () else .Err E) else .Err E :
        core.result.Result Unit asn1.Error) = .Ok () ↔ A ∧ B) ∧
      (∀ e, (if A then (if B then .Ok () else .Err E) else .Err E :
        core.result.Result Unit asn1.Error) = .Err e → e = E) := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

/-! ## Octets of the translation as octets of the spec -/

theorem u_eq (x : U8) (n : UInt8) : UInt8.ofNat x.val = n ↔ x.val = n.toNat := by
  constructor
  · intro h
    rw [← Asn1Header.u_toNat x]
    exact congrArg UInt8.toNat h
  · intro h
    rw [h]
    exact Asn1Spec.uint8_eq_ofNat n

theorem map_toNat (c : List U8) :
    (c.map fun b => UInt8.ofNat b.val).map UInt8.toNat = c.map (·.val) := by
  simp [List.map_map, Function.comp_def, Asn1Header.u_toNat]

/-- Some state is reached by some octets: the bound in `Base`. -/
theorem base_count_one (t : asn1.Tag) (p : List U8) (s : asn1.Check) (hb : Base t p s) :
    (s.count.val = 1 ↔ p.length = 1) ∧ (s.count.val = 0 ↔ p = []) := by
  rw [hb.count]
  exact ⟨Iff.rfl, List.length_eq_zero_iff⟩

/-! ## BOOLEAN -/

/-- A BOOLEAN contents octet is refused when it is not the first, or is
neither 00 nor FF. -/
def boolBad (p : List U8) (b : U8) : Prop := p ≠ [] ∨ (b.val ≠ 0 ∧ b.val ≠ 255)

theorem boolean_run (t : asn1.Tag) (hcls : t.class = .Universal) (hn : t.number = 1#u32)
    (c : List U8) (hc : c.length ≤ 1048576) :
    (do let s ← asn1.Check.new t
        let s ← c.foldlM stepF s
        finishF s) =
      ok (if AllGood boolBad [] c then (if c.length = 1 then .Ok () else .Err .Boolean)
        else .Err .Boolean) := by
  refine run_stateless t hcls c hc boolBad .Boolean ?_ _ ?_
  · intro p s b hb _
    have hn' : s.tag.number = 1#u32 := by rw [hb.tag]; exact hn
    rw [content_boolean s b hn', boolean_byte_der]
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
        intro h
        apply hbad
        rcases h with h | h
        · exact Or.inl (fun hp => h (hz.2 hp))
        · exact Or.inr h
      simp only [this, ↓reduceIte, bind_tc_ok, bind_ok]
  · intro _ s hb
    have hcls' : s.tag.class = .Universal := by rw [hb.tag]; exact hcls
    have hn' : s.tag.number = 1#u32 := by rw [hb.tag]; exact hn
    rw [finish_boolean s hcls' hn']
    unfold asn1.boolean_finish
    by_cases h1 : c.length = 1
    · have : s.count = 1#usize := by
        apply UScalar.eq_of_val_eq; rw [hb.count, h1]; rfl
      simp [this, h1]
    · have : s.count ≠ 1#usize := by
        intro h; apply h1; rw [← hb.count, h]; rfl
      simp [this, h1]

theorem boolean_spec (c : List U8) :
    (AllGood boolBad [] c ∧ c.length = 1) ↔
      ∃ v, Asn1Spec.PrimDecodes .boolean (c.map fun b => UInt8.ofNat b.val) v := by
  simp only [Asn1Spec.PrimDecodes]
  match c with
  | [] => simp
  | x :: y :: r => simp
  | [x] =>
    rw [allGood_cons]
    simp only [allGood_nil, and_true, boolBad, List.length_singleton, List.map_cons,
      List.map_nil, List.cons.injEq]
    constructor
    · intro h
      by_cases h0 : x.val = 0
      · refine ⟨.boolean false, Or.inl ⟨?_, rfl⟩⟩
        rw [u_eq]; simpa using h0
      · refine ⟨.boolean true, Or.inr ⟨?_, rfl⟩⟩
        rw [u_eq]; simp; omega
    · rintro ⟨v, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> rw [u_eq] at h <;> simp at h ⊢ <;> omega

theorem allGood_triv (bad : List U8 → U8 → Prop) (p c : List U8)
    (h : ∀ q b, ¬ bad (p ++ q) b) : AllGood bad p c :=
  fun q b _ _ => h q b

/-! ## INTEGER and ENUMERATED -/

/-- The second contents octet of an INTEGER is refused when it and the first
are not in the fewest octets. -/
def intBad (p : List U8) (b : U8) : Prop :=
  ∃ a, p = [a] ∧ ((a.val = 0 ∧ b.val < 128) ∨ (a.val = 255 ∧ 128 ≤ b.val))

theorem integer_run (t : asn1.Tag) (hcls : t.class = .Universal) (hn : t.number = 2#u32 ∨
    t.number = 10#u32) (c : List U8) (hc : c.length ≤ 1048576) :
    (do let s ← asn1.Check.new t
        let s ← c.foldlM stepF s
        finishF s) =
      ok (if AllGood intBad [] c then (if c ≠ [] then .Ok () else .Err .Integer)
        else .Err .Integer) := by
  refine run_stateless t hcls c hc intBad .Integer ?_ _ ?_
  · intro p s b hb _
    have hcontent : asn1.Check.content_byte s b .Der =
        (do let r ← asn1.integer_byte s.count s.first b; ok (r, s)) := by
      rcases hn with hn | hn
      · exact content_integer s b (by rw [hb.tag]; exact hn)
      · exact content_enumerated s b (by rw [hb.tag]; exact hn)
    rw [hcontent, integer_byte_eq]
    constructor
    · rintro ⟨a, rfl, ha⟩
      have h1 : s.count.val = 1 := by rw [hb.count]; rfl
      have h2 : s.first = a := hb.first a rfl
      subst h2
      simp only [h1, ha, and_self, ↓reduceIte, bind_tc_ok, bind_ok]
    · intro hbad
      have : ¬ (s.count.val = 1 ∧ ((s.first.val = 0 ∧ b.val < 128) ∨
          (s.first.val = 255 ∧ 128 ≤ b.val))) := by
        rintro ⟨h1, h2⟩
        rw [hb.count] at h1
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
        have : s.first = a := hb.first a rfl
        subst this
        exact hbad ⟨_, rfl, h2⟩
      simp only [this, ↓reduceIte, bind_tc_ok, bind_ok]
  · intro _ s hb
    have hcls' : s.tag.class = .Universal := by rw [hb.tag]; exact hcls
    have hfin : asn1.Check.finish s .Der = asn1.integer_finish s.count := by
      rcases hn with hn | hn
      · exact finish_integer s hcls' (by rw [hb.tag]; exact hn)
      · exact finish_enumerated s hcls' (by rw [hb.tag]; exact hn)
    rw [hfin]
    unfold asn1.integer_finish
    by_cases h0 : c = []
    · have : s.count = 0#usize := by
        apply UScalar.eq_of_val_eq; rw [hb.count, h0]; rfl
      simp [this, h0]
    · have : s.count ≠ 0#usize := by
        intro h; apply h0; apply List.length_eq_zero_iff.mp; rw [← hb.count, h]; rfl
      simp [this, h0]

theorem integer_content_spec (c : List U8) :
    (AllGood intBad [] c ∧ c ≠ []) ↔
      Asn1Spec.IntegerContentOk (c.map fun b => UInt8.ofNat b.val) := by
  unfold Asn1Spec.IntegerContentOk
  match c with
  | [] => simp
  | [x] =>
    rw [allGood_cons]
    simp [allGood_nil, intBad]
  | x :: y :: r =>
    have hx := Asn1Header.u_toNat x
    have hy := Asn1Header.u_toNat y
    simp only [Asn1Header.u] at hx hy
    have hAG : AllGood intBad [] (x :: y :: r) ↔ ¬ intBad [x] y := by
      rw [allGood_cons, allGood_cons]
      have h0 : ¬ intBad [] x := by rintro ⟨a, ha, _⟩; simp at ha
      have htail : AllGood intBad ([] ++ [x] ++ [y]) r := by
        apply allGood_triv; rintro q b ⟨a, ha, _⟩; simp at ha
      simp only [List.nil_append] at htail ⊢
      exact ⟨fun h => h.2.1, fun h => ⟨h0, h, htail⟩⟩
    rw [hAG]
    constructor
    · rintro ⟨h, -⟩
      refine ⟨by simp, ?_⟩
      intro a b rest he
      simp only [List.map_cons, List.cons.injEq] at he
      obtain ⟨rfl, rfl, -⟩ := he
      rw [hx, hy]
      have : ¬ ((x.val = 0 ∧ y.val < 128) ∨ (x.val = 255 ∧ 128 ≤ y.val)) :=
        fun hh => h ⟨x, rfl, hh⟩
      omega
    · rintro ⟨-, h⟩
      refine ⟨?_, by simp⟩
      rintro ⟨a, ha, hh⟩
      simp only [List.cons.injEq, and_true] at ha
      subst ha
      have := h _ _ _ rfl
      rw [hx, hy] at this
      omega

theorem integer_spec (c : List U8) :
    (AllGood intBad [] c ∧ c ≠ []) ↔
      ∃ v, Asn1Spec.PrimDecodes .integer (c.map fun b => UInt8.ofNat b.val) v := by
  rw [integer_content_spec]
  simp [Asn1Spec.PrimDecodes]

theorem enumerated_spec (c : List U8) :
    (AllGood intBad [] c ∧ c ≠ []) ↔
      ∃ v, Asn1Spec.PrimDecodes .enumerated (c.map fun b => UInt8.ofNat b.val) v := by
  rw [integer_content_spec]
  simp [Asn1Spec.PrimDecodes]

/-! ## OCTET STRING and NULL -/

theorem octets_run (t : asn1.Tag) (hcls : t.class = .Universal) (hn : t.number = 4#u32)
    (c : List U8) (hc : c.length ≤ 1048576) :
    (do let s ← asn1.Check.new t
        let s ← c.foldlM stepF s
        finishF s) =
      ok (if AllGood (fun _ _ => False) [] c then (if True then .Ok () else .Err .Null)
        else .Err .Null) := by
  refine run_stateless t hcls c hc (fun _ _ => False) .Null ?_ _ ?_
  · intro p s b hb _
    exact ⟨fun h => h.elim, fun _ => content_octets s b (by rw [hb.tag]; exact hn)⟩
  · intro _ s hb
    rw [finish_other s (by rw [hb.tag]; exact hcls) 4#u32 (by rw [hb.tag]; exact hn) (Or.inl rfl)]
    simp

theorem octets_spec (c : List U8) :
    (AllGood (fun _ _ => False) [] c ∧ True) ↔
      ∃ v, Asn1Spec.PrimDecodes .octetString (c.map fun b => UInt8.ofNat b.val) v := by
  simp only [Asn1Spec.PrimDecodes, exists_eq, and_true, iff_true]
  exact allGood_triv _ _ _ (fun _ _ h => h)

theorem null_run (t : asn1.Tag) (hcls : t.class = .Universal) (hn : t.number = 5#u32)
    (c : List U8) (hc : c.length ≤ 1048576) :
    (do let s ← asn1.Check.new t
        let s ← c.foldlM stepF s
        finishF s) =
      ok (if AllGood (fun _ _ => True) [] c then (if True then .Ok () else .Err .Null)
        else .Err .Null) := by
  refine run_stateless t hcls c hc (fun _ _ => True) .Null ?_ _ ?_
  · intro p s b hb _
    exact ⟨fun _ => content_null s b (by rw [hb.tag]; exact hn), fun h => absurd trivial h⟩
  · intro _ s hb
    rw [finish_other s (by rw [hb.tag]; exact hcls) 5#u32 (by rw [hb.tag]; exact hn)
      (Or.inr (Or.inl rfl))]
    simp

theorem null_spec (c : List U8) :
    (AllGood (fun _ _ => True) [] c ∧ True) ↔
      ∃ v, Asn1Spec.PrimDecodes .null (c.map fun b => UInt8.ofNat b.val) v := by
  simp only [Asn1Spec.PrimDecodes, and_true, exists_eq_right, List.map_eq_nil_iff]
  match c with
  | [] => exact ⟨fun _ => rfl, fun _ => allGood_nil _ _⟩
  | b :: c =>
    simp only [reduceCtorEq, iff_false]
    intro h
    exact h [] b c rfl trivial

/-! ## NumericString, PrintableString, VisibleString -/

theorem text_run (t : asn1.Tag) (hcls : t.class = .Universal) (P : Nat → Prop) [DecidablePred P]
    (n : U32) (hn : t.number = n) (hn' : n = 18#u32 ∨ n = 19#u32 ∨ n = 26#u32)
    (hpred : ∀ s b, s.tag = t → asn1.Check.content_byte s b .Der =
      ok (if P b.val then .Ok () else .Err .Charset, s))
    (c : List U8) (hc : c.length ≤ 1048576) :
    (do let s ← asn1.Check.new t
        let s ← c.foldlM stepF s
        finishF s) =
      ok (if AllGood (fun _ b => ¬ P b.val) [] c then (if True then .Ok () else .Err .Charset)
        else .Err .Charset) := by
  refine run_stateless t hcls c hc (fun _ b => ¬ P b.val) .Charset ?_ _ ?_
  · intro p s b hb _
    rw [hpred s b hb.tag]
    exact ⟨fun h => by simp [h], fun h => by simp at h; simp [h]⟩
  · intro _ s hb
    rw [finish_other s (by rw [hb.tag]; exact hcls) n (by rw [hb.tag]; exact hn) (by
      rcases hn' with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]
    simp

theorem numeric_content (s : asn1.Check) (b : U8) (hn : s.tag.number = 18#u32) :
    asn1.Check.content_byte s b .Der =
      ok (if Charsets.IsNumeric b.val then .Ok () else .Err .Charset, s) := by
  rw [content_numeric s b hn, numeric_eq]
  simp only [bind_tc_ok, bind_ok, text_byte_eq, decide_eq_true_eq]

theorem printable_content (s : asn1.Check) (b : U8) (hn : s.tag.number = 19#u32) :
    asn1.Check.content_byte s b .Der =
      ok (if Charsets.IsPrintable b.val then .Ok () else .Err .Charset, s) := by
  rw [content_printable s b hn, printable_eq]
  simp only [bind_tc_ok, bind_ok, text_byte_eq, decide_eq_true_eq]

theorem visible_content (s : asn1.Check) (b : U8) (hn : s.tag.number = 26#u32) :
    asn1.Check.content_byte s b .Der =
      ok (if Charsets.IsVisible b.val then .Ok () else .Err .Charset, s) := by
  rw [content_visible s b hn, visible_eq]
  simp only [bind_tc_ok, bind_ok, text_byte_eq, decide_eq_true_eq]

theorem text_spec (P : Nat → Prop) (k : Asn1Spec.StringKind)
    (hk : ∀ (c : Asn1Spec.Bytes) chars, Asn1Spec.StringContent k c chars ↔
      chars = c.map UInt8.toNat ∧ ∀ ch, ch ∈ chars → P ch)
    (hk' : k ≠ .teletex) (c : List U8) :
    (AllGood (fun _ b => ¬ P b.val) [] c ∧ True) ↔
      ∃ v, Asn1Spec.PrimDecodes (.string k) (c.map fun b => UInt8.ofNat b.val) v := by
  have hpd : ∀ (c : Asn1Spec.Bytes) v, Asn1Spec.PrimDecodes (.string k) c v ↔
      ∃ chars, Asn1Spec.StringContent k c chars ∧ v = .string k chars := by
    intro c v
    cases k <;> first | exact absurd rfl hk' | rfl
  simp only [hpd, hk, and_true, allGood_pointwise]
  constructor
  · intro h
    refine ⟨_, _, ⟨rfl, ?_⟩, rfl⟩
    intro ch hch
    rw [map_toNat] at hch
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hch
    exact h b hb
  · rintro ⟨v, chars, ⟨rfl, h⟩, _⟩ b hb
    apply h
    rw [map_toNat]
    exact List.mem_map.mpr ⟨b, hb, rfl⟩

theorem toNat_u (b : U8) : (UInt8.ofNat b.val).toNat = b.val := Asn1Header.u_toNat b

/-! ## BIT STRING without named bits -/

/-- The initial octet of a BIT STRING is refused when it counts more than
seven unused bits. -/
def bitsBad (p : List U8) (b : U8) : Prop := p = [] ∧ 7 < b.val

/-- What `finish` asks of BIT STRING contents: an initial octet, zero when
it is alone, and unused bits of the final octet that are zero. -/
def BitsEnd (c : List U8) : Prop :=
  ∃ u rest, c = u :: rest ∧ (rest = [] → u.val = 0) ∧
    ∀ l, rest.getLast? = some l → l.val % 2 ^ u.val = 0

theorem mask_eq (u : U8) (h : u.val ≤ 7) :
    ∃ m : U8, asn1.mask u = ok (.Ok m) ∧ m.val = 2 ^ u.val - 1 := by
  have h' : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨ u.val = 5 ∨
      u.val = 6 ∨ u.val = 7 := by omega
  rcases h' with h' | h' | h' | h' | h' | h' | h' | h'
  · obtain rfl : u = 0#u8 := UScalar.eq_of_val_eq h'
    exact ⟨_, rfl, rfl⟩
  · obtain rfl : u = 1#u8 := UScalar.eq_of_val_eq h'
    exact ⟨_, rfl, rfl⟩
  · obtain rfl : u = 2#u8 := UScalar.eq_of_val_eq h'
    exact ⟨_, rfl, rfl⟩
  · obtain rfl : u = 3#u8 := UScalar.eq_of_val_eq h'
    exact ⟨_, rfl, rfl⟩
  · obtain rfl : u = 4#u8 := UScalar.eq_of_val_eq h'
    exact ⟨_, rfl, rfl⟩
  · obtain rfl : u = 5#u8 := UScalar.eq_of_val_eq h'
    exact ⟨_, rfl, rfl⟩
  · obtain rfl : u = 6#u8 := UScalar.eq_of_val_eq h'
    exact ⟨_, rfl, rfl⟩
  · obtain rfl : u = 7#u8 := UScalar.eq_of_val_eq h'
    exact ⟨_, rfl, rfl⟩

theorem and_mask (l m : U8) (u : Nat) (hm : m.val = 2 ^ u - 1) :
    (l &&& m).val = l.val % 2 ^ u := by
  rw [UScalar.val_and, hm]
  exact Nat.and_two_pow_sub_one_eq_mod l.val u

theorem bits_finish_eq (count : Usize) (first last : U8) (hf : first.val ≤ 7) :
    asn1.bits_finish count first last .Der =
      ok (if count.val = 0 ∨ (count.val = 1 ∧ first.val ≠ 0) ∨ last.val % 2 ^ first.val ≠ 0
        then .Err .Bits else .Ok ()) := by
  obtain ⟨m, hm, hmv⟩ := mask_eq first hf
  have hand := and_mask last m first.val hmv
  generalize hD : last.val % 2 ^ first.val = D at hand
  unfold asn1.bits_finish
  simp only [hm, bind_tc_ok, bind_ok, Library.result_branch_ok, lift]
  split_ifs <;> simp_all <;> scalar_tac

theorem bits_run (t : asn1.Tag) (hcls : t.class = .Universal) (hn : t.number = 3#u32)
    (c : List U8) (hc : c.length ≤ 1048576) :
    (do let s ← asn1.Check.new t
        let s ← c.foldlM stepF s
        finishF s) =
      ok (if AllGood bitsBad [] c then (if BitsEnd c then .Ok () else .Err .Bits)
        else .Err .Bits) := by
  refine run_stateless t hcls c hc bitsBad .Bits ?_ _ ?_
  · intro p s b hb _
    rw [content_bits s b (by rw [hb.tag]; exact hn), bits_byte_eq]
    have hz := (base_count_one t p s hb).2
    constructor
    · rintro ⟨hp, hb7⟩
      simp only [hz.2 hp, hb7, and_self, ↓reduceIte, bind_tc_ok, bind_ok]
    · intro hbad
      have : ¬ (s.count.val = 0 ∧ 7 < b.val) := fun ⟨h1, h2⟩ => hbad ⟨hz.1 h1, h2⟩
      simp only [this, ↓reduceIte, bind_tc_ok, bind_ok]
  · intro hg s hb
    have hcls' : s.tag.class = .Universal := by rw [hb.tag]; exact hcls
    rw [finish_bits s hcls' (by rw [hb.tag]; exact hn)]
    match c, hg, hb with
    | [], _, hb =>
      have : s.count = 0#usize := by
        apply UScalar.eq_of_val_eq; rw [hb.count]; rfl
      have hend : ¬ BitsEnd [] := by rintro ⟨u, rest, he, _⟩; cases he
      simp [asn1.bits_finish, this, hend]
    | x :: r, hg, hb =>
      have hx : x.val ≤ 7 := by
        have := ((allGood_cons bitsBad [] x r).1 hg).1
        simp only [bitsBad, true_and, not_lt] at this
        exact this
      have hfirst : s.first = x := hb.first x rfl
      rw [hfirst, bits_finish_eq _ _ _ hx]
      have hcount : s.count.val = r.length + 1 := by rw [hb.count]; rfl
      congr 1
      by_cases hr : r = []
      · subst hr
        have hlast : s.last = x := hb.last x rfl
        rw [hlast, hcount]
        by_cases h0 : x.val = 0
        · have hend : BitsEnd [x] := ⟨x, [], rfl, fun _ => h0, by simp⟩
          simp [h0, hend]
        · have hend : ¬ BitsEnd [x] := by
            rintro ⟨u, rest, he, h1, _⟩
            simp only [List.cons.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            exact h0 (h1 rfl)
          simp [h0, hend]
      · obtain ⟨l, hl⟩ : ∃ l, r.getLast? = some l := by
          cases h : r.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.mp h) hr
          | some l => exact ⟨l, rfl⟩
        have hlast : s.last = l := hb.last l (by
          rw [List.getLast?_cons, hl]; rfl)
        rw [hlast, hcount]
        have hlen : r.length ≠ 0 := fun h => hr (List.length_eq_zero_iff.mp h)
        by_cases hm : l.val % 2 ^ x.val = 0
        · have hend : BitsEnd (x :: r) := by
            refine ⟨x, r, rfl, fun h => absurd h hr, ?_⟩
            intro l' hl'
            rw [hl] at hl'
            cases hl'
            exact hm
          simp [hend, hm, hlen]
        · have hend : ¬ BitsEnd (x :: r) := by
            rintro ⟨u, rest, he, _, h2⟩
            simp only [List.cons.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            exact hm (h2 l hl)
          simp [hend, hm, hlen]

theorem getLast_map_u (r : List U8) (l : UInt8)
    (h : (r.map fun b => UInt8.ofNat b.val).getLast? = some l) :
    ∃ y, r.getLast? = some y ∧ l = UInt8.ofNat y.val := by
  rw [List.getLast?_map] at h
  cases hr : r.getLast? with
  | none => rw [hr] at h; cases h
  | some y =>
    rw [hr] at h
    cases h
    exact ⟨y, rfl, rfl⟩

theorem bits_spec (c : List U8) :
    (AllGood bitsBad [] c ∧ BitsEnd c) ↔
      ∃ v, Asn1Spec.PrimDecodes (.bitString false) (c.map fun b => UInt8.ofNat b.val) v := by
  simp only [Asn1Spec.PrimDecodes, Asn1Spec.BitStringContent]
  constructor
  · rintro ⟨hg, u, rest, rfl, h1, h2⟩
    have hu : u.val ≤ 7 := by
      have := ((allGood_cons bitsBad [] u rest).1 hg).1
      simp only [bitsBad, true_and, not_lt] at this
      exact this
    refine ⟨_, _, ⟨UInt8.ofNat u.val, rest.map (fun b => UInt8.ofNat b.val), rfl, ?_, ?_, ?_,
      rfl, ?_⟩, rfl⟩
    · rw [toNat_u]; exact hu
    · intro hr
      rw [toNat_u]
      exact h1 (List.map_eq_nil_iff.mp hr)
    · intro last hl
      obtain ⟨y, hy, rfl⟩ := getLast_map_u rest last hl
      rw [toNat_u, toNat_u]
      exact h2 y hy
    · intro h; cases h
  · rintro ⟨v, bits, ⟨u', rest', hc, hu, h1, h2, _, _⟩, _⟩
    obtain ⟨u, r, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hc
    rw [toNat_u] at hu h1 h2
    refine ⟨?_, u, r, rfl, ?_, ?_⟩
    · rw [allGood_cons]
      refine ⟨?_, allGood_triv _ _ _ (fun q b h => by simp [bitsBad] at h)⟩
      simp only [bitsBad, true_and, not_lt]
      exact hu
    · intro hr; exact h1 (by simp [hr])
    · intro l hl
      have := h2 (UInt8.ofNat l.val) (by rw [List.getLast?_map, hl]; rfl)
      rwa [toNat_u] at this

/-! ## OBJECT IDENTIFIER -/

/-- The octets read so far end inside a subidentifier: the last has bit 8 set. -/
def Cont (p : List U8) : Prop := ∃ x, p.getLast? = some x ∧ 128 ≤ x.val

/-- An OBJECT IDENTIFIER contents octet is refused when it is 80 hex and
starts a subidentifier. -/
def oidBad (p : List U8) (b : U8) : Prop := b.val = 128 ∧ ¬ Cont p

theorem cont_snoc (p : List U8) (b : U8) : Cont (p ++ [b]) ↔ 128 ≤ b.val := by
  simp [Cont]

theorem cont_nil : ¬ Cont [] := by simp [Cont]

/-- A step of a type whose contents check changes only its own fields. -/
theorem step_with (t : asn1.Tag) (p : List U8) (s : asn1.Check) (b : U8)
    (hb : Base t p s) (hr : s.result = .Ok ()) (hcls : t.class = .Universal)
    (hlen : p.length < 1048576) (r : core.result.Result Unit asn1.Error) (s1 : asn1.Check)
    (htag : s1.tag = s.tag) (hcount : s1.count = s.count) (hfirst : s1.first = s.first)
    (hlast : s1.last = s.last)
    (hc : asn1.Check.content_byte s b .Der = ok (r, s1)) :
    (∀ e, r = .Err e → ∃ s', stepF s b = ok s' ∧ s'.result = .Err e) ∧
      (r = .Ok () → ∃ s', stepF s b = ok s' ∧ s'.result = .Ok () ∧ Base t (p ++ [b]) s' ∧
        s'.continued = s1.continued ∧ s'.escape = s1.escape ∧ s'.digits = s1.digits) := by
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
    obtain ⟨n, hn, hfb⟩ := finish_byte_ok s1 b (by rw [hb1.count]; exact hlen)
    simp only [hfb, bind_tc_ok, bind_ok]
    exact ⟨_, rfl, rfl, by refine base_snoc t p s1 b n hb1 hn _ ?_ ?_ ?_ ?_ <;> rfl, rfl, rfl, rfl⟩

theorem oid_byte_eq (s : asn1.Check) (b : U8) (hcount : s.count.val < 255) :
    asn1.Check.oid_byte s b =
      ok (if b.val = 128 ∧ s.continued = false then (.Err .Oid, s)
        else (.Ok (), { s with continued := decide (128 ≤ b.val) })) := by
  unfold asn1.Check.oid_byte
  have h1 : ¬ s.count ≥ asn1.MAX_OID_LEN := by
    simp only [asn1.MAX_OID_LEN]; scalar_tac
  simp only [h1, ↓reduceIte]
  split_ifs <;> simp_all <;> scalar_tac

theorem oid_run (t : asn1.Tag) (hcls : t.class = .Universal) (hn : t.number = 6#u32)
    (c : List U8) (hc : c.length ≤ 255) :
    (do let s ← asn1.Check.new t
        let s ← c.foldlM stepF s
        finishF s) =
      ok (if AllGood oidBad [] c then (if c ≠ [] ∧ ¬ Cont c then .Ok () else .Err .Oid)
        else .Err .Oid) := by
  obtain ⟨s0, h0, hr0, ht0, hc0, hk0, _, _⟩ := new_eq t
  refine run_eq 255 t c hc s0 h0 (fun p s => Base t p s ∧ (s.continued = true ↔ Cont p)) oidBad
    .Oid ?_ ⟨base_init t s0 ht0 hc0, by simp [hk0, cont_nil]⟩ hr0 _ ?_
  · intro p s b hp ⟨hb, hk⟩ hr
    have hcount : s.count.val < 255 := by rw [hb.count]; exact hp
    have hc' := content_oid s b (by rw [hb.tag]; exact hn)
    rw [oid_byte_eq s b hcount] at hc'
    constructor
    · rintro ⟨h128, hnc⟩
      have hkf : s.continued = false := by
        cases h : s.continued
        · rfl
        · exact absurd (hk.1 h) hnc
      have hcond : b.val = 128 ∧ s.continued = false := ⟨h128, hkf⟩
      simp only [hcond, and_self, ↓reduceIte] at hc'
      exact (step_stateless t p s b hb hr hcls (by omega) _ hc').1 .Oid rfl
    · intro hbad
      have hcond : ¬ (b.val = 128 ∧ s.continued = false) := by
        rintro ⟨h1, h2⟩
        apply hbad
        refine ⟨h1, fun hc => ?_⟩
        rw [← hk] at hc
        rw [hc] at h2
        cases h2
      simp only [hcond, ↓reduceIte] at hc'
      obtain ⟨s', h1, h2, h3, h4, _⟩ :=
        (step_with t p s b hb hr hcls (by omega) (.Ok ())
          { s with continued := decide (128 ≤ b.val) } rfl rfl rfl rfl hc').2 rfl
      refine ⟨s', h1, h2, h3, ?_⟩
      rw [h4, cont_snoc]
      simp
  · intro _ s ⟨hb, hk⟩ _
    have hcls' : s.tag.class = .Universal := by rw [hb.tag]; exact hcls
    rw [finish_oid s hcls' (by rw [hb.tag]; exact hn)]
    unfold asn1.oid_finish
    by_cases h0 : c = []
    · have : s.count = 0#usize := by
        apply UScalar.eq_of_val_eq; rw [hb.count, h0]; rfl
      simp [this, h0]
    · have : s.count ≠ 0#usize := by
        intro h; apply h0; apply List.length_eq_zero_iff.mp; rw [← hb.count, h]; rfl
      by_cases h1 : Cont c
      · have : s.continued = true := hk.2 h1
        simp [*]
      · have : s.continued = false := by
          cases h : s.continued
          · rfl
          · exact absurd (hk.1 h) h1
        simp [*]

/-- Reading OBJECT IDENTIFIER contents octet by octet: `cont` says whether
the octets so far end inside a subidentifier. A subidentifier never starts
with 80 hex, and the contents end outside one. -/
def Scan : Bool → List UInt8 → Prop
  | cont, [] => cont = false
  | cont, x :: xs => ¬ (x.toNat = 0x80 ∧ cont = false) ∧ Scan (decide (128 ≤ x.toNat)) xs

theorem scan_of_rust : ∀ (c p : List U8),
    (AllGood oidBad p c ∧ ¬ Cont (p ++ c)) ↔
      Scan (decide (Cont p)) (c.map fun b => UInt8.ofNat b.val)
  | [], p => by
    simp only [List.append_nil, List.map_nil, Scan, decide_eq_false_iff_not]
    exact ⟨fun h => h.2, fun h => ⟨allGood_nil _ _, h⟩⟩
  | b :: c, p => by
    have ih := scan_of_rust c (p ++ [b])
    rw [allGood_cons]
    simp only [List.map_cons, Scan, toNat_u]
    have hpc : p ++ b :: c = p ++ [b] ++ c := by simp
    have hd : decide (Cont (p ++ [b])) = decide (128 ≤ b.val) := by simp [cont_snoc]
    rw [hpc, and_assoc, ih, hd]
    simp only [oidBad, decide_eq_false_iff_not]

theorem scan_groups : ∀ (l pend : List UInt8), (∀ x, x ∈ pend → 128 ≤ x.toNat) →
    (∀ h, pend.head? = some h → h.toNat ≠ 0x80) → Scan (decide (pend ≠ [])) l →
    ∃ gs : List Asn1Spec.Bytes, pend ++ l = gs.flatten ∧ ∀ g, g ∈ gs → Asn1Spec.SubidGroup g
  | [], pend, _, _, hs => by
    simp only [Scan, decide_eq_false_iff_not, not_not] at hs
    subst hs
    exact ⟨[], rfl, by simp⟩
  | x :: l, pend, hp, hh, hs => by
    simp only [Scan] at hs
    obtain ⟨hx, hs⟩ := hs
    by_cases h128 : 128 ≤ x.toNat
    · have hs' : Scan (decide (pend ++ [x] ≠ [])) l := by simpa [h128] using hs
      obtain ⟨gs, he, hg⟩ := scan_groups l (pend ++ [x])
        (fun y hy => by
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hp y hy
          · exact h128)
        (fun h hhd => by
          cases pend with
          | nil =>
            simp at hhd
            subst hhd
            intro h80
            exact hx ⟨h80, by simp⟩
          | cons y ys => exact hh h (by simpa using hhd))
        hs'
      exact ⟨gs, by simpa using he, hg⟩
    · have hs' : Scan (decide (([] : List UInt8) ≠ [])) l := by simpa [h128] using hs
      obtain ⟨gs, he, hg⟩ := scan_groups l [] (by simp) (by simp) hs'
      refine ⟨(pend ++ [x]) :: gs, by simp [← he], ?_⟩
      intro g hgm
      simp only [List.mem_cons] at hgm
      rcases hgm with rfl | hgm
      · refine ⟨pend, x, rfl, by omega, hp, ?_⟩
        intro h hhd
        cases pend with
        | nil => simp at hhd; subst hhd; omega
        | cons y ys => exact hh h (by simpa using hhd)
      · exact hg g hgm

theorem scan_tail (last : UInt8) (rest : List UInt8) (hl : last.toNat < 128)
    (hr : Scan false rest) : ∀ (init : List UInt8) (cont : Bool),
    (∀ y, y ∈ init → 128 ≤ y.toNat) →
    (cont = false → ∀ h, (init ++ [last]).head? = some h → h.toNat ≠ 0x80) →
    Scan cont (init ++ last :: rest)
  | [], cont, _, hh => by
    simp only [List.nil_append, Scan]
    refine ⟨fun ⟨h80, _⟩ => by omega, ?_⟩
    have : decide (128 ≤ last.toNat) = false := by simp; omega
    rw [this]; exact hr
  | y :: init, cont, hi, hh => by
    simp only [List.cons_append, Scan]
    refine ⟨fun ⟨h80, hc⟩ => hh hc y rfl h80, ?_⟩
    have : decide (128 ≤ y.toNat) = true := by simp; exact hi y (by simp)
    rw [this]
    exact scan_tail last rest hl hr init true (fun z hz => hi z (by simp [hz]))
      (fun h => by cases h)

theorem scan_of_groups : ∀ (gs : List Asn1Spec.Bytes), (∀ g, g ∈ gs → Asn1Spec.SubidGroup g) →
    Scan false gs.flatten
  | [], _ => rfl
  | g :: gs, hg => by
    obtain ⟨init, last, rfl, hl, hi, hh⟩ := hg g (by simp)
    have hr := scan_of_groups gs (fun g' hg' => hg g' (by simp [hg']))
    simp only [List.flatten_cons, List.append_assoc, List.singleton_append]
    exact scan_tail last gs.flatten hl hr init false hi (fun _ => hh)

theorem oid_spec (c : List U8) :
    (AllGood oidBad [] c ∧ (c ≠ [] ∧ ¬ Cont c)) ↔
      ∃ v, Asn1Spec.PrimDecodes .oid (c.map fun b => UInt8.ofNat b.val) v := by
  simp only [Asn1Spec.PrimDecodes, Asn1Spec.OidContent]
  have hscan := scan_of_rust c []
  simp only [List.nil_append, cont_nil, decide_false] at hscan
  constructor
  · rintro ⟨hg, hne, hnc⟩
    have hs := hscan.1 ⟨hg, hnc⟩
    obtain ⟨gs, he, hgs⟩ := scan_groups _ [] (by simp) (by simp) (by simpa using hs)
    cases gs with
    | nil =>
      simp only [List.nil_append, List.flatten_nil, List.map_eq_nil_iff] at he
      exact absurd he hne
    | cons g gs =>
      exact ⟨_, _, ⟨g, gs, by simpa using he, hgs, rfl⟩, rfl⟩
  · rintro ⟨v, arcs, ⟨g, gs, he, hgs, _⟩, _⟩
    have hs := scan_of_groups (g :: gs) hgs
    rw [← he] at hs
    obtain ⟨hg, hnc⟩ := hscan.2 hs
    refine ⟨hg, ?_, hnc⟩
    intro h0
    subst h0
    obtain ⟨init, last, hgl, _⟩ := hgs g (by simp)
    simp only [List.map_nil] at he
    have : g = [] := by
      have := congrArg List.length he
      simp at this
      exact this.1
    rw [this] at hgl
    simp at hgl

/-! ## IA5String -/

/-- One character through the escape-sequence state of `Check`: whether the
characters so far end in ESC and intermediates (NUL changes nothing). -/
def escStep (e : Bool) (ch : Nat) : Bool :=
  decide (ch = 0x1B) || (e && (decide (ch = 0) || (decide (0x20 ≤ ch) && decide (ch ≤ 0x2F))))

/-- The escape-sequence state after the characters `q`. -/
def esc (q : List Nat) : Bool := q.foldl escStep false

/-- A final character of an escape sequence (ISO/IEC 2022 13.1). -/
def Final (ch : Nat) : Prop := 0x30 ≤ ch ∧ ch ≤ 0x7E

/-- An escape-sequence intermediate character (ISO/IEC 2022 13.1). -/
def Inter (ch : Nat) : Prop := 0x20 ≤ ch ∧ ch ≤ 0x2F

theorem escape_char_eq (s : asn1.Check) (ch : U32) :
    asn1.Check.escape_char s ch =
      ok (if s.escape = true ∧ 48 ≤ ch.val ∧ ch.val ≤ 126 then (.Err .Charset, s)
        else (.Ok (), { s with escape := escStep s.escape ch.val })) := by
  unfold asn1.Check.escape_char
  have hb : ((ch = 27#u32) || (s.escape && ((ch = 0#u32) || ((ch >= 32#u32) && (ch <= 47#u32))))) =
      escStep s.escape ch.val := by
    unfold escStep
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro h; scalar_tac
    · intro h; scalar_tac
  rw [hb]
  split_ifs <;> simp_all <;> scalar_tac

theorem ia5_byte_eq (s : asn1.Check) (b : U8) :
    asn1.Check.ia5_byte s b =
      ok (if 128 ≤ b.val ∨ (s.escape = true ∧ Final b.val) then (.Err .Charset, s)
        else (.Ok (), { s with escape := escStep s.escape b.val })) := by
  unfold asn1.Check.ia5_byte
  by_cases h : 128 ≤ b.val
  · have : b ≥ 128#u8 := by scalar_tac
    simp [this, h]
  · have : ¬ b ≥ 128#u8 := by scalar_tac
    simp only [this, ↓reduceIte, lift, bind_tc_ok, bind_ok, escape_char_eq,
      core.convert.num.FromU32U8.from_val_eq, h, false_or, Final]

/-- An IA5String contents octet is refused when it is above 7F or is the
final character of an escape sequence. -/
def ia5Bad (p : List U8) (b : U8) : Prop :=
  128 ≤ b.val ∨ (esc (p.map (·.val)) = true ∧ Final b.val)

theorem ia5_run (t : asn1.Tag) (hcls : t.class = .Universal) (hn : t.number = 22#u32)
    (c : List U8) (hc : c.length ≤ 1048576) :
    (do let s ← asn1.Check.new t
        let s ← c.foldlM stepF s
        finishF s) =
      ok (if AllGood ia5Bad [] c then (if True then .Ok () else .Err .Charset)
        else .Err .Charset) := by
  obtain ⟨s0, h0, hr0, ht0, hc0, _, he0, _⟩ := new_eq t
  refine run_eq 1048576 t c hc s0 h0
    (fun p s => Base t p s ∧ s.escape = esc (p.map (·.val))) ia5Bad
    .Charset ?_ ⟨base_init t s0 ht0 hc0, by simp [he0, esc]⟩ hr0 _ ?_
  · intro p s b hp ⟨hb, he⟩ hr
    have hc' := content_ia5 s b (by rw [hb.tag]; exact hn)
    rw [ia5_byte_eq] at hc'
    constructor
    · intro hbad
      have hcond : 128 ≤ b.val ∨ (s.escape = true ∧ Final b.val) := by
        rw [he]; exact hbad
      simp only [hcond, ↓reduceIte] at hc'
      exact (step_stateless t p s b hb hr hcls hp _ hc').1 .Charset rfl
    · intro hbad
      have hcond : ¬ (128 ≤ b.val ∨ (s.escape = true ∧ Final b.val)) := by
        rw [he]; exact hbad
      simp only [hcond, ↓reduceIte] at hc'
      obtain ⟨s', h1, h2, h3, _, h4, _⟩ :=
        (step_with t p s b hb hr hcls hp (.Ok ())
          { s with escape := escStep s.escape b.val } rfl rfl rfl rfl hc').2 rfl
      refine ⟨s', h1, h2, h3, ?_⟩
      rw [h4, he]
      simp [esc, List.foldl_append]
  · intro _ s ⟨hb, _⟩ _
    rw [finish_other s (by rw [hb.tag]; exact hcls) 22#u32 (by rw [hb.tag]; exact hn)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]
    simp

/-- The escape-sequence state from any start: on, exactly when the
characters (NUL left out) end in ESC and intermediates, or the state
started on and only intermediates followed. -/
theorem esc_from : ∀ (q : List Nat) (e0 : Bool),
    q.foldl escStep e0 = true ↔
      (∃ pre ints, q.filter (· ≠ 0) = pre ++ [0x1B] ++ ints ∧ ∀ i, i ∈ ints → Inter i) ∨
        (e0 = true ∧ ∀ y, y ∈ q.filter (· ≠ 0) → Inter y)
  | [], e0 => by
    simp only [List.foldl_nil, List.filter_nil, List.not_mem_nil, false_implies,
      implies_true, and_true]
    constructor
    · intro h; exact Or.inr h
    · rintro (⟨pre, ints, h, _⟩ | h)
      · have := congrArg List.length h; simp at this
      · exact h
  | x :: q, e0 => by
    rw [List.foldl_cons, esc_from q (escStep e0 x)]
    by_cases h0 : x = 0
    · subst h0
      have : escStep e0 0 = e0 := by cases e0 <;> rfl
      rw [this]
      simp
    · have hf : (x :: q).filter (· ≠ 0) = x :: q.filter (· ≠ 0) := by simp [h0]
      rw [hf]
      generalize q.filter (· ≠ 0) = fq
      by_cases h1 : x = 0x1B
      · subst h1
        have : escStep e0 0x1B = true := by simp [escStep]
        rw [this]
        constructor
        · rintro (⟨pre, ints, he, hi⟩ | ⟨_, hi⟩)
          · exact Or.inl ⟨0x1B :: pre, ints, by simp [he], hi⟩
          · exact Or.inl ⟨[], fq, by simp, hi⟩
        · rintro (⟨pre, ints, he, hi⟩ | ⟨_, hi⟩)
          · cases pre with
            | nil =>
              simp only [List.nil_append, List.singleton_append, List.cons.injEq, true_and] at he
              subst he
              exact Or.inr ⟨rfl, hi⟩
            | cons y pre =>
              simp only [List.cons_append, List.cons.injEq] at he
              exact Or.inl ⟨pre, ints, by simpa using he.2, hi⟩
          · have := hi 0x1B (by simp)
            simp [Inter] at this
      · by_cases h2 : Inter x
        · have : escStep e0 x = e0 := by
            unfold Inter at h2
            cases e0 <;> simp [escStep, h0, h1, h2.1, h2.2]
          rw [this]
          constructor
          · rintro (⟨pre, ints, he, hi⟩ | ⟨he0, hi⟩)
            · exact Or.inl ⟨x :: pre, ints, by simp [he], hi⟩
            · refine Or.inr ⟨he0, ?_⟩
              intro y hy
              simp only [List.mem_cons] at hy
              rcases hy with rfl | hy
              · exact h2
              · exact hi y hy
          · rintro (⟨pre, ints, he, hi⟩ | ⟨he0, hi⟩)
            · cases pre with
              | nil =>
                simp only [List.nil_append, List.singleton_append, List.cons.injEq] at he
                exact absurd he.1 h1
              | cons y pre =>
                simp only [List.cons_append, List.cons.injEq] at he
                exact Or.inl ⟨pre, ints, by simpa using he.2, hi⟩
            · exact Or.inr ⟨he0, fun y hy => hi y (by simp [hy])⟩
        · have : escStep e0 x = false := by
            unfold Inter at h2
            cases he : escStep e0 x with
            | false => rfl
            | true =>
              exfalso
              simp [escStep, h0, h1] at he
              omega
          rw [this]
          simp only [Bool.false_eq_true, false_and, or_false]
          constructor
          · rintro ⟨pre, ints, he, hi⟩
            exact Or.inl ⟨x :: pre, ints, by simp [he], hi⟩
          · rintro (⟨pre, ints, he, hi⟩ | ⟨_, hi⟩)
            · cases pre with
              | nil =>
                simp only [List.nil_append, List.singleton_append, List.cons.injEq] at he
                exact absurd he.1 h1
              | cons y pre =>
                simp only [List.cons_append, List.cons.injEq] at he
                exact ⟨pre, ints, by simpa using he.2, hi⟩
            · exact absurd (hi x (by simp)) h2

theorem esc_iff (q : List Nat) :
    esc q = true ↔
      ∃ pre ints, q.filter (· ≠ 0) = pre ++ [0x1B] ++ ints ∧ ∀ i, i ∈ ints → Inter i := by
  unfold esc
  rw [esc_from]
  simp

/-- A character other than NUL that `filter` keeps comes from some place. -/
theorem filter_split : ∀ (l A B : List Nat) (x : Nat), x ≠ 0 →
    l.filter (· ≠ 0) = A ++ x :: B → ∃ q r, l = q ++ x :: r ∧ q.filter (· ≠ 0) = A
  | [], A, B, x, _, h => by
    have := congrArg List.length h; simp at this
  | y :: l, A, B, x, hx, h => by
    by_cases hy : y = 0
    · subst hy
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨q, r, rfl, hq⟩ := filter_split l A B x hx h
      exact ⟨0 :: q, r, rfl, by simpa using hq⟩
    · simp only [List.filter_cons, ne_eq, hy, not_false_eq_true, decide_true, ↓reduceIte] at h
      cases A with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact ⟨[], l, rfl, rfl⟩
      | cons a A =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨q, r, rfl, hq⟩ := filter_split l A B x hx h
        exact ⟨y :: q, r, rfl, by simpa [hy] using hq⟩

theorem noEscape_iff (l : List Nat) :
    Asn1Spec.NoEscapeSequence l ↔ ∀ q x r, l = q ++ x :: r → ¬ (esc q = true ∧ Final x) := by
  unfold Asn1Spec.NoEscapeSequence
  constructor
  · intro hno q x r hl ⟨he, hfin⟩
    obtain ⟨pre, ints, hq, hi⟩ := (esc_iff q).1 he
    apply hno
    have hx : x ≠ 0 := by unfold Final at hfin; omega
    refine ⟨pre, ints, x, r.filter (· ≠ 0), ?_, hi, hfin.1, hfin.2⟩
    rw [hl, List.filter_append, hq]
    simp [hx]
  · rintro h ⟨pre, ints, fin, post, hl, hi, hf1, hf2⟩
    have hx : fin ≠ 0 := by omega
    obtain ⟨q, r, hqr, hq⟩ := filter_split l (pre ++ [0x1B] ++ ints) post fin hx
      (by rw [hl]; simp)
    exact h q fin r hqr ⟨(esc_iff q).2 ⟨pre, ints, hq, hi⟩, hf1, hf2⟩

theorem split_map {α : Type} (f : α → Nat) (c : List α) (P : List Nat → Nat → Prop) :
    (∀ q x r, c.map f = q ++ x :: r → P q x) ↔ (∀ q b r, c = q ++ b :: r → P (q.map f) (f b)) := by
  constructor
  · intro h q b r hc
    exact h _ _ (r.map f) (by simp [hc])
  · intro h q x r hc
    obtain ⟨l1, l2, rfl, rfl, h2⟩ := List.map_eq_append_iff.mp hc
    obtain ⟨b, r', rfl, rfl, _⟩ := List.map_eq_cons_iff.mp h2
    exact h l1 b r' rfl

theorem ia5_spec (c : List U8) :
    (AllGood ia5Bad [] c ∧ True) ↔
      ∃ v, Asn1Spec.PrimDecodes (.string .ia5) (c.map fun b => UInt8.ofNat b.val) v := by
  have hpd : ∀ (c : Asn1Spec.Bytes) v, Asn1Spec.PrimDecodes (.string .ia5) c v ↔
      ∃ chars, Asn1Spec.StringContent .ia5 c chars ∧ v = .string .ia5 chars := fun _ _ => Iff.rfl
  simp only [hpd, Asn1Spec.StringContent, and_true]
  rw [map_toNat]
  have hall : AllGood ia5Bad [] c ↔ (∀ b, b ∈ c → b.val < 128) ∧
      ∀ q b r, c = q ++ b :: r → ¬ (esc (q.map (·.val)) = true ∧ Final b.val) := by
    unfold AllGood ia5Bad
    simp only [List.nil_append, not_or, not_le]
    constructor
    · intro h
      refine ⟨fun b hb => ?_, fun q b r hc => (h q b r hc).2⟩
      obtain ⟨q, r, hq⟩ := List.append_of_mem hb
      exact (h q b r hq).1
    · rintro ⟨h1, h2⟩ q b r hc
      exact ⟨h1 b (by simp [hc]), h2 q b r hc⟩
  rw [hall]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨_, _, ⟨rfl, ?_, ?_⟩, rfl⟩
    · intro ch hch
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hch
      exact h1 b hb
    · rw [noEscape_iff, split_map (·.val) c (fun q x => ¬ (esc q = true ∧ Final x))]
      exact h2
  · rintro ⟨v, chars, ⟨rfl, h1, h2⟩, _⟩
    rw [noEscape_iff, split_map (·.val) c (fun q x => ¬ (esc q = true ∧ Final x))] at h2
    exact ⟨fun b hb => h1 _ (List.mem_map.mpr ⟨b, hb, rfl⟩), h2⟩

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
      rw [← hspec, ← (answer A B E).1, he]
      simp
    obtain ⟨e', he'⟩ := Asn1Spec.primError_total k _ hnot
    exact ⟨e', he', hEe ▸ hE e' he'⟩

/-- X.690 8.2, 8.3, 8.4, 8.6, 8.7, 8.8, 8.19, 8.23 and 11.2.1, receiver
side, for the contents of a primitive DER encoding of BOOLEAN, INTEGER,
ENUMERATED, BIT STRING (of a type without named bits), OCTET STRING, NULL,
OBJECT IDENTIFIER (of at most `MAX_OID_LEN`, 255, octets), NumericString,
PrintableString, IA5String and VisibleString, up to `MAX_INPUT` (1 MiB)
octets. The translated contents check, run as `Check::step` runs it (each
octet through `advance_byte` while no error is held) and closed with
`finish`, accepts exactly the contents `Asn1Spec.PrimDecodes` gives a value,
and when it refuses them its error names a rule `Asn1Spec.PrimError` says
the contents break. -/
theorem contents_decode_rfc (k : Asn1Spec.PrimKind)
    (hk : k = .boolean ∨ k = .integer ∨ k = .enumerated ∨ k = .bitString false ∨
      k = .octetString ∨ k = .null ∨ k = .oid ∨ k = .string .numeric ∨
      k = .string .printable ∨ k = .string .ia5 ∨ k = .string .visible)
    (t : asn1.Tag) (hcls : t.class = .Universal) (hnum : t.number.val = k.tagNumber)
    (c : List U8) (hc : c.length ≤ 1048576) (hoid : k = .oid → c.length ≤ 255) :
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
      (boolean_run t hcls (UScalar.eq_of_val_eq hnum) c hc)
  · exact kind_result _ c _ _ .Integer _ (integer_spec c)
      (fun e' he' => by rcases he' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp) _
      (integer_run t hcls (Or.inl (UScalar.eq_of_val_eq hnum)) c hc)
  · exact kind_result _ c _ _ .Integer _ (enumerated_spec c)
      (fun e' he' => by rcases he' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp) _
      (integer_run t hcls (Or.inr (UScalar.eq_of_val_eq hnum)) c hc)
  · exact kind_result _ c _ _ .Bits _ (bits_spec c)
      (fun e' he' => by
        rcases he' with ⟨_, rfl⟩ | ⟨u, rest, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
          ⟨_, _, _, rfl⟩⟩ <;> simp) _
      (bits_run t hcls (UScalar.eq_of_val_eq hnum) c hc)
  · exact kind_result _ c _ _ .Null _ (octets_spec c) (fun e' he' => he'.elim) _
      (octets_run t hcls (UScalar.eq_of_val_eq hnum) c hc)
  · exact kind_result _ c _ _ .Null _ (null_spec c) (fun e' he' => he') _
      (null_run t hcls (UScalar.eq_of_val_eq hnum) c hc)
  · exact kind_result _ c _ _ .Oid _ (oid_spec c)
      (fun e' he' => by
        rcases he' with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> simp) _
      (oid_run t hcls (UScalar.eq_of_val_eq hnum) c (hoid rfl))
  · exact kind_result _ c _ _ .Charset _
      (text_spec Charsets.IsNumeric .numeric (fun _ _ => Iff.rfl) (by decide) c)
      (fun e' he' => he') _
      (text_run t hcls Charsets.IsNumeric 18#u32 (UScalar.eq_of_val_eq hnum) (Or.inl rfl)
        (fun s b hs => numeric_content s b (by rw [hs]; exact UScalar.eq_of_val_eq hnum)) c hc)
  · exact kind_result _ c _ _ .Charset _
      (text_spec Charsets.IsPrintable .printable (fun _ _ => Iff.rfl) (by decide) c)
      (fun e' he' => he') _
      (text_run t hcls Charsets.IsPrintable 19#u32 (UScalar.eq_of_val_eq hnum)
        (Or.inr (Or.inl rfl))
        (fun s b hs => printable_content s b (by rw [hs]; exact UScalar.eq_of_val_eq hnum)) c hc)
  · exact kind_result _ c _ _ .Charset _ (ia5_spec c) (fun e' he' => he') _
      (ia5_run t hcls (UScalar.eq_of_val_eq hnum) c hc)
  · exact kind_result _ c _ _ .Charset _
      (text_spec Charsets.IsVisible .visible (fun _ _ => Iff.rfl) (by decide) c)
      (fun e' he' => he') _
      (text_run t hcls Charsets.IsVisible 26#u32 (UScalar.eq_of_val_eq hnum)
        (Or.inr (Or.inr rfl))
        (fun s b hs => visible_content s b (by rw [hs]; exact UScalar.eq_of_val_eq hnum)) c hc)

#print axioms contents_decode_rfc

end Asn1Prim
