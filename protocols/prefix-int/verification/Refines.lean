import FictionetProtoPrefixInt
import Driver
import Spec

/-! # The translated reader and writer meet RFC 7541 Section 5.1

The theorems here are about the Aeneas translation of
`protocols/prefix-int/src/prefix_int.rs` and the spec in `spec/Spec.lean`,
used as written:

* `decode_refines`: the reader, fed any input one octet at a time from a
  fresh `Integer::with_limits`, reports what `DecoderMust` requires for
  that input under the reader's limits. `pull_refines` and `feed_any_cut`
  (proved in codec) carry this to `step` over any ordered source, however
  the input is cut: `step_refines`.
* `encode_refines`: what `PutInteger::new` followed by any sequence of
  `emit` calls writes is allowed by `EncoderMay`, and is the RFC's own
  minimal encoding. `Integer::new`'s limits meet `QpackLimits`.
-/

open Aeneas Aeneas.Std Result
open fictionet_proto_prefix_int
open CodecInputProofs
open PrefixInt

namespace PrefixIntRefines

/-! ## Facts about the spec's octet lists -/

theorem isContList_cons {a : UInt8} {m : List UInt8} (h : m ≠ []) :
    isContList (a :: m) = (contFlag a && isContList m) := by
  cases m with
  | nil => exact absurd rfl h
  | cons d r => rfl

theorem isContList_snoc (l : List UInt8) (c : UInt8) :
    isContList (l ++ [c]) = true ↔ (∀ x ∈ l, contFlag x = true) ∧ contFlag c = false := by
  induction l with
  | nil => simp [isContList]
  | cons a l ih =>
    rw [List.cons_append, isContList_cons (by simp), Bool.and_eq_true, ih]
    simp [and_assoc]

theorem isContList_split {es : List UInt8} (h : isContList es = true) :
    ∃ l c, es = l ++ [c] ∧ (∀ x ∈ l, contFlag x = true) ∧ contFlag c = false := by
  rcases List.eq_nil_or_concat es with rfl | ⟨l, c, rfl⟩
  · simp [isContList] at h
  · rw [List.concat_eq_append] at h ⊢
    exact ⟨l, c, rfl, (isContList_snoc l c).mp h⟩

theorem contValue_append (l m : List UInt8) :
    contValue (l ++ m) = contValue l + 128 ^ l.length * contValue m := by
  induction l with
  | nil => simp [contValue]
  | cons a l ih =>
    simp only [List.cons_append, contValue, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 128 (128 ^ l.length)]
    omega

theorem contValue_le_append (l m : List UInt8) : contValue l ≤ contValue (l ++ m) := by
  rw [contValue_append]; omega

/-- A continuation list that is a prefix of `cs ++ t`, where every octet of
`cs` has its flag set and `t` has at most one octet, is all of `cs ++ t`. -/
theorem contList_no_strict (es u cs t : List UInt8) (h : isContList es = true)
    (he : es ++ u = cs ++ t) (hcs : ∀ x ∈ cs, contFlag x = true) (ht : t.length ≤ 1) :
    u = [] := by
  induction es generalizing cs with
  | nil => simp [isContList] at h
  | cons a es ih =>
    cases es with
    | nil =>
      have ha : contFlag a = false := by simpa [isContList] using h
      cases cs with
      | nil =>
        simp only [List.cons_append, List.nil_append] at he
        rw [← he] at ht
        simp only [List.length_cons] at ht
        exact List.eq_nil_of_length_eq_zero (by omega)
      | cons c cs =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
        have := hcs c (by simp)
        rw [← he.1, ha] at this
        exact absurd this (by simp)
    | cons d r =>
      rw [isContList_cons (by simp), Bool.and_eq_true] at h
      cases cs with
      | nil =>
        simp only [List.cons_append, List.nil_append] at he
        rw [← he] at ht
        simp at ht
      | cons c cs =>
        simp only [List.cons_append, List.cons.injEq] at he
        exact ih cs h.2 (by simpa using he.2) (fun x hx => hcs x (by simp [hx]))

/-- Two octet lists either of which is a prefix of the other. -/
def Compat (a b : List UInt8) : Prop := a <+: b ∨ b <+: a

theorem compat_head {a b : UInt8} {x y : List UInt8} (h : Compat (a :: x) (b :: y)) :
    a = b := by
  rcases h with ⟨u, hu⟩ | ⟨u, hu⟩
  · simp only [List.cons_append, List.cons.injEq] at hu; exact hu.1
  · simp only [List.cons_append, List.cons.injEq] at hu; exact hu.1.symm

/-- A representation that agrees with `b :: (cs ++ t)` as far as either
goes, where `b` has an all-ones prefix, every octet of `cs` has its flag set
and `t` has at most one octet, extends it. -/
theorem compat_form {N : PrefixSize} {b : UInt8} {cs t rep : List UInt8} {v : Nat}
    (hb : prefixBits N b = N.maxPrefix) (hcs : ∀ x ∈ cs, contFlag x = true)
    (ht : t.length ≤ 1) (hr : Represents N rep v) (hc : Compat rep (b :: (cs ++ t))) :
    ∃ ext, rep = b :: (cs ++ t ++ ext) ∧ v = N.maxPrefix + contValue (cs ++ t ++ ext) ∧
      isContList (cs ++ t ++ ext) = true := by
  cases hr with
  | inPrefix b' h =>
    have : b' = b := compat_head hc
    subst this; omega
  | extended b' es h hes =>
    have : b' = b := compat_head hc
    subst this
    rcases hc with ⟨u, hu⟩ | ⟨u, hu⟩
    · simp only [List.cons_append, List.cons.injEq] at hu
      have hu0 := contList_no_strict es u cs t hes hu.2 hcs ht
      subst hu0
      simp only [List.append_nil] at hu
      rw [← hu.2]
      exact ⟨[], by simp, by simp, by simpa using hes⟩
    · simp only [List.cons_append, List.cons.injEq] at hu
      rw [← hu.2]
      exact ⟨u, rfl, rfl, by rw [hu.2]; exact hes⟩

theorem rep_ne_nil {N : PrefixSize} {rep : List UInt8} {v : Nat} (h : Represents N rep v) :
    rep ≠ [] := by
  cases h <;> simp


/-! ## What a decided or undecided prefix of the input means -/

/-- Every representation that agrees with `done` as far as either goes is
over a limit: whatever octets follow `done`, the decoder rule requires the
decoding error. -/
def Doomed (N : PrefixSize) (L : Limits) (done : List UInt8) : Prop :=
  ∀ rep v, Represents N rep v → Compat rep done → ¬ Within L rep v

theorem doomed_empty (N : PrefixSize) (L : Limits) (h : L.maxOctets = 0) : Doomed N L [] := by
  intro rep v hr _ hw
  have := hw.2
  rw [h] at this
  exact rep_ne_nil hr (List.eq_nil_of_length_eq_zero (by omega))

theorem doomed_first_value {N : PrefixSize} {L : Limits} {b : UInt8}
    (hb : L.maxValue < prefixBits N b) : Doomed N L [b] := by
  intro rep v hr hc hw
  have hv := hw.1
  cases hr with
  | inPrefix b' h =>
    have : b' = b := compat_head (x := []) hc
    subst this; omega
  | extended b' cs h _ =>
    have : b' = b := compat_head hc
    subst this; omega

theorem doomed_first_len {N : PrefixSize} {L : Limits} {b : UInt8}
    (hb : prefixBits N b = N.maxPrefix) (hL : L.maxOctets < 2) : Doomed N L [b] := by
  intro rep v hr hc hw
  have hl := hw.2
  cases hr with
  | inPrefix b' h =>
    have : b' = b := compat_head (x := []) hc
    subst this; omega
  | extended b' cs h hcs =>
    have hne : cs ≠ [] := by rintro rfl; simp [isContList] at hcs
    have : cs.length ≠ 0 := fun h0 => hne (List.eq_nil_of_length_eq_zero h0)
    simp only [List.length_cons] at hl
    omega

theorem doomed_rest_value {N : PrefixSize} {L : Limits} {b c : UInt8} {cs : List UInt8}
    (hb : prefixBits N b = N.maxPrefix) (hcs : ∀ x ∈ cs, contFlag x = true)
    (hv : L.maxValue < N.maxPrefix + contValue (cs ++ [c])) :
    Doomed N L (b :: (cs ++ [c])) := by
  intro rep v hr hc hw
  obtain ⟨ext, _, hve, _⟩ := compat_form (t := [c]) hb hcs (by simp) hr hc
  have := contValue_le_append (cs ++ [c]) ext
  have := hw.1
  omega

theorem doomed_rest_len {N : PrefixSize} {L : Limits} {b c : UInt8} {cs : List UInt8}
    (hb : prefixBits N b = N.maxPrefix) (hcs : ∀ x ∈ cs, contFlag x = true)
    (hc : contFlag c = true) (hL : L.maxOctets ≤ cs.length + 2) :
    Doomed N L (b :: (cs ++ [c])) := by
  intro rep v hr hcm hw
  obtain ⟨ext, hre, _, hl⟩ := compat_form (t := [c]) hb hcs (by simp) hr hcm
  have hne : ext ≠ [] := by
    rintro rfl
    rw [List.append_nil, isContList_snoc] at hl
    rw [hc] at hl
    exact absurd hl.2 (by simp)
  have : ext.length ≠ 0 := fun h0 => hne (List.eq_nil_of_length_eq_zero h0)
  have hw2 := hw.2
  rw [hre] at hw2
  simp only [List.length_cons, List.length_append] at hw2
  omega

theorem no_rep_nil (N : PrefixSize) : ¬ HasRep N [] := by
  rintro ⟨rep, v, rest, he, hr⟩
  exact rep_ne_nil hr (List.append_eq_nil_iff.mp he.symm).1

theorem no_rep_rest {N : PrefixSize} {b : UInt8} {cs : List UInt8}
    (hb : prefixBits N b = N.maxPrefix) (hcs : ∀ x ∈ cs, contFlag x = true) :
    ¬ HasRep N (b :: cs) := by
  rintro ⟨rep, v, rest, he, hr⟩
  have hc : Compat rep (b :: (cs ++ [])) := Or.inl ⟨rest, by simpa using he.symm⟩
  obtain ⟨ext, hre, _, hl⟩ := compat_form (t := []) hb hcs (by simp) hr hc
  have hlen := congrArg List.length he
  rw [hre] at hlen
  simp only [List.length_cons, List.length_append, List.length_nil] at hlen
  have hext : ext = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hext
  simp only [List.append_nil] at hl
  obtain ⟨l, c, rfl, _, hcf⟩ := isContList_split hl
  have := hcs c (by simp)
  rw [hcf] at this
  exact absurd this (by simp)

theorem contValue_zero : contValue [0] = 0 := by decide

theorem open_rest {N : PrefixSize} {L : Limits} {b : UInt8} {cs : List UInt8}
    (hb : prefixBits N b = N.maxPrefix) (hcs : ∀ x ∈ cs, contFlag x = true)
    (hv : N.maxPrefix + contValue cs ≤ L.maxValue) (hl : cs.length + 2 ≤ L.maxOctets) :
    ∃ ext v, Represents N (b :: cs ++ ext) v ∧ Within L (b :: cs ++ ext) v := by
  have hr := Represents.extended (N := N) b (cs ++ [0]) hb
    ((isContList_snoc cs 0).mpr ⟨hcs, by decide⟩)
  rw [contValue_append, contValue_zero, Nat.mul_zero, Nat.add_zero] at hr
  refine ⟨[0], _, by simpa using hr, hv, ?_⟩
  simp only [List.cons_append, List.length_cons, List.length_append]
  omega

theorem open_nil {N : PrefixSize} {L : Limits} (h : 1 ≤ L.maxOctets) :
    ∃ ext v, Represents N ([] ++ ext) v ∧ Within L ([] ++ ext) v := by
  have hp : prefixBits N 0 = 0 := by simp [prefixBits]
  have h2 : 2 ^ 1 ≤ 2 ^ N.n := Nat.pow_le_pow_right (by decide) N.one_le
  have hr := Represents.inPrefix (N := N) 0 (by rw [hp]; unfold PrefixSize.maxPrefix; omega)
  rw [hp] at hr
  exact ⟨[0], 0, by simpa using hr, Nat.zero_le _, by simpa using h⟩

/-! ## From the reader's state to the decoder rule -/

theorem must_of_good {N : PrefixSize} {L : Limits} {used rest : List UInt8} {v : Nat}
    (hr : Represents N used v) (hw : Within L used v) :
    DecoderMust N L (used ++ rest) (.value v used.length) := by
  constructor
  · intro rep v' rest' he hr'
    obtain ⟨h1, h2⟩ := represents_prefix_unique N hr hr' he
    subst h1; subst h2
    exact ⟨fun _ => rfl, fun hn => absurd hw hn⟩
  · intro hn
    exact absurd ⟨used, v, rest, rfl, hr⟩ hn

theorem must_of_doomed {N : PrefixSize} {L : Limits} {used rest : List UInt8}
    (hd : Doomed N L used) : DecoderMust N L (used ++ rest) .decodingError := by
  constructor
  · intro rep v rest' he hr
    have hc : Compat rep used :=
      List.prefix_or_prefix_of_prefix ⟨rest', he.symm⟩ (List.prefix_append used rest)
    exact ⟨fun hw => absurd hw (hd rep v hr hc), fun _ => rfl⟩
  · intro _
    refine ⟨fun ⟨ext, v, hr, hw⟩ => ?_, fun _ => rfl⟩
    exact absurd hw (hd _ v hr (Or.inr ⟨rest ++ ext, by simp⟩))

theorem must_of_open {N : PrefixSize} {L : Limits} {used : List UInt8}
    (hn : ¬ HasRep N used)
    (hx : ∃ ext v, Represents N (used ++ ext) v ∧ Within L (used ++ ext) v) :
    DecoderMust N L used .needMore := by
  constructor
  · intro rep v rest he hr
    exact absurd ⟨rep, v, rest, he, hr⟩ hn
  · intro _
    refine ⟨fun _ => rfl, fun hall => ?_⟩
    obtain ⟨ext, v, hr, hw⟩ := hx
    exact absurd hw (hall ext v hr)


/-! ## Octets: the translation's `U8` and the spec's `UInt8` -/

/-- The spec's octet for a translated byte. -/
def oct (b : U8) : UInt8 := UInt8.ofNat b.val

theorem oct_toNat (b : U8) : (oct b).toNat = b.val := by
  have := b.hmax
  simp only [oct, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem and128 (n : Nat) (h : n < 256) : n &&& 128 = 0 ↔ n < 128 := by
  rw [Nat.land_comm, show (128 : Nat) = 2 ^ 7 from rfl, Nat.two_pow_and,
    Nat.testBit_eq_decide_div_mod_eq]
  have h7 : (2 : Nat) ^ 7 = 128 := rfl
  rw [h7]
  constructor
  · intro h0
    by_contra hn
    have : n / 128 % 2 = 1 := by omega
    simp [this] at h0
  · intro hl
    have : n / 128 % 2 = 0 := by omega
    simp [this]

theorem contFlag_oct (b : U8) : contFlag (oct b) = decide (128 ≤ b.val) := by
  simp [contFlag, oct_toNat]

theorem contBits_oct (b : U8) : contBits (oct b) = b.val % 128 := by
  simp [contBits, oct_toNat]

theorem prefixBits_oct (N : PrefixSize) (b : U8) : prefixBits N (oct b) = b.val % 2 ^ N.n := by
  simp [prefixBits, oct_toNat]

/-! ## The prefix mask -/

/-- A program that meets a specification returns a value that meets it. -/
theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem prefix_size_spec (p : U8) :
    ∃ q, prefix_int.prefix_size p = ok q ∧ 1 ≤ q.val ∧ q.val ≤ 8 ∧
      (1 ≤ p.val → p.val ≤ 8 → q = p) := by
  unfold prefix_int.prefix_size
  split
  · rename_i h
    refine ⟨1#u8, rfl, by simp, by simp, fun h1 _ => ?_⟩
    rw [h] at h1; simp at h1
  · rename_i h0
    split
    · rename_i h8
      refine ⟨8#u8, rfl, by simp, by simp, fun _ h => ?_⟩
      scalar_tac
    · rename_i h8
      refine ⟨p, rfl, ?_, by scalar_tac, fun _ _ => rfl⟩
      have : p.val ≠ 0 := fun hv => h0 (by scalar_tac)
      omega

theorem mask_spec (p : U8) :
    ∃ m q, prefix_int.mask p = ok m ∧ (1 ≤ p.val → p.val ≤ 8 → q = p) ∧
      m.val = 2 ^ q.val - 1 := by
  obtain ⟨q, hq, h1, h8, hqp⟩ := prefix_size_spec p
  unfold prefix_int.mask
  simp only [hq, bind_ok]
  split
  · rename_i h
    refine ⟨255#u8, q, rfl, hqp, ?_⟩
    rw [h]; rfl
  · rename_i h
    have hq8 : q.val < 8 := by
      have : q.val ≠ 8 := fun hv => h (by scalar_tac)
      omega
    have hs := U8.ShiftLeft_spec 1#u8 q (by simpa using hq8)
    obtain ⟨i, hi, hiv, _⟩ := ok_of_spec hs
    have hiv' : i.val = 2 ^ q.val := by
      have h1v : (1#u8).val = 1 := rfl
      have hsz : U8.size = 2 ^ 8 := by simp [U8.size, U8.numBits]
      rw [hiv, h1v, Nat.shiftLeft_eq, Nat.one_mul, hsz]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hq8)
    have hpos : 1 ≤ i.val := by rw [hiv']; exact Nat.one_le_two_pow
    obtain ⟨j, hj, hjv⟩ := ok_of_spec (U8.sub_spec (x := i) (y := 1#u8) (by simpa using hpos))
    refine ⟨j, q, ?_, hqp, ?_⟩
    · simp only [hi, bind_ok]; exact hj
    · rw [hjv.1, hiv']; rfl


/-! ## The reader's states -/

abbrev BI := prefix_int.Integer.Insts.Fictionet_codecParseBytewise

/-- The limits a reader built with `with_limits _ mv mo` applies. -/
def lim (mv : U64) (mo : Usize) : Limits := ⟨mv.val, mo.val⟩

/-- A decided reader's output means what the decoder rule requires for any
input that begins with `done`. -/
def Decided (N : PrefixSize) (L : Limits)
    (out : Option (core.result.Result (fictionet_codec.parse.Fed U64) prefix_int.Error))
    (done : List UInt8) : Prop :=
  (∃ v : U64, out = some (.Ok (.Last v)) ∧ Represents N done v.val ∧ Within L done v.val) ∨
  (out = some (.Err .Overflow) ∧ Doomed N L done)

/-- After the prefix octet and some continuation octets, all with the flag
set: the reader holds the partial value and the octet count, both within
the limits. -/
def RestInv (N : PrefixSize) (mv : U64) (mo : Usize) (s : prefix_int.Integer)
    (done : List UInt8) : Prop :=
  ∃ b cs, done = b :: cs ∧ prefixBits N b = N.maxPrefix ∧ (∀ x ∈ cs, contFlag x = true) ∧
    s.octets.val = cs.length + 1 ∧ s.octets.val < mo.val ∧
    s.value.val = N.maxPrefix + contValue cs ∧ s.value.val ≤ mv.val ∧
    s.shift.val = min (7 * cs.length) 70

def Phased (N : PrefixSize) (mv : U64) (mo : Usize) (s : prefix_int.Integer)
    (done : List UInt8) : Prop :=
  match s.phase with
  | .Prefix => done = [] ∧ s.out = none ∧ 1 ≤ mo.val
  | .Rest => s.out = none ∧ RestInv N mv mo s done
  | .Done => Decided N (lim mv mo) s.out done

/-- The reader `s`, having taken the octets `done`, for prefix size `N`
(its `prefix` field is `p`) and limits `mv` and `mo`. -/
def Inv (N : PrefixSize) (p : U8) (mv : U64) (mo : Usize) (s : prefix_int.Integer)
    (done : List UInt8) : Prop :=
  s.prefix = p ∧ s.max_value = mv ∧ s.max_octets = mo ∧ Phased N mv mo s done

def fullF (s : prefix_int.Integer) : Bool :=
  match s.phase with
  | .Prefix => false
  | .Rest => false
  | .Done => true

theorem full_eq (s : prefix_int.Integer) : BI.full s = ok (fullF s) := by
  simp only [prefix_int.Integer.Insts.Fictionet_codecParseBytewise.full, fullF]
  cases s.phase <;> rfl

/-! ## One octet -/

theorem u64_max_val : core.num.U64.MAX.val = 2 ^ 64 - 1 := by
  simp [core.num.U64.MAX, U64.rMax]

theorem pow7 (k : Nat) : 2 ^ (7 * k) = 128 ^ k := by
  rw [Nat.pow_mul]

theorem added_spec (s : prefix_int.Integer) (d : U64) (k : Nat) (hd : d.val < 128)
    (hsh : s.shift.val = min (7 * k) 70) :
    ∃ o, prefix_int.Integer.added s d = ok o ∧
      (o = none → 2 ^ 64 - 1 < s.value.val + d.val * 128 ^ k) ∧
      (∀ w, o = some w → w.val = s.value.val + d.val * 128 ^ k) := by
  unfold prefix_int.Integer.added
  split
  · rename_i h0
    have : d.val = 0 := by scalar_tac
    refine ⟨_, rfl, by simp, fun w hw => ?_⟩
    simp only [Option.some.injEq] at hw
    rw [← hw, this]; simp
  · rename_i h0
    have hd0 : d.val ≠ 0 := fun hv => h0 (by scalar_tac)
    split
    · rename_i hs
      refine ⟨_, rfl, fun _ => ?_, by simp⟩
      have hk : 10 ≤ k := by
        have : 64 ≤ s.shift.val := by scalar_tac
        omega
      have h1 : 128 ^ 10 ≤ 128 ^ k := Nat.pow_le_pow_right (by decide) hk
      have h2 : 128 ^ k ≤ d.val * 128 ^ k := Nat.le_mul_of_pos_left _ (by omega)
      have h3 : (2 : Nat) ^ 64 - 1 < 128 ^ 10 := by decide
      omega
    · rename_i hs
      have hs64 : s.shift.val < 64 := by scalar_tac
      have hsk : s.shift.val = 7 * k := by omega
      obtain ⟨i, hi, hiv, _⟩ := ok_of_spec (U64.ShiftRight_spec core.num.U64.MAX s.shift hs64)
      rw [u64_max_val, Nat.shiftRight_eq_div_pow, hsk, pow7] at hiv
      have hpos : 0 < 128 ^ k := Nat.pow_pos (by decide)
      simp only [hi, bind_ok]
      split
      · rename_i hgt
        refine ⟨_, rfl, fun _ => ?_, by simp⟩
        have : i.val < d.val := (UScalar.lt_equiv _ _).mp hgt
        rw [hiv] at this
        have := (Nat.div_lt_iff_lt_mul hpos).mp this
        omega
      · rename_i hle
        have hle' : d.val ≤ i.val := Nat.le_of_not_lt (fun h => hle ((UScalar.lt_equiv _ _).mpr h))
        rw [hiv] at hle'
        have hm := (Nat.le_div_iff_mul_le hpos).mp hle'
        obtain ⟨j, hj, hjv, _⟩ := ok_of_spec (U64.ShiftLeft_spec d s.shift hs64)
        have hjv' : j.val = d.val * 128 ^ k := by
          rw [hjv, Nat.shiftLeft_eq, hsk, pow7]
          have hsz : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
          rw [hsz]
          exact Nat.mod_eq_of_lt (by omega)
        simp only [hj, bind_ok]
        have hc := U64.checked_add_bv_spec s.value j
        refine ⟨_, rfl, fun hn => ?_, fun w hw => ?_⟩
        · rw [hn] at hc
          simp only [U64.max_eq] at hc
          rw [← hjv']; omega
        · rw [hw] at hc
          rw [hc.2.1, hjv']


theorem sat_add_val (a b : Usize) :
    (core.num.Usize.saturating_add a b).val = min Usize.max (a.val + b.val) := by
  change (min (UScalar.max .Usize) (a.val + b.val)) % 2 ^ UScalarTy.Usize.numBits = _
  rw [Nat.mod_eq_of_lt]
  · rw [UScalar.max_USize_eq]
  · have := Nat.min_le_left (UScalar.max .Usize) (a.val + b.val)
    have := Nat.two_pow_pos UScalarTy.Usize.numBits
    simp only [UScalar.max] at *
    omega

theorem from_val (x : U8) : (core.convert.num.FromU64U8.from x).val = x.val :=
  core.convert.num.FromU64U8.from_val_eq x

theorem low7 (b : U8) : (b &&& 127#u8).val = contBits (oct b) := by
  rw [UScalar.val_and, contBits_oct]
  have := Nat.and_two_pow_sub_one_eq_mod b.val 7
  simpa using this

theorem high_bit (b : U8) : (b &&& 128#u8 = 0#u8) ↔ contFlag (oct b) = false := by
  have hb := b.hmax
  have hb' : b.val < 256 := by scalar_tac
  rw [contFlag_oct, UScalar.eq_equiv, UScalar.val_and]
  have h128 : (128#u8).val = 128 := rfl
  have h0 : (0#u8).val = 0 := rfl
  rw [h128, h0, and128 _ hb']
  simp


/-- The prefix octet. -/
theorem first_step (N : PrefixSize) (p : U8) (mv : U64) (mo : Usize) (s : prefix_int.Integer)
    (b : U8) (hp : p.val = N.n) (hpre : s.prefix = p) (hmv : s.max_value = mv)
    (hmo : s.max_octets = mo) (hmo1 : 1 ≤ mo.val) (hout : s.out = none) :
    ∃ t, prefix_int.Integer.first s b = ok t ∧ Inv N p mv mo t [oct b] := by
  obtain ⟨m, q, hm, hqp, hmval⟩ := mask_spec p
  have hqq : q = p := hqp (by have := N.one_le; omega) (by have := N.le_eight; omega)
  have hlow : (b &&& m).val = prefixBits N (oct b) := by
    rw [UScalar.val_and, hmval, hqq, hp, Nat.and_two_pow_sub_one_eq_mod, prefixBits_oct]
  have hmx : m.val = N.maxPrefix := by rw [hmval, hqq, hp]; rfl
  have hi := from_val (b &&& m)
  unfold prefix_int.Integer.first
  simp only [hpre, hm, lift, bind_ok, prefix_int.Integer.fail, prefix_int.Integer.give]
  split
  · rename_i h1
    refine ⟨_, rfl, by simp, by simp [hmv], by simp [hmo], ?_⟩
    refine Or.inr ⟨rfl, doomed_first_value ?_⟩
    have := (UScalar.lt_equiv _ _).mp h1
    rw [hmv, hi, hlow] at this
    exact this
  · rename_i h1
    have hle : (core.convert.num.FromU64U8.from (b &&& m)).val ≤ mv.val := by
      rw [← hmv]; exact Nat.le_of_not_lt (fun h => h1 ((UScalar.lt_equiv _ _).mpr h))
    rw [hi, hlow] at hle
    split
    · rename_i h2
      have h2' := (UScalar.lt_equiv _ _).mp h2
      rw [hlow, hmx] at h2'
      refine ⟨_, rfl, by simp, by simp [hmv], by simp [hmo], ?_⟩
      refine Or.inl ⟨_, rfl, ?_, ?_⟩
      · rw [hi, hlow]; exact Represents.inPrefix (oct b) h2'
      · rw [hi, hlow]; exact ⟨hle, by show [oct b].length ≤ mo.val; simpa using hmo1⟩
    · rename_i h2
      have h2' : ¬ (b &&& m).val < m.val := fun h => h2 ((UScalar.lt_equiv _ _).mpr h)
      rw [hlow, hmx] at h2'
      have hlt : prefixBits N (oct b) < 2 ^ N.n := by
        rw [prefixBits_oct]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      have hb : prefixBits N (oct b) = N.maxPrefix := by
        unfold PrefixSize.maxPrefix at h2' ⊢; omega
      split
      · rename_i h3
        refine ⟨_, rfl, by simp, by simp [hmv], by simp [hmo], ?_⟩
        refine Or.inr ⟨rfl, doomed_first_len hb ?_⟩
        have := (UScalar.lt_equiv _ _).mp h3
        rw [hmo] at this
        exact this
      · rename_i h3
        have h3' : 2 ≤ mo.val := by
          rw [← hmo]; exact Nat.le_of_not_lt (fun h => h3 ((UScalar.lt_equiv _ _).mpr h))
        refine ⟨_, rfl, by simp, by simp [hmv], by simp [hmo], ?_⟩
        refine ⟨?_, oct b, [], rfl, hb, by simp, rfl, ?_, ?_, ?_, rfl⟩
        · exact hout
        · show 1 < mo.val; omega
        · show (core.convert.num.FromU64U8.from (b &&& m)).val = _
          rw [hi, hlow, hb]; simp [contValue]
        · show (core.convert.num.FromU64U8.from (b &&& m)).val ≤ mv.val
          rw [hi, hlow]; exact hle


/-- A continuation octet. -/
theorem group_step (N : PrefixSize) (p : U8) (mv : U64) (mo : Usize) (s : prefix_int.Integer)
    (b : U8) (done : List UInt8) (hpre : s.prefix = p) (hmv : s.max_value = mv)
    (hmo : s.max_octets = mo) (hout : s.out = none) (hphase : s.phase = .Rest) (hr : RestInv N mv mo s done) :
    ∃ t, prefix_int.Integer.group s b = ok t ∧ Inv N p mv mo t (done ++ [oct b]) := by
  obtain ⟨b0, cs, rfl, hb, hcs, hoct, hoctlt, hval, hvle, hsh⟩ := hr
  have hsat : (core.num.Usize.saturating_add s.octets 1#usize).val = cs.length + 2 := by
    rw [sat_add_val]
    have := mo.hmax
    have h1 : (1#usize).val = 1 := rfl
    rw [h1]
    scalar_tac
  have hd : (core.convert.num.FromU64U8.from (b &&& 127#u8)).val = contBits (oct b) := by
    rw [from_val, low7]
  have hd128 : contBits (oct b) < 128 := by rw [contBits_oct]; omega
  have hfull : N.maxPrefix + contValue (cs ++ [oct b]) =
      s.value.val + (core.convert.num.FromU64U8.from (b &&& 127#u8)).val * 128 ^ cs.length := by
    rw [contValue_append, hval, hd]
    simp only [contValue, Nat.mul_zero, Nat.add_zero]
    rw [Nat.mul_comm (contBits (oct b))]
    omega
  have hmvmax : mv.val ≤ 2 ^ 64 - 1 := by have := mv.hmax; scalar_tac
  obtain ⟨o, ho, hnone, hsome⟩ := added_spec
    { s with octets := core.num.Usize.saturating_add s.octets 1#usize }
    (core.convert.num.FromU64U8.from (b &&& 127#u8)) cs.length (by rw [hd]; exact hd128) hsh
  dsimp only at hnone hsome
  have hdone : b0 :: cs ++ [oct b] = b0 :: (cs ++ [oct b]) := rfl
  rw [hdone]
  unfold prefix_int.Integer.group
  simp only [lift, bind_ok, ho, prefix_int.Integer.fail, prefix_int.Integer.give]
  cases o with
  | none =>
    refine ⟨_, rfl, hpre, hmv, hmo, ?_⟩
    refine Or.inr ⟨rfl, doomed_rest_value hb hcs ?_⟩
    have := hnone rfl
    show mv.val < _
    omega
  | some w =>
    have hw := hsome w rfl
    simp only
    split
    · rename_i h1
      refine ⟨_, rfl, hpre, hmv, hmo, ?_⟩
      refine Or.inr ⟨rfl, doomed_rest_value hb hcs ?_⟩
      have := (UScalar.lt_equiv _ _).mp h1
      rw [hmv] at this
      show mv.val < _
      omega
    · rename_i h1
      have hwle : w.val ≤ mv.val := by
        rw [← hmv]; exact Nat.le_of_not_lt (fun h => h1 ((UScalar.lt_equiv _ _).mpr h))
      split
      · rename_i h2
        have hf : contFlag (oct b) = false := (high_bit b).mp h2
        refine ⟨_, rfl, hpre, hmv, hmo, ?_⟩
        have hrep := Represents.extended (N := N) b0 (cs ++ [oct b]) hb
          ((isContList_snoc cs (oct b)).mpr ⟨hcs, hf⟩)
        rw [hfull, ← hw] at hrep
        refine Or.inl ⟨w, rfl, hrep, hwle, ?_⟩
        show (b0 :: (cs ++ [oct b])).length ≤ mo.val
        simp only [List.length_cons, List.length_append, List.length_nil]
        omega
      · rename_i h2
        have hf : contFlag (oct b) = true := by
          have := (high_bit b).not.mp h2
          simpa using this
        split
        · rename_i h3
          refine ⟨_, rfl, hpre, hmv, hmo, ?_⟩
          refine Or.inr ⟨rfl, doomed_rest_len hb hcs hf ?_⟩
          have := (UScalar.le_equiv _ _).mp h3
          rw [hmo, hsat] at this
          exact this
        · rename_i h3
          have h3' : cs.length + 2 < mo.val := by
            have : ¬ (mo.val ≤ cs.length + 2) := by
              intro h; apply h3; apply (UScalar.le_equiv _ _).mpr; rw [hmo, hsat]; exact h
            omega
          have hcs' : ∀ x ∈ cs ++ [oct b], contFlag x = true := by
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hcs x hx
            · rw [List.mem_singleton.mp hx]; exact hf
          split
          · rename_i h4
            have h4' : s.shift.val < 64 := (UScalar.lt_equiv _ _).mp h4
            obtain ⟨z, hz, hzv⟩ := ok_of_spec (U32.add_spec (x := s.shift) (y := 7#u32)
              (by scalar_tac))
            simp only [hz, bind_ok]
            refine ⟨_, rfl, hpre, hmv, hmo, ?_⟩
            unfold Phased; simp only [hphase]
            refine ⟨hout, b0, cs ++ [oct b], rfl, hb, hcs', ?_, ?_, ?_,
              ?_, ?_⟩
            · show (core.num.Usize.saturating_add s.octets 1#usize).val = _
              rw [hsat]; simp
            · show (core.num.Usize.saturating_add s.octets 1#usize).val < mo.val
              rw [hsat]; exact h3'
            · show w.val = _
              rw [hw, hfull]
            · exact hwle
            · show z.val = _
              have h7 : (7#u32).val = 7 := rfl
              rw [hzv, h7, hsh]
              simp only [List.length_append, List.length_singleton]
              omega
          · rename_i h4
            have h4' : 64 ≤ s.shift.val :=
              Nat.le_of_not_lt (fun h => h4 ((UScalar.lt_equiv _ _).mpr h))
            refine ⟨_, rfl, hpre, hmv, hmo, ?_⟩
            unfold Phased; simp only [hphase]
            refine ⟨hout, b0, cs ++ [oct b], rfl, hb, hcs', ?_, ?_, ?_,
              ?_, ?_⟩
            · show (core.num.Usize.saturating_add s.octets 1#usize).val = _
              rw [hsat]; simp
            · show (core.num.Usize.saturating_add s.octets 1#usize).val < mo.val
              rw [hsat]; exact h3'
            · show w.val = _
              rw [hw, hfull]
            · exact hwle
            · show s.shift.val = _
              rw [hsh]
              simp only [List.length_append, List.length_singleton]
              omega


/-! ## The reader is a lawful bytewise parser -/

theorem first_total (s : prefix_int.Integer) (b : U8) :
    ∃ t, prefix_int.Integer.first s b = ok t := by
  obtain ⟨m, q, hm, _, _⟩ := mask_spec s.prefix
  unfold prefix_int.Integer.first
  simp only [hm, lift, bind_ok, prefix_int.Integer.fail, prefix_int.Integer.give]
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩

theorem added_total (s : prefix_int.Integer) (d : U64) :
    ∃ o, prefix_int.Integer.added s d = ok o := by
  unfold prefix_int.Integer.added
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · rename_i hs
      have hs64 : s.shift.val < 64 := Nat.lt_of_not_le (fun h => hs ((UScalar.le_equiv _ _).mpr
        (by simpa using h)))
      obtain ⟨i, hi, _⟩ := ok_of_spec (U64.ShiftRight_spec core.num.U64.MAX s.shift hs64)
      simp only [hi, bind_ok]
      split
      · exact ⟨_, rfl⟩
      · obtain ⟨j, hj, _⟩ := ok_of_spec (U64.ShiftLeft_spec d s.shift hs64)
        simp only [hj, bind_ok]
        exact ⟨_, rfl⟩

theorem group_total (s : prefix_int.Integer) (b : U8) :
    ∃ t, prefix_int.Integer.group s b = ok t := by
  obtain ⟨o, ho⟩ := added_total
    { s with octets := core.num.Usize.saturating_add s.octets 1#usize }
    (core.convert.num.FromU64U8.from (b &&& 127#u8))
  unfold prefix_int.Integer.group
  simp only [lift, bind_ok, ho, prefix_int.Integer.fail, prefix_int.Integer.give]
  cases o with
  | none => exact ⟨_, rfl⟩
  | some w =>
    simp only
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · split
        · exact ⟨_, rfl⟩
        · split
          · rename_i h4
            have h4' : s.shift.val < 64 := (UScalar.lt_equiv _ _).mp h4
            obtain ⟨z, hz, _⟩ := ok_of_spec (U32.add_spec (x := s.shift) (y := 7#u32)
              (by scalar_tac))
            simp only [hz, bind_ok]
            exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩

theorem byte_total (s : prefix_int.Integer) (b : U8) : ∃ t, BI.byte s b = ok t := by
  show ∃ t, prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte s b = ok t
  unfold prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte
  cases s.phase
  · exact first_total s b
  · exact group_total s b
  · exact ⟨_, rfl⟩

/-- The reader's meaning of one octet: the translated `byte`. -/
noncomputable abbrev byteF : prefix_int.Integer → U8 → prefix_int.Integer := byteMeaning BI

theorem full_eq' (s : prefix_int.Integer) :
    prefix_int.Integer.Insts.Fictionet_codecParseBytewise.full s = ok (fullF s) := full_eq s

theorem byte_eq' (s : prefix_int.Integer) (b : U8) :
    prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte s b = ok (byteF s b) :=
  byteMeaning_spec BI byte_total s b

theorem run_loop_feed (r : Slice U8) :
    ∀ (k : Nat) (s : prefix_int.Integer) (taken : Usize), taken.val ≤ r.val.length →
      r.val.length - taken.val = k →
      ∃ n s1, prefix_int.Integer.Insts.Fictionet_codecParseBytewise.run_loop s r taken =
          ok (n, s1) ∧ taken.val ≤ n.val ∧ n.val ≤ r.val.length ∧
        feed fullF byteF s ((r.val.drop taken.val).take (n.val - taken.val)) = (s1, []) := by
  intro k
  induction k with
  | zero =>
    intro s taken hle hk
    refine ⟨taken, s, ?_, Nat.le_refl _, hle, by simp [feed]⟩
    rw [prefix_int.Integer.Insts.Fictionet_codecParseBytewise.run_loop]
    have : ¬ taken < Slice.len r := by
      intro h
      have := (UScalar.lt_equiv _ _).mp h
      simp at this
      omega
    simp [this]
  | succ k ih =>
    intro s taken hle hk
    have hlt : taken.val < r.val.length := by omega
    rw [prefix_int.Integer.Insts.Fictionet_codecParseBytewise.run_loop]
    have hlt' : taken < Slice.len r := by
      apply (UScalar.lt_equiv _ _).mpr; simpa [Slice.len_val] using hlt
    simp only [hlt', ↓reduceIte, full_eq', bind_ok]
    by_cases hf : fullF s = true
    · simp only [hf, ↓reduceIte]
      exact ⟨taken, s, rfl, Nat.le_refl _, hle, by simp [feed]⟩
    · have hf' : fullF s = false := by simpa using hf
      simp only [hf', Bool.false_eq_true, ↓reduceIte]
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec r taken (by simpa using hlt))
      obtain ⟨t1, ht1, ht1v⟩ := ok_of_spec (Usize.add_spec (x := taken) (y := 1#usize)
        (by have := r.property; scalar_tac))
      have h1 : (1#usize).val = 1 := rfl
      rw [h1] at ht1v
      simp only [hx, bind_ok, byte_eq' s x, ht1]
      obtain ⟨n, s1, hloop, hn1, hn2, hfeed⟩ := ih (byteF s x) t1 (by omega) (by omega)
      refine ⟨n, s1, hloop, by omega, hn2, ?_⟩
      have hsplit : (r.val.drop taken.val).take (n.val - taken.val) =
          x :: (r.val.drop t1.val).take (n.val - t1.val) := by
        rw [List.drop_eq_getElem_cons hlt, ht1v, hxv]
        have : n.val - taken.val = (n.val - (taken.val + 1)) + 1 := by omega
        rw [this, List.take_succ_cons]
      rw [hsplit]
      simp only [feed, hf', Bool.false_eq_true, ↓reduceIte]
      exact hfeed

theorem integer_lawful : Lawful BI fullF byteF where
  full_eq := full_eq
  byte_eq := byteMeaning_spec BI byte_total
  run_eq s r _ := by
    obtain ⟨n, s1, h, _, hn, hf⟩ := run_loop_feed r _ s 0#usize (by simp) rfl
    refine ⟨n, s1, h, hn, ?_⟩
    simpa using hf


/-! ## The reader over a whole input -/

theorem with_limits_spec (N : PrefixSize) (p : U8) (hp : p.val = N.n) (mv : U64) (mo : Usize) :
    ∃ s0, prefix_int.Integer.with_limits p mv mo = ok s0 ∧ Inv N p mv mo s0 [] := by
  obtain ⟨q, hq, _, _, hqp⟩ := prefix_size_spec p
  have hqq : q = p := hqp (by have := N.one_le; omega) (by have := N.le_eight; omega)
  unfold prefix_int.Integer.with_limits
  simp only [hq, bind_ok, hqq]
  split
  · rename_i h0
    refine ⟨_, rfl, rfl, rfl, rfl, Or.inr ⟨rfl, doomed_empty N _ ?_⟩⟩
    show mo.val = 0
    rw [h0]; rfl
  · rename_i h0
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    have : mo.val ≠ 0 := fun h => h0 (by scalar_tac)
    omega

theorem byte_step (N : PrefixSize) (p : U8) (hp : p.val = N.n) (mv : U64) (mo : Usize)
    (s : prefix_int.Integer) (done : List UInt8) (b : U8) (hs : Inv N p mv mo s done)
    (hf : fullF s = false) : Inv N p mv mo (byteF s b) (done ++ [oct b]) := by
  obtain ⟨hpre, hmv, hmo, hph⟩ := hs
  unfold Phased at hph
  cases hphase : s.phase with
  | Prefix =>
    rw [hphase] at hph
    obtain ⟨rfl, hout, hmo1⟩ := hph
    obtain ⟨t, ht, hinv⟩ := first_step N p mv mo s b hp hpre hmv hmo hmo1 hout
    have hbt : prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte s b = ok t := by
      unfold prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte
      rw [hphase]; exact ht
    rw [show byteF s b = t from byteMeaning_of_eq BI s t b hbt]
    simpa using hinv
  | Rest =>
    rw [hphase] at hph
    obtain ⟨hout, hr⟩ := hph
    obtain ⟨t, ht, hinv⟩ := group_step N p mv mo s b done hpre hmv hmo hout hphase hr
    have hbt : prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte s b = ok t := by
      unfold prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte
      rw [hphase]; exact ht
    rw [show byteF s b = t from byteMeaning_of_eq BI s t b hbt]
    exact hinv
  | Done =>
    simp [fullF, hphase] at hf

theorem feed_inv (N : PrefixSize) (p : U8) (hp : p.val = N.n) (mv : U64) (mo : Usize) :
    ∀ (l : List U8) (s : prefix_int.Integer) (done : List UInt8), Inv N p mv mo s done →
      ∃ used, l = used ++ (feed fullF byteF s l).2 ∧
        Inv N p mv mo (feed fullF byteF s l).1 (done ++ used.map oct) ∧
        (fullF (feed fullF byteF s l).1 = false → (feed fullF byteF s l).2 = []) := by
  intro l
  induction l with
  | nil =>
    intro s done hs
    exact ⟨[], by simp [feed], by simpa [feed] using hs, by simp [feed]⟩
  | cons b l ih =>
    intro s done hs
    by_cases hf : fullF s = true
    · refine ⟨[], by simp [feed, hf], by simpa [feed, hf] using hs, fun h => ?_⟩
      simp [feed, hf] at h
    · have hf' : fullF s = false := by simpa using hf
      obtain ⟨used, h1, h2, h3⟩ := ih (byteF s b) (done ++ [oct b]) (byte_step N p hp mv mo s done b hs hf')
      refine ⟨b :: used, ?_, ?_, ?_⟩
      · simp only [feed, hf', Bool.false_eq_true, ↓reduceIte, List.cons_append]
        rw [← h1]
      · simp only [feed, hf', Bool.false_eq_true, ↓reduceIte, List.map_cons]
        simpa using h2
      · simp only [feed, hf', Bool.false_eq_true, ↓reduceIte]
        exact h3

/-- What the reader's output says, in the spec's terms: no output yet is a
request for more octets, the integer is a value with the octets it used,
and the overflow error is the decoding error. -/
def outcome (o : Option (core.result.Result (fictionet_codec.parse.Fed U64) prefix_int.Error))
    (used : Nat) : Option Outcome :=
  match o with
  | none => some .needMore
  | some (.Ok (.Last v)) => some (.value v.val used)
  | some (.Err .Overflow) => some .decodingError
  | _ => none

theorem must_of_inv (N : PrefixSize) (p : U8) (mv : U64) (mo : Usize) (s : prefix_int.Integer)
    (used rest : List UInt8) (hs : Inv N p mv mo s used) (hopen : fullF s = false → rest = []) :
    ∃ out, outcome s.out used.length = some out ∧ DecoderMust N (lim mv mo) (used ++ rest) out := by
  obtain ⟨_, _, _, hph⟩ := hs
  unfold Phased at hph
  cases hphase : s.phase with
  | Prefix =>
    rw [hphase] at hph
    obtain ⟨rfl, hout, hmo1⟩ := hph
    have hr : rest = [] := hopen (by simp [fullF, hphase])
    subst hr
    refine ⟨.needMore, by simp [outcome, hout], ?_⟩
    exact must_of_open (no_rep_nil N) (open_nil hmo1)
  | Rest =>
    rw [hphase] at hph
    obtain ⟨hout, b, cs, rfl, hb, hcs, hoct, hoctlt, _, hvle, _⟩ := hph
    have hr : rest = [] := hopen (by simp [fullF, hphase])
    subst hr
    refine ⟨.needMore, by simp [outcome, hout], ?_⟩
    rw [List.append_nil]
    refine must_of_open (no_rep_rest hb hcs) (open_rest hb hcs ?_ ?_)
    · show _ ≤ mv.val; omega
    · show _ ≤ mo.val; omega
  | Done =>
    rw [hphase] at hph
    rcases hph with ⟨v, hout, hr, hw⟩ | ⟨hout, hd⟩
    · exact ⟨_, by simp [outcome, hout], must_of_good hr hw⟩
    · exact ⟨_, by simp [outcome, hout], must_of_doomed hd⟩

theorem next_out (s : prefix_int.Integer) :
    prefix_int.Integer.Insts.Fictionet_coreSourceResultFedU64Error.next s =
      ok (s.out, { s with out := none }) := by
  simp [prefix_int.Integer.Insts.Fictionet_coreSourceResultFedU64Error.next,
    core.option.Option.take]

theorem decode_from (N : PrefixSize) (p : U8) (hp : p.val = N.n) (mv : U64) (mo : Usize)
    (s0 : prefix_int.Integer) (hinv : Inv N p mv mo s0 []) (input : List U8) :
    (feed fullF byteF s0 input).2 <:+ input ∧
      ∃ o s2, prefix_int.Integer.Insts.Fictionet_coreSourceResultFedU64Error.next
          (feed fullF byteF s0 input).1 = ok (o, s2) ∧
        ∃ out, outcome o (input.length - (feed fullF byteF s0 input).2.length) = some out ∧
          DecoderMust N (lim mv mo) (input.map oct) out := by
  obtain ⟨used, hsplit, hinv1, hopen⟩ := feed_inv N p hp mv mo input s0 [] hinv
  refine ⟨⟨used, hsplit.symm⟩, _, _, next_out _, ?_⟩
  have hlen : input.length - (feed fullF byteF s0 input).2.length = (used.map oct).length := by
    have := congrArg List.length hsplit
    simp only [List.length_append] at this
    simp only [List.length_map]
    omega
  rw [hlen]
  have hmap : input.map oct = used.map oct ++ (feed fullF byteF s0 input).2.map oct := by
    rw [← List.map_append, ← hsplit]
  rw [hmap]
  apply must_of_inv N p mv mo _ _ _ (by simpa using hinv1)
  intro hf
  rw [hopen hf]; rfl

/-! ## Main theorems: the reader -/

/-- RFC 7541 Section 5.1 and Section 7.4, the decoder rule. A reader built by
`Integer::with_limits p mv mo`, for prefix size `N` (`p = N`), takes octets
of any input one at a time until it decides, leaving the octets after. What
its `next` then reports, read through `outcome` (counting the octets it
took), is the outcome `DecoderMust` requires for that input under the limits
`mv` and `mo`: the value and length of a representation within the limits,
the decoding error for one that exceeds either or will exceed one however it
ends, and a request for more octets only when the input could still finish
within them. -/
theorem decode_refines (N : PrefixSize) (p : U8) (hp : p.val = N.n) (mv : U64) (mo : Usize)
    (input : List U8) :
    ∃ s0, prefix_int.Integer.with_limits p mv mo = ok s0 ∧
      (feed fullF byteF s0 input).2 <:+ input ∧
      ∃ o s2, prefix_int.Integer.Insts.Fictionet_coreSourceResultFedU64Error.next
          (feed fullF byteF s0 input).1 = ok (o, s2) ∧
        ∃ out, outcome o (input.length - (feed fullF byteF s0 input).2.length) = some out ∧
          DecoderMust N (lim mv mo) (input.map oct) out := by
  obtain ⟨s0, h0, hinv⟩ := with_limits_spec N p hp mv mo
  exact ⟨s0, h0, decode_from N p hp mv mo s0 hinv input⟩

/-- However the input arrives in pieces, feeding them in order leaves the
reader exactly where `decode_refines` puts it (codec's `feed_any_cut`). -/
theorem decode_any_cut (s0 : prefix_int.Integer) (pieces : List (List U8)) :
    feedPieces fullF byteF s0 pieces = feed fullF byteF s0 pieces.flatten :=
  feed_any_cut fullF byteF s0 pieces

/-- The same through the translated `step` (the codec's `pull`) over any
source that holds its octets in order, whatever runs it exposes: one `step`
of a fresh reader, then `next`, reports what `DecoderMust` requires for the
octets the source held, and leaves the octets after the integer in the
source. -/
theorem step_refines {I : Type} (src : fictionet_core.Source I U8) (held : I → List U8)
    (valid : I → Prop) (hI : Fifo src held valid) (N : PrefixSize) (p : U8)
    (hp : p.val = N.n) (mv : U64) (mo : Usize) (now : fictionet_core.Time) (i : I)
    (hi : valid i) :
    ∃ s0, prefix_int.Integer.with_limits p mv mo = ok s0 ∧
      ∃ tick s1 i1, prefix_int.Integer.Insts.Fictionet_coreSMU8.step src s0 now i =
          ok (tick, s1, i1) ∧ valid i1 ∧ held i1 <:+ held i ∧
        ∃ o s2, prefix_int.Integer.Insts.Fictionet_coreSourceResultFedU64Error.next s1 =
            ok (o, s2) ∧
          ∃ out, outcome o ((held i).length - (held i1).length) = some out ∧
            DecoderMust N (lim mv mo) ((held i).map oct) out := by
  obtain ⟨s0, h0, hinv⟩ := with_limits_spec N p hp mv mo
  obtain ⟨tick, s1, i1, hpull, hv1, hfeed⟩ :=
    pull_refines BI src fullF byteF held valid integer_lawful hI s0 now i hi
  obtain ⟨hsuf, rest⟩ := decode_from N p hp mv mo s0 hinv (held i)
  rw [hfeed] at hsuf rest
  exact ⟨s0, h0, tick, s1, i1, hpull, hv1, hsuf, rest⟩


/-! ## The writer -/

theorem contEncodeFuel_fuel : ∀ (f g i : Nat), i ≤ f → i ≤ g →
    contEncodeFuel f i = contEncodeFuel g i
  | 0, 0, _, _, _ => rfl
  | 0, g + 1, i, hf, _ => by
    have : i = 0 := by omega
    subst this
    simp [contEncodeFuel]
  | f + 1, 0, i, _, hg => by
    have : i = 0 := by omega
    subst this
    simp [contEncodeFuel]
  | f + 1, g + 1, i, hf, hg => by
    simp only [contEncodeFuel]
    split
    · rfl
    · rename_i h
      rw [contEncodeFuel_fuel f g (i / 128) (by omega) (by omega)]

theorem contEncode_small {r : Nat} (h : r < 128) : contEncode r = [UInt8.ofNat r] := by
  unfold contEncode
  cases r with
  | zero => rfl
  | succ r => simp [contEncodeFuel, h]

theorem contEncode_big {r : Nat} (h : 128 ≤ r) :
    contEncode r = UInt8.ofNat (r % 128 + 128) :: contEncode (r / 128) := by
  unfold contEncode
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp only [contEncodeFuel]
  have : ¬ r' + 1 < 128 := by omega
  simp only [this, ↓reduceIte, List.cons.injEq, true_and]
  exact contEncodeFuel_fuel _ _ _ (by omega) (Nat.le_refl _)

theorem contEncode_ne_nil (r : Nat) : contEncode r ≠ [] := by
  by_cases h : r < 128
  · rw [contEncode_small h]; simp
  · rw [contEncode_big (by omega)]; simp

/-- The octets a writer still has to write. -/
def bytesOf (e : prefix_int.PutInteger) : List UInt8 :=
  (match e.first with
    | none => []
    | some x => [oct x]) ++
  (match e.rest with
    | none => []
    | some r => contEncode r.val)

theorem bytesOf_nil (e : prefix_int.PutInteger) :
    bytesOf e = [] ↔ e.first = none ∧ e.rest = none := by
  unfold bytesOf
  cases e.first <;> cases e.rest <;> simp [contEncode_ne_nil]

theorem next_spec (e : prefix_int.PutInteger) :
    ∃ o e', prefix_int.PutInteger.next e = ok (o, e') ∧
      match o with
      | none => bytesOf e = [] ∧ bytesOf e' = []
      | some y => bytesOf e = oct y :: bytesOf e' := by
  obtain ⟨first, rest⟩ := e
  unfold prefix_int.PutInteger.next
  cases first with
  | some x =>
    refine ⟨_, _, rfl, ?_⟩
    simp [bytesOf]
  | none =>
    cases rest with
    | none =>
      refine ⟨_, _, rfl, ?_⟩
      simp [bytesOf]
    | some r =>
      simp only
      split
      · rename_i h
        have h' : r.val < 128 := (UScalar.lt_equiv _ _).mp h
        simp only [lift, bind_ok]
        refine ⟨_, _, rfl, ?_⟩
        simp only [bytesOf, List.nil_append, List.append_nil]
        rw [contEncode_small h']
        congr 1
        simp only [oct, UScalar.cast_val_eq]
        congr 1
        have : (2 : Nat) ^ UScalarTy.U8.numBits = 256 := rfl
        rw [this]; omega
      · rename_i h
        have h' : 128 ≤ r.val := Nat.le_of_not_lt (fun hl => h ((UScalar.lt_equiv _ _).mpr hl))
        obtain ⟨i, hi, hiv, _⟩ := ok_of_spec (U64.ShiftRight_IScalar_spec r 7#i32
          (by decide) (by decide))
        simp only [hi, bind_ok, lift]
        refine ⟨_, _, rfl, ?_⟩
        simp only [bytesOf, List.nil_append]
        rw [contEncode_big h']
        have h7 : (7#i32).toNat = 7 := rfl
        rw [h7, Nat.shiftRight_eq_div_pow] at hiv
        rw [hiv]
        congr 1
        simp only [oct, UScalar.val_or, UScalar.cast_val_eq, UScalar.val_and]
        congr 1
        have h127 : (127#u64).val = 2 ^ 7 - 1 := rfl
        have h128 : (128#u8).val = 2 ^ 7 := rfl
        have h256 : (2 : Nat) ^ UScalarTy.U8.numBits = 256 := rfl
        rw [h127, h128, h256, Nat.and_two_pow_sub_one_eq_mod]
        have hlt : r.val % 2 ^ 7 < 2 ^ 7 := Nat.mod_lt _ (by decide)
        rw [Nat.mod_eq_of_lt (by omega : r.val % 2 ^ 7 < 256),
          Nat.or_two_pow_eq_add_of_lt hlt]
        rfl

theorem take_set_succ (l : List U8) (w : Nat) (y : U8) (h : w < l.length) :
    (l.set w y).take (w + 1) = l.take w ++ [y] := by
  rw [List.set_eq_take_append_cons_drop]
  simp only [h, ↓reduceIte]
  rw [List.take_append]
  have hl : (l.take w).length = w := List.length_take_of_le (Nat.le_of_lt h)
  rw [hl, show w + 1 - w = 1 by omega, List.take_take]
  simp

theorem emit_loop_spec : ∀ (k : Nat) (e : prefix_int.PutInteger)
    (out : Slice U8) (written : Usize), written.val ≤ out.val.length →
    out.val.length - written.val = k →
    ∃ e' out' n, prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit_loop e out written =
        ok (e', out', n) ∧ written.val ≤ n.val ∧ n.val ≤ out.val.length ∧
      out'.val.length = out.val.length ∧
      (∃ W, out'.val.take n.val = out.val.take written.val ++ W ∧
        W.map oct ++ bytesOf e' = bytesOf e) ∧
      (n.val < out.val.length → bytesOf e' = []) := by
  intro k
  induction k with
  | zero =>
    intro e out written hle hk
    rw [prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit_loop]
    have : ¬ written < Slice.len out := by
      intro h
      have := (UScalar.lt_equiv _ _).mp h
      simp at this
      omega
    simp only [this, ↓reduceIte]
    exact ⟨e, out, written, rfl, Nat.le_refl _, hle, rfl, ⟨[], by simp, by simp⟩,
      fun h => absurd h (by omega)⟩
  | succ k ih =>
    intro e out written hle hk
    have hlt : written.val < out.val.length := by omega
    rw [prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit_loop]
    have hlt' : written < Slice.len out := by
      apply (UScalar.lt_equiv _ _).mpr; simpa using hlt
    obtain ⟨o, e1, hn, ho⟩ := next_spec e
    simp only [hlt', ↓reduceIte, hn, bind_ok]
    cases o with
    | none =>
      obtain ⟨h1, h2⟩ := ho
      exact ⟨e1, out, written, rfl, Nat.le_refl _, hle, rfl, ⟨[], by simp, by simp [h1, h2]⟩,
        fun _ => h2⟩
    | some y =>
      obtain ⟨s, hs, hsv⟩ := ok_of_spec (Slice.update_spec out written y (by simpa using hlt))
      obtain ⟨w1, hw1, hw1v⟩ := ok_of_spec (Usize.add_spec (x := written) (y := 1#usize)
        (by have := out.property; scalar_tac))
      have h1 : (1#usize).val = 1 := rfl
      rw [h1] at hw1v
      simp only [hw1, bind_ok]
      have hslen : s.val.length = out.val.length := by rw [hsv]; simp
      obtain ⟨e', out', n, hloop, hn1, hn2, hlen, ⟨W, hW, hWb⟩, hdone⟩ :=
        ih e1 s w1 (by omega) (by omega)
      refine ⟨e', out', n, ?_, by omega, by omega, by omega, ⟨y :: W, ?_, ?_⟩, ?_⟩
      · show (do let s ← out.update written y; prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit_loop e1 s w1) = ok (e', out', n)
        rw [hs]; simp only [bind_ok]; exact hloop
      · rw [hW, hw1v, hsv, Slice.set_val_eq, take_set_succ _ _ _ hlt]
        simp
      · simp only [List.map_cons, List.cons_append, hWb]
        exact ho.symm
      · intro h; exact hdone (by omega)

/-- One `emit` call: it writes `n` octets, the first `n` the writer still
had, no more than the buffer holds, and reports done exactly when none are
left. Calls in sequence therefore write the writer's octets in order. -/
theorem emit_spec (e : prefix_int.PutInteger) (out : Slice U8) :
    ∃ n done e' out', prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit e out =
        ok ((n, done), e', out') ∧ n.val ≤ out.val.length ∧
      out'.val.length = out.val.length ∧
      (out'.val.take n.val).map oct ++ bytesOf e' = bytesOf e ∧
      (done = true ↔ bytesOf e' = []) ∧ (n.val < out.val.length → done = true) := by
  obtain ⟨e', out', n, hloop, _, hn2, hlen, ⟨W, hW, hWb⟩, hdone⟩ :=
    emit_loop_spec _ e out 0#usize (by simp) rfl
  have hd : (core.option.Option.is_none e'.first && core.option.Option.is_none e'.rest) = true ↔
      bytesOf e' = [] := by
    rw [bytesOf_nil]
    cases e'.first <;> cases e'.rest <;> simp [core.option.Option.is_none]
  refine ⟨n, _, e', out', ?_, hn2, hlen, ?_, hd, fun h => hd.mpr (hdone h)⟩
  · unfold prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit
    rw [hloop]; simp only [bind_ok]; rfl
  · rw [hW]; simpa using hWb

theorem or_flags {f v n : Nat} (hf : f % 2 ^ n = 0) (hv : v < 2 ^ n) :
    f ||| v = f / 2 ^ n * 2 ^ n + v := by
  have h := Nat.div_add_mod f (2 ^ n)
  rw [hf, Nat.add_zero] at h
  conv_lhs => rw [← h]
  rw [← Nat.two_pow_add_eq_or_of_lt hv, Nat.mul_comm]

theorem new_spec (N : PrefixSize) (p : U8) (hp : p.val = N.n) (flags : U8) (value : U64) :
    (flags.val % 2 ^ N.n ≠ 0 →
      prefix_int.PutInteger.new p flags value = ok (.Err .Flags)) ∧
    (flags.val % 2 ^ N.n = 0 → ∃ e,
      prefix_int.PutInteger.new p flags value = ok (.Ok e) ∧
      bytesOf e = rfcEncode N (flags.val / 2 ^ N.n) value.val) := by
  obtain ⟨m, q, hm, hqp, hmval⟩ := mask_spec p
  have hqq : q = p := hqp (by have := N.one_le; omega) (by have := N.le_eight; omega)
  have hmv : m.val = 2 ^ N.n - 1 := by rw [hmval, hqq, hp]
  have hpos : 1 ≤ 2 ^ N.n := Nat.one_le_two_pow
  have hn8 : 2 ^ N.n ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) N.le_eight
  have hand : (flags &&& m).val = flags.val % 2 ^ N.n := by
    rw [UScalar.val_and, hmv, Nat.and_two_pow_sub_one_eq_mod]
  unfold prefix_int.PutInteger.new
  simp only [hm, bind_ok, lift]
  constructor
  · intro hne
    have : (flags &&& m) ≠ 0#u8 := by
      intro h; apply hne; rw [← hand, h]; rfl
    simp [this]
  · intro h0
    have : (flags &&& m) = 0#u8 := by
      apply UScalar.eq_imp; rw [hand, h0]; rfl
    simp only [this, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hm64 : (UScalar.cast .U64 m).val = 2 ^ N.n - 1 := by
      rw [UScalar.cast_val_eq, hmv]
      exact Nat.mod_eq_of_lt (by
        have : (2 : Nat) ^ UScalarTy.U64.numBits = 2 ^ 64 := rfl
        rw [this]
        have : (2 : Nat) ^ 8 < 2 ^ 64 := by decide
        omega)
    split
    · rename_i hlt
      have hlt' : value.val < 2 ^ N.n - 1 := by
        have := (UScalar.lt_equiv _ _).mp hlt; rwa [hm64] at this
      refine ⟨_, rfl, ?_⟩
      have hmax : N.maxPrefix = 2 ^ N.n - 1 := rfl
      simp only [bytesOf, rfcEncode, hmax, hlt', ↓reduceIte, List.append_nil]
      congr 1
      simp only [oct, UScalar.val_or, UScalar.cast_val_eq]
      have h256 : (2 : Nat) ^ UScalarTy.U8.numBits = 256 := rfl
      rw [h256, Nat.mod_eq_of_lt (by omega : value.val < 256)]
      rw [or_flags h0 (by omega : value.val < 2 ^ N.n)]
    · rename_i hlt
      have hge : 2 ^ N.n - 1 ≤ value.val := by
        rw [← hm64]; exact Nat.le_of_not_lt (fun h => hlt ((UScalar.lt_equiv _ _).mpr h))
      obtain ⟨r, hr, hrv⟩ := ok_of_spec (U64.sub_spec (x := value) (y := UScalar.cast .U64 m)
        (by rw [hm64]; exact hge))
      simp only [hr, bind_ok]
      refine ⟨_, rfl, ?_⟩
      have hmax : N.maxPrefix = 2 ^ N.n - 1 := rfl
      have hnlt : ¬ value.val < 2 ^ N.n - 1 := by omega
      simp only [bytesOf, rfcEncode, hmax, hnlt, ↓reduceIte, List.singleton_append]
      rw [hrv.1, hm64]
      congr 1
      simp only [oct, UScalar.val_or]
      rw [hmv, or_flags h0 (by omega : 2 ^ N.n - 1 < 2 ^ N.n)]

/-! ## Main theorems: the writer -/

/-- RFC 7541 Section 5.1, the encoder rule. `PutInteger::new p flags value`
for prefix size `N` (`p = N`), with the enclosing representation's bits
`flags` in place above the prefix, refuses flags that overlap the prefix.
Otherwise the octets it writes (`bytesOf`, which `emit_spec` shows any
sequence of `emit` calls writes in order) are an encoding `EncoderMay`
allows for `value` with flag bits `flags / 2^N`, in minimal form: the RFC's
own encoding. -/
theorem encode_refines (N : PrefixSize) (p : U8) (hp : p.val = N.n) (flags : U8)
    (value : U64) :
    (flags.val % 2 ^ N.n ≠ 0 →
      prefix_int.PutInteger.new p flags value = ok (.Err .Flags)) ∧
    (flags.val % 2 ^ N.n = 0 → ∃ e,
      prefix_int.PutInteger.new p flags value = ok (.Ok e) ∧
      EncoderMay N (flags.val / 2 ^ N.n) value.val (bytesOf e) ∧ IsMinimal (bytesOf e) ∧
      bytesOf e = rfcEncode N (flags.val / 2 ^ N.n) value.val) := by
  obtain ⟨hbad, hgood⟩ := new_spec N p hp flags value
  refine ⟨hbad, fun h0 => ?_⟩
  obtain ⟨e, he, hb⟩ := hgood h0
  have hfit : FlagsFit N (flags.val / 2 ^ N.n) := by
    unfold FlagsFit
    have hf : flags.val < 2 ^ 8 := by have := flags.hmax; scalar_tac
    have h8 : 2 ^ 8 = 2 ^ N.n * 2 ^ (8 - N.n) := by
      rw [← Nat.pow_add]; congr 1; have := N.le_eight; omega
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← h8]
    exact hf
  obtain ⟨hmay, hmin⟩ := rfcEncode_allowed N (flags.val / 2 ^ N.n) value.val hfit
  rw [← hb] at hmay hmin
  exact ⟨e, he, hmay, hmin, hb⟩

/-- A buffer that holds the whole encoding gets all of it from one `emit`,
which reports done: what it writes is the allowed encoding of
`encode_refines`. -/
theorem emit_whole (e : prefix_int.PutInteger) (out : Slice U8)
    (hroom : (bytesOf e).length ≤ out.val.length) :
    ∃ n e' out', prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit e out =
        ok ((n, true), e', out') ∧ (out'.val.take n.val).map oct = bytesOf e := by
  obtain ⟨n, done, e', out', h, hn, hlen, hw, hd, hdone⟩ := emit_spec e out
  have he' : bytesOf e' = [] := by
    by_cases hlt : n.val < out.val.length
    · exact hd.mp (hdone hlt)
    · have hl := congrArg List.length hw
      simp only [List.length_append, List.length_map, List.length_take] at hl
      apply List.eq_nil_of_length_eq_zero
      omega
  have : done = true := hd.mpr he'
  subst this
  refine ⟨n, e', out', h, ?_⟩
  rw [he', List.append_nil] at hw
  exact hw

/-! ## QPACK's floor on the limits -/

/-- RFC 9204 Section 4.1.1: `Integer::new` is `with_limits` with the value
limit `u64::MAX` and the octet limit `MAX_BYTES` (11), and those limits meet
`QpackLimits` for every prefix size. -/
theorem new_qpack (N : PrefixSize) (p : U8) :
    prefix_int.Integer.new p = prefix_int.Integer.with_limits p core.num.U64.MAX prefix_int.MAX_BYTES ∧
    QpackLimits N (lim core.num.U64.MAX prefix_int.MAX_BYTES) := by
  refine ⟨rfl, ?_, ?_⟩
  · show 2 ^ 62 - 1 ≤ core.num.U64.MAX.val
    rw [u64_max_val]; decide
  · show (rfcEncode N 0 (2 ^ 62 - 1)).length ≤ prefix_int.MAX_BYTES.val
    rw [prefix_int.MAX_BYTES]
    obtain ⟨n, h1, h8⟩ := N
    have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (revert h1 h8; decide)

#print axioms decode_refines
#print axioms step_refines
#print axioms encode_refines
#print axioms emit_spec
#print axioms emit_whole
#print axioms new_qpack

end PrefixIntRefines
