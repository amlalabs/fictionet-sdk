import Asn1.Facts.Disjoint
import Asn1.Facts.IsDer
import X509.Facts.ProtoSpec

section

/-!
# Contents octets: DER by `rfc/asn1`, and one value per encoding

The contents octets this spec writes for INTEGER, OBJECT IDENTIFIER, BIT
STRING, BOOLEAN, UTCTime and GeneralizedTime meet `rfc/asn1`'s DER contents
rules for their types (`intContent_ok`, `Asn1Spec.oidNode_content`,
`bitContent_ok`, the time rules are part of `UtcOk` and `DateTime.Valid`),
so the trees built from them are DER (`intDer_isDer` and the rest). The
contents are injective on the values the spec allows.
-/

namespace X509Spec
namespace Properties

open Asn1Spec (IntegerContentOk BitStringContent LengthEncodable UntypedSetOrder)

theorem map_toNat_ofNat (l : List Nat) (h : ∀ d ∈ l, d < 256) :
    (l.map UInt8.ofNat).map UInt8.toNat = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons]
    rw [Asn1Spec.uint8_ofNat_toNat_of_lt a (h a (by simp)), ih (fun d hd => h d (by simp [hd]))]

theorem map_ofNat_inj {l l' : List Nat} (h : ∀ d ∈ l, d < 256) (h' : ∀ d ∈ l', d < 256)
    (e : l.map UInt8.ofNat = l'.map UInt8.ofNat) : l = l' := by
  have := congrArg (List.map UInt8.toNat) e
  rwa [map_toNat_ofNat _ h, map_toNat_ofNat _ h'] at this

/-! ## INTEGER (X.690 8.3) -/

/-- Two's complement big-endian value of a list of octets. -/
def sdec (l : List Nat) : Int :=
  match l with
  | [] => 0
  | b :: r => r.foldl (fun (a : Int) (d : Nat) => a * 256 + (d : Int)) (if b < 128 then (b : Int) else (b : Int) - 256)

theorem sdec_snoc (l : List Nat) (b : Nat) (hl : l ≠ []) : sdec (l ++ [b]) = sdec l * 256 + b := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a r => simp [sdec, List.foldl_append]

theorem intBytes_ne_nil (v : Int) : intBytes v ≠ [] := by
  rw [intBytes]; split <;> simp

theorem intBytes_lt : ∀ (v : Int), ∀ d ∈ intBytes v, d < 256 := by
  intro v
  induction v using intBytes.induct with
  | case1 v h =>
    rw [intBytes]; simp only [h, and_self, ↓reduceDIte]; simp; omega
  | case2 v h ih =>
    rw [intBytes]; simp only [h]
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact ih d hd
    · simp at hd; omega

theorem sdec_single (b : Nat) : sdec [b] = if b < 128 then (b : Int) else (b : Int) - 256 := rfl

theorem sdec_intBytes : ∀ v, sdec (intBytes v) = v := by
  intro v
  have h1 : ∀ v : Int, ((v % 256).toNat : Int) = v % 256 := fun v => Int.toNat_of_nonneg (by omega)
  induction v using intBytes.induct with
  | case1 v h =>
    rw [intBytes]
    simp only [h, and_self, ↓reduceDIte]
    rw [sdec_single]
    have := h1 v
    split <;> omega
  | case2 v h ih =>
    rw [intBytes]
    simp only [h, ↓reduceDIte]
    rw [sdec_snoc _ _ (intBytes_ne_nil _), ih]
    have := h1 v
    omega

/-- X.690 8.3: one INTEGER per contents. -/
theorem intContent_injective {v w : Int} (h : intContent v = intContent w) : v = w := by
  have := map_ofNat_inj (intBytes_lt v) (intBytes_lt w) h
  rw [← sdec_intBytes v, ← sdec_intBytes w, this]

/-- The first two octets `intBytes` writes are never a redundant sign octet
(X.690 8.3.2). -/
theorem intBytes_minimal : ∀ (v : Int) (a b : Nat) (rest : List Nat), intBytes v = a :: b :: rest →
    ¬ (a = 0xFF ∧ b ≥ 0x80) ∧ ¬ (a = 0 ∧ b < 0x80) := by
  intro v
  have h1 : ∀ v : Int, ((v % 256).toNat : Int) = v % 256 := fun v => Int.toNat_of_nonneg (by omega)
  induction v using intBytes.induct with
  | case1 v h =>
    intro a b rest e
    rw [intBytes] at e
    simp only [h, and_self, ↓reduceDIte] at e
    simp at e
  | case2 v h ih =>
    intro a b rest e
    rw [intBytes] at e
    simp only [h, ↓reduceDIte] at e
    by_cases hw : -128 ≤ v / 256 ∧ v / 256 < 128
    · rw [intBytes] at e
      simp only [hw, and_self, ↓reduceDIte, List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨ha, hb, -⟩ := e
      have ea := h1 (v / 256)
      have eb := h1 v
      subst ha hb
      omega
    · obtain ⟨a', b', rest', e'⟩ : ∃ a' b' rest', intBytes (v / 256) = a' :: b' :: rest' := by
        rw [intBytes]
        simp only [hw, ↓reduceDIte]
        cases hn : intBytes (v / 256 / 256) with
        | nil => exact absurd hn (intBytes_ne_nil _)
        | cons x xs => exact ⟨x, (xs ++ [((v / 256) % 256).toNat]).headD 0,
            (xs ++ [((v / 256) % 256).toNat]).tail, by cases xs <;> simp⟩
      rw [e'] at e
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      exact ih a' b' rest' e'

/-- X.690 8.3.2: the contents `intContent` writes are minimal. -/
theorem intContent_ok (v : Int) : IntegerContentOk (intContent v) := by
  refine ⟨by simp [intContent, intBytes_ne_nil], ?_⟩
  intro a b rest e
  unfold intContent at e
  cases hv : intBytes v with
  | nil => exact absurd hv (intBytes_ne_nil v)
  | cons x xs =>
    cases xs with
    | nil => rw [hv] at e; simp at e
    | cons y ys =>
      rw [hv] at e
      simp only [List.map_cons, List.cons.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      have hx := intBytes_lt v x (by simp [hv])
      have hy := intBytes_lt v y (by simp [hv])
      rw [Asn1Spec.uint8_ofNat_toNat_of_lt x hx, Asn1Spec.uint8_ofNat_toNat_of_lt y hy]
      exact intBytes_minimal v x y ys hv

/-! ## BOOLEAN (X.690 11.1) -/

theorem boolContent_injective {a b : Bool} (h : boolContent a = boolContent b) : a = b := by
  cases a <;> cases b <;> simp_all [boolContent]

/-! ## OBJECT IDENTIFIER (X.690 8.19) -/

/-- X.690 8.19.4: one OBJECT IDENTIFIER per contents, for identifiers whose
first two arcs X.660 allows (`Asn1Spec.Oid.valid`). -/
theorem oidContent_injective {o o' : Oid} (ho : o.valid) (ho' : o'.valid)
    (h : o.content = o'.content) : o = o' := by
  have h1 := Asn1Spec.Oid.content_ok ho
  rw [h] at h1
  have := Asn1Spec.oidContent_unique h1 (Asn1Spec.Oid.content_ok ho')
  cases o; cases o'
  simp only at this
  rw [this]

/-! ## BIT STRING (X.690 8.6, 11.2) -/

/-- The value of octets read big-endian. -/
def val256 (l : List Nat) : Nat := l.foldl (fun a d => a * 256 + d) 0

theorem fixedBE_length (k v : Nat) : (fixedBE k v).length = k := by simp [fixedBE]

theorem foldl256_acc (l : List Nat) (acc : Nat) :
    l.foldl (fun a d => a * 256 + d) acc = acc * 256 ^ l.length + l.foldl (fun a d => a * 256 + d) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons d l ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (0 * 256 + d), Nat.pow_succ]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.mul_comm 256]

theorem fixedBE_succ (k v : Nat) : fixedBE (k + 1) v = (v / 256 ^ k % 256) :: fixedBE k v := by
  simp [fixedBE, List.range_succ]

theorem val256_fixedBE : ∀ k v, val256 (fixedBE k v) = v % 256 ^ k := by
  intro k
  induction k with
  | zero => intro v; simp [fixedBE, val256, Nat.mod_one]
  | succ k ih =>
    intro v
    rw [fixedBE_succ]
    simp only [val256, List.foldl_cons]
    rw [foldl256_acc, fixedBE_length]
    have := ih v
    simp only [val256] at this
    rw [this, Nat.zero_mul, Nat.zero_add, Nat.pow_succ]
    rw [Nat.mod_mul, Nat.mul_comm (256 ^ k)]
    omega

theorem fixedBE_lt (k v : Nat) : ∀ d ∈ fixedBE k v, d < 256 := by
  intro d hd
  simp only [fixedBE, List.mem_map] at hd
  obtain ⟨_, _, rfl⟩ := hd
  omega

theorem bitsValue_foldl (l : List Bool) (acc : Nat) :
    l.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) acc = acc * 2 ^ l.length + bitsValue l := by
  induction l generalizing acc with
  | nil => simp [bitsValue]
  | cons c l ih =>
    simp only [List.foldl_cons, List.length_cons, bitsValue]
    rw [ih, ih (2 * 0 + _), Nat.pow_succ]
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.mul_comm 2]
    omega

theorem bitsValue_cons (b : Bool) (l : List Bool) :
    bitsValue (b :: l) = (if b then 1 else 0) * 2 ^ l.length + bitsValue l := by
  simp only [bitsValue, List.foldl_cons]
  rw [bitsValue_foldl]
  simp [bitsValue]

theorem bitsValue_append (a b : List Bool) :
    bitsValue (a ++ b) = bitsValue a * 2 ^ b.length + bitsValue b := by
  unfold bitsValue
  rw [List.foldl_append, bitsValue_foldl]
  rfl

theorem bitsValue_lt (l : List Bool) : bitsValue l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsValue]
  | cons b l ih =>
    rw [bitsValue_cons, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

theorem bitsValue_injective : ∀ (l l' : List Bool), l.length = l'.length →
    bitsValue l = bitsValue l' → l = l'
  | [], [], _, _ => rfl
  | b :: l, b' :: l', hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [bitsValue_cons, bitsValue_cons, hl] at h
    have h1 := bitsValue_lt l
    have h2 := bitsValue_lt l'
    rw [hl] at h1
    have hb : b = b' := by
      cases b <;> cases b' <;> simp at h <;> first | rfl | omega
    subst hb
    have : bitsValue l = bitsValue l' := by cases b <;> simp at h <;> omega
    rw [bitsValue_injective l l' hl this]

/-- X.690 8.6.2, 11.2: one bit string per contents (the initial octet gives
the unused bits, the rest the bits). -/
theorem bitContent_injective {bs bs' : List Bool} (h : bitContent bs = bitContent bs') : bs = bs' := by
  unfold bitContent at h
  have hlt : ∀ (bs : List Bool), ∀ d ∈ ((8 - bs.length % 8) % 8 :: fixedBE ((bs.length + 7) / 8)
      (bitsValue (bs ++ List.replicate ((8 - bs.length % 8) % 8) false))), d < 256 := by
    intro bs d hd
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hd
    · omega
    · exact fixedBE_lt _ _ d hd
  have e := map_ofNat_inj (hlt bs) (hlt bs') h
  simp only [List.cons.injEq] at e
  obtain ⟨hu, hv⟩ := e
  have hk := congrArg List.length hv
  rw [fixedBE_length, fixedBE_length] at hk
  have hlen : bs.length = bs'.length := by omega
  have hval := congrArg val256 hv
  rw [val256_fixedBE, val256_fixedBE] at hval
  have hpl : ∀ (bs : List Bool), (bs ++ List.replicate ((8 - bs.length % 8) % 8) false).length =
      8 * ((bs.length + 7) / 8) := by
    intro bs; simp; omega
  have hsmall : ∀ (bs : List Bool), bitsValue (bs ++ List.replicate ((8 - bs.length % 8) % 8) false) <
      256 ^ ((bs.length + 7) / 8) := by
    intro bs
    have := bitsValue_lt (bs ++ List.replicate ((8 - bs.length % 8) % 8) false)
    rw [hpl, Nat.pow_mul] at this
    simpa using this
  rw [Nat.mod_eq_of_lt (hsmall bs), Nat.mod_eq_of_lt (hsmall bs')] at hval
  have := bitsValue_injective _ _ (by rw [hpl, hpl, hk]) hval
  have := congrArg (List.take bs.length) this
  rwa [List.take_left, hlen, List.take_left] at this

/-- The bits of an octet, most significant first, are the octet's value. -/
theorem octetBits_bitsValue (a : List Bool) (h : a.length = 8) :
    Asn1Spec.octetBits (UInt8.ofNat (bitsValue a)) = a := by
  match a, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ =>
    revert a0 a1 a2 a3 a4 a5 a6 a7
    decide

/-- The low `k` octets of `X * 256 ^ k + Y` are those of `Y`. -/
theorem fixedBE_add (k X Y : Nat) : fixedBE k (X * 256 ^ k + Y) = fixedBE k Y := by
  unfold fixedBE
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_reverse, List.mem_range] at hi
  obtain ⟨j, rfl⟩ : ∃ j, k = i + (j + 1) := ⟨k - i - 1, by omega⟩
  rw [Nat.pow_add, Nat.pow_succ]
  have e : X * (256 ^ i * (256 ^ j * 256)) + Y = Y + (X * 256 ^ j * 256) * 256 ^ i := by
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm]
  rw [e, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 256)), Nat.add_mul_mod_self_right]

/-- Octets written big-endian and read as bits give the bits back. -/
theorem fixedBE_bits : ∀ (k : Nat) (p : List Bool), p.length = 8 * k →
    ((fixedBE k (bitsValue p)).map UInt8.ofNat).flatMap Asn1Spec.octetBits = p
  | 0, p, h => by
    have : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [fixedBE]
  | k + 1, p, h => by
    have hlen : 8 ≤ p.length := by omega
    obtain ⟨a, q, rfl, ha⟩ : ∃ a q, p = a ++ q ∧ a.length = 8 :=
      ⟨p.take 8, p.drop 8, (List.take_append_drop 8 p).symm, by simp; omega⟩
    have hq : q.length = 8 * k := by simp at h; omega
    rw [fixedBE_succ, bitsValue_append, hq]
    have hqv := bitsValue_lt q
    have hav := bitsValue_lt a
    rw [hq] at hqv
    rw [ha] at hav
    have p8 : (2 : Nat) ^ (8 * k) = 256 ^ k := by rw [Nat.pow_mul]
    rw [p8] at hqv ⊢
    have hd : (bitsValue a * 256 ^ k + bitsValue q) / 256 ^ k % 256 = bitsValue a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 256)),
        Nat.div_eq_of_lt hqv, Nat.zero_add, Nat.mod_eq_of_lt (by simpa using hav)]
    rw [hd, fixedBE_add]
    simp only [List.map_cons, List.flatMap_cons]
    rw [octetBits_bitsValue a ha, fixedBE_bits k q hq]

theorem fixedBE_getLast (k v : Nat) : (fixedBE (k + 1) v).getLast? = some (v % 256) := by
  induction k with
  | zero => simp [fixedBE]
  | succ k ih =>
    rw [fixedBE_succ]
    have hne : fixedBE (k + 1) v ≠ [] := by
      intro e; have := congrArg List.length e; simp [fixedBE_length] at this
    rw [List.getLast?_cons, ih]
    rfl

theorem bitsValue_replicate_false (n : Nat) : bitsValue (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, bitsValue_cons]; simpa using ih

/-- X.690 8.6.2, 11.2.1: the contents `bitContent` writes are the DER contents
of the bits (unused bits counted in the initial octet and set to zero). -/
theorem bitContent_ok (bs : List Bool) : BitStringContent false (bitContent bs) bs := by
  have hdef : bitContent bs = ((8 - bs.length % 8) % 8 :: fixedBE ((bs.length + 7) / 8)
      (bitsValue (bs ++ List.replicate ((8 - bs.length % 8) % 8) false))).map UInt8.ofNat := rfl
  rw [hdef]
  generalize hu : (8 - bs.length % 8) % 8 = u
  generalize hk : (bs.length + 7) / 8 = k
  generalize hp : bs ++ List.replicate u false = p
  have hpl : p.length = 8 * k := by rw [← hp]; simp; omega
  have hu8 : u < 8 := by omega
  have hut : (UInt8.ofNat u).toNat = u := Asn1Spec.uint8_ofNat_toNat_of_lt u (by omega)
  simp only [List.map_cons]
  refine ⟨UInt8.ofNat u, (fixedBE k (bitsValue p)).map UInt8.ofNat, rfl, by omega, ?_, ?_, ?_, ?_⟩
  · intro e
    have : k = 0 := by simpa [fixedBE_length] using congrArg List.length e
    rw [hut]
    omega
  · intro last hl
    rw [hut]
    cases k with
    | zero => simp [fixedBE] at hl
    | succ k' =>
      rw [List.getLast?_map, fixedBE_getLast] at hl
      simp only [Option.map_some, Option.some.injEq] at hl
      subst hl
      have hval : bitsValue p = bitsValue bs * 2 ^ u := by
        rw [← hp, bitsValue_append, bitsValue_replicate_false]
        simp
      have hdvd : 2 ^ u ∣ 256 := by
        refine ⟨2 ^ (8 - u), ?_⟩
        rw [← Nat.pow_add]
        have : u + (8 - u) = 8 := by omega
        rw [this]
      rw [Asn1Spec.uint8_ofNat_toNat_of_lt _ (Nat.mod_lt _ (by decide)), hval,
        Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod_left]
  · rw [fixedBE_bits k p hpl, List.length_map, fixedBE_length, hut]
    have : 8 * k - u = bs.length := by omega
    rw [this, ← hp, List.take_left]
  · intro h; cases h

/-! ## UTCTime and GeneralizedTime (X.690 11.7, 11.8; RFC 5280 4.1.2.5) -/

/-- RFC 5280 4.1.2.5.1: one UTCTime per contents within 1950..2049. -/
theorem utcContent_injective {d e : DateTime} (hd : UtcOk d) (he : UtcOk e)
    (h : utcContent d = utcContent e) : d = e := by
  obtain ⟨hy1, hy2, hf, hc⟩ := hd
  obtain ⟨hy1', hy2', hf', hc'⟩ := he
  rw [h] at hc
  have := Asn1Spec.utcTimeContent_unique hc hc'
  obtain ⟨y, mo, da, ho, mi, se, fr⟩ := d
  obtain ⟨y', mo', da', ho', mi', se', fr'⟩ := e
  simp only [Asn1Spec.UtcTime.mk.injEq] at this
  simp only at hy1 hy2 hy1' hy2' hf hf'
  obtain ⟨hy, rfl, rfl, rfl, rfl, rfl⟩ := this
  subst hf hf'
  have : y = y' := by omega
  subst this
  rfl

/-- RFC 5280 4.1.2.5.2: one GeneralizedTime per contents. -/
theorem genContent_injective {d e : DateTime} (hd : d.Valid) (he : e.Valid)
    (h : genContent d = genContent e) : d = e := by
  unfold DateTime.Valid at hd he
  rw [h] at hd
  have := Asn1Spec.genTimeContent_unique hd he
  obtain ⟨y, mo, da, ho, mi, se, fr⟩ := d
  obtain ⟨y', mo', da', ho', mi', se', fr'⟩ := e
  simp only [DateTime.genTime, Asn1Spec.GenTime.mk.injEq] at this
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := this
  rfl

/-- RFC 5280 4.1: one Time per encoding (the tag picks UTCTime or
GeneralizedTime). -/
theorem Time.der_injective {t u : Time} (ht : t.Syntax) (hu : u.Syntax) (h : t.der = u.der) : t = u := by
  cases t <;> cases u <;>
    simp only [Time.der, Tag.univ, Asn1Spec.Tag.univ, Asn1Spec.Node.prim.injEq, Asn1Spec.Tag.mk.injEq] at h <;>
    simp only [Time.Syntax] at ht hu
  · rw [utcContent_injective ht hu h.2]
  · omega
  · omega
  · rw [genContent_injective ht hu h.2]

/-! ## DER trees by `rfc/asn1` -/

theorem lengthEncodable_lt {n : Nat} (h : n < 256) : LengthEncodable n :=
  Asn1Spec.lengthEncodable_small n h

theorem intDer_isDer (v : Int) (h : LengthEncodable (intContent v).length) :
    (intDer v).IsDer held :=
  Asn1Spec.Node.IsDer.prim h (Asn1Spec.univ_ne_univ0 (by decide))
    (Asn1Spec.universalNode_integer (intContent_ok v))

theorem boolDer_isDer (b : Bool) : (boolDer b).IsDer held := by
  have hb : boolContent b = [if b then 0xFF else 0x00] := by cases b <;> rfl
  unfold boolDer
  rw [hb]
  exact Asn1Spec.Node.IsDer.prim (lengthEncodable_lt (by simp)) (Asn1Spec.univ_ne_univ0 (by decide))
    (Asn1Spec.universalNode_boolean b)

theorem oidDer_isDer {o : Oid} (ho : o.valid)
    (h : LengthEncodable o.content.length) : (oidDer o).IsDer held :=
  Asn1Spec.Node.IsDer.prim h (Asn1Spec.univ_ne_univ0 (by decide))
    (Asn1Spec.universalNode_oid (Asn1Spec.oidNode_content ho))

theorem bitsDer_isDer (bs : List Bool) (h : LengthEncodable (bitContent bs).length) :
    (bitsDer bs).IsDer held :=
  Asn1Spec.Node.IsDer.prim h (Asn1Spec.univ_ne_univ0 (by decide))
    (Asn1Spec.universalNode_bitString (bitContent_ok bs))

theorem octetsDer_isDer (b : Bytes) (h : LengthEncodable b.length) : (octetsDer b).IsDer held :=
  Asn1Spec.Node.IsDer.prim h (Asn1Spec.univ_ne_univ0 (by decide)) (Asn1Spec.universalNode_octetString b)

theorem nullDer_isDer : (Node.prim (Tag.univ 5) []).IsDer held :=
  Asn1Spec.Node.IsDer.prim (lengthEncodable_lt (by decide)) (Asn1Spec.univ_ne_univ0 (by decide))
    Asn1Spec.universalNode_null

theorem utcDer_isDer {d : DateTime} (hd : UtcOk d) : (Time.utc d).der.IsDer held :=
  Asn1Spec.Node.IsDer.prim (lengthEncodable_lt (by simp [utcContent, Asn1Spec.digits2]))
    (Asn1Spec.univ_ne_univ0 (by decide)) (Asn1Spec.universalNode_utcTime hd.2.2.2)

theorem genDer_isDer {d : DateTime} (hd : d.Valid)
    (h : LengthEncodable (genContent d).length) : (Time.gen d).der.IsDer held :=
  Asn1Spec.Node.IsDer.prim h (Asn1Spec.univ_ne_univ0 (by decide)) (Asn1Spec.universalNode_genTime hd)

theorem strDer_isDer {s : Str} {chars : List Nat} (hs : Asn1Spec.StringContent s.kind s.content chars)
    (h : LengthEncodable s.content.length) : s.der.IsDer held :=
  Asn1Spec.Node.IsDer.prim h (by cases s with | mk k c => cases k <;> simp [Asn1Spec.Tag.univ, Asn1Spec.StringKind.tagNumber])
    (Asn1Spec.universalNode_string hs)

theorem seqDer_isDer {cs : List Node} (h : LengthEncodable (Node.encodeAll cs).length)
    (hcs : ∀ x ∈ cs, x.IsDer held) : (seqDer cs).IsDer held :=
  Asn1Spec.Node.IsDer.cons h (Asn1Spec.univ_ne_univ0 (by decide)) (Asn1Spec.universalNode_sequence cs) hcs

theorem setDer_isDer {cs : List Node} (h : LengthEncodable (Node.encodeAll cs).length)
    (ho : UntypedSetOrder .der cs) (hcs : ∀ x ∈ cs, x.IsDer held) : (setDer cs).IsDer held :=
  Asn1Spec.Node.IsDer.cons h (Asn1Spec.univ_ne_univ0 (by decide)) (Asn1Spec.universalNode_set ho) hcs

theorem ctxCons_isDer {n : Nat} {cs : List Node} (h : LengthEncodable (Node.encodeAll cs).length)
    (hcs : ∀ x ∈ cs, x.IsDer held) : (Node.cons (Tag.ctx n) cs).IsDer held :=
  Asn1Spec.Node.IsDer.cons h (Asn1Spec.ctx_ne_univ0 n) (Asn1Spec.universalNode_ctxCons n cs) hcs

theorem ctxPrim_isDer {n : Nat} {c : Bytes} (h : LengthEncodable c.length) :
    (Node.prim (Tag.ctx n) c).IsDer held :=
  Asn1Spec.Node.IsDer.prim h (Asn1Spec.ctx_ne_univ0 n) (Asn1Spec.universalNode_ctxPrim n c)

/-! ## Times and strings -/

theorem digits_lt (l : List Nat) (h : ∀ d ∈ l, d < 256) : (l.map UInt8.ofNat).map UInt8.toNat = l :=
  map_toNat_ofNat l h

/-- A time with seconds below 60 and no fraction is one GeneralizedTime can
carry (`Asn1Spec.GenTimeContent`). -/
theorem dateTime_valid_of {d : DateTime} (hy : d.year < 10000)
    (hd : Asn1Spec.ValidDate d.year d.month d.day) (hh : d.hour < 24) (hm : d.minute < 60)
    (hs : d.second < 60) (hf : d.frac = []) : d.Valid := by
  unfold DateTime.Valid Asn1Spec.GenTimeContent
  refine ⟨?_, hy, hd, hh, hm, Or.inl hs, by simp [DateTime.genTime, hf], by simp [DateTime.genTime, hf]⟩
  simp only [genContent, DateTime.genTime, hf, ite_true]
  apply map_toNat_ofNat
  intro x hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Asn1Spec.digits2,
    Asn1Spec.digits4] at hx
  omega

/-- A time in 1950..2049 with seconds below 60 and no fraction is a UTCTime
of RFC 5280 4.1.2.5.1. -/
theorem utcOk_of {d : DateTime} (hy1 : 1950 ≤ d.year) (hy2 : d.year ≤ 2049)
    (hd : Asn1Spec.ValidDate d.year d.month d.day) (hh : d.hour < 24) (hm : d.minute < 60)
    (hs : d.second < 60) (hf : d.frac = []) : UtcOk d := by
  refine ⟨hy1, hy2, hf, ?_, Nat.mod_lt _ (by decide), ?_, hh, hm, hs⟩
  · simp only [utcContent]
    apply map_toNat_ofNat
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Asn1Spec.digits2] at hx
    omega
  · have : Asn1Spec.UtcTime.fullYear ⟨d.year % 100, d.month, d.day, d.hour, d.minute, d.second⟩ =
        d.year := by
      simp only [Asn1Spec.UtcTime.fullYear]
      split <;> omega
    rw [this]
    exact hd

/-- X.690 Table 3: a string of at most one character holds no escape
sequence. -/
theorem noEscapeSequence_short {l : List Nat} (h : l.length ≤ 1) : Asn1Spec.NoEscapeSequence l := by
  rintro ⟨pre, mid, fin, post, e, -⟩
  have h1 := congrArg List.length e
  have h2 : (l.filter (· ≠ 0)).length ≤ l.length := List.length_filter_le _ _
  simp only [List.length_append, List.length_cons, List.length_nil] at h1
  omega

/-- A one-octet IA5String below 0x80 is DER. -/
theorem ia5Der_isDer {b : UInt8} (h : b.toNat < 128) : (Str.der ⟨.ia5, [b]⟩).IsDer held :=
  strDer_isDer (chars := [b.toNat]) ⟨rfl, by simpa [Charsets.IsIa5] using h,
    noEscapeSequence_short (by simp)⟩ (lengthEncodable_lt (by simp))

/-- A set of one element is in SET OF order. -/
theorem setOrder_single (x : Node) : UntypedSetOrder .der [x] :=
  Or.inl fun _ => List.pairwise_singleton _ _

/-- A constructed node whose tag is SEQUENCE or context-specific is DER when
its lengths fit and its children are DER. -/
theorem cons_isDer {t : Tag} {cs : List Node} (h : LengthEncodable (Node.encodeAll cs).length)
    (ht : t = Asn1Spec.Tag.univ 16 ∨ t.cls = .contextSpecific) (hcs : ∀ x ∈ cs, x.IsDer held) :
    (Node.cons t cs).IsDer held := by
  rcases ht with rfl | ht
  · exact seqDer_isDer h hcs
  · obtain ⟨c, n⟩ := t
    simp only at ht
    subst ht
    exact ctxCons_isDer h hcs

end Properties
end X509Spec

end
