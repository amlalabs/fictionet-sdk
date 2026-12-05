import Library
import FictionetProtoKeys
import Asn1Proofs.Effect.Base

open Aeneas Aeneas.Std Result fictionet_proto_keys

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KeysProofs.Effect

/-! ## Scalars, arrays, and common byte constants -/

theorem usize_max_ge' : 4294967295 ≤ Usize.max := by
  have h := Usize.max_succ_eq_pow
  rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] at h <;> omega

theorem csub1 (a b : Usize) (h : a.val = b.val + 1) : Usize.checked_sub a 1#usize = some b := by
  have hs := Usize.checked_sub_bv_spec a 1#usize
  split at hs
  · rename_i z hz
    rw [hz]
    congr 1
    apply UScalar.eq_of_val_eq
    have := hs.2.1
    simp at this
    omega
  · simp at hs; omega

theorem csub0 : Usize.checked_sub 0#usize 1#usize = none := by
  have hs := Usize.checked_sub_bv_spec 0#usize 1#usize
  split at hs
  · simp at hs
  · rfl

theorem cadd1 (a b : Usize) (h : b.val = a.val + 1) : Usize.checked_add a 1#usize = some b := by
  have hs := Usize.checked_add_bv_spec a 1#usize
  split at hs
  · rename_i z hz
    rw [hz]
    congr 1
    apply UScalar.eq_of_val_eq
    have := hs.2.1
    simp at this
    omega
  · simp at hs
    have := b.hBounds
    scalar_tac

theorem add2 (w : Usize) (hw : w.val ≤ 10000) :
    ∃ z : Usize, Usize.checked_add w 2#usize = some z ∧ z.val = w.val + 2 := by
  have h := Usize.checked_add_bv_spec w 2#usize
  have := usize_max_ge'
  split at h
  · rename_i z hz
    exact ⟨z, hz, by simpa using h.2.1⟩
  · simp at h; omega

theorem set_opt_some {α : Type} : ∀ (l : List α) (i : Nat) (x : α), l.set_opt i (some x) = l.set i x
  | [], _, _ => rfl
  | _ :: _, i, x => by cases i <;> simp [List.set_opt, set_opt_some]

theorem array_back {α : Type} {n : Usize} (a : Std.Array α n) (i : Usize) (x : α) :
    Std.Array.from_slice a (Slice.set_opt (Std.Array.to_slice a) i (some x)) = a.set i x := by
  rw [Std.Array.eq_iff]
  rw [Std.Array.from_slice_val _ _ (by simp [Slice.set_opt, Std.Array.to_slice])]
  simp [Slice.set_opt, Std.Array.to_slice, set_opt_some]

theorem frames_back (a : Std.Array keys.Frame 33#usize) (i : Usize) (x : keys.Frame) :
    Std.Array.from_slice a (Slice.set_opt (Std.Array.to_slice a) i (some x)) = a.set i x :=
  array_back a i x

theorem frames_get (a : Std.Array keys.Frame 33#usize) (i : Usize) (h : i.val < 33) :
    (Std.Array.to_slice a)[i]? = some (a.val[i.val]'(by rw [a.property]; simpa using h)) := by
  simp [Std.Array.to_slice, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem]

@[simp] theorem to_slice_val' (a : Std.Array keys.Frame 33#usize) :
    (Std.Array.to_slice a).val = a.val := by simp [Std.Array.to_slice]

theorem frames_len (a : Std.Array keys.Frame 33#usize) : a.val.length = 33 := by
  rw [a.property]; rfl

theorem frames_get_none (a : Std.Array keys.Frame 33#usize) (i : Usize) (h : 33 ≤ i.val) :
    (Std.Array.to_slice a)[i]? = none := by
  simp [Std.Array.to_slice, Slice.getElem?_Usize_eq]
  have := a.property
  simp at this
  omega

theorem usize_bne (x y : Usize) : (x != y) = !(decide (x.val = y.val)) := by
  by_cases h : x = y
  · subst h; simp
  · have hv : x.val ≠ y.val := fun e => h (UScalar.eq_of_val_eq e)
    simp [h, hv]

theorem land_128 (n : Nat) (hn : n < 256) : n &&& 128 = 0 ↔ n < 128 := by
  have h0 : (n &&& 128) = if n.testBit 7 then 128 else 0 := by
    have h128 : (128 : Nat) = 2 ^ 7 := rfl
    rw [h128]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    split
    · rename_i hb
      rw [Nat.testBit_two_pow]
      by_cases hi : 7 = i
      · subst hi; simp [hb]
      · simp [hi]
    · rename_i hb
      by_cases hi : 7 = i
      · subst hi; simp [hb]
      · simp [hi]
  have hbit : n.testBit 7 = decide (128 ≤ n) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have h128 : 2 ^ 7 = 128 := rfl
    rw [h128]
    by_cases h : 128 ≤ n
    · have : n / 128 = 1 := by omega
      simp [this, h]
    · have : n / 128 = 0 := by omega
      simp [this, h]
  rw [h0, hbit]
  by_cases h : 128 ≤ n <;> (simp [h]; try omega)

theorem first_bit (x : U8) : (x &&& 128#u8 != 0#u8) = decide (128 ≤ x.val) := by
  have hx : (x &&& 128#u8).val = x.val &&& 128 := by simp
  have hlt : x.val < 256 := x.bv.isLt
  have h0 := land_128 x.val hlt
  by_cases h : 128 ≤ x.val
  · have hne : x &&& 128#u8 ≠ 0#u8 := by
      intro he; have := congrArg UScalar.val he; rw [hx] at this; simp at this; omega
    simp [hne, h]
  · have he : x &&& 128#u8 = 0#u8 := UScalar.eq_of_val_eq (by rw [hx]; simp; exact h0.mpr (by omega))
    simp [he, h]

abbrev octet (b : UInt8) : U8 := ⟨b.toBitVec⟩

theorem octet_val (b : UInt8) : (octet b).val = b.toNat := rfl

/-! ## Kinds and ASN.1 tags -/

deriving instance DecidableEq for keys.Kind

theorem kind_eq_effect (a b : keys.Kind) :
    keys.Kind.Insts.CoreCmpPartialEqKind.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [keys.Kind.Insts.CoreCmpPartialEqKind.eq, keys.Kind.read_discriminant]

theorem class_eq_effect (a b : fictionet_proto_asn1.asn1.Class) :
    fictionet_proto_asn1.asn1.Class.Insts.CoreCmpPartialEqClass.eq a b = ok (decide (a = b)) :=
  Asn1Proofs.Effect.class_eq_effect a b

theorem tag_eq_effect (a b : fictionet_proto_asn1.asn1.Tag) :
    fictionet_proto_asn1.asn1.Tag.Insts.CoreCmpPartialEqTag.eq a b = ok (decide (a = b)) :=
  Asn1Proofs.Effect.tag_eq_effect a b

/-- A universal tag. -/
abbrev univ (n : U32) (constructed : Bool := false) : fictionet_proto_asn1.asn1.Tag :=
  fictionet_proto_asn1.asn1.Tag.mk .Universal constructed n

/-- A context-specific tag. -/
abbrev ctx (n : U32) (constructed : Bool) : fictionet_proto_asn1.asn1.Tag :=
  fictionet_proto_asn1.asn1.Tag.mk .ContextSpecific constructed n

theorem tag_octets_effect : fictionet_proto_asn1.asn1.Tag.OCTET_STRING = ok (univ 4#u32) := by
  unfold fictionet_proto_asn1.asn1.Tag.OCTET_STRING; rfl

theorem tag_sequence_effect : fictionet_proto_asn1.asn1.Tag.SEQUENCE = ok (univ 16#u32 true) := by
  unfold fictionet_proto_asn1.asn1.Tag.SEQUENCE
  simp [fictionet_proto_asn1.asn1.Tag.universal, fictionet_proto_asn1.asn1.Tag.as_constructed]

theorem tag_set_effect : fictionet_proto_asn1.asn1.Tag.SET = ok (univ 17#u32 true) := by
  unfold fictionet_proto_asn1.asn1.Tag.SET
  simp [fictionet_proto_asn1.asn1.Tag.universal, fictionet_proto_asn1.asn1.Tag.as_constructed]

theorem tag_integer_effect : fictionet_proto_asn1.asn1.Tag.INTEGER = ok (univ 2#u32) := by
  unfold fictionet_proto_asn1.asn1.Tag.INTEGER; rfl

theorem tag_oid_effect : fictionet_proto_asn1.asn1.Tag.OID = ok (univ 6#u32) := by
  unfold fictionet_proto_asn1.asn1.Tag.OID; rfl

theorem tag_null_effect : fictionet_proto_asn1.asn1.Tag.NULL = ok (univ 5#u32) := by
  unfold fictionet_proto_asn1.asn1.Tag.NULL; rfl

theorem tag_bits_effect : fictionet_proto_asn1.asn1.Tag.BIT_STRING = ok (univ 3#u32) := by
  unfold fictionet_proto_asn1.asn1.Tag.BIT_STRING; rfl

theorem tag_context_effect (n : U32) : fictionet_proto_asn1.asn1.Tag.context n = ok (ctx n false) := by
  simp [fictionet_proto_asn1.asn1.Tag.context, fictionet_proto_asn1.asn1.Tag.universal]

theorem tag_constructed_effect (t : fictionet_proto_asn1.asn1.Tag) :
    fictionet_proto_asn1.asn1.Tag.as_constructed t = ok { t with constructed := true } := by
  simp [fictionet_proto_asn1.asn1.Tag.as_constructed]

/-- The tag each kind of value has, as `Kind::tag` gives it. -/
def kindTag : keys.Kind → Option fictionet_proto_asn1.asn1.Tag
  | .PrivateKeyInfo | .EcPrivateKey | .RsaPrivateKey | .OtherPrimeInfo
  | .AlgorithmIdentifier | .Attribute | .OtherPrimeInfos => some (univ 16#u32 true)
  | .Attributes | .Parameters => some (ctx 0#u32 true)
  | .PublicKey => some (ctx 1#u32 true)
  | .AttributeValues => some (univ 17#u32 true)
  | .Version | .Integer => some (univ 2#u32)
  | .Ed25519PrivateKey | .X25519PrivateKey | .X448PrivateKey | .Ed448PrivateKey | .Octets =>
    some (univ 4#u32)
  | .Oid => some (univ 6#u32)
  | .Null => some (univ 5#u32)
  | .Bits => some (univ 3#u32)
  | .ImplicitBits => some (ctx 1#u32 false)
  | .Raw => none

theorem kind_tag_effect (k : keys.Kind) : keys.Kind.tag k = ok (kindTag k) := by
  cases k <;> simp [keys.Kind.tag, kindTag, tag_octets_effect, tag_sequence_effect, tag_set_effect,
    tag_integer_effect, tag_oid_effect, tag_null_effect, tag_bits_effect, tag_context_effect,
    tag_constructed_effect]

/-! ## Algorithm codes, curve lengths, and OID byte slices -/

theorem alg_RSA_effect : keys.alg.RSA = 1#u8 := by unfold keys.alg.RSA; rfl
theorem alg_EC_effect : keys.alg.EC = 2#u8 := by unfold keys.alg.EC; rfl
theorem alg_ED25519_effect : keys.alg.ED25519 = 3#u8 := by unfold keys.alg.ED25519; rfl
theorem alg_X25519_effect : keys.alg.X25519 = 4#u8 := by unfold keys.alg.X25519; rfl
theorem alg_X448_effect : keys.alg.X448 = 5#u8 := by unfold keys.alg.X448; rfl
theorem alg_ED448_effect : keys.alg.ED448 = 6#u8 := by unfold keys.alg.ED448; rfl

macro "match_lit" : tactic => `(tactic| (split <;> first
  | rfl
  | (rename_i h; exact absurd h (by decide))
  | (rename_i h _; exact absurd h (by decide))
  | (rename_i h _ _; exact absurd h (by decide))
  | (rename_i h _ _ _; exact absurd h (by decide))
  | simp))

theorem curve_key_length_effect (a : U8) :
    keys.curve_key_length a =
      ok (if a = 3#u8 then 32#usize else if a = 4#u8 then 32#usize
        else if a = 5#u8 then 56#usize else if a = 6#u8 then 57#usize else 0#usize) := by
  by_cases h3 : a = 3#u8
  · subst h3; unfold keys.curve_key_length; match_lit
  by_cases h4 : a = 4#u8
  · subst h4; unfold keys.curve_key_length; match_lit
  by_cases h5 : a = 5#u8
  · subst h5; unfold keys.curve_key_length; match_lit
  by_cases h6 : a = 6#u8
  · subst h6; unfold keys.curve_key_length; match_lit
  unfold keys.curve_key_length
  split
  · exact absurd rfl h3
  · exact absurd rfl h4
  · exact absurd rfl h5
  · exact absurd rfl h6
  · simp [h3, h4, h5, h6]

theorem kind_curve_key_length_effect (k : keys.Kind) :
    keys.Kind.curve_key_length k = ok (match k with
      | .Ed25519PrivateKey => 32#usize | .X25519PrivateKey => 32#usize
      | .X448PrivateKey => 56#usize | .Ed448PrivateKey => 57#usize | _ => 0#usize) := by
  cases k <;> simp [keys.Kind.curve_key_length, curve_key_length_effect,
    alg_ED25519_effect, alg_X25519_effect, alg_X448_effect, alg_ED448_effect]

theorem algorithm_components_effect (a : U8) :
    keys.algorithm_components a = ok (if a.val = 1 ∨ a.val = 2 then 2#usize else 1#usize) := by
  by_cases h1 : a = 1#u8
  · subst h1; unfold keys.algorithm_components; match_lit
  by_cases h2 : a = 2#u8
  · subst h2; unfold keys.algorithm_components; match_lit
  have h1' : a.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by simpa using h))
  have h2' : a.val ≠ 2 := fun h => h2 (UScalar.eq_of_val_eq (by simpa using h))
  unfold keys.algorithm_components
  split
  · exact absurd rfl h1
  · exact absurd rfl h2
  · simp [h1', h2']

abbrev kRsa : List UInt8 := [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01]
abbrev kPss : List UInt8 := [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0a]
abbrev kEc : List UInt8 := [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01]
abbrev kEcDh : List UInt8 := [0x2b, 0x81, 0x04, 0x01, 0x0c]
abbrev kEcMqv : List UInt8 := [0x2b, 0x81, 0x04, 0x01, 0x0d]
abbrev kEd25519 : List UInt8 := [0x2b, 0x65, 0x70]
abbrev kX25519 : List UInt8 := [0x2b, 0x65, 0x6e]
abbrev kX448 : List UInt8 := [0x2b, 0x65, 0x6f]
abbrev kEd448 : List UInt8 := [0x2b, 0x65, 0x71]
abbrev kP256 : List UInt8 := [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]
abbrev kP384 : List UInt8 := [0x2b, 0x81, 0x04, 0x00, 0x22]
abbrev kP521 : List UInt8 := [0x2b, 0x81, 0x04, 0x00, 0x23]

theorem oid_PRIME256V1_val : fictionet_proto_x509.x509.oid.PRIME256V1.val = kP256.map octet := by
  simp only [fictionet_proto_x509.x509.oid.PRIME256V1]; decide
theorem oid_SECP384R1_val : fictionet_proto_x509.x509.oid.SECP384R1.val = kP384.map octet := by
  simp only [fictionet_proto_x509.x509.oid.SECP384R1]; decide
theorem oid_SECP521R1_val : keys.ids.SECP521R1.val = kP521.map octet := by
  simp only [keys.ids.SECP521R1]; decide
theorem oid_RSA_ENCRYPTION_val : fictionet_proto_x509.x509.oid.RSA_ENCRYPTION.val = kRsa.map octet := by
  simp only [fictionet_proto_x509.x509.oid.RSA_ENCRYPTION]; decide
theorem oid_EC_PUBLIC_KEY_val : fictionet_proto_x509.x509.oid.EC_PUBLIC_KEY.val = kEc.map octet := by
  simp only [fictionet_proto_x509.x509.oid.EC_PUBLIC_KEY, fictionet_proto_x509.x509.EC_PUBLIC_KEY_BYTES]; decide
theorem oid_EC_DH_val : keys.ids.EC_DH.val = kEcDh.map octet := by
  simp only [keys.ids.EC_DH]; decide
theorem oid_EC_MQV_val : keys.ids.EC_MQV.val = kEcMqv.map octet := by
  simp only [keys.ids.EC_MQV]; decide
theorem oid_ED25519_val : fictionet_proto_x509.x509.oid.ED25519.val = kEd25519.map octet := by
  simp only [fictionet_proto_x509.x509.oid.ED25519, fictionet_proto_x509.x509.ED25519_BYTES]; decide
theorem oid_X25519_val : keys.ids.X25519.val = kX25519.map octet := by
  simp only [keys.ids.X25519]; decide
theorem oid_X448_val : keys.ids.X448.val = kX448.map octet := by
  simp only [keys.ids.X448]; decide
theorem oid_ED448_val : keys.ids.ED448.val = kEd448.map octet := by
  simp only [keys.ids.ED448]; decide

/-! ## OID accumulator, point length, and public-key check -/

def accNat (o : Option Nat) (b : Nat) : Option Nat :=
  match o with
  | none => none
  | some v => if v * 256 + b < 2 ^ 128 then some (v * 256 + b) else none

def accList (c : List U8) : Option Nat := c.foldl (fun o b => accNat o b.val) (some 0)

theorem oid_step_effect (o : Option U128) (b : U8) :
    ∃ o', keys.oid_step o b = ok o' ∧ o'.map (·.val) = accNat (o.map (·.val)) b.val := by
  cases o with
  | none => exact ⟨none, by simp [keys.oid_step], by simp [accNat]⟩
  | some v =>
    have hmax : U128.max = 2 ^ 128 - 1 := by simp [U128.max_eq]
    have hb : b.val < 256 := b.bv.isLt
    have hcast : (UScalar.cast .U128 b).val = b.val := by
      simp [UScalar.cast_val_eq, UScalarTy.numBits]; omega
    have hmul := U128.checked_mul_bv_spec v 256#u128
    cases hm : U128.checked_mul v 256#u128 with
    | none =>
      rw [hm] at hmul; simp at hmul
      refine ⟨none, by simp [keys.oid_step, lift, hm], ?_⟩
      simp only [Option.map, accNat]; split
      · rename_i h; exact absurd h (by omega)
      · rfl
    | some s =>
      rw [hm] at hmul
      have hs : s.val = v.val * 256 := by simpa using hmul.2.1
      have hadd := U128.checked_add_bv_spec s (UScalar.cast .U128 b)
      cases ha : U128.checked_add s (UScalar.cast .U128 b) with
      | none =>
        rw [ha] at hadd; simp at hadd
        refine ⟨none, by simp [keys.oid_step, lift, hm, ha], ?_⟩
        simp only [Option.map, accNat]; split
        · rename_i h; exact absurd h (by omega)
        · rfl
      | some w =>
        rw [ha] at hadd
        have hw : w.val = s.val + (UScalar.cast .U128 b).val := by simpa using hadd.2.1
        refine ⟨some w, by simp [keys.oid_step, lift, hm, ha], ?_⟩
        simp only [Option.map, accNat]; split
        · simp only [Option.some.injEq]; omega
        · rename_i h; exact absurd (by omega) h

theorem point_length_other_effect (w : Usize) (x : U8) (h2 : x ≠ 2#u8) (h3 : x ≠ 3#u8)
    (h4 : x ≠ 4#u8) : keys.point_length w x = ok (.Err .Bits) := by
  unfold keys.point_length
  split
  · exact absurd rfl h2
  · exact absurd rfl h3
  · exact absurd rfl h4
  · rfl

theorem point_length_effect (w : Usize) (x : U8) (hw : w.val ≤ 1000) :
    ∃ r, keys.point_length w x = ok r ∧ ∀ n : Usize, r = .Ok n ↔
      (((x.val = 2 ∨ x.val = 3) ∧ n.val = w.val + 2) ∨ (x.val = 4 ∧ n.val = 2 * w.val + 2)) := by
  have := usize_max_ge'
  by_cases h2 : x = 2#u8
  · subst h2
    obtain ⟨z, hz, hzv⟩ := add2 w (by omega)
    refine ⟨.Ok z, by simp only [keys.point_length, lift, hz, bind_ok]; match_lit, fun n => ?_⟩
    have hx : (2#u8).val = 2 := rfl; rw [hx]
    constructor
    · intro he; cases he; left; exact ⟨Or.inl rfl, hzv⟩
    · rintro (⟨-, hn⟩ | ⟨hx4, -⟩)
      · rw [UScalar.eq_of_val_eq (by omega : z.val = n.val)]
      · omega
  by_cases h3 : x = 3#u8
  · subst h3
    obtain ⟨z, hz, hzv⟩ := add2 w (by omega)
    refine ⟨.Ok z, by simp only [keys.point_length, lift, hz, bind_ok]; match_lit, fun n => ?_⟩
    have hx : (3#u8).val = 3 := rfl; rw [hx]
    constructor
    · intro he; cases he; left; exact ⟨Or.inr rfl, hzv⟩
    · rintro (⟨-, hn⟩ | ⟨hx4, -⟩)
      · rw [UScalar.eq_of_val_eq (by omega : z.val = n.val)]
      · omega
  by_cases h4 : x = 4#u8
  · subst h4
    have hm := Usize.checked_mul_bv_spec w 2#usize
    obtain ⟨m, hm', hmv⟩ : ∃ m : Usize, Usize.checked_mul w 2#usize = some m ∧ m.val = w.val * 2 := by
      split at hm
      · rename_i z hz; exact ⟨z, hz, by simpa using hm.2.1⟩
      · simp at hm; omega
    obtain ⟨z, hz, hzv⟩ := add2 m (by omega)
    refine ⟨.Ok z, by simp only [keys.point_length, lift, hm', hz, bind_ok]; match_lit, fun n => ?_⟩
    have hx : (4#u8).val = 4 := rfl; rw [hx]
    constructor
    · intro he; cases he; right; exact ⟨rfl, by omega⟩
    · rintro (⟨hx23, -⟩ | ⟨-, hn⟩)
      · omega
      · rw [UScalar.eq_of_val_eq (by omega : z.val = n.val)]
  refine ⟨.Err .Bits, point_length_other_effect w x h2 h3 h4, fun n => ?_⟩
  simp only [reduceCtorEq, false_iff]
  have n2 : x.val ≠ 2 := fun he => h2 (UScalar.eq_of_val_eq (by rw [he]; rfl))
  have n3 : x.val ≠ 3 := fun he => h3 (UScalar.eq_of_val_eq (by rw [he]; rfl))
  have n4 : x.val ≠ 4 := fun he => h4 (UScalar.eq_of_val_eq (by rw [he]; rfl))
  omega

theorem public_key_check_ec_effect (w len : Usize) (x : U8) (hw : w.val ≤ 1000) :
    keys.public_key_check 2#u8 w len x = ok (.Ok ()) ↔ keys.point_length w x = ok (.Ok len) := by
  obtain ⟨r, hp, -⟩ := point_length_effect w x hw
  simp only [keys.public_key_check, alg_EC_effect, ↓reduceIte, hp, bind_ok]
  cases r with
  | Ok wanted =>
    by_cases hw : len = wanted
    · subst hw; simp
    · have hw' : wanted ≠ len := Ne.symm hw
      simp [hw, hw']
  | Err e => simp

theorem public_key_check_curve_effect (a : U8) (w len : Usize) (x : U8) (ha : a ≠ 2#u8) :
    let kl := if a = 3#u8 then 32 else if a = 4#u8 then 32 else if a = 5#u8 then 56 else if a = 6#u8 then 57 else 0
    keys.public_key_check a w len x =
      ok (if kl = 0 then .Ok () else if len.val = kl + 1 then .Ok () else .Err .Length) := by
  intro kl
  have hne : a ≠ keys.alg.EC := by rw [alg_EC_effect]; exact ha
  have hkl := curve_key_length_effect a
  simp only [keys.public_key_check, hne, ↓reduceIte, hkl, bind_ok]
  by_cases h3 : a = 3#u8
  · subst h3
    obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := 32#usize) (y := 1#usize) (by have := usize_max_ge'; simp; omega))
    have hzv' : z.val = 33 := by scalar_tac
    simp only [↓reduceIte, kl, hz, bind_ok, show (32#usize : Usize) ≠ 0#usize by decide,
      show (32 : Nat) ≠ 0 by decide]
    by_cases hl : len.val = 33
    · have : len = z := UScalar.eq_of_val_eq (by omega)
      simp [this, hl, hzv']
    · have : len ≠ z := fun e => hl (by rw [e]; exact hzv')
      simp [this, hl]
  by_cases h4 : a = 4#u8
  · subst h4
    obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := 32#usize) (y := 1#usize) (by have := usize_max_ge'; simp; omega))
    have hzv' : z.val = 33 := by scalar_tac
    simp only [h3, ↓reduceIte, kl, hz, bind_ok, show (32#usize : Usize) ≠ 0#usize by decide,
      show (32 : Nat) ≠ 0 by decide]
    by_cases hl : len.val = 33
    · have : len = z := UScalar.eq_of_val_eq (by omega)
      simp [this, hl, hzv']
    · have : len ≠ z := fun e => hl (by rw [e]; exact hzv')
      simp [this, hl]
  by_cases h5 : a = 5#u8
  · subst h5
    obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := 56#usize) (y := 1#usize) (by have := usize_max_ge'; simp; omega))
    have hzv' : z.val = 57 := by scalar_tac
    simp only [h3, h4, ↓reduceIte, kl, hz, bind_ok, show (56#usize : Usize) ≠ 0#usize by decide,
      show (56 : Nat) ≠ 0 by decide]
    by_cases hl : len.val = 57
    · have : len = z := UScalar.eq_of_val_eq (by omega)
      simp [this, hl, hzv']
    · have : len ≠ z := fun e => hl (by rw [e]; exact hzv')
      simp [this, hl]
  by_cases h6 : a = 6#u8
  · subst h6
    obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := 57#usize) (y := 1#usize) (by have := usize_max_ge'; simp; omega))
    have hzv' : z.val = 58 := by scalar_tac
    simp only [h3, h4, h5, ↓reduceIte, kl, hz, bind_ok, show (57#usize : Usize) ≠ 0#usize by decide,
      show (57 : Nat) ≠ 0 by decide]
    by_cases hl : len.val = 58
    · have : len = z := UScalar.eq_of_val_eq (by omega)
      simp [this, hl, hzv']
    · have : len ≠ z := fun e => hl (by rw [e]; exact hzv')
      simp [this, hl]
  simp only [h3, h4, h5, h6, ↓reduceIte, kl]

theorem public_key_check_ok_effect (a : U8) (w len : Usize) (x : U8) (hw : w.val ≤ 1000) :
    ∃ y, keys.public_key_check a w len x = ok y := by
  by_cases ha : a = 2#u8
  · subst ha
    obtain ⟨r, hr, -⟩ := point_length_effect w x hw
    simp only [keys.public_key_check, alg_EC_effect, ↓reduceIte, hr, bind_ok]
    cases r <;> simp
    split <;> simp
  · exact ⟨_, public_key_check_curve_effect a w len x ha⟩

end KeysProofs.Effect
