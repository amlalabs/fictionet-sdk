import KeysProofs.Effect.Frame
import Keys.Spec.ProtoSpec
import Asn1.Facts.ProtoSpec
import Keys.Facts.Core

/-!
# The key parser's checks on one value's contents

The translated key parser reads the contents octets of each value through
`Frame::advance_byte`, which counts them and keeps the first two, whether
any is nonzero (INTEGER) and their big-endian value (OBJECT IDENTIFIER).
`Frame::finish` then checks the value, and `Frame::is_oid` compares an
identifier with a known one. The theorems here feed the contents of a value
through `advance_byte` exactly as the parser does and state what the checks
decide against `rfc/keys` (`Keys`) and `rfc/asn1` (`Asn1Spec`).
-/

open Aeneas Aeneas.Std Result fictionet_proto_keys
open KeysProofs.Effect

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KeysChecks

/-! ## Reading contents octets -/

/-- What the parser's frame holds after reading the octets `c` of a value
of kind `kind`, from a fresh frame. -/
structure Read (knd : keys.Kind) (slt : Usize) (c : List U8) (f : keys.Frame) : Prop where
  kind : f.kind = knd
  slot : f.slot = slt
  result : f.result = .Ok ()
  fields : f.fields = Array.repeat 10#usize fictionet_codec.parse.Span.EMPTY
  next : f.next = 0#usize
  version : f.version = 0#u8
  algorithm : f.algorithm = 0#u8
  curve_len : f.curve_len = 0#usize
  key_len : f.key_len = 0#usize
  length : f.length.val = c.length
  first : f.first = c.headD 0#u8
  second : f.second = (c.drop 1).headD 0#u8
  nonzero : f.nonzero = (decide (knd = .Integer) && c.any (· != 0#u8))
  oid : f.oid.map (·.val) = if knd = .Oid then accList c else some 0

/-- The parser's step on one contents octet, as `Frame::step` takes it:
the frame after `advance_byte`, with its result. -/
def feedStep (f : keys.Frame) (b : U8) : Result keys.Frame := do
  let (r, f') ← keys.Frame.advance_byte f b
  ok { f' with result := r }

theorem read_nil (kind : keys.Kind) (slot : Usize) :
    ∃ f, keys.Frame.new kind slot = ok f ∧ Read kind slot [] f := by
  refine ⟨fresh kind slot, frame_new_effect kind slot, ?_⟩
  constructor <;> first | rfl | simp [fresh, accList]

theorem read_snoc {kind : keys.Kind} {slot : Usize} {pre : List U8} {f : keys.Frame}
    (h : Read kind slot pre f) (b : U8) (hl : pre.length < Usize.max) :
    ∃ f', feedStep f b = ok f' ∧ Read kind slot (pre ++ [b]) f' := by
  obtain ⟨ab⟩ := advance_byte_effect f b (by rw [h.length]; exact hl)
  let f' : keys.Frame :=
    { f with result := .Ok (), first := if f.length = 0#usize then b else f.first,
             second := if f.length = 1#usize then b else f.second,
             nonzero := if f.kind = .Integer then (f.nonzero || b != 0#u8) else f.nonzero,
             length := ab.n, oid := ab.o }
  refine ⟨f', by simp [feedStep, ab.call, f'], ?_⟩
  have hlen := h.length
  constructor
  · exact h.kind
  · exact h.slot
  · rfl
  · exact h.fields
  · exact h.next
  · exact h.version
  · exact h.algorithm
  · exact h.curve_len
  · exact h.key_len
  · show ab.n.val = (pre ++ [b]).length
    simp [ab.lenEq, hlen]
  · show (if f.length = 0#usize then b else f.first) = (pre ++ [b]).headD 0#u8
    rw [h.first]
    by_cases hp : pre = []
    · subst hp; simp at hlen
      have : f.length = 0#usize := UScalar.eq_of_val_eq (by simpa using hlen)
      simp [this]
    · have : f.length ≠ 0#usize := fun he => by
        have := congrArg UScalar.val he; simp [hlen] at this; exact hp this
      obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hp
      simp [this]
  · show (if f.length = 1#usize then b else f.second) = ((pre ++ [b]).drop 1).headD 0#u8
    rw [h.second]
    match pre, hlen with
    | [], hlen =>
      have : f.length ≠ 1#usize := fun he => by have := congrArg UScalar.val he; simp [hlen] at this
      simp [this]
    | [x], hlen =>
      have : f.length = 1#usize := UScalar.eq_of_val_eq (by simpa using hlen)
      simp [this]
    | x :: y :: ys, hlen =>
      have : f.length ≠ 1#usize := fun he => by have := congrArg UScalar.val he; simp [hlen] at this
      simp [this]
  · show (if f.kind = .Integer then (f.nonzero || b != 0#u8) else f.nonzero) =
      (decide (kind = .Integer) && (pre ++ [b]).any (· != 0#u8))
    rw [h.nonzero, h.kind]
    by_cases hk : kind = .Integer <;> simp [hk, List.any_append]
  · show ab.o.map (·.val) = if kind = .Oid then accList (pre ++ [b]) else some 0
    rw [ab.oidEq, h.kind]
    by_cases hk : kind = .Oid
    · simp only [hk, ite_true]; rw [h.oid]; simp [hk, accList, List.foldl_append]
    · simp only [hk, ite_false]; rw [h.oid]; simp [hk]

theorem read_all {kind : keys.Kind} {slot : Usize} :
    ∀ (c pre : List U8) (f : keys.Frame), Read kind slot pre f →
      pre.length + c.length ≤ Usize.max →
      ∃ f', c.foldlM feedStep f = ok f' ∧ Read kind slot (pre ++ c) f'
  | [], pre, f, h, _ => ⟨f, rfl, by simpa using h⟩
  | b :: c, pre, f, h, hl => by
    obtain ⟨f1, h1, hr1⟩ := read_snoc h b (by simp at hl; omega)
    obtain ⟨f2, h2, hr2⟩ := read_all c (pre ++ [b]) f1 hr1 (by simp at hl ⊢; omega)
    refine ⟨f2, ?_, by simpa using hr2⟩
    simp [List.foldlM, h1, h2]

/-- The frame of a value of kind `kind` after its contents `c`. -/
theorem read (kind : keys.Kind) (slot : Usize) (c : List U8) (hl : c.length ≤ Usize.max) :
    ∃ f, (do let f ← keys.Frame.new kind slot; c.foldlM feedStep f) = ok f ∧
      Read kind slot c f := by
  obtain ⟨f0, h0, hr0⟩ := read_nil kind slot
  obtain ⟨f, hf, hr⟩ := read_all c [] f0 hr0 (by simpa using hl)
  exact ⟨f, by simp [h0, hf], by simpa using hr⟩

/-! ## RFC 8410 Section 7: the Ed25519 private key -/

/-- RFC 8410 Section 7: `CurvePrivateKey ::= OCTET STRING`, which for
Ed25519 holds the 32-octet seed. The translated parser, reading the
contents `c` of the CurvePrivateKey of an Ed25519 key (its root kind
`Ed25519PrivateKey`) octet by octet as `Frame::step` does, accepts them
exactly when they break no MUST rule of `Keys.CurveKeyMust .ed25519`, and
otherwise reports its length error, exactly when `c` breaks the length
rule. -/
theorem ed25519_private_key_rfc (c : Asn1Spec.Bytes) (slot : Usize)
    (hl : c.length ≤ Usize.max) :
    ∃ f, (do
        let f ← keys.Frame.new .Ed25519PrivateKey slot
        (c.map (fun b => (⟨b.toBitVec⟩ : U8))).foldlM
          (fun f b => do
            let (r, f') ← keys.Frame.advance_byte f b
            ok { f' with result := r }) f) = ok f ∧
      (keys.Frame.finish f = ok (.Ok ()) ↔ ∀ e, ¬ Keys.CurveKeyMust .ed25519 c e) ∧
      (keys.Frame.finish f = ok (.Err .Length) ↔
        Keys.CurveKeyMust .ed25519 c .privateKeyLength) := by
  obtain ⟨f, hf, hr⟩ := read .Ed25519PrivateKey slot (c.map octet) (by simpa using hl)
  refine ⟨f, hf, ?_⟩
  have hlen : f.length.val = c.length := by simpa using hr.length
  have hmust : ∀ e, Keys.CurveKeyMust .ed25519 c e ↔ e = .privateKeyLength ∧ c.length ≠ 32 := by
    intro e; cases e <;> simp [Keys.CurveKeyMust, Keys.CurveAlg.keyLength]
  have hfin := finish_curve_effect f (Or.inl hr.kind)
  simp only [hr.kind, hlen] at hfin
  rw [hfin]
  by_cases hc : c.length = 32 <;> simp [hc, hmust]

/-! ## Identifiers -/

/-- The big-endian value of octets from a running value `a`. -/
def be (a : Nat) (c : List UInt8) : Nat := c.foldl (fun acc b => acc * 256 + b.toNat) a

theorem be_ge (a : Nat) : ∀ c : List UInt8, a ≤ be a c
  | [] => le_refl _
  | b :: c => by
    have := be_ge (a * 256 + b.toNat) c
    simp only [be, List.foldl] at this ⊢; omega

theorem be_none : ∀ c : List UInt8,
    c.foldl (fun o b => accNat o (octet b).val) none = none
  | [] => rfl
  | _ :: c => by simpa [accNat] using be_none c

theorem acc_be : ∀ (c : List UInt8) (a : Nat), a < 2 ^ 128 →
    c.foldl (fun o b => accNat o (octet b).val) (some a) =
      if be a c < 2 ^ 128 then some (be a c) else none
  | [], a, h => by simp only [List.foldl, be]; exact (if_pos h).symm
  | b :: c, a, h => by
    rw [List.foldl_cons]
    have hstep : accNat (some a) (octet b).val =
        if a * 256 + b.toNat < 2 ^ 128 then some (a * 256 + b.toNat) else none := rfl
    have hbe : be a (b :: c) = be (a * 256 + b.toNat) c := rfl
    rw [hstep, hbe]
    by_cases hb : a * 256 + b.toNat < 2 ^ 128
    · rw [if_pos hb]; exact acc_be c _ hb
    · rw [if_neg hb, be_none]
      have := be_ge (a * 256 + b.toNat) c
      rw [if_neg (by omega)]

theorem accList_be (c : List UInt8) :
    accList (c.map octet) = if Asn1Spec.bigEndian c < 2 ^ 128 then some (Asn1Spec.bigEndian c)
      else none := by
  have := acc_be c 0 (by decide)
  simp only [accList, List.foldl_map]; exact this

theorem be_lt (a : Nat) : ∀ c : List UInt8, be a c < (a + 1) * 256 ^ c.length
  | [] => by simp [be]
  | b :: c => by
    have h := be_lt (a * 256 + b.toNat) c
    have hb : b.toNat < 256 := b.toNat_lt
    have hbe : be a (b :: c) = be (a * 256 + b.toNat) c := rfl
    rw [hbe]
    calc be (a * 256 + b.toNat) c < (a * 256 + b.toNat + 1) * 256 ^ c.length := h
      _ ≤ ((a + 1) * 256) * 256 ^ c.length := Nat.mul_le_mul_right _ (by omega)
      _ = (a + 1) * 256 ^ (b :: c).length := by simp [pow_succ]; ring

theorem be_snoc (a : Nat) (c : List UInt8) (b : UInt8) :
    be a (c ++ [b]) = be a c * 256 + b.toNat := by simp [be, List.foldl_append]

theorem be_inj : ∀ (c d : List UInt8), c.length = d.length → be 0 c = be 0 d → c = d := by
  intro c
  induction c using List.reverseRecOn with
  | nil =>
    intro d hl _
    cases d with | nil => rfl | cons _ _ => simp at hl
  | append_singleton c x ih =>
    intro d hl he
    induction d using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton d y _ =>
      rw [be_snoc, be_snoc] at he
      have hx := x.toNat_lt; have hy := y.toNat_lt
      have h1 : be 0 c = be 0 d := by omega
      have h2 : x.toNat = y.toNat := by omega
      have hcd := ih d (by simpa using hl) h1
      subst hcd
      rw [UInt8.toNat_inj.mp h2]

/-- After the contents `c` of an OBJECT IDENTIFIER, the frame's comparison
with an identifier `d` of at most 16 octets is the equality of the octets. -/
theorem is_oid_read {slot : Usize} {c : List UInt8} {f : keys.Frame}
    (hr : Read .Oid slot (c.map octet) f) (e : Slice U8) (d : List UInt8)
    (he : e.val = d.map octet) (hd : d.length ≤ 16) :
    keys.Frame.is_oid f e = ok (decide (c = d)) := by
  obtain ⟨b, hb, hbv⟩ := is_oid_effect f e
  rw [hb]; congr 1
  have hlen : f.length.val = c.length := by simpa using hr.length
  have hoid : f.oid.map (·.val) = accList (c.map octet) := by simpa using hr.oid
  rw [hoid, he, accList_be, accList_be] at hbv
  have hdl : Asn1Spec.bigEndian d < 2 ^ 128 := by
    have := be_lt 0 d
    have : (256 : Nat) ^ d.length ≤ 256 ^ 16 := Nat.pow_le_pow_right (by decide) hd
    have h16 : (256 : Nat) ^ 16 = 2 ^ 128 := by norm_num
    simp only [Asn1Spec.bigEndian] at *; unfold be at *; omega
  have hbe : ∀ x : List UInt8, Asn1Spec.bigEndian x = be 0 x := fun _ => rfl
  rw [if_pos hdl] at hbv
  by_cases hcd : c = d
  · subst hcd; simp only [decide_true]
    apply hbv.mpr; refine ⟨by simp [hlen], _, ?_, rfl⟩; rw [if_pos hdl]
  · simp only [hcd, decide_false]
    cases b with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨hl, v, hv, hv'⟩ := hbv.mp rfl
      simp at hl
      have hv'' := Option.some.inj hv'
      split at hv
      · have := Option.some.inj hv
        apply hcd; apply be_inj c d (by omega); rw [← hbe, ← hbe]; omega
      · simp at hv

/-! ## RFC 5480 Section 2.1.1.1: the named curves -/

theorem curveOfParams_prim_tag {t : Asn1Spec.Tag} {c : List UInt8} {curve : Keys.Curve}
    (h : Keys.curveOfParams (some (.prim t c)) = some curve) :
    t = ⟨.universal, 6⟩ ∧ Asn1Spec.OidContent c curve.oid.arcs := by
  cases Keys.curveOfParams_some h with
  | intro p hp =>
    have hpeq := hp.1
    cases hpeq
    cases hp.2.2 with
    | intro cc hcc =>
      cases hcc.1
      exact ⟨rfl, hcc.2⟩

theorem named_curve_rfc (c : Asn1Spec.Bytes) (slot : Usize) (hl : c.length ≤ Usize.max) :
    ∃ f, (do
        let f ← keys.Frame.new .Oid slot
        (c.map (fun b => (⟨b.toBitVec⟩ : U8))).foldlM
          (fun f b => do
            let (r, f') ← keys.Frame.advance_byte f b
            ok { f' with result := r }) f) = ok f ∧
      (keys.Frame.is_oid f fictionet_proto_x509.x509.oid.PRIME256V1 = ok true ↔
        Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ c)) = some .p256) ∧
      (keys.Frame.is_oid f fictionet_proto_x509.x509.oid.SECP384R1 = ok true ↔
        Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ c)) = some .p384) := by
  obtain ⟨f, hf, hr⟩ := read .Oid slot (c.map octet) (by simpa using hl)
  refine ⟨f, hf, ?_, ?_⟩
  · rw [is_oid_read hr _ kP256 oid_PRIME256V1_val (by decide)]
    have : Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ c)) = some .p256 ↔ c = kP256 := by
      constructor
      · intro h
        rw [Keys.oidContent_canonical (curveOfParams_prim_tag h).2]; decide +kernel
      · rintro rfl; decide +kernel
    simp [this]
  · rw [is_oid_read hr _ kP384 oid_SECP384R1_val (by decide)]
    have : Keys.curveOfParams (some (.prim ⟨.universal, 6⟩ c)) = some .p384 ↔ c = kP384 := by
      constructor
      · intro h
        rw [Keys.oidContent_canonical (curveOfParams_prim_tag h).2]; decide +kernel
      · rintro rfl; decide +kernel
    simp [this]

/-! ## RFC 8017 A.1, RFC 5480 Section 2.1.1, RFC 8410 Section 3: the algorithms -/

theorem oid_of_content {c : List UInt8} {o : Asn1Spec.Oid}
    (ho : Asn1Spec.OidNode (.prim (Asn1Spec.Tag.univ 6) c) o) (o' : Asn1Spec.Oid)
    (hv : o'.valid) : c = o'.content ↔ o = o' := by
  constructor
  · rintro rfl; exact Keys.oidNode_fun ho ⟨hv, _, rfl, Keys.oidContent_content o' hv⟩
  · rintro rfl; obtain ⟨-, cc, he, hc⟩ := ho; cases he; exact Keys.oidContent_canonical hc

theorem algorithm_rfc (c : Asn1Spec.Bytes) (o : Asn1Spec.Oid) (slot : Usize)
    (hl : c.length ≤ Usize.max) (ho : Asn1Spec.OidNode (.prim (Asn1Spec.Tag.univ 6) c) o) :
    ∃ f, (do
        let f ← keys.Frame.new .Oid slot
        (c.map (fun b => (⟨b.toBitVec⟩ : U8))).foldlM
          (fun f b => do
            let (r, f') ← keys.Frame.advance_byte f b
            ok { f' with result := r }) f) = ok f ∧
      (keys.Frame.is_oid f fictionet_proto_x509.x509.oid.RSA_ENCRYPTION = ok true ↔
        Keys.classify o = .rsa) ∧
      (keys.Frame.is_oid f fictionet_proto_x509.x509.oid.EC_PUBLIC_KEY = ok true ↔
        Keys.classify o = .ec .ecPublicKey) ∧
      (keys.Frame.is_oid f fictionet_proto_x509.x509.oid.ED25519 = ok true ↔
        Keys.classify o = .curve .ed25519) := by
  obtain ⟨f, hf, hr⟩ := read .Oid slot (c.map octet) (by simpa using hl)
  exists f
  refine ⟨hf, ?_, ?_, ?_⟩
  · rw [is_oid_read hr _ kRsa oid_RSA_ENCRYPTION_val (by decide)]
    have hc := oid_of_content ho Keys.oidRsaEncryption (by simp [Keys.oidRsaEncryption, Asn1Spec.Oid.valid])
    have hcontent : Keys.oidRsaEncryption.content = kRsa := by decide +kernel
    rw [hcontent] at hc
    have hcl : Keys.classify o = .rsa ↔ o = Keys.oidRsaEncryption := by
      unfold Keys.classify; split_ifs <;> simp_all
    simp [hc, hcl]
  · rw [is_oid_read hr _ kEc oid_EC_PUBLIC_KEY_val (by decide)]
    have hc := oid_of_content ho Keys.oidEcPublicKey (by simp [Keys.oidEcPublicKey, Asn1Spec.Oid.valid])
    have hcontent : Keys.oidEcPublicKey.content = kEc := by decide +kernel
    rw [hcontent] at hc
    have hcl : Keys.classify o = .ec .ecPublicKey ↔ o = Keys.oidEcPublicKey := by
      unfold Keys.classify; split_ifs <;> simp_all <;> decide
    simp [hc, hcl]
  · rw [is_oid_read hr _ kEd25519 oid_ED25519_val (by decide)]
    have hc := oid_of_content ho Keys.oidEd25519 (by simp [Keys.oidEd25519, Asn1Spec.Oid.valid])
    have hcontent : Keys.oidEd25519.content = kEd25519 := by decide +kernel
    rw [hcontent] at hc
    have hcl : Keys.classify o = .curve .ed25519 ↔ o = Keys.oidEd25519 := by
      unfold Keys.classify; split_ifs <;> simp_all <;> decide
    simp [hc, hcl]

/-! ## RFC 5480 Section 2.2: the EC public key -/

/-- Named view of `Asn1Spec.BitStringContent false bc bits`. -/
structure BitStringParts (bc : List UInt8) (bits : List Bool) where
  unused : UInt8
  rest : List UInt8
  eq : bc = unused :: rest
  unusedLe : unused.toNat ≤ 7
  emptyZero : rest = [] → unused.toNat = 0
  bitsEq : bits = (rest.flatMap Asn1Spec.octetBits).take (8 * rest.length - unused.toNat)

theorem unpack_bitString {bc : List UInt8} {bits : List Bool}
    (hc : Asn1Spec.BitStringContent false bc bits) : Nonempty (BitStringParts bc bits) := by
  cases hc with
  | intro u hu =>
    cases hu with
    | intro rest h =>
      exact ⟨{
        unused := u
        rest := rest
        eq := by tauto
        unusedLe := by tauto
        emptyZero := by tauto
        bitsEq := by tauto
      }⟩

/-- The bits of whole octets read back as the octets. -/
theorem bitsToBytes_octets : ∀ l : List UInt8, Keys.bitsToBytes (l.flatMap Asn1Spec.octetBits) = l
  | [] => rfl
  | b :: l => by
    have hb : ∀ b : UInt8,
        (([7, 6, 5, 4, 3, 2, 1, 0].map (fun i => b.toNat / 2 ^ i % 2 == 1)).foldl
          (fun (acc : Nat) (x : Bool) => acc * 2 + (if x = true then 1 else 0)) 0).toUInt8 = b := by
      decide
    have := bitsToBytes_octets l
    simp only [List.flatMap_cons, Asn1Spec.octetBits, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, Keys.bitsToBytes] at this ⊢
    rw [this]
    have := hb b
    simp only [List.map_cons, List.map_nil] at this
    rw [this]

theorem octetBits_length (l : List UInt8) : (l.flatMap Asn1Spec.octetBits).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [List.flatMap_cons, Asn1Spec.octetBits, ih]; ring

/-- The BIT STRING check of `Frame::finish` on contents `u :: rest`: at
least one octet after the unused-bits octet, and no unused bits. -/
theorem bits_fin {knd : keys.Kind} {slot : Usize} {u : UInt8} {rest : List UInt8} {f : keys.Frame}
    (hk : knd = .Bits ∨ knd = .ImplicitBits) (hr : Read knd slot ((u :: rest).map octet) f) :
    keys.Frame.finish f = ok (if rest = [] ∨ u.toNat ≠ 0 then .Err .Bits else .Ok ()) := by
  have hlen : f.length.val = rest.length + 1 := by simpa using hr.length
  have hfirst : f.first = octet u := by simpa using hr.first
  have hfin := finish_bits_effect f (by rw [hr.kind]; exact hk)
  rw [hfin, hlen, hfirst, octet_val]
  by_cases hr0 : rest = []
  · simp [hr0]
  · have hge : 1 ≤ rest.length := by cases rest with | nil => exact absurd rfl hr0 | cons _ _ => simp
    have hnotlt : ¬ (rest.length + 1 < 2) := by omega
    simp [hr0, hnotlt]

/-- The EC point checks on the frame of a BIT STRING whose DER contents
`bc` hold `bits`. -/
theorem point_core {knd : keys.Kind} {slot : Usize} {bc : List UInt8} {bits : List Bool}
    {f : keys.Frame} (hk : knd = .Bits ∨ knd = .ImplicitBits)
    (hr : Read knd slot (bc.map octet) f) (hc : Asn1Spec.BitStringContent false bc bits)
    (curve : Keys.Curve) (w : Usize) (hw : w.val = curve.fieldBytes) :
    (keys.Frame.finish f = ok (.Ok ()) ∧ keys.point_length w f.second = ok (.Ok f.length)) ↔
      ∀ e, ¬ Keys.EcPublicMust (some curve) bits e := by
  have hfb : curve.fieldBytes ≤ 66 := by cases curve <;> decide
  obtain ⟨r, hpl, hrv⟩ := point_length_effect w f.second (by omega)
  have hmust : (∀ e, ¬ Keys.EcPublicMust (some curve) bits e) ↔
      Keys.EcPointPrefixOk bits ∧ Keys.EcPointLengthOk curve bits := by
    constructor
    · intro h
      have := h .publicKeyFormat
      simp only [Keys.EcPublicMust, not_or, not_exists, not_and, not_not] at this
      exact ⟨this.1, this.2 curve rfl⟩
    · rintro ⟨hp, hlk⟩ e
      cases e <;> simp [Keys.EcPublicMust, hp, hlk]
  rw [hmust, hpl]
  obtain ⟨bs⟩ := unpack_bitString hc
  have hr' : Read knd slot ((bs.unused :: bs.rest).map octet) f := by rw [← bs.eq]; exact hr
  have hlen : f.length.val = bs.rest.length + 1 := by simpa using hr'.length
  have hsecond : f.second = (bs.rest.map octet).headD 0#u8 := by simpa using hr'.second
  rw [bits_fin hk hr']
  by_cases hr0 : bs.rest = []
  · simp only [hr0, true_or, ↓reduceIte]
    constructor
    · rintro ⟨h, -⟩; simp at h
    · rintro ⟨hp, -⟩; exfalso
      obtain ⟨x, xs, hx, -⟩ := hp.2
      have hu' := bs.emptyZero hr0
      rw [bs.bitsEq, hr0] at hx
      simp [Keys.bitsToBytes] at hx
  · by_cases hu : bs.unused.toNat = 0
    · have hcond : ¬ (bs.rest = [] ∨ bs.unused.toNat ≠ 0) := by simp [hr0, hu]
      simp only [hcond, ↓reduceIte, true_and, Result.ok.injEq]
      rw [hrv f.length]
      have hbits' : bits = bs.rest.flatMap Asn1Spec.octetBits :=
        bs.bitsEq.trans (by rw [hu, Nat.sub_zero, ← octetBits_length]; exact List.take_length)
      obtain ⟨x, xs, hrest⟩ := List.exists_cons_of_ne_nil hr0
      have hbb : Keys.bitsToBytes bits = x :: xs := by rw [hbits', hrest, bitsToBytes_octets]
      have hbl : bits.length % 8 = 0 := by rw [hbits', octetBits_length]; omega
      have hsec : f.second.val = x.toNat := by rw [hsecond, hrest]; rfl
      have hP : Keys.EcPointPrefixOk bits ↔ (x = 2 ∨ x = 3 ∨ x = 4) := by
        unfold Keys.EcPointPrefixOk
        rw [hbb]
        constructor
        · intro hp
          obtain ⟨a, r, h, hx⟩ := hp.2
          injection h with h1 h2; subst h1; exact hx
        · intro hx
          exact And.intro hbl ⟨x, xs, rfl, hx⟩
      have hL : Keys.EcPointLengthOk curve bits ↔
          ((x = 4 ∧ xs.length = 2 * curve.fieldBytes) ∨
            ((x = 2 ∨ x = 3) ∧ xs.length = curve.fieldBytes)) := by
        unfold Keys.EcPointLengthOk
        rw [hbb]
        constructor
        · rintro ⟨a, r, h, hx⟩
          injection h with h1 h2; subst h1; subst h2; exact hx
        · intro hx
          exact ⟨x, xs, rfl, hx⟩
      rw [hP, hL, hsec, hlen, hrest, hw]
      have e2 : x = 2 ↔ x.toNat = 2 := ⟨by rintro rfl; rfl, fun h => UInt8.toNat_inj.mp h⟩
      have e3 : x = 3 ↔ x.toNat = 3 := ⟨by rintro rfl; rfl, fun h => UInt8.toNat_inj.mp h⟩
      have e4 : x = 4 ↔ x.toNat = 4 := ⟨by rintro rfl; rfl, fun h => UInt8.toNat_inj.mp h⟩
      rw [e2, e3, e4]
      simp only [List.length_cons]
      omega
    · have hcond : bs.rest = [] ∨ bs.unused.toNat ≠ 0 := Or.inr hu
      simp only [hcond, ↓reduceIte]
      constructor
      · rintro ⟨h, -⟩; simp at h
      · rintro ⟨hp, -⟩; exfalso
        obtain ⟨hl8, -⟩ := hp
        rw [bs.bitsEq, List.length_take, octetBits_length] at hl8
        have hrl : bs.rest.length ≥ 1 := by
          cases h : bs.rest with | nil => exact absurd h hr0 | cons _ _ => simp
        have := bs.unused.toNat_lt
        have := bs.unusedLe
        omega

theorem ec_point_rfc (bc : Asn1Spec.Bytes) (bits : List Bool) (curve : Keys.Curve) (w : Usize)
    (slot : Usize) (hl : bc.length ≤ Usize.max) (hw : w.val = curve.fieldBytes)
    (hb : Asn1Spec.BitStr .der .universal 3 (.prim ⟨.universal, 3⟩ bc) bits) :
    ∃ f, (do
        let f ← keys.Frame.new .Bits slot
        (bc.map (fun b => (⟨b.toBitVec⟩ : U8))).foldlM
          (fun f b => do
            let (r, f') ← keys.Frame.advance_byte f b
            ok { f' with result := r }) f) = ok f ∧
      ((keys.Frame.finish f = ok (.Ok ()) ∧ keys.point_length w f.second = ok (.Ok f.length)) ↔
        ∀ e, ¬ Keys.EcPublicMust (some curve) bits e) := by
  obtain ⟨f, hf, hr⟩ := read .Bits slot (bc.map octet) (by simpa using hl)
  refine ⟨f, hf, ?_⟩
  cases hb with
  | prim hc => exact point_core (Or.inl rfl) hr hc curve w hw

theorem ec_point_compressed_rfc (bc : Asn1Spec.Bytes) (bits : List Bool) (curve : Keys.Curve)
    (w : Usize) (slot : Usize) (hl : bc.length ≤ Usize.max) (hw : w.val = curve.fieldBytes)
    (hb : Asn1Spec.BitStr .der .universal 3 (.prim ⟨.universal, 3⟩ bc) bits)
    (hcomp : Keys.EcPointCompressed bits) (hbl : bits.length % 8 = 0)
    (hlk : Keys.EcPointLengthOk curve bits) :
    ∃ f, (do
        let f ← keys.Frame.new .Bits slot
        (bc.map (fun b => (⟨b.toBitVec⟩ : U8))).foldlM
          (fun f b => do
            let (r, f') ← keys.Frame.advance_byte f b
            ok { f' with result := r }) f) = ok f ∧
      keys.Frame.finish f = ok (.Ok ()) ∧ keys.point_length w f.second = ok (.Ok f.length) := by
  obtain ⟨f, hf, hr⟩ := read .Bits slot (bc.map octet) (by simpa using hl)
  refine ⟨f, hf, ?_⟩
  have hp : Keys.EcPointPrefixOk bits := by
    obtain ⟨x, rest, hx, hx23⟩ := hcomp
    exact And.intro hbl ⟨x, rest, hx, by rcases hx23 with h | h <;> simp [h]⟩
  have hmust : ∀ e, ¬ Keys.EcPublicMust (some curve) bits e := by
    intro e; cases e <;> simp [Keys.EcPublicMust, hp, hlk]
  cases hb with
  | prim hc => exact (point_core (Or.inl rfl) hr hc curve w hw).mpr hmust

theorem ec_public_key_rfc (bc : Asn1Spec.Bytes) (bits : List Bool) (curve : Keys.Curve) (w : Usize)
    (slot : Usize) (hl : bc.length ≤ Usize.max) (hw : w.val = curve.fieldBytes)
    (hb : Asn1Spec.BitStr .der .contextSpecific 1 (.prim ⟨.contextSpecific, 1⟩ bc) bits) :
    ∃ f, (do
        let f ← keys.Frame.new .ImplicitBits slot
        (bc.map (fun b => (⟨b.toBitVec⟩ : U8))).foldlM
          (fun f b => do
            let (r, f') ← keys.Frame.advance_byte f b
            ok { f' with result := r }) f) = ok f ∧
      ((keys.Frame.finish f = ok (.Ok ()) ∧
          keys.public_key_check 2#u8 w f.length f.second = ok (.Ok ())) ↔
        ∀ e, ¬ Keys.EcPublicMust (some curve) bits e) := by
  obtain ⟨f, hf, hr⟩ := read .ImplicitBits slot (bc.map octet) (by simpa using hl)
  refine ⟨f, hf, ?_⟩
  have hfb : curve.fieldBytes ≤ 66 := by cases curve <;> decide
  rw [public_key_check_ec_effect _ _ _ (by omega)]
  cases hb with
  | prim hc => exact point_core (Or.inr rfl) hr hc curve w hw

theorem public_key_check_ed25519 (w len : Usize) (x : U8) :
    keys.public_key_check 3#u8 w len x = ok (.Ok ()) ↔ len.val = 33 := by
  rw [public_key_check_curve_effect 3#u8 w len x (by decide)]
  by_cases h : len.val = 33 <;> simp [h]

theorem ed25519_public_key_rfc (bc : Asn1Spec.Bytes) (bits : List Bool) (w : Usize)
    (slot : Usize) (hl : bc.length ≤ Usize.max)
    (hb : Asn1Spec.BitStr .der .contextSpecific 1 (.prim ⟨.contextSpecific, 1⟩ bc) bits) :
    ∃ f, (do
        let f ← keys.Frame.new .ImplicitBits slot
        (bc.map (fun b => (⟨b.toBitVec⟩ : U8))).foldlM
          (fun f b => do
            let (r, f') ← keys.Frame.advance_byte f b
            ok { f' with result := r }) f) = ok f ∧
      ((keys.Frame.finish f = ok (.Ok ()) ∧
          keys.public_key_check 3#u8 w f.length f.second = ok (.Ok ())) ↔
        ∀ e, ¬ Keys.CurvePublicMust .ed25519 bits e) := by
  obtain ⟨f, hf, hr⟩ := read .ImplicitBits slot (bc.map octet) (by simpa using hl)
  refine ⟨f, hf, ?_⟩
  rw [public_key_check_ed25519]
  have hmust : (∀ e, ¬ Keys.CurvePublicMust .ed25519 bits e) ↔ bits.length = 256 := by
    constructor
    · intro h
      have := h .publicKeyFormat
      simp only [Keys.CurvePublicMust, Keys.CurveAlg.publicKeyLength, ne_eq, not_not] at this
      omega
    · intro h e; cases e <;> simp [Keys.CurvePublicMust, Keys.CurveAlg.publicKeyLength, h]
  rw [hmust]
  cases hb with
  | prim hc =>
  obtain ⟨bs⟩ := unpack_bitString hc
  have hr' : Read .ImplicitBits slot ((bs.unused :: bs.rest).map octet) f := by rw [← bs.eq]; exact hr
  have hlen : f.length.val = bs.rest.length + 1 := by simpa using hr'.length
  have hbitsLen : bits.length = min (8 * bs.rest.length - bs.unused.toNat) (8 * bs.rest.length) := by
    have h := congrArg List.length bs.bitsEq
    rw [List.length_take, octetBits_length] at h
    exact h
  rw [bits_fin (Or.inr rfl) hr', hlen, hbitsLen]
  have := bs.unused.toNat_lt
  have := bs.unusedLe
  by_cases hr0 : bs.rest = []
  · rw [hr0]; simp
  · have hrl : bs.rest.length ≥ 1 := by
      cases h : bs.rest with | nil => exact absurd h hr0 | cons _ _ => simp
    by_cases hu : bs.unused.toNat = 0
    · simp only [hr0, hu, ne_eq, not_true_eq_false, or_self, ↓reduceIte, true_and]; omega
    · simp only [hr0, hu, ne_eq, not_false_eq_true, or_true, ↓reduceIte, Result.ok.injEq,
        reduceCtorEq, false_and, false_iff]
      generalize bs.rest.length = R at hrl ⊢
      generalize bs.unused.toNat = U at hu ‹bs.unused.toNat ≤ 7› ⊢
      rw [Nat.min_def]
      split <;> omega

/-! ## RFC 8017 Appendix A.1.2: the RSA private key versions -/

theorem version_contents {c : List UInt8} (hc : Asn1Spec.IntegerContentOk c) :
    (Asn1Spec.twosComplement c = 0 ∨ Asn1Spec.twosComplement c = 1) ↔
      ∃ a, c = [a] ∧ a.toNat ≤ 1 := by
  obtain ⟨hne, hmin⟩ := hc
  match c, hne, hmin with
  | [a], _, _ =>
    have ha := a.toNat_lt
    simp only [Asn1Spec.twosComplement, Asn1Spec.bigEndian, List.foldl, List.length_singleton,
      List.cons.injEq, and_true, exists_eq_left']
    by_cases h : a.toNat ≥ 128 <;> (simp only [h, ↓reduceIte]; omega)
  | a :: b :: rest, _, hmin =>
    have hm := hmin a b rest rfl
    have ha := a.toNat_lt; have hb := b.toNat_lt
    have hge := be_ge (a.toNat * 256 + b.toNat) rest
    have hlt := be_lt 0 (a :: b :: rest)
    have hbe : Asn1Spec.bigEndian (a :: b :: rest) = be (a.toNat * 256 + b.toNat) rest := by
      simp [Asn1Spec.bigEndian, be, List.foldl]
    have hbe0 : be 0 (a :: b :: rest) = be (a.toNat * 256 + b.toNat) rest := by
      simp [be, List.foldl]
    simp only [Asn1Spec.twosComplement, hbe, List.cons.injEq, reduceCtorEq, and_false,
      false_and, exists_false, iff_false]
    have hpow : (2 : Nat) ^ (8 * (a :: b :: rest).length) = 256 ^ (a :: b :: rest).length := by
      rw [pow_mul]; norm_num
    have hcast : ((2 : Int) ^ (8 * (a :: b :: rest).length)) =
        ((256 ^ (a :: b :: rest).length : Nat) : Int) := by
      rw [← hpow]; push_cast; rfl
    rw [hbe0] at hlt
    generalize 256 ^ (a :: b :: rest).length = P at hlt hcast
    generalize be (a.toNat * 256 + b.toNat) rest = V at hge hlt ⊢
    by_cases h : a.toNat ≥ 128 <;> (simp only [h, ↓reduceIte, hcast]; omega)

/-! ## RFC 5958 Section 2: the OneAsymmetricKey version -/

theorem oak_version_mismatch (r : Asn1Spec.Rules) (k : Keys.RawOak) :
    Keys.OakMust r k .versionMismatch ↔ k.version = 0 ∧ k.publicKey ≠ none := by
  unfold Keys.OakMust
  have halg : ¬ Keys.AlgMust r k.privateKeyAlgorithm .versionMismatch := by simp [Keys.AlgMust]
  cases hc : Keys.classify k.privateKeyAlgorithm.algorithm <;>
    simp [halg, Keys.LayerMust, Keys.RsaKeyMust, Keys.EcKeyMust, Keys.EcPublicMust,
      Keys.CurveKeyMust, Keys.CurvePublicMust]

end KeysChecks
