import FictionetProtoAsn1
import FictionetProtoKeys
import FictionetProtoX509

open Aeneas Aeneas.Std Result
open fictionet_proto_asn1 fictionet_proto_keys fictionet_proto_x509

namespace Pki

private theorem zero_add_one : Usize.checked_add 0#usize 1#usize = some 1#usize := by
  have h : System.Platform.numBits ≠ 0 := UScalarTy.numBits_nonzero .Usize
  change Option.ofResult (UScalar.add 0#usize 1#usize) = some 1#usize
  simp [UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
    Option.ofResult, h]

/-- X.690 section 8.2.1: a BOOLEAN is primitive in both BER and DER. -/
theorem boolean_form (constructed : Bool) (rules : asn1.Rules) :
    asn1.Tag.check ⟨.Universal, constructed, 1#u32⟩ rules =
      ok (if constructed then .Err .Constructed else .Ok ()) := by
  cases constructed <;>
    simp [asn1.Tag.check, asn1.Class.Insts.CoreCmpPartialEqClass.eq, UScalar.ofNatCore]

/-- X.690 sections 8.9.1 and 8.11.1: SEQUENCE and SET are constructed. -/
theorem sequence_set_form (number : U32) (constructed : Bool) (rules : asn1.Rules)
    (hn : number = 16#u32 ∨ number = 17#u32) :
    asn1.Tag.check ⟨.Universal, constructed, number⟩ rules =
      ok (if constructed then .Ok () else .Err .Primitive) := by
  rcases hn with rfl | rfl <;> cases constructed <;> cases rules <;>
    simp [asn1.Tag.check, asn1.Tag.string,
      asn1.Class.Insts.CoreCmpPartialEqClass.eq, asn1.Rules.Insts.CoreCmpPartialEqRules.eq,
      asn1.Rules.read_discriminant, UScalar.ofNatCore]
  all_goals simp only [UScalar.val]
  all_goals simp

/-- X.690 section 10.2: DER OCTET STRING uses the primitive form. -/
theorem der_octets_form (constructed : Bool) :
    asn1.Tag.check ⟨.Universal, constructed, 4#u32⟩ .Der =
      ok (if constructed then .Err .Constructed else .Ok ()) := by
  cases constructed <;>
    simp [asn1.Tag.check, asn1.Tag.string,
      asn1.Class.Insts.CoreCmpPartialEqClass.eq, asn1.Rules.Insts.CoreCmpPartialEqRules.eq,
      asn1.Rules.read_discriminant, UScalar.ofNatCore]

/-- X.690 section 8.7.1: BER OCTET STRING permits both forms. -/
theorem ber_octets_form (constructed : Bool) :
    asn1.Tag.check ⟨.Universal, constructed, 4#u32⟩ .Ber = ok (.Ok ()) := by
  cases constructed <;>
    simp [asn1.Tag.check, asn1.Class.Insts.CoreCmpPartialEqClass.eq,
      asn1.Rules.Insts.CoreCmpPartialEqRules.eq, asn1.Rules.read_discriminant,
      UScalar.ofNatCore]

/-- X.690 section 8.1: end rejects a partially read identifier or length. -/
theorem header_end (s : asn1.GetHeader) :
    asn1.GetHeader.Insts.Fictionet_codecParseParseHeaderError.end s =
      ok (if s.phase = 0#u8 ∨ s.phase = 3#u8 then .Ok () else .Err .Truncated, s) := by
  rcases s with ⟨rules, ⟨bits⟩, tag, number, length, octets, out⟩
  simp [asn1.GetHeader.Insts.Fictionet_codecParseParseHeaderError.end, UScalar.ofNatCore]
  split <;> simp_all [← BitVec.toNat_inj]

/-- RFC 7468 section 2: end accepts idle and closed states, and rejects
unfinished states. Matching labels remains the caller's check. -/
theorem pem_end (s : x509.PemBlocks) :
    x509.PemBlocks.Insts.Fictionet_codecParseParsePemEventError.end s =
      ok (if s.state = 0#u8 ∨ s.state = 3#u8 then .Ok () else .Err .Pem, s) := by
  by_cases h : s.state = 0#u8 <;> by_cases h' : s.state = 3#u8 <;>
    simp [x509.PemBlocks.Insts.Fictionet_codecParseParsePemEventError.end, h, h']

/-- RFC 5958 section 2, RFC 5915 section 3, RFC 8017 appendix A.1.2:
each private-key sequence begins with a primitive INTEGER version. -/
theorem key_version_field (s : keys.Frame) (constructed : Bool) (number : U32)
    (hk : s.kind = .PrivateKeyInfo ∨ s.kind = .EcPrivateKey ∨ s.kind = .RsaPrivateKey)
    (hn : s.next = 0#usize) :
    keys.Frame.child s ⟨.Universal, constructed, number⟩ =
      if constructed || number != 2#u32
      then ok (.Err .Shape, s)
      else ok (.Ok (.Version, 0#usize), { s with next := 1#usize }) := by
  rcases hk with hk | hk | hk <;> cases constructed <;> by_cases h : number = 2#u32 <;>
    have h' : (2#u32 = number) ↔ number = 2#u32 := eq_comm
  all_goals
    simp [keys.Frame.child, hk, hn, h, h', keys.Kind.tag, asn1.Tag.INTEGER,
      asn1.Tag.universal, core.option.Option.is_some_and,
      keys.Frame.child.closure.Insts.CoreOpsFunctionFnOnceTupleTagBool.call_once,
      core.cmp.PartialEq.ne.trait_default, asn1.Tag.Insts.CoreCmpPartialEqTag.eq,
      core.cmp.PartialEq.ne.default, asn1.Class.Insts.CoreCmpPartialEqClass.eq,
      zero_add_one, lift, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch]

/-- RFC 5958 section 2, RFC 5915 section 3, RFC 8017 appendix A.1.2:
the version field rejects every non-universal tag class. -/
theorem key_version_class (s : keys.Frame) (tag : asn1.Tag)
    (hk : s.kind = .PrivateKeyInfo ∨ s.kind = .EcPrivateKey ∨ s.kind = .RsaPrivateKey)
    (hn : s.next = 0#usize) (hc : tag.class ≠ .Universal) :
    keys.Frame.child s tag = ok (.Err .Shape, s) := by
  rcases tag with ⟨c, constructed, number⟩
  cases c <;> simp only at hc
  all_goals
    rcases hk with hk | hk | hk <;> cases constructed <;>
      by_cases h : number = 2#u32 <;>
      simp_all [keys.Frame.child, keys.Kind.tag, asn1.Tag.INTEGER,
        asn1.Tag.universal, core.option.Option.is_some_and,
        keys.Frame.child.closure.Insts.CoreOpsFunctionFnOnceTupleTagBool.call_once,
        core.cmp.PartialEq.ne.trait_default, asn1.Tag.Insts.CoreCmpPartialEqTag.eq,
        core.cmp.PartialEq.ne.default, asn1.Class.Insts.CoreCmpPartialEqClass.eq,
        asn1.Class.read_discriminant]

/-- RFC 5280 section 4.2.1.6: all nine GeneralName alternatives have
the prescribed primitive or constructed form. -/
theorem general_name_forms (number : U32) (constructed : Bool) (hn : number.val ≤ 8) :
    x509.accepts .GeneralName ⟨.ContextSpecific, constructed, number⟩ false =
      ok (constructed == decide (number.val = 0 ∨ number.val = 3 ∨
        number.val = 4 ∨ number.val = 5)) := by
  have h : number = 0#u32 ∨ number = 1#u32 ∨ number = 2#u32 ∨
      number = 3#u32 ∨ number = 4#u32 ∨ number = 5#u32 ∨
      number = 6#u32 ∨ number = 7#u32 ∨ number = 8#u32 := by scalar_tac
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases constructed <;>
    simp [x509.accepts, asn1.Class.Insts.CoreCmpPartialEqClass.eq,
      asn1.Class.read_discriminant, UScalar.ofNatCore]
  all_goals simp only [UScalar.val]
  all_goals simp

/-- RFC 5280 section 4.2.1.6: a GeneralName choice tag above eight is rejected. -/
theorem general_name_number (number : U32) (constructed : Bool) (hn : 8 < number.val) :
    x509.accepts .GeneralName ⟨.ContextSpecific, constructed, number⟩ false = ok false := by
  have h : ¬number ≤ 8#u32 := by scalar_tac
  simp [x509.accepts, asn1.Class.Insts.CoreCmpPartialEqClass.eq,
    asn1.Class.read_discriminant, h]

/-- RFC 5280 section 4.2.1.6: GeneralName choices use context-specific tags. -/
theorem general_name_class (tag : asn1.Tag) (hc : tag.class ≠ .ContextSpecific) :
    x509.accepts .GeneralName tag false = ok false := by
  rcases tag with ⟨c, constructed, number⟩
  cases c <;> simp_all [x509.accepts, asn1.Class.Insts.CoreCmpPartialEqClass.eq,
    asn1.Class.read_discriminant]

/-- List insertion at its configured bound rejects without changing any state. -/
theorem list_limit (s : x509.Frame) (tag : asn1.Tag) (kind : x509.Kind)
    (required : Option asn1.Tag) (limit : Usize) (h : limit ≤ s.count) :
    x509.Frame.item s tag kind required limit = ok (.Err .Limit, s) := by
  simp [x509.Frame.item, h]

/-- Bookkeeping for the INTEGER fields in RFC 8017 appendix A.1.2.
The byte transition returns on every byte and every counter,
including an exhausted counter. It retains the first two octets and whether
any nonzero octet has appeared. -/
theorem integer_byte_total (s : keys.Frame) (byte : U8) (hk : s.kind = .Integer) :
    ∃ r s', keys.Frame.byte s byte = ok (r, s') ∧
      s'.first = (if s.length = 0#usize then byte else s.first) ∧
      s'.second = (if s.length = 1#usize then byte else s.second) ∧
      s'.nonzero = (s.nonzero || byte != 0#u8) := by
  unfold keys.Frame.byte
  simp [hk, keys.Kind.Insts.CoreCmpPartialEqKind.eq, keys.Kind.read_discriminant]
  cases h : Usize.checked_add s.length 1#usize <;>
    by_cases h0 : s.length = 0#usize <;> by_cases h1 : s.length = 1#usize <;>
    simp [h0, h1, lift, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end Pki

#print axioms Pki.boolean_form
#print axioms Pki.sequence_set_form
#print axioms Pki.der_octets_form
#print axioms Pki.ber_octets_form
#print axioms Pki.header_end
#print axioms Pki.pem_end
#print axioms Pki.key_version_field
#print axioms Pki.key_version_class
#print axioms Pki.general_name_forms
#print axioms Pki.general_name_number
#print axioms Pki.general_name_class
#print axioms Pki.list_limit
#print axioms Pki.integer_byte_total
