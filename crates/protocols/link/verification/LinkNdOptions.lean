import FictionetProtoLink
import LinkNdFacts
import CodecMeaning.Pull
import LinkNdKinds
import LinkWire.Constants

open Aeneas Aeneas.Std Result
open fictionet_proto_link
open CodecMeaning

namespace LinkNdOptions

def optionNumber : ndp.NdOption → Nat
  | .SourceLinkLayer _ => Link.Nd.optSourceLinkAddr
  | .TargetLinkLayer _ => Link.Nd.optTargetLinkAddr
  | .PrefixInformation _ => Link.Nd.optPrefixInfo
  | .RedirectedHeader _ => Link.Nd.optRedirectedHeader
  | .Mtu _ => Link.Nd.optMtu
  | .Unknown kind _ => kind.val

theorem option_type_spec (o : ndp.NdOption) :
    ∃ t, ndp.option_type o = ok t ∧ t.val = optionNumber o := by
  cases o <;> refine ⟨_, rfl, ?_⟩ <;>
    simp [optionNumber, LinkWire.option_source_link_layer_eq, LinkWire.option_target_link_layer_eq,
      LinkWire.option_prefix_information_eq, LinkWire.option_redirected_header_eq, LinkWire.option_mtu_eq,
      Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr, Link.Nd.optPrefixInfo,
      Link.Nd.optRedirectedHeader, Link.Nd.optMtu]

theorem option_shape_spec (kind units : U8) :
    ndp.option_shape kind units = ok (decide (LinkNdFacts.LengthForm kind.val units.val)) := by
  unfold ndp.option_shape
  split <;>
    simp_all [LinkNdFacts.LengthForm, Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr,
      Link.Nd.optMtu, Link.Nd.optPrefixInfo, UScalar.eq_equiv, uscalar_mk_val]

/-- Every call returns normally. Zero units discard every message;
incompatible nonzero lengths discard only when the message uses the type. -/
theorem receive_option_spec (h : ndp.Header) (kind units : U8) :
    ndp.receive_option h kind units = ok
      (if units.val = 0 then .Err .OptionLength
       else if LinkNdFacts.LengthForm kind.val units.val then .Ok true
       else if ((headerKind h).usesWithNonce true).contains kind.val then .Err .OptionLength
       else .Ok false) := by
  simp [ndp.receive_option, option_shape_spec, uses_option_spec, UScalar.eq_equiv]
  split_ifs <;> simp_all

theorem unused_option_retained (h : ndp.Header) (kind units : U8)
    (hn : units.val ≠ 0) (hu : kind.val ∉ (headerKind h).usesWithNonce true) :
    ∃ keep, ndp.receive_option h kind units = ok (.Ok keep) := by
  rw [receive_option_spec]
  by_cases hs : LinkNdFacts.LengthForm kind.val units.val
  · exact ⟨true, by simp [hn, hs]⟩
  · exact ⟨false, by simp [hn, hs, hu]⟩

/-- A length-based discard of a nonzero framed option selects an option
the spec permits discarding: it is used and unusable on Ethernet. -/
theorem rejected_length_unusable (h : ndp.Header) (kind units : U8)
    (body : Link.Bytes) (hn : units.val ≠ 0) (hb : body.length = 8 * units.val - 2)
    (hr : ndp.receive_option h kind units = ok (.Err .OptionLength)) :
    kind.val ∈ (headerKind h).usesWithNonce true ∧
      Link.Nd.unusableOnEthernet (Link.Nd.interpret ⟨kind.val, units.val, body⟩) = true := by
  rw [receive_option_spec] at hr
  have hs : ¬ LinkNdFacts.LengthForm kind.val units.val := by
    intro hs
    simp [hn, hs] at hr
  have hu : kind.val ∈ (headerKind h).usesWithNonce true := by
    by_contra hu
    simp [hn, hs, hu] at hr
  exact ⟨hu, LinkNdFacts.incompatible_length_unusable ⟨kind.val, units.val, body⟩
    (Nat.pos_of_ne_zero hn) hb hs⟩

theorem ignore_open (label : fictionet_codec.view.Name) (span : fictionet_codec.parse.Span) :
    ndp.Ignore.Insts.Fictionet_codecViewView.open () label span = ok () := rfl

theorem ignore_field (label : fictionet_codec.view.Name) (span : fictionet_codec.parse.Span)
    (v : fictionet_codec.view.Value) :
    ndp.Ignore.Insts.Fictionet_codecViewView.field () label span v = ok () := rfl

theorem ignore_close : ndp.Ignore.Insts.Fictionet_codecViewView.close () = ok () := rfl

end LinkNdOptions
