import QuicProofs.Effect.ParamFacts

/-! # QUIC transport parameters against the QUIC RFC spec

`TransportParameter::read_from` (`src/quic.rs`) stated against the QUIC RFC
spec (`rfc/quic`, `QuicProtoSpec`) directly. A translated octet is the spec
octet with the same bits (`octs`); the octets of a span `sp` of the reader's
octets are `span r.bytes sp`. Both are notations and leave no constant
behind.

* `param_read_rfc`: every transport parameter `TransportParameter::read_from`
  reads is a parameter on the wire as RFC 9000 section 18 defines it
  (`QuicSpec.TransportParameterEnc`): the octets it passes are its ID and
  the length of its value, then the value. An integer parameter's value is
  one integer (`QuicSpec.IntegerValue`, section 18.2), a preferred_address
  value is the spec's encoding of the translated address
  (`QuicSpec.PreferredAddressEnc`, Figure 22), and any other value is the
  octets of its span. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic

namespace QuicParamRfc

set_option quotPrecheck false in
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

set_option quotPrecheck false in
local notation:max "span " bs:max sp:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8))
  (List.take (UScalar.val (fictionet_codec.parse.Span.«end» sp) -
      UScalar.val (fictionet_codec.parse.Span.start sp))
    (List.drop (UScalar.val (fictionet_codec.parse.Span.start sp)) (Slice.val bs)))

/-- RFC 9000 section 18: `TransportParameter::read_from` reads a transport
parameter on the wire, its value read as section 18.2 says. -/
theorem param_read_rfc (r : quic.wire.Reader) (h1 : r.at.val ≤ r.end.val)
    (h2 : r.end.val ≤ r.bytes.length) :
    quic.TransportParameter.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok p => r'.bytes = r.bytes ∧ r'.end = r.end ∧ r.at.val ≤ r'.at.val ∧
          r'.at.val ≤ r.end.val ∧
          ∃ V : QuicSpec.Bytes, QuicSpec.TransportParameterEnc p.id.value.val V
              (octs ((r.bytes.val.drop r.at.val).take (r'.at.val - r.at.val))) ∧
            match p.value with
            | .Number n => QuicSpec.IntegerValue n.value.val V
            | .Preferred a => QuicSpec.PreferredAddressEnc
                (QuicSpec.PreferredAddress.mk (octs a.ipv4.val) a.ipv4_port.val (octs a.ipv6.val)
                  a.ipv6_port.val (span r.bytes a.connection_id) (octs a.reset_token.val)) V
            | .Bytes sp => V = span r.bytes sp
      | .Err _ => True ⦄ := by
  have h : QuicReaderFacts.Ok' r := ⟨h1, h2⟩
  apply spec_mono (QuicParamFacts.param_took r h)
  rintro ⟨res, r'⟩ hres
  cases res with
  | Err e => trivial
  | Ok p =>
    obtain ⟨c, V, hp⟩ := hres
    have hc := QuicFrameFacts.took_bytes h hp.took
    have hlen : r'.at.val - r.at.val = c.length := by have := hp.took.at_eq; omega
    refine ⟨hp.took.bytes, hp.took.end_eq, by have := hp.took.at_eq; omega, ?_⟩
    refine ⟨hp.took.at_le, V, ?_, ?_⟩
    · rw [hlen, ← hc]
      exact hp.enc
    · have hm := hp.meaning
      cases hv : p.value <;> rw [hv] at hm <;> exact hm

end QuicParamRfc
