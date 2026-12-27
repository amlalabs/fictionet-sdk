import QuicProofs.Effect.ParamWrite
import QuicProofs.Top.ParamRfc

/-! # Transport parameters written against the QUIC RFC spec

`TransportParameter::write_to` (`src/quic.rs`) stated against the QUIC RFC
spec (`rfc/quic`, `QuicProtoSpec`) directly. A translated octet is the spec
octet with the same bits (`octs`); the octets of a span `sp` of the source
octets `bytes` are `span bytes sp`. Both are notations and leave no
constant behind.

* `param_write_rfc`: every transport parameter `TransportParameter::write_to`
  writes is a transport parameter on the wire (`QuicSpec.TransportParameterEnc`,
  RFC 9000 section 18: its ID, the length of its value, the value), written
  at the writer's position and nowhere else, its value as section 18.2
  says: an integer parameter one integer (`QuicSpec.IntegerValue`), the
  preferred address in its layout (`QuicSpec.PreferredAddressEnc`), any other
  the octets of its span. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic QuicReaderFacts QuicFrameFacts
  QuicWriterFacts QuicWriteFacts

namespace QuicParamWriteRfc

set_option quotPrecheck false in
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

set_option quotPrecheck false in
local notation:max "span " bs:max sp:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8))
  (List.take (UScalar.val (fictionet_codec.parse.Span.«end» sp) -
      UScalar.val (fictionet_codec.parse.Span.start sp))
    (List.drop (UScalar.val (fictionet_codec.parse.Span.start sp)) (Slice.val bs)))

theorem head_wrote (w : quic.wire.Writer) (x : quic.PreferredHead) :
    quic.wire.Writer.put quic.PreferredHead.Insts.Fictionet_pzFromBytes
      quic.PreferredHead.Insts.Fictionet_pzIntoBytesArrayU825 w x ⦃ res w' _ =>
      match res with
      | .Ok _ => Wrote w w' (quic.PreferredHead.bytes x)
      | .Err _ => True ⦄ :=
  QuicParamWriteEffect.head_wrote w x

/-- RFC 9000 section 18: `TransportParameter::write_to` writes, at the
writer's position and nowhere else, a transport parameter on the wire whose
ID is the translated parameter's and whose value is its value as section
18.2 says. -/
theorem param_write_rfc (p : quic.TransportParameter) (bytes : Slice U8) (w : quic.wire.Writer)
    (hw : w.at.val ≤ w.out.length) :
    quic.TransportParameter.Insts.Fictionet_proto_quicQuicWireWire.write_to p bytes w ⦃ res w' _ =>
      match res with
      | .Ok _ => w'.out.length = w.out.length ∧ w.at.val ≤ w'.at.val ∧
          w'.out.val.take w.at.val = w.out.val.take w.at.val ∧
          w'.out.val.drop w'.at.val = w.out.val.drop w'.at.val ∧
          ∃ V : QuicSpec.Bytes, QuicSpec.TransportParameterEnc p.id.value.val V
              (octs ((w'.out.val.drop w.at.val).take (w'.at.val - w.at.val))) ∧
            match p.value with
            | .Number n => QuicSpec.IntegerValue n.value.val V
            | .Preferred a => QuicSpec.PreferredAddressEnc
                (QuicSpec.PreferredAddress.mk (octs a.ipv4.val) a.ipv4_port.val (octs a.ipv6.val)
                  a.ipv6_port.val (span bytes a.connection_id) (octs a.reset_token.val)) V
            | .Bytes sp => V = span bytes sp
      | .Err _ => True ⦄ := by
  apply spec_mono (QuicParamWriteEffect.param_write_spec p bytes w (by simpa [WOk, Slice.length] using hw))
  rintro ⟨res, w', b⟩ hres
  cases res with
  | Err e => trivial
  | Ok u =>
    obtain ⟨d, V, hpw⟩ := hres
    have wf := wrote_facts hpw.wrote
    refine ⟨wf.len_eq, wf.at_le, wf.take_eq, ?_⟩
    refine ⟨wf.drop_eq, V, ?_, ?_⟩
    · rw [wf.written]
      exact hpw.enc
    · have hm := hpw.meaning
      cases hv : p.value <;> rw [hv] at hm <;> exact hm

end QuicParamWriteRfc
