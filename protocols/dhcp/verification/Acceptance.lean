import RfcAcceptance
import DhcpRfc
import DhcpRfcCheck

/-! # RFC acceptance: the DHCP codec

The top theorems of `protocols/dhcp` (`DhcpRfc`), each checked against the
DHCP spec (`rfc/dhcp`, `DhcpProtoSpec`). Each mutant gives a wrong answer
that the spec rules out on the DHCPDISCOVER of the spec's examples
(`DhcpRfcCheck.discoverWire`), or on one small option area. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp

#rfc_acceptance DhcpRfc.decoder_rfc
  (witness := trivial)
  (mutant dhcp.decode := fun _ => ok (.Err .TooShort))
  (refutes := DhcpRfcCheck.tooShort_wrong _ (by
    simp only [DhcpRfcCheck.discover_length, ↓reduceDIte, Result.match.ok]))
  (pin := 8408077623028761332)

#rfc_acceptance DhcpRfc.conforms_rfc
  (witness := by
    obtain ⟨m, hm⟩ := DhcpRfcCheck.discover_conforms
    exact ⟨_, m, hm, trivial⟩)
  (mutant dhcp.decode := fun _ => ok (.Err .TooShort))
  (refutes := by
    intro h
    obtain ⟨m, hm⟩ := DhcpRfcCheck.discover_conforms
    have hv := h _ m hm
    simp only [DhcpRfcCheck.discover_length, ↓reduceDIte, Result.match.ok, reduceCtorEq] at hv)
  (pin := 17197138603244701922)

#rfc_acceptance DhcpRfc.decode_rfc
  (witness := ⟨DhcpRfcCheck.sl [], trivial⟩)
  (mutant dhcp.decode := fun _ => ok (.Err .TooShort))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h DhcpRfcCheck.discoverWire
    rw [Result.ok.injEq] at hr
    subst hr
    have hv' : Dhcp.decode (DhcpRfcCheck.discoverWire.val.map
        (fun x : U8 => (⟨UScalar.bv x⟩ : UInt8))) = .error .tooShort := hv
    rw [DhcpRfcCheck.discover_bytes] at hv'
    obtain ⟨rd, hd, -⟩ := DhcpRfcCheck.discover_read
    rw [hd] at hv'
    cases hv')
  (pin := 6112429519539191403)

#rfc_acceptance DhcpRfc.option_rfc
  (witness := by
    obtain ⟨m, hm⟩ := DhcpRfcCheck.discover_decoded
    exact ⟨_, DhcpRfcCheck.discoverWire, m, 53#u8, hm, le_refl _, trivial⟩)
  (mutant dhcp.option := fun _ _ _ out => ok (.Absent, out))
  (refutes := by
    intro h
    obtain ⟨m, hm⟩ := DhcpRfcCheck.discover_decoded
    obtain ⟨rd, r, out', hrd, ho, hv⟩ :=
      h DhcpRfcCheck.discoverWire DhcpRfcCheck.discoverWire m 53#u8 hm (le_refl _)
    rw [Result.ok.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    rw [DhcpRfcCheck.discover_bytes] at hrd
    have hv' : rd.msg.opts 53 = none := hv
    rw [(DhcpRfcCheck.discover_facts hrd).2.1] at hv'
    cases hv')
  (pin := 18093238214171226903)

#rfc_acceptance DhcpRfc.locate_rfc
  (witness := by
    obtain ⟨m, hm⟩ := DhcpRfcCheck.discover_decoded
    exact ⟨_, DhcpRfcCheck.discoverWire, m, DhcpRfcCheck.emptyIndex, 53#u8, hm, le_refl _, trivial⟩)
  (mutant dhcp.locate := fun _ _ _ _ out => ok (.Absent, out))
  (refutes := by
    intro h
    obtain ⟨m, hm⟩ := DhcpRfcCheck.discover_decoded
    obtain ⟨rd, idx', r, out', hrd, -, -, hl, hv⟩ := h DhcpRfcCheck.discoverWire
      DhcpRfcCheck.discoverWire m DhcpRfcCheck.emptyIndex 53#u8 hm (le_refl _)
    rw [Result.ok.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    rw [DhcpRfcCheck.discover_bytes] at hrd
    have hv' : rd.msg.opts 53 = none := hv
    rw [(DhcpRfcCheck.discover_facts hrd).2.1] at hv'
    cases hv')
  (pin := 10841075074132469246)

#rfc_acceptance DhcpRfc.direction_rfc
  (witness := by
    obtain ⟨m, hm⟩ := DhcpRfcCheck.discover_decoded
    exact ⟨_, m, hm, trivial⟩)
  (mutant dhcp.Message.direction_ok := fun _ => ok false)
  (refutes := by
    intro h
    obtain ⟨m, hm⟩ := DhcpRfcCheck.discover_decoded
    obtain ⟨rd, v, hrd, hv, hvi⟩ := h DhcpRfcCheck.discoverWire m hm
    rw [Result.ok.injEq] at hv
    subst hv
    rw [DhcpRfcCheck.discover_bytes] at hrd
    rw [(DhcpRfcCheck.discover_facts hrd).1] at hvi
    simp at hvi)
  (pin := 3570095825320547236)

#rfc_acceptance DhcpRfc.flags_rfc
  (witness := by
    obtain ⟨m, hm⟩ := DhcpRfcCheck.discover_decoded
    exact ⟨_, m, hm, trivial⟩)
  (mutant dhcp.Header.broadcast := fun _ => ok false)
  (refutes := by
    intro h
    obtain ⟨m, hm⟩ := DhcpRfcCheck.discover_decoded
    obtain ⟨rd, r, hrd, hb, -⟩ := h DhcpRfcCheck.discoverWire m hm
    rw [Result.ok.injEq] at hb
    rw [DhcpRfcCheck.discover_bytes] at hrd
    rw [(DhcpRfcCheck.discover_facts hrd).2.2] at hb
    cases hb)
  (pin := 17761071438673371340)

#rfc_acceptance DhcpRfc.scan_rfc
  (witness := ⟨DhcpRfcCheck.sl [], 0#usize, 0#usize, le_refl _, by simp, trivial⟩)
  (mutant dhcp.scan := fun _ _ _ => ok dhcp.Area.START)
  (refutes := by
    intro h
    obtain ⟨a, ha, hstop, -⟩ := h (DhcpRfcCheck.sl [255#u8]) 0#usize 1#usize (by simp) (by simp)
    rw [Result.ok.injEq] at ha
    subst ha
    have hs : (Dhcp.scan [255]).stop = .ended [] := by decide +kernel
    change dhcp.Area.stop dhcp.Area.START = ok (match (Dhcp.scan [255]).stop with
      | .ended _ => dhcp.Stop.Ended
      | .unterminated => .Unterminated
      | .overrun => .Overrun) at hstop
    rw [hs, DhcpDerived.stop_spec] at hstop
    simp [dhcp.Area.START] at hstop)
  (pin := 2215122425132279067)

#rfc_acceptance DhcpRfc.message_type_rfc
  (witness := ⟨0#u8, trivial⟩)
  (mutant dhcp.MessageType.of := fun _ => ok none)
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h 1#u8
    rw [Result.ok.injEq] at hr
    subst hr
    revert hv
    decide)
  (pin := 7118477159108363756)

#rfc_acceptance DhcpRfc.from_client_rfc
  (witness := ⟨.Discover, trivial⟩)
  (mutant dhcp.MessageType.from_client := fun _ => ok false)
  (refutes := by
    intro h
    have hv := h .Discover
    rw [Result.ok.injEq] at hv
    revert hv
    decide)
  (pin := 5268593669406898880)

#rfc_acceptance DhcpRfc.overload_rfc
  (witness := ⟨.None, trivial⟩)
  (mutant dhcp.Overload.file := fun _ => ok false)
  (refutes := by
    intro h
    have hv := (h .File).1
    rw [Result.ok.injEq] at hv
    revert hv
    decide)
  (pin := 437097333987414617)

/- Part 1, the wire format, is covered on the decoding side: the decoder
contract and the reading of each part. The crate has no encoder (it parses
payloads and writes no message), so the encoder contract and the encoding
rules of the ENCODING part are not covered: `EncoderCorrect`,
`EncodingShould`, `EncodeOk`, `ReplyOk`, `PadsAfterEnd`, `TextNulFree`,
`Whole`, `SplitsOnlyForced`, `InRequestedOrder`, `ServerOrderMust`,
`ServerBytesMust` and `DatagramSizeOk`. The crate hands on option values
as octets and reads no typed value except options 52 and 53, so
`Kind.decode` and `Kind.lengthOk` are not covered. Parts 2 and 3 (what each
message must carry, and where it goes) are rules on the messages an engine
sends, which no function of this crate builds. -/
#rfc_coverage (spec := DhcpProtoSpec)
  Dhcp.DecoderCorrect => DhcpRfc.decoder_rfc
  Dhcp.Violates => DhcpRfc.decoder_rfc
  Dhcp.lenOk => DhcpRfc.decoder_rfc
  Dhcp.ExtraInsts => DhcpRfc.decoder_rfc
  Dhcp.scanOverloaded => DhcpRfc.decoder_rfc
  Dhcp.textField => DhcpRfc.decoder_rfc
  Dhcp.OverloadIs => DhcpRfc.decode_rfc
  Dhcp.overloadOf => DhcpRfc.decode_rfc
  Dhcp.Message.msgType => DhcpRfc.decode_rfc
  Dhcp.Conforms => DhcpRfc.conforms_rfc
  Dhcp.decode => DhcpRfc.decode_rfc
  Dhcp.scan => DhcpRfc.scan_rfc
  Dhcp.collect => DhcpRfc.scan_rfc
  Dhcp.MessageType.ofCode => DhcpRfc.message_type_rfc
  Dhcp.MessageType.fromClient => DhcpRfc.from_client_rfc
  Dhcp.usesFile => DhcpRfc.overload_rfc
  Dhcp.usesSname => DhcpRfc.overload_rfc
  Dhcp.Kind.decode => not covered
  Dhcp.Kind.lengthOk => not covered
  Dhcp.EncoderCorrect => not covered
  Dhcp.EncodingShould => not covered
  Dhcp.EncodeOk => not covered
  Dhcp.ReplyOk => not covered
  Dhcp.PadsAfterEnd => not covered
  Dhcp.TextNulFree => not covered
  Dhcp.Whole => not covered
  Dhcp.SplitsOnlyForced => not covered
  Dhcp.InRequestedOrder => not covered
  Dhcp.ServerOrderMust => not covered
  Dhcp.ServerBytesMust => not covered
  Dhcp.DatagramSizeOk => not covered
  Dhcp.ClientSendMust => not covered
  Dhcp.ClientSendShould => not covered
  Dhcp.ClientSessionMust => not covered
  Dhcp.ClientIdTypeShould => not covered
  Dhcp.VendorClassShould => not covered
  Dhcp.ClientDestOk => not covered
  Dhcp.ReplyDestOk => not covered
  Dhcp.ServerSendMust => not covered
  Dhcp.ServerSendShould => not covered
  Dhcp.ServerAddressMust => not covered
  Dhcp.ServerParamsMust => not covered
  Dhcp.ServerTimesMust => not covered
  Dhcp.PreferenceOrderShould => not covered
  Dhcp.StaticRouteOrderShould => not covered
  Dhcp.VendorReplyShould => not covered
  Dhcp.VendorEncapsulationShould => not covered
  Dhcp.FieldContent.altOf => not covered
  Dhcp.Req.mustHold => not covered
  Dhcp.Req.shouldHold => not covered
