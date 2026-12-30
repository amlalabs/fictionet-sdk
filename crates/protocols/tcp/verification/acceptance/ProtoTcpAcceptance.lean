import RfcAcceptance
import TcpSegment
import TcpSegmentCheck
import TcpOptionRfc

/-! # RFC acceptance: the TCP segment codec

The top theorems of `crates/protocols/tcp/src/segment.rs` (`TcpSegment`) and of
the option emitter of `crates/protocols/tcp/src/tcp.rs` (`TcpOptionRfc`), each
checked against the TCP spec (`rfc/tcp`, `TcpProtoSpec`). Each mutant
gives a wrong answer that the spec rules out on one concrete input: twenty
zero octets, whose Data Offset of zero the spec refuses (RFC 9293 section
3.1), a valid SYN with no MSS option, an empty option area, or a header
with no options and no payload, which the spec can send. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_tcp TcpSegmentCheck

#rfc_acceptance TcpSegmentRfc.options_rfc
  (witness := ⟨sl [], by simp [sl], trivial⟩)
  (mutant segment.options := fun _ => ok (.Err .NonZeroPadding))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h (sl []) (by simp [sl])
    rw [Result.ok.injEq] at hr
    subst hr
    revert hv
    simp [TcpProtoSpec.parseOptions])
  (pin := 16265007887406097536)

#rfc_acceptance TcpSegmentRfc.decode_rfc
  (witness := ⟨v4, sl [], trivial⟩)
  (mutant segment.decode := fun _ _ => ok (.Err .TooShort))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h v4 (sl (List.replicate 20 0#u8))
    rw [Result.ok.injEq] at hr
    subst hr
    revert hv
    simp [v4, TcpProtoSpec.decode, TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt, TcpProtoSpec.fixedHeaderLen,
      TcpProtoSpec.maxSegmentLen])
  (pin := 6449713436035100581)

#rfc_acceptance TcpSegmentRfc.decode_as_received_rfc
  (witness := ⟨v4, sl [], trivial⟩)
  (mutant segment.decode := fun _ _ => ok (.Err .TooShort))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h v4 (sl (List.replicate 20 0#u8))
    rw [Result.ok.injEq] at hr
    subst hr
    revert hv
    simp [TcpProtoSpec.Received, TcpProtoSpec.HasError, TcpProtoSpec.fixedHeaderLen])
  (pin := 3480393964560493233)

-- Prove the refutation for both readers against the same statement.
#rfc_acceptance TcpSegmentRfc.decode_received_rfc
  (witness := ⟨synNet, synBytes, trivial⟩)
  (mutant segment.decode_received := WrongReader.read .tooShort)
  (refutes := by
    generalize WrongReader.tooShort = reader
    cases reader with
    | tooShort =>
      intro h
      obtain ⟨r, hr, hv⟩ := h v4 (sl (List.replicate 20 0#u8))
      rw [WrongReader.read, Result.ok.injEq] at hr
      subst hr
      revert hv
      simp [TcpProtoSpec.Received, TcpProtoSpec.HasError, TcpProtoSpec.fixedHeaderLen]
    | inventsMss =>
      intro h
      obtain ⟨r, hr, hv⟩ := h synNet synBytes
      rw [WrongReader.read, Result.ok.injEq] at hr
      subst hr
      obtain ⟨seg, received, -, -, mss, -⟩ := hv
      have eq := (TcpProtoSpec.Wire.received_accept_iff_decode _ _ _ seg syn_decodes).mp received
      subst seg
      change some (1460 : Nat) = none at mss
      cases mss)
  (pin := 3788898645807808931)

#rfc_acceptance TcpSegmentRfc.encode_with_rfc
  (witness := ⟨v4, bare, sl [], sl [], [], by simp [sl, TcpProtoSpec.WireRoundTrip.optionBytes], by simp, trivial⟩)
  (mutant segment.encode_with := fun _ _ _ _ => ok none)
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h v4 bare (sl []) (sl []) [] (by simp [sl, TcpProtoSpec.WireRoundTrip.optionBytes])
      (by simp)
    rw [Result.ok.injEq] at hr
    subst hr
    revert hv
    simp [bare, noOptions, v4, TcpProtoSpec.WireRoundTrip.OptionsEncodable, TcpProtoSpec.WireRoundTrip.optionAreaOf,
      TcpProtoSpec.WireRoundTrip.optionBytes, TcpProtoSpec.fixedHeaderLen, TcpProtoSpec.maxSegmentLen])
  (pin := 15130655880274445984)

#rfc_acceptance TcpSegmentRfc.encode_rfc
  (witness := ⟨v4, bare, sl [], trivial⟩)
  (mutant segment.encode := fun _ _ _ => ok none)
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h v4 bare (sl [])
    rw [Result.ok.injEq] at hr
    subst hr
    revert hv
    simp [bare, noOptions, v4, TcpProtoSpec.WireRoundTrip.OptionsEncodable, TcpProtoSpec.WireRoundTrip.optionAreaOf,
      TcpProtoSpec.WireRoundTrip.optionBytes, TcpProtoSpec.fixedHeaderLen, TcpProtoSpec.maxSegmentLen])
  (pin := 8085841394720960871)

#rfc_acceptance TcpSegmentRfc.write_rfc
  (witness := ⟨v4, bare, sl [], 20#usize, sl [], [], by simp [sl, TcpProtoSpec.WireRoundTrip.optionBytes],
    by simp, trivial⟩)
  (mutant segment.write := fun _ _ _ _ octets => ok (false, octets))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h v4 bare (sl []) 20#usize (sl (List.replicate 20 0#u8)) []
      (by simp [sl, TcpProtoSpec.WireRoundTrip.optionBytes]) (by simp)
    rw [Result.ok.injEq] at hr
    subst hr
    revert hv
    simp [bare, noOptions, v4, sl, TcpProtoSpec.WireRoundTrip.OptionsEncodable,
      TcpProtoSpec.WireRoundTrip.optionAreaOf, TcpProtoSpec.WireRoundTrip.optionBytes,
      TcpProtoSpec.fixedHeaderLen, TcpProtoSpec.maxSegmentLen])
  (pin := 2217700589095953294)

#rfc_acceptance TcpSegmentRfc.begin_seal_rfc
  (witness := ⟨v4, bare, sl [], sl (List.replicate 20 0#u8), sl [], [],
    by simp [sl, TcpProtoSpec.WireRoundTrip.optionBytes], by simp, trivial⟩)
  (mutant segment.begin := fun _ _ _ header _ => ok (none, header))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h v4 bare (sl []) (sl (List.replicate 20 0#u8)) (sl []) []
      (by simp [sl, TcpProtoSpec.WireRoundTrip.optionBytes]) (by simp)
    rw [Result.ok.injEq] at hr
    subst hr
    revert hv
    simp [bare, noOptions, v4, sl, TcpProtoSpec.WireRoundTrip.OptionsEncodable,
      TcpProtoSpec.WireRoundTrip.optionAreaOf, TcpProtoSpec.WireRoundTrip.optionBytes,
      TcpProtoSpec.fixedHeaderLen, TcpProtoSpec.maxSegmentLen])
  (pin := 10220389565834097230)

#rfc_acceptance TcpOptionRfc.option_emitter_rfc
  (witness := ⟨.End, sl [], trivial⟩)
  (mutant tcp.TcpOption.emitter := fun _ _ => ok (.Err .Value))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h .End (sl [])
    rw [Result.ok.injEq] at hr
    subst hr
    exact hv)
  (pin := 14189377234932723328)

#rfc_coverage (spec := TcpWireSpec, TcpProtoSpec.WireRoundTrip)
  TcpProtoSpec.decode => TcpSegmentRfc.decode_rfc
  TcpProtoSpec.parseHeader => TcpSegmentRfc.decode_rfc
  TcpProtoSpec.Flags.ofNat => TcpSegmentRfc.decode_rfc
  TcpProtoSpec.headerLen => TcpSegmentRfc.decode_rfc
  TcpProtoSpec.optionArea => TcpSegmentRfc.decode_rfc
  TcpProtoSpec.payload => TcpSegmentRfc.decode_rfc
  TcpProtoSpec.maxSegmentLen => TcpSegmentRfc.decode_rfc
  TcpProtoSpec.pseudoHeader => TcpSegmentRfc.decode_rfc
  TcpProtoSpec.zeroChecksumField => TcpSegmentRfc.decode_rfc
  TcpProtoSpec.computedChecksum => TcpSegmentRfc.decode_rfc
  TcpProtoSpec.onesEq => TcpSegmentRfc.decode_rfc
  TcpProtoSpec.checksumOk => TcpSegmentRfc.decode_rfc
  TcpProtoSpec.parseOptions => TcpSegmentRfc.options_rfc
  TcpProtoSpec.lengthRule => TcpSegmentRfc.options_rfc
  TcpProtoSpec.wrongLength => TcpSegmentRfc.options_rfc
  TcpProtoSpec.sackBlocks => TcpSegmentRfc.options_rfc
  TcpProtoSpec.decodeOption => TcpSegmentRfc.options_rfc
  TcpProtoSpec.Segment.mssValues => TcpSegmentRfc.decode_rfc
  TcpProtoSpec.Segment.wsValues => TcpSegmentRfc.decode_rfc
  TcpProtoSpec.Segment.tsValues => TcpSegmentRfc.decode_rfc
  TcpProtoSpec.Segment.hasSackPermitted => TcpSegmentRfc.decode_rfc
  TcpProtoSpec.Segment.sackValues => TcpSegmentRfc.decode_rfc
  TcpProtoSpec.OptionChoice => TcpSegmentRfc.decode_rfc
  TcpProtoSpec.HasError => TcpSegmentRfc.decode_received_rfc
  TcpProtoSpec.OptionsTolerated => TcpSegmentRfc.decode_received_rfc
  TcpProtoSpec.Received => TcpSegmentRfc.decode_received_rfc
  TcpProtoSpec.Encodes => TcpSegmentRfc.encode_with_rfc
  TcpProtoSpec.Encodes => TcpSegmentRfc.encode_rfc
  TcpProtoSpec.Encodes => TcpSegmentRfc.write_rfc
  TcpProtoSpec.Encodes => TcpSegmentRfc.begin_seal_rfc
  TcpProtoSpec.WireRoundTrip.encode => TcpSegmentRfc.encode_with_rfc
  TcpProtoSpec.WireRoundTrip.encode => TcpSegmentRfc.encode_rfc
  TcpProtoSpec.WireRoundTrip.encode => TcpSegmentRfc.write_rfc
  TcpProtoSpec.WireRoundTrip.encode => TcpSegmentRfc.begin_seal_rfc
  TcpProtoSpec.WireRoundTrip.sent => TcpSegmentRfc.encode_with_rfc
  TcpProtoSpec.WireRoundTrip.frame => TcpSegmentRfc.encode_with_rfc
  TcpProtoSpec.WireRoundTrip.raw => TcpSegmentRfc.encode_with_rfc
  TcpProtoSpec.WireRoundTrip.checksumOf => TcpSegmentRfc.encode_with_rfc
  TcpProtoSpec.WireRoundTrip.headerBytes => TcpSegmentRfc.encode_with_rfc
  TcpProtoSpec.WireRoundTrip.flagsByte => TcpSegmentRfc.encode_with_rfc
  TcpProtoSpec.WireRoundTrip.encodeOption => TcpSegmentRfc.encode_with_rfc
  TcpProtoSpec.WireRoundTrip.be4 => TcpSegmentRfc.encode_with_rfc
  TcpProtoSpec.WireRoundTrip.sackBytes => TcpSegmentRfc.encode_with_rfc
  TcpProtoSpec.WireRoundTrip.optionBytes => TcpSegmentRfc.encode_with_rfc
  TcpProtoSpec.WireRoundTrip.optionAreaOf => TcpSegmentRfc.encode_with_rfc
  TcpProtoSpec.WireRoundTrip.OptionEncodable => TcpSegmentRfc.encode_with_rfc
  TcpProtoSpec.WireRoundTrip.OptionsEncodable => TcpSegmentRfc.encode_with_rfc
  TcpProtoSpec.WireRoundTrip.encodeOption => TcpOptionRfc.option_emitter_rfc
  TcpProtoSpec.parseOptions => TcpOptionRfc.option_emitter_rfc
  TcpProtoSpec.decodeOption => TcpOptionRfc.option_emitter_rfc
  TcpProtoSpec.wrongLength => TcpOptionRfc.option_emitter_rfc
  TcpProtoSpec.maxShift => TcpOptionRfc.option_emitter_rfc

/-! ## Rules outside the wire spec (`TcpProtoSpec`)

Every rule of `TcpWireSpec` and `TcpProtoSpec.WireRoundTrip` is covered above.
The remaining 58 rules of `TcpProtoSpec` (`AckCountOk`, `AckDeadlinesOk`,
`AckPromptOk`, `ActionOk`, `AgreedOk`, `ChallengeOk`, `CloseOk`, `ClosedOk`,
`ConnectionPortsOk`, `CwrRetransmitOk`, `DataWindowOk`, `DsackBlockOk`,
`EctKeptOffOk`, `EventOk`, `InWindowOk`, `InvalidateOk`, `IsnClockIndependent`,
`IsnClockOk`, `IsnKeyedOk`, `ListenOk`, `OrigInWindow`, `PathMtuSendOk`,
`PawsTsInput`, `RcvNxtOk`, `ReceiveQueueOk`, `RecommendedTrace`, `RecvOk`,
`ReopenIsnOk`, `ReopenOk`, `RepliesSent`, `ReplyOk`, `RstFormOk`,
`SackBlockOk`, `SackFullOk`, `SackOptionOk`, `SegmentSizeOk`, `SendMss`,
`SendOk`, `SendRules`, `SendSequenceOk`, `SyncedActionOk`, `TimesOk`,
`TsClockOk`, `TsClockProportional`, `ValidFinishedTrace`, `ValidOutgoing`,
`ValidTrace`, `WindowKeptOk`, `MssOfferedOk`, `WsReplyOk`,
`TsOptionRecommendedOk`, `MissingTsDropOk`, `rstInCurrentWindow`,
`IsnFormulaOk`, `RecvWindowKeptOk`, `RetainOutOfOrderOk`,
`RetainOutOfOrderSendOk`, `RttmOk`) are host state-machine, connection-log,
configuration, clock and liveness rules, not wire-codec rules: each takes
state or history that a single segment's octets do not hold, and belongs to
`crates/layers/tcp/verification` (`TcpTop.tcp_meets_rfc`,
`TcpLayerDispatch.closed_rfc`, `listen_rfc`, `write_reset_rfc`,
`TcpLayerArrive.arrive_rfc`, `TcpLayerAcceptable.acceptable_rfc`,
`TcpLayerIsn.isn_clock_ok`). -/
