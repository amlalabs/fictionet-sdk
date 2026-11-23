import RfcAcceptance
import TcpSegment
import TcpSegmentCheck
import TcpOptionRfc

/-! # RFC acceptance: the TCP segment codec

The top theorems of `protocols/tcp/src/segment.rs` (`TcpSegment`) and of
the option emitter of `protocols/tcp/src/tcp.rs` (`TcpOptionRfc`), each
checked against the TCP spec (`rfc/tcp`, `TcpProtoSpec`). Each mutant
gives a wrong answer that the spec rules out on one concrete input: twenty
zero octets, whose Data Offset of zero the spec refuses (RFC 9293 section
3.1), an empty option area, or a header with no options and no payload,
which the spec can send. -/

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
  (pin := 818801506915453760)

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
  (pin := 2537258602510648949)

#rfc_acceptance TcpSegmentRfc.decode_received_rfc
  (witness := ⟨v4, sl [], trivial⟩)
  (mutant segment.decode := fun _ _ => ok (.Err .TooShort))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h v4 (sl (List.replicate 20 0#u8))
    rw [Result.ok.injEq] at hr
    subst hr
    revert hv
    simp [TcpProtoSpec.Received, TcpProtoSpec.HasError, TcpProtoSpec.fixedHeaderLen])
  (pin := 11504283130976348618)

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
  (pin := 1231982378431653671)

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
  (pin := 13224030587746126996)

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
  (pin := 14966972839281160838)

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
  (pin := 13077570765055051812)

#rfc_acceptance TcpOptionRfc.option_emitter_rfc
  (witness := ⟨.End, sl [], trivial⟩)
  (mutant tcp.TcpOption.emitter := fun _ _ => ok (.Err .Value))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h .End (sl [])
    rw [Result.ok.injEq] at hr
    subst hr
    exact hv)
  (pin := 12217945550463763930)

#rfc_coverage (spec := TcpProtoSpec, TcpProtoSpec.WireRoundTrip)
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
  -- The remaining `TcpProtoSpec` rules. None is a rule of the codec: each
  -- reads the connection's log, its configuration or its replies, so a
  -- theorem about one segment's octets cannot state it. Each was classified
  -- and the classification checked by a second reader. "Layer theorem" names
  -- the theorem in `layers/tcp/verification` whose statement reaches the
  -- rule. `TcpLayerTop.tcp_meets_rfc` (`layers/tcp/verification/TcpLayerTop.lean`)
  -- exists only on branch `stack/fused-by-compiler-tcp-tier1`, commit
  -- ba43d6de2b106ba1915315b0bcb603636b63d4e7, and is not landed. Its statement
  -- names `TcpProtoSpec.HostCalls.form` and reaches these rules only by
  -- unfolding it (HostForm.form, RecReads, EndpointTrace, ValidTrace, EventOk).
  -- Its proof keeps `HostNoConnOk` (no `.conn`, `.listen` or `.refused` host
  -- event) with `Api.none` and all rows Closed, so on the readers' check it
  -- reaches no connection log: its coverage of per-connection rules is
  -- vacuous until it covers opened connections.
  --
  -- Layer rule. RFC 5681 section 4.2: "A TCP receiver MUST NOT generate more
  -- than one ACK for every incoming segment, other than to update the offered
  -- window as the receiving application consumes new data." Layer theorem:
  -- TcpLayerTop.tcp_meets_rfc (not landed), via ValidTrace.
  TcpProtoSpec.AckCountOk => not covered
  -- Layer rule. RFC 9293 section 3.8.6.3 (MUST-40): "the delay MUST be less
  -- than 0.5 seconds". Layer theorem: TcpLayerTop.tcp_meets_rfc (not landed),
  -- via ValidTrace and ValidFinishedTrace.
  TcpProtoSpec.AckDeadlinesOk => not covered
  -- Layer rule, SHOULD tier (RecommendedTrace only). RFC 5681 section 4.2:
  -- out-of-order and gap-filling data SHOULD be acknowledged at once; RFC 9293
  -- section 3.8.6.3 SHLD-19: "An ACK SHOULD be generated for at least every
  -- second full-sized segment or 2*RMSS bytes of new data". Layer theorem:
  -- none. HostCalls.form reads EndpointTrace only, never RecommendedTrace or
  -- EndpointRecommended.
  TcpProtoSpec.AckPromptOk => not covered
  -- Layer rule. RFC 9293 section 3.10.7 (3.10.7.3, 3.10.7.4), with RFC 7323
  -- sections 3.2 and 5.3 and RFC 5961 section 3.2: the action taken on each
  -- arriving segment, e.g. "if the ACK bit is off, drop the segment and
  -- return". Layer theorem: TcpLayerTop.tcp_meets_rfc (not landed), via
  -- RecvOk. Landed partial: TcpLayerSynSent.arrive_syn_sent_rfc (SYN-SENT only).
  TcpProtoSpec.ActionOk => not covered
  -- Layer rule. RFC 7323 sections 2.2 and 2.3: "both sides MUST send Window
  -- Scale options in their <SYN> segments to enable window scaling in either
  -- direction"; "otherwise, it MUST set both Snd.Wind.Shift and
  -- Rcv.Wind.Shift to zero." Layer theorem: TcpLayerTop.tcp_meets_rfc (not
  -- landed), via EventOk; the agreed values are existential in the form.
  TcpProtoSpec.AgreedOk => not covered
  -- Layer rule. RFC 9293 section 3.10.7.4 (challenge ACK; "MUST drop the
  -- unacceptable segment") and RFC 5961 section 7 (ACK throttling, SHOULD).
  -- Layer theorem: TcpLayerTop.tcp_meets_rfc (not landed), via RecvOk,
  -- ActionOk.
  TcpProtoSpec.ChallengeOk => not covered
  -- Layer rule. RFC 9293 section 3.10.5 (ABORT), 3.10.7.4 LAST-ACK ("If our
  -- FIN is now acknowledged, delete the TCB, enter the CLOSED state, and
  -- return."), 3.10.8 TIME-WAIT timeout, and 3.6.1 MUST-13 ("it MUST linger in
  -- the TIME-WAIT state for a time 2xMSL"). Layer theorem: none.
  -- tcp_meets_rfc (not landed) reaches it only by unfolding, and its proof
  -- produces no `.closed` connection event.
  TcpProtoSpec.CloseOk => not covered
  -- Layer rule (host, no TCB). RFC 9293 section 3.10.7.1: "An incoming
  -- segment containing a RST is discarded. An incoming segment not containing
  -- a RST causes a RST to be sent in response." Layer theorem (landed):
  -- TcpLayerDispatch.closed_rfc (layers/tcp/verification/TcpLayerDispatch.lean),
  -- which names ClosedOk; it assumes `discardsSyn arr = false`, so the
  -- discarded-SYN branch is not stated.
  TcpProtoSpec.ClosedOk => not covered
  -- Layer rule. RFC 9293 sections 3.1 and 3.4.1: "A connection is defined by
  -- a pair of sockets"; the port pair is fixed for one connection. Layer
  -- theorem: TcpLayerTop.tcp_meets_rfc (not landed), via ValidTrace.
  TcpProtoSpec.ConnectionPortsOk => not covered
  -- Layer rule, SHOULD tier (RecommendedTrace only). RFC 3168 section 6.1.2:
  -- "the CWR bit in the TCP header SHOULD NOT be set on retransmitted
  -- packets." Layer theorem: none; HostCalls.form never reads
  -- RecommendedTrace.
  TcpProtoSpec.CwrRetransmitOk => not covered
  -- Layer rule. RFC 9293 section 3.8.6 and 3.8.6.1 (MUST-36, zero-window
  -- probe); RFC 7323 section 2.4 rules 3 to 5 (initial transmission within the
  -- most recent ACK's window; retransmission rules). Layer theorem:
  -- TcpLayerTop.tcp_meets_rfc (not landed), via SendOk, SendRules.
  TcpProtoSpec.DataWindowOk => not covered
  -- Layer rule. RFC 2883 section 4 (D-SACK), through SackOptionOk (RFC 2018
  -- sections 4 and 8). Layer theorem: TcpLayerTop.tcp_meets_rfc (not landed),
  -- via SendRules, SackOptionOk.
  TcpProtoSpec.DsackBlockOk => not covered
  -- Layer rule, SHOULD tier (RecommendedTrace only). RFC 3168 section 6.1.1:
  -- "If a host has received at least one non-ECN-setup SYN or non-ECN-setup
  -- SYN-ACK packet, then it SHOULD NOT set ECT on data packets." Layer
  -- theorem: none.
  TcpProtoSpec.EctKeptOffOk => not covered
  -- Classification unresolved: the second reader refuted the cover by
  -- tcp_meets_rfc (rfcReach does not descend through the rfc-form modules).
  -- RFC 9293 sections 3.10.5, 3.10.7.4 (LAST-ACK) and 3.10.8 (TIME-WAIT
  -- timeout).
  TcpProtoSpec.EventOk => not covered
  -- Layer rule. RFC 9293 section 3.10.7.4 (segment acceptability against
  -- RCV.NXT and RCV.WND) and RFC 7323 section 2.4 rule 1. Layer theorem:
  -- TcpLayerTop.tcp_meets_rfc (not landed), via RecvOk.
  TcpProtoSpec.InWindowOk => not covered
  -- Layer rule. RFC 7323 section 5.5: "an implementation of PAWS include a
  -- mechanism to 'invalidate' the TS.Recent value when a connection is idle
  -- for more than 24 days", with sections 5.2 and 5.3. Layer theorem:
  -- TcpLayerTop.tcp_meets_rfc (not landed), via RecvOk.
  TcpProtoSpec.InvalidateOk => not covered
  -- Layer rule. RFC 9293 section 3.4.1 (MUST-9) and RFC 6528 section 3: "ISN
  -- = M + F(localip, localport, remoteip, remoteport, secretkey) ... F() MUST
  -- NOT be computable from the outside". Layer theorem: none. tcp_meets_rfc
  -- (not landed) reaches it only vacuously (no SYN is sent in its logs);
  -- landed TcpLayerIsn.isn_clock_ok proves IsnClockOk only.
  TcpProtoSpec.IsnClockIndependent => not covered
  -- Classification unresolved: the second reader refuted statement_mentions_rule
  -- (the statement reaches it through rfc/ definitions) and found the cover
  -- vacuous. RFC 9293 section 3.4.1 (MUST-8, the ISN clock).
  TcpProtoSpec.IsnClockOk => not covered
  -- Classification unresolved: the second reader refuted the cover
  -- (tcp_meets_rfc quantifies over every cfgOf with no link from core's
  -- isn_hash to isnOffset). RFC 9293 section 3.4.1 (MUST-9) and RFC 6528
  -- section 3.
  TcpProtoSpec.IsnKeyedOk => not covered
  -- Layer rule (host, LISTEN). RFC 9293 section 3.10.7.2: "An incoming RST
  -- should be ignored."; "An acceptable reset segment should be formed for any
  -- arriving ACK-bearing segment"; on SYN "The connection state should be
  -- changed to SYN-RECEIVED". Layer theorem (landed):
  -- TcpLayerDispatch.listen_rfc (layers/tcp/verification/TcpLayerDispatch.lean),
  -- which names ListenOk; it assumes `discardsSyn arr = false`.
  TcpProtoSpec.ListenOk => not covered
  -- Layer rule. RFC 7323 section 2.4 rule 4: retransmit "without regard to the
  -- receiver window as long as the original segment was in window when it was
  -- sent." Layer theorem: TcpLayerTop.tcp_meets_rfc (not landed), via
  -- SendRules, DataWindowOk.
  TcpProtoSpec.OrigInWindow => not covered
  -- Classification unresolved: the second reader did not confirm the cover
  -- (the Reads-to-EventOk link was not traced). RFC 7323 section 5.7: "any TCP
  -- implementation that implements PAWS MUST also implement Path MTU
  -- Discovery."
  TcpProtoSpec.PathMtuSendOk => not covered
  -- Layer rule. RFC 7323 section 3.2: "If a TSopt is received on a connection
  -- where TSopt was not negotiated in the initial three-way handshake, the
  -- TSopt MUST be ignored and the packet processed normally." Layer theorem
  -- (landed): TcpLayerArrive.arrive_rfc
  -- (layers/tcp/verification/TcpLayerArrive.lean), which names PawsTsInput.
  TcpProtoSpec.PawsTsInput => not covered
  -- Layer rule. RFC 9293 section 3.1 (the ACK field carries the next sequence
  -- number expected), 3.10.7.4 and 3.10.8; RFC 7323 sections 4.3 and 5.3.
  -- Layer theorem: TcpLayerTop.tcp_meets_rfc (not landed), via RecvOk,
  -- ReplyOk, SendRules.
  TcpProtoSpec.RcvNxtOk => not covered
  -- Layer rule. RFC 9293 section 3.10.7.4 (advance RCV.NXT; FIN ends the
  -- stream) and RFC 2018 section 8 (a receiver may discard queued data not
  -- yet acknowledged). Layer theorem: TcpLayerTop.tcp_meets_rfc (not landed),
  -- via RecvOk.
  TcpProtoSpec.ReceiveQueueOk => not covered
  -- Layer rule, the SHOULD tier: ValidTrace plus AckPromptOk, WindowKeptOk,
  -- EctKeptOffOk, CwrRetransmitOk and SackFullOk. RFC 9293 section 3.8.6
  -- (SHLD-14) and SHLD-19; RFC 3168 sections 6.1.1 and 6.1.2; RFC 2018
  -- section 4; RFC 5681 section 4.2. Layer theorem: none.
  TcpProtoSpec.RecommendedTrace => not covered
  -- Classification unresolved: the second reader refuted
  -- statement_mentions_rule (tcp_meets_rfc reaches it through rfc/
  -- definitions). RFC 9293 sections 3.9.2.3 and 3.10.7.4; RFC 7323 sections
  -- 2.4 and 5.3; RFC 3168 section 6.1.1; RFC 5961 section 3.2.
  TcpProtoSpec.RecvOk => not covered
  -- Classification unresolved: the second reader refuted
  -- statement_mentions_rule. RFC 9293 section 3.6 MAY-2 condition (1):
  -- "assigns its initial sequence number for the new connection to be larger
  -- than the largest sequence number it used on the previous connection
  -- incarnation".
  TcpProtoSpec.ReopenIsnOk => not covered
  -- Layer rule. RFC 9293 section 3.6 MAY-2: "MAY accept a new SYN from the
  -- remote TCP endpoint to reopen the connection directly from TIME-WAIT
  -- state", if it raises the ISN and "returns to TIME-WAIT state if the SYN
  -- turns out to be an old duplicate". Layer theorem:
  -- TcpLayerTop.tcp_meets_rfc (not landed), via IncReopens.
  TcpProtoSpec.ReopenOk => not covered
  -- Layer rule, liveness over an endless run. RFC 9293 section 3.10.7: segment
  -- processing forms a reply "and send it". Layer theorem: none.
  -- EndpointRunOk, which holds it, is used by no theorem.
  TcpProtoSpec.RepliesSent => not covered
  -- Classification unresolved: the second reader refuted the cover
  -- (tcp_meets_rfc's proof reaches no connection, so no owed reply is
  -- formed). RFC 9293 section 3.10.7.4: "an acknowledgment should be sent in
  -- reply ...: <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>".
  TcpProtoSpec.ReplyOk => not covered
  -- Layer rule. RFC 9293 section 3.5.2 group 1: "If the incoming segment has
  -- the ACK bit set, the reset takes its sequence number from the ACK field of
  -- the segment; otherwise, the reset has sequence number zero and the ACK
  -- field is set to the sum of the sequence number and segment length of the
  -- incoming segment." Layer theorem (landed): TcpLayerDispatch.write_reset_rfc
  -- (layers/tcp/verification/TcpLayerDispatch.lean), which names RstFormOk.
  TcpProtoSpec.RstFormOk => not covered
  -- Layer rule. RFC 2018 section 8: "Except for the newest segment, all SACK
  -- blocks MUST NOT report any old data which is no longer actually held by
  -- the receiver." Layer theorem: TcpLayerTop.tcp_meets_rfc (not landed), via
  -- SendRules, SackOptionOk.
  TcpProtoSpec.SackBlockOk => not covered
  -- Layer rule, SHOULD tier (RecommendedTrace only). RFC 2018 section 4: "SACK
  -- options SHOULD be included in all ACKs which do not ACK the highest
  -- sequence number in the data receiver's queue". Layer theorem: none.
  TcpProtoSpec.SackFullOk => not covered
  -- Layer rule. RFC 2018 sections 4 and 8 (the first block reflects the newest
  -- segment), RFC 2883 section 4 (D-SACK). The option's wire form is the
  -- codec's (options_rfc, encode_with_rfc). Layer theorem:
  -- TcpLayerTop.tcp_meets_rfc (not landed), via SendRules.
  TcpProtoSpec.SackOptionOk => not covered
  -- Layer rule. RFC 9293 section 3.7.1 (MUST-16): "Eff.snd.MSS = min(SendMSS+20,
  -- MMS_S) - TCPhdrsize - IPoptionsize". Layer theorem:
  -- TcpLayerTop.tcp_meets_rfc (not landed), via SendOk.
  TcpProtoSpec.SegmentSizeOk => not covered
  -- Classification unresolved: the second reader refuted the cover (the
  -- agreed send MSS is existential in the form; layers/tcp/src/arrive.rs sets
  -- send_mss to a value the rule need not allow). RFC 9293 section 3.7.1
  -- (MUST-14, MUST-15).
  TcpProtoSpec.SendMss => not covered
  -- Classification unresolved: the second reader refuted
  -- statement_mentions_rule and did not confirm the ISN clause. The Encodes
  -- clause is the codec's (encode_rfc and the others above). RFC 9293
  -- sections 3.1, 3.4.1, 3.7.1, 3.10.5, 3.10.7; RFC 7323 section 5.7; RFC 6528
  -- section 3; RFC 3168 section 6.1.
  TcpProtoSpec.SendOk => not covered
  -- Layer rule. RFC 9293 section 3.8.5 and the sections cited in its clauses
  -- (owed replies, sequence, ACK, ECN). Layer theorem:
  -- TcpLayerTop.tcp_meets_rfc (not landed), via SendOk.
  TcpProtoSpec.SendRules => not covered
  -- Layer rule. RFC 9293 sections 3.1, 3.4 and 3.6: "the first data octet
  -- immediately following the header is the lowest numbered, and the
  -- following octets are numbered consecutively"; retransmissions keep their
  -- data and FIN fixes the end. Layer theorem: TcpLayerTop.tcp_meets_rfc (not
  -- landed), via SendRules.
  TcpProtoSpec.SendSequenceOk => not covered
  -- Layer rule. RFC 9293 section 3.10.7.4 (second, fourth and fifth checks)
  -- and RFC 5961 sections 3.2, 4.2 and 5.2: "If the RST bit is set and the
  -- sequence number exactly matches the next expected sequence number
  -- (RCV.NXT), then TCP endpoints MUST reset the connection". Layer theorem:
  -- TcpLayerTop.tcp_meets_rfc (not landed), via ActionOk; landed partial
  -- TcpLayerArrive.arrive_rfc. The layer always mitigates, while the rule
  -- requires `.reset` when cfg.rfc5961Rst = false.
  TcpProtoSpec.SyncedActionOk => not covered
  -- Layer rule, log well-formedness: "Times never go back." No RFC text
  -- states it. Layer theorem: TcpLayerTop.tcp_meets_rfc (not landed), via
  -- ValidTrace and NonDecreasing.
  TcpProtoSpec.TimesOk => not covered
  -- Classification unresolved: the second reader refuted both the cover (the
  -- proof reaches no connection) and the layer placement (the clock is an
  -- input). RFC 7323 sections 4.1 and 5.4.
  TcpProtoSpec.TsClockOk => not covered
  -- Classification unresolved: the second reader refuted the cover
  -- (tcp_meets_rfc assumes nothing about cfgOf's clock). RFC 7323 section
  -- 4.1: "Values of this clock MUST be at least approximately proportional to
  -- real time".
  TcpProtoSpec.TsClockProportional => not covered
  -- Layer rule. RFC 9293 section 3.10.7.4 LAST-ACK ("If our FIN is now
  -- acknowledged, delete the TCB") and 3.10.8 ("If the time-wait timeout
  -- expires on a connection, delete the TCB"), with the 500 ms ACK limit of
  -- section 3.8.6.3. Layer theorem: TcpLayerTop.tcp_meets_rfc (not landed),
  -- via the Finished clause of MeetsRfc and EndpointFinished.
  TcpProtoSpec.ValidFinishedTrace => not covered
  -- Layer rule: a segment fit to send after the log (ValidTrace of the log
  -- with it appended). RFC 9293, with RFC 7323 and RFC 6528 as cited in
  -- ValidTrace. Layer theorem: TcpLayerTop.tcp_meets_rfc (not landed), via
  -- the Allowed clause after each send.
  TcpProtoSpec.ValidOutgoing => not covered
  -- Layer rule, the correct log. RFC 5681 section 4.2, RFC 9293 sections 3.1,
  -- 3.4.1 (MUST-8, MUST-9) and 3.8.6.3, RFC 7323 sections 4.1 and 5.4, RFC
  -- 6528 section 3. Layer theorem: TcpLayerTop.tcp_meets_rfc (not landed),
  -- via EndpointTrace.
  TcpProtoSpec.ValidTrace => not covered
  -- Layer rule, SHOULD tier (RecommendedTrace only). RFC 9293 section 3.8.6:
  -- "A TCP receiver SHOULD NOT shrink the window, i.e., move the right window
  -- edge to the left (SHLD-14)." Layer theorem: none.
  TcpProtoSpec.WindowKeptOk => not covered
  -- Layer rule. RFC 9293 section 3.10.7.4 and RFC 5961 section 3.2: a
  -- nonexact RST in the current receive window draws a challenge ACK; other
  -- RSTs are dropped. Layer theorem (landed): TcpLayerArrive.arrive_rfc
  -- (layers/tcp/verification/TcpLayerArrive.lean), which names
  -- rstInCurrentWindow; it always mitigates (as if cfg.rfc5961Rst = true) and
  -- states only RSTs with no data.
  TcpProtoSpec.rstInCurrentWindow => not covered
  -- Layer rule (added with the Audit-2 fixes, 9de847b03c). SHLD-1, RFC 9293
  -- section 3.4.1: the first SYN selects its ISS by the clock-plus-keyed-hash
  -- formula. Layer theorem: TCP top theorem (pending, Row 1).
  TcpProtoSpec.IsnFormulaOk => not covered
  -- Layer rule. SHLD-14, RFC 9293 section 3.8.6, at segment arrival: the
  -- right edge of the receive window is not moved left. Layer theorem: TCP top
  -- theorem (pending).
  TcpProtoSpec.RecvWindowKeptOk => not covered
  -- Layer rule. SHLD-31, RFC 9293 section 3.10.7.4, and RFC 2018 section 8:
  -- in-window out-of-order data on a taken segment is held. Layer theorem:
  -- TCP top theorem (pending).
  TcpProtoSpec.RetainOutOfOrderOk => not covered
  -- Layer rule. SHLD-31 and RFC 2018 section 8 across outgoing segments:
  -- held out-of-order data stays reported (SACK) in later segments. Layer
  -- theorem: TCP top theorem (pending).
  TcpProtoSpec.RetainOutOfOrderSendOk => not covered
  -- Classification unresolved: no classification was made. RFC 7323 section
  -- 4.1: "A TSecr value received in a segment MAY be used to update the
  -- averaged RTT measurement only if the segment advances the left edge of
  -- the send window".
  TcpProtoSpec.RttmOk => not covered
