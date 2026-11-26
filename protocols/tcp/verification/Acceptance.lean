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
  -- takes something one segment's octets do not hold (the connection's log
  -- or agreed values, the host's state, its configuration or clocks, or two
  -- segments: an arrival and the reply to it), and `protocols/tcp` has no
  -- function that computes it. Each was rechecked against the rule's
  -- definition (codec-udp-tcp-rows, 2026-11-23). What the codec does for
  -- these rules (the option values, flags, sequence and acknowledgment fields
  -- they read, and the octets of every segment they constrain) is covered
  -- above by decode_rfc, options_rfc, decode_received_rfc and the four
  -- Encodes theorems.
  --
  -- Where the rule belongs: `layers/tcp/verification`, the TCP layer. Its
  -- whole-layer theorem `TcpLayerTop.tcp_meets_rfc`
  -- (`layers/tcp/verification/TcpLayerTop.lean`) is landed. Its statement
  -- names `TcpProtoSpec.HostCalls.form`, which reaches the per-connection
  -- rules below only by unfolding (HostForm.form, RecReads, EndpointTrace,
  -- ValidTrace, EventOk). It is proved with `Api.none` (no user call) and
  -- all rows Closed, and its invariant keeps `HostNoConnOk` (no `.conn`,
  -- `.listen` or `.refused` host event), so no connection log is ever
  -- formed: for every per-connection rule below its cover is vacuous until
  -- it is proved with opened connections. "Should cover" names the file that
  -- must state each rule over the translated layer.
  --
  -- Connection log rule. RFC 5681 section 4.2: "A TCP receiver MUST NOT
  -- generate more than one ACK for every incoming segment, other than to
  -- update the offered window as the receiving application consumes new
  -- data." Should cover: TcpLayerTop.lean (tcp_meets_rfc, via ValidTrace).
  TcpProtoSpec.AckCountOk => not covered
  -- Connection log rule. RFC 9293 section 3.8.6.3 (MUST-40): "the delay MUST
  -- be less than 0.5 seconds". Reads the times of a received segment and of
  -- the later ACK. Should cover: TcpLayerTop.lean (via ValidTrace and
  -- ValidFinishedTrace).
  TcpProtoSpec.AckDeadlinesOk => not covered
  -- Connection log rule, SHOULD tier (RecommendedTrace only). RFC 5681
  -- section 4.2: out-of-order and gap-filling data SHOULD be acknowledged at
  -- once; RFC 9293 section 3.8.6.3 SHLD-19: "An ACK SHOULD be generated for
  -- at least every second full-sized segment or 2*RMSS bytes of new data".
  -- Should cover: TcpLayerTop.lean, by a theorem against RecommendedTrace;
  -- HostCalls.form reads EndpointTrace only.
  TcpProtoSpec.AckPromptOk => not covered
  -- Connection log rule. RFC 9293 section 3.10.7 (3.10.7.3, 3.10.7.4), with
  -- RFC 7323 sections 3.2 and 5.3 and RFC 5961 section 3.2: the action taken
  -- on each arriving segment against the connection's state, e.g. "if the ACK
  -- bit is off, drop the segment and return". Should cover: TcpLayerTop.lean
  -- (via RecvOk). Landed partial: TcpLayerSynSent.arrive_syn_sent_rfc
  -- (SYN-SENT only).
  TcpProtoSpec.ActionOk => not covered
  -- Connection log rule. RFC 7323 sections 2.2 and 2.3: "both sides MUST send
  -- Window Scale options in their <SYN> segments to enable window scaling in
  -- either direction"; "otherwise, it MUST set both Snd.Wind.Shift and
  -- Rcv.Wind.Shift to zero." Relates the agreed values to the two SYNs of
  -- the log. Should cover: TcpLayerTop.lean (via EventOk).
  TcpProtoSpec.AgreedOk => not covered
  -- Layer rule over the receive action and the configuration's
  -- `ackThrottle`, not over octets. RFC 9293 section 3.10.7.4 (challenge ACK;
  -- "MUST drop the unacceptable segment") and RFC 5961 section 7 (ACK
  -- throttling, SHOULD). Should cover: TcpLayerTop.lean (via RecvOk,
  -- ActionOk).
  TcpProtoSpec.ChallengeOk => not covered
  -- Connection log rule. RFC 9293 section 3.10.5 (ABORT), 3.10.7.4 LAST-ACK
  -- ("If our FIN is now acknowledged, delete the TCB, enter the CLOSED state,
  -- and return."), 3.10.8 TIME-WAIT timeout, and 3.6.1 MUST-13 ("it MUST
  -- linger in the TIME-WAIT state for a time 2xMSL"). Should cover:
  -- TcpLayerTop.lean; its proof produces no `.closed` connection event.
  TcpProtoSpec.CloseOk => not covered
  -- Host rule over an arrival and its reply (two segments, and IP's verdicts
  -- on the arrival). RFC 9293 section 3.10.7.1: "An incoming segment
  -- containing a RST is discarded. An incoming segment not containing a RST
  -- causes a RST to be sent in response." The reply is formed in
  -- `layers/tcp` (`arrive.reset_for`, `Tcp.write_reset`). Covered in the
  -- layer: TcpLayerDispatch.closed_rfc
  -- (layers/tcp/verification/TcpLayerDispatch.lean), which names ClosedOk;
  -- it assumes `discardsSyn arr = false`, so the discarded-SYN branch is not
  -- stated there.
  TcpProtoSpec.ClosedOk => not covered
  -- Connection log rule. RFC 9293 sections 3.1 and 3.4.1: "A connection is
  -- defined by a pair of sockets"; the port pair is fixed across one
  -- connection's segments. Should cover: TcpLayerTop.lean (via ValidTrace).
  TcpProtoSpec.ConnectionPortsOk => not covered
  -- Connection log rule, SHOULD tier (RecommendedTrace only). RFC 3168
  -- section 6.1.2: "the CWR bit in the TCP header SHOULD NOT be set on
  -- retransmitted packets." Whether a segment is a retransmission is a fact
  -- of the log. Should cover: TcpLayerTop.lean, by a theorem against
  -- RecommendedTrace.
  TcpProtoSpec.CwrRetransmitOk => not covered
  -- Connection log rule. RFC 9293 section 3.8.6 and 3.8.6.1 (MUST-36,
  -- zero-window probe); RFC 7323 section 2.4 rules 3 to 5 (initial
  -- transmission within the most recent ACK's window; retransmission rules).
  -- Should cover: TcpLayerTop.lean (via SendOk, SendRules).
  TcpProtoSpec.DataWindowOk => not covered
  -- Receiver-state rule: reads `SackState` (data held and the triggering
  -- arrival). RFC 2883 section 4 (D-SACK), through SackOptionOk (RFC 2018
  -- sections 4 and 8). Should cover: TcpLayerTop.lean (via SendRules,
  -- SackOptionOk).
  TcpProtoSpec.DsackBlockOk => not covered
  -- Connection log rule, SHOULD tier (RecommendedTrace only). RFC 3168
  -- section 6.1.1: "If a host has received at least one non-ECN-setup SYN or
  -- non-ECN-setup SYN-ACK packet, then it SHOULD NOT set ECT on data
  -- packets." Should cover: TcpLayerTop.lean, by a theorem against
  -- RecommendedTrace.
  TcpProtoSpec.EctKeptOffOk => not covered
  -- Connection log rule: one event against the log before it (agreed values,
  -- an owed RST close, abort, LAST-ACK and TIME-WAIT ends). RFC 9293 sections
  -- 3.10.5, 3.10.7.4 (LAST-ACK) and 3.10.8 (TIME-WAIT timeout); RFC 7323
  -- sections 2.2 and 2.3 through AgreedOk. Should cover: TcpLayerTop.lean.
  -- The earlier second reader's point stands: the acceptance check's
  -- rfcReach does not descend through the rfc-form modules, so even a
  -- non-vacuous tcp_meets_rfc must name it in a form the check reaches.
  TcpProtoSpec.EventOk => not covered
  -- Receiver-state rule: reads `RcvWindow` (RCV.NXT, RCV.WND and the windows
  -- announced). RFC 9293 section 3.10.7.4 (segment acceptability) and RFC
  -- 7323 section 2.4 rule 1. Should cover: TcpLayerTop.lean (via RecvOk).
  -- Landed partial: TcpLayerAcceptable.acceptable_rfc states the Table 6
  -- test (`acceptable`), not InWindowOk's announced windows.
  TcpProtoSpec.InWindowOk => not covered
  -- Connection log rule. RFC 7323 section 5.5: "an implementation of PAWS
  -- include a mechanism to 'invalidate' the TS.Recent value when a
  -- connection is idle for more than 24 days", with sections 5.2 and 5.3.
  -- Should cover: TcpLayerTop.lean (via RecvOk).
  TcpProtoSpec.InvalidateOk => not covered
  -- Configuration rule, over every secret (`cfgOf`). RFC 9293 section 3.4.1
  -- (MUST-9) and RFC 6528 section 3: "ISN = M + F(localip, localport,
  -- remoteip, remoteport, secretkey) ... F() MUST NOT be computable from the
  -- outside". The ISN is computed by `layers/tcp/src/lib.rs` (`isn`) with
  -- core's `isn_hash` (`core/src/endpoints.rs`). Should cover:
  -- TcpLayerIsn.lean, linked into TcpLayerTop.lean's `cfgOf`.
  TcpProtoSpec.IsnClockIndependent => not covered
  -- Configuration rule over the ISN clock function (no octets). RFC 9293
  -- section 3.4.1 (MUST-8, the ISN clock). Landed in the layer:
  -- TcpLayerIsn.isn_clock_ok (layers/tcp/verification/TcpLayerIsn.lean)
  -- proves IsnClockOk of the layer's clock `fun t => t * 250`; it is not yet
  -- tied to tcp_meets_rfc, which assumes nothing about `cfgOf`'s clock.
  -- Should cover: TcpLayerTop.lean, with the clock of TcpLayerIsn.lean.
  TcpProtoSpec.IsnClockOk => not covered
  -- Configuration rule over every secret (`cfgOf`'s `isnOffset`). RFC 9293
  -- section 3.4.1 (MUST-9) and RFC 6528 section 3. Code: `layers/tcp/src/lib.rs`
  -- (`isn`) and core's `isn_hash`. tcp_meets_rfc quantifies over every
  -- `cfgOf` with no link from `isn_hash` to `isnOffset`. Should cover:
  -- TcpLayerIsn.lean, linked into TcpLayerTop.lean.
  TcpProtoSpec.IsnKeyedOk => not covered
  -- Host rule over an arrival at a listening socket and the outcome (a reply
  -- segment or a new connection). RFC 9293 section 3.10.7.2: "An incoming
  -- RST should be ignored."; "An acceptable reset segment should be formed
  -- for any arriving ACK-bearing segment"; on SYN "The connection state
  -- should be changed to SYN-RECEIVED". Covered in the layer:
  -- TcpLayerDispatch.listen_rfc (layers/tcp/verification/TcpLayerDispatch.lean),
  -- which names ListenOk; it assumes `discardsSyn arr = false`.
  TcpProtoSpec.ListenOk => not covered
  -- Connection log rule. RFC 7323 section 2.4 rule 4: retransmit "without
  -- regard to the receiver window as long as the original segment was in
  -- window when it was sent." Should cover: TcpLayerTop.lean (via SendRules,
  -- DataWindowOk).
  TcpProtoSpec.OrigInWindow => not covered
  -- Connection log rule: reads the agreed timestamps and the IP layer's path
  -- MTU state in the configuration. RFC 7323 section 5.7: "any TCP
  -- implementation that implements PAWS MUST also implement Path MTU
  -- Discovery." Should cover: TcpLayerTop.lean (via SendOk).
  TcpProtoSpec.PathMtuSendOk => not covered
  -- Connection rule: which TSval PAWS uses depends on `negotiated`, whether
  -- the handshake agreed TSopt. RFC 7323 section 3.2: "If a TSopt is
  -- received on a connection where TSopt was not negotiated in the initial
  -- three-way handshake, the TSopt MUST be ignored and the packet processed
  -- normally." The codec's part, the choice of one Timestamps option
  -- (OptionChoice), is covered by decode_rfc. Covered in the layer:
  -- TcpLayerArrive.arrive_rfc (layers/tcp/verification/TcpLayerArrive.lean),
  -- which names PawsTsInput.
  TcpProtoSpec.PawsTsInput => not covered
  -- Connection log rule. RFC 9293 section 3.1 (the ACK field carries the
  -- next sequence number expected), 3.10.7.4 and 3.10.8; RFC 7323 sections
  -- 4.3 and 5.3. Should cover: TcpLayerTop.lean (via RecvOk, ReplyOk,
  -- SendRules).
  TcpProtoSpec.RcvNxtOk => not covered
  -- Connection log rule. RFC 9293 section 3.10.7.4 (advance RCV.NXT; FIN ends
  -- the stream) and RFC 2018 section 8 (a receiver may discard queued data
  -- not yet acknowledged). Should cover: TcpLayerTop.lean (via RecvOk).
  TcpProtoSpec.ReceiveQueueOk => not covered
  -- Connection log rule, the SHOULD tier: ValidTrace plus AckPromptOk,
  -- WindowKeptOk, EctKeptOffOk, CwrRetransmitOk and SackFullOk. RFC 9293
  -- section 3.8.6 (SHLD-14) and SHLD-19; RFC 3168 sections 6.1.1 and 6.1.2;
  -- RFC 2018 section 4; RFC 5681 section 4.2. Should cover: TcpLayerTop.lean,
  -- by a theorem against RecommendedTrace (none exists).
  TcpProtoSpec.RecommendedTrace => not covered
  -- Connection log rule: each received segment against the log before it.
  -- RFC 9293 sections 3.9.2.3 and 3.10.7.4; RFC 7323 sections 2.4 and 5.3;
  -- RFC 3168 section 6.1.1; RFC 5961 section 3.2. Should cover:
  -- TcpLayerTop.lean. As for EventOk, the acceptance check does not reach it
  -- through rfc-form's definitions, so the cover must name it reachably.
  TcpProtoSpec.RecvOk => not covered
  -- Connection log rule over the previous incarnation's log. RFC 9293
  -- section 3.6 MAY-2 condition (1): "assigns its initial sequence number for
  -- the new connection to be larger than the largest sequence number it used
  -- on the previous connection incarnation". Should cover: TcpLayerTop.lean
  -- (via ReopenOk); the layer's reopen test is `arrive.Conn.can_reopen_time_wait`.
  TcpProtoSpec.ReopenIsnOk => not covered
  -- Connection log rule over two incarnations. RFC 9293 section 3.6 MAY-2:
  -- "MAY accept a new SYN from the remote TCP endpoint to reopen the
  -- connection directly from TIME-WAIT state", if it raises the ISN and
  -- "returns to TIME-WAIT state if the SYN turns out to be an old
  -- duplicate". Should cover: TcpLayerTop.lean (via IncReopens).
  TcpProtoSpec.ReopenOk => not covered
  -- Liveness over an endless run of events. RFC 9293 section 3.10.7: segment
  -- processing forms a reply "and send it". Should cover: TcpLayerTop.lean,
  -- by a theorem over runs; EndpointRunOk, which holds it, is used by no
  -- theorem.
  TcpProtoSpec.RepliesSent => not covered
  -- Connection log rule: the reply a received segment owes, formed from
  -- SND.NXT and RCV.NXT of the log. RFC 9293 section 3.10.7.4: "an
  -- acknowledgment should be sent in reply ...:
  -- <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>". Should cover: TcpLayerTop.lean
  -- (via SendRules); its proof reaches no connection, so no owed reply is
  -- formed.
  TcpProtoSpec.ReplyOk => not covered
  -- Rule over two segments: the reset `r` for the offending segment `s`. RFC
  -- 9293 section 3.5.2 group 1: "If the incoming segment has the ACK bit set,
  -- the reset takes its sequence number from the ACK field of the segment;
  -- otherwise, the reset has sequence number zero and the ACK field is set
  -- to the sum of the sequence number and segment length of the incoming
  -- segment." `protocols/tcp` has no reset builder; the reset is formed in
  -- `layers/tcp` (`arrive.reset_for`, `Tcp.write_reset`) and its octets by
  -- the codec's encoder (Encodes, covered above). Covered in the layer:
  -- TcpLayerDispatch.write_reset_rfc
  -- (layers/tcp/verification/TcpLayerDispatch.lean), which names RstFormOk.
  TcpProtoSpec.RstFormOk => not covered
  -- Receiver-state rule: reads `SackState`. RFC 2018 section 8: "Except for
  -- the newest segment, all SACK blocks MUST NOT report any old data which is
  -- no longer actually held by the receiver." Should cover: TcpLayerTop.lean
  -- (via SendRules, SackOptionOk).
  TcpProtoSpec.SackBlockOk => not covered
  -- Connection log rule, SHOULD tier (RecommendedTrace only). RFC 2018
  -- section 4: "SACK options SHOULD be included in all ACKs which do not ACK
  -- the highest sequence number in the data receiver's queue". Should cover:
  -- TcpLayerTop.lean, by a theorem against RecommendedTrace.
  TcpProtoSpec.SackFullOk => not covered
  -- Receiver-state rule: reads `SackState`. RFC 2018 sections 4 and 8 (the
  -- first block reflects the newest segment), RFC 2883 section 4 (D-SACK).
  -- The option's wire form is the codec's (options_rfc, encode_with_rfc).
  -- Should cover: TcpLayerTop.lean (via SendRules).
  TcpProtoSpec.SackOptionOk => not covered
  -- Connection rule over the agreed send MSS, MMS_S and the IP option size.
  -- RFC 9293 section 3.7.1 (MUST-16): "Eff.snd.MSS = min(SendMSS+20, MMS_S) -
  -- TCPhdrsize - IPoptionsize". The data length of an outgoing segment is
  -- chosen in `layers/tcp/src/output.rs`. Should cover: TcpLayerTop.lean
  -- (via SendOk).
  TcpProtoSpec.SegmentSizeOk => not covered
  -- Connection rule: the send MSS the connection assumes from the peer's
  -- SYN, with the defaults 536 and 1220. RFC 9293 section 3.7.1 (MUST-14,
  -- MUST-15). It constrains no octets: the codec's part, the MSS option's
  -- value (Segment.mssValues), is covered by decode_rfc. The connection's
  -- value is set in `layers/tcp` (`conn.rs` DEFAULT_MSS_V4 and DEFAULT_MSS_V6;
  -- `arrive.rs` stores `min(peer, ours)` less the option octets in
  -- `agreed.send_mss`, so the field holds an effective MSS, not SendMSS).
  -- Should cover: TcpLayerTop.lean (via SendOk, SegmentSizeOk).
  TcpProtoSpec.SendMss => not covered
  -- Connection log rule: each sent segment against the log before it, with
  -- the configuration's ISN. RFC 9293 sections 3.1, 3.4.1, 3.7.1, 3.10.5,
  -- 3.10.7; RFC 7323 section 5.7; RFC 6528 section 3; RFC 3168 section 6.1.
  -- Its Encodes clause is the codec's, covered above by the four Encodes
  -- theorems. Should cover: TcpLayerTop.lean (the Allowed clause after each
  -- send), named in a form the acceptance check reaches.
  TcpProtoSpec.SendOk => not covered
  -- Connection log rule. RFC 9293 section 3.8.5 and the sections cited in its
  -- clauses (owed replies, sequence, ACK, ECN). Should cover:
  -- TcpLayerTop.lean (via SendOk).
  TcpProtoSpec.SendRules => not covered
  -- Connection log rule. RFC 9293 sections 3.1, 3.4 and 3.6: "the first data
  -- octet immediately following the header is the lowest numbered, and the
  -- following octets are numbered consecutively"; retransmissions keep
  -- their data and FIN fixes the end. Should cover: TcpLayerTop.lean (via
  -- SendRules).
  TcpProtoSpec.SendSequenceOk => not covered
  -- Connection log rule. RFC 9293 section 3.10.7.4 (second, fourth and fifth
  -- checks) and RFC 5961 sections 3.2, 4.2 and 5.2: "If the RST bit is set
  -- and the sequence number exactly matches the next expected sequence
  -- number (RCV.NXT), then TCP endpoints MUST reset the connection". Should
  -- cover: TcpLayerTop.lean (via ActionOk); landed partial
  -- TcpLayerArrive.arrive_rfc. Finding for the owner: the layer always
  -- mitigates, while the rule requires `.reset` when cfg.rfc5961Rst = false.
  TcpProtoSpec.SyncedActionOk => not covered
  -- Log well-formedness: "Times never go back." No RFC text states it; it
  -- reads event times only. Should cover: TcpLayerTop.lean (via ValidTrace;
  -- its invariant keeps HostCalls.NonDecreasing).
  TcpProtoSpec.TimesOk => not covered
  -- Configuration rule over the timestamp clock and the bytes sent over
  -- time. RFC 7323 sections 4.1 and 5.4. The clock is the layer's input;
  -- tcp_meets_rfc assumes nothing about `cfgOf`'s clock. Should cover:
  -- TcpLayerTop.lean, with a theorem on the clock the layer is given.
  TcpProtoSpec.TsClockOk => not covered
  -- Configuration rule over the timestamp clock. RFC 7323 section 4.1:
  -- "Values of this clock MUST be at least approximately proportional to
  -- real time". Should cover: TcpLayerTop.lean, as for TsClockOk.
  TcpProtoSpec.TsClockProportional => not covered
  -- Connection log rule. RFC 9293 section 3.10.7.4 LAST-ACK ("If our FIN is
  -- now acknowledged, delete the TCB") and 3.10.8 ("If the time-wait timeout
  -- expires on a connection, delete the TCB"), with the 500 ms ACK limit of
  -- section 3.8.6.3. Should cover: TcpLayerTop.lean (the Finished clause of
  -- MeetsRfc and EndpointFinished).
  TcpProtoSpec.ValidFinishedTrace => not covered
  -- Connection log rule: a segment fit to send after the log (ValidTrace of
  -- the log with it appended). RFC 9293, with RFC 7323 and RFC 6528 as cited
  -- in ValidTrace. Should cover: TcpLayerTop.lean (the Allowed clause after
  -- each send).
  TcpProtoSpec.ValidOutgoing => not covered
  -- Connection log rule, the correct log. RFC 5681 section 4.2, RFC 9293
  -- sections 3.1, 3.4.1 (MUST-8, MUST-9) and 3.8.6.3, RFC 7323 sections 4.1
  -- and 5.4, RFC 6528 section 3. Should cover: TcpLayerTop.lean (via
  -- EndpointTrace).
  TcpProtoSpec.ValidTrace => not covered
  -- Connection log rule, SHOULD tier (RecommendedTrace only). RFC 9293
  -- section 3.8.6: "A TCP receiver SHOULD NOT shrink the window, i.e., move
  -- the right window edge to the left (SHLD-14)." Compares the window a
  -- segment announces with those announced before. Should cover:
  -- TcpLayerTop.lean, by a theorem against RecommendedTrace.
  TcpProtoSpec.WindowKeptOk => not covered
  -- Connection log rule, SHOULD tier (RecommendedTrace only). SHLD-5, RFC
  -- 9293 section 3.7.1: "TCP implementations SHOULD send an MSS Option in
  -- every SYN segment when its receive MSS differs from the default".
  -- Should cover: TcpLayerTop.lean, by a theorem against RecommendedTrace.
  TcpProtoSpec.MssOfferedOk => not covered
  -- Connection log rule, SHOULD tier (RecommendedTrace only). RFC 7323
  -- section 2.3: a <SYN,ACK> answering a <SYN> with a Window Scale option
  -- carries one. Should cover: TcpLayerTop.lean, by a theorem against
  -- RecommendedTrace.
  TcpProtoSpec.WsReplyOk => not covered
  -- Connection log rule, SHOULD tier (RecommendedTrace only). RFC 7323
  -- sections 3.2 and 5.2: TSecr zero without ACK; an <RST> answering a
  -- segment with TSopt echoes its TSval with TSval zero; an abort <RST>
  -- carries TSopt when Snd.TS.OK. Should cover: TcpLayerTop.lean, by a
  -- theorem against RecommendedTrace.
  TcpProtoSpec.TsOptionRecommendedOk => not covered
  -- Connection log rule, SHOULD tier (RecommendedTrace only). RFC 7323
  -- section 3.2: "If a non-<RST> segment is received without a TSopt, a TCP
  -- SHOULD silently drop the segment." Should cover: TcpLayerTop.lean, by a
  -- theorem against RecommendedTrace.
  TcpProtoSpec.MissingTsDropOk => not covered
  -- Arithmetic over RCV.NXT, RCV.WND and a lifted sequence position, no
  -- octets. RFC 9293 section 3.10.7.4 and RFC 5961 section 3.2: a nonexact
  -- RST in the current receive window draws a challenge ACK; other RSTs are
  -- dropped. Covered in the layer: TcpLayerArrive.arrive_rfc
  -- (layers/tcp/verification/TcpLayerArrive.lean), which names
  -- rstInCurrentWindow; it always mitigates (as if cfg.rfc5961Rst = true)
  -- and states only RSTs with no data.
  TcpProtoSpec.rstInCurrentWindow => not covered
  -- Connection log rule. SHLD-1, RFC 9293 section 3.4.1: the first SYN
  -- selects its ISS by the clock-plus-keyed-hash formula. The ISS is
  -- computed in `layers/tcp/src/lib.rs` (`isn`). Should cover:
  -- TcpLayerTop.lean, with TcpLayerIsn.lean's clock and core's `isn_hash`.
  TcpProtoSpec.IsnFormulaOk => not covered
  -- Connection log rule. SHLD-14, RFC 9293 section 3.8.6, at segment
  -- arrival: the right edge of the receive window is not moved left. Should
  -- cover: TcpLayerTop.lean.
  TcpProtoSpec.RecvWindowKeptOk => not covered
  -- Connection log rule. SHLD-31, RFC 9293 section 3.10.7.4, and RFC 2018
  -- section 8: in-window out-of-order data on a taken segment is held.
  -- Should cover: TcpLayerTop.lean.
  TcpProtoSpec.RetainOutOfOrderOk => not covered
  -- Connection log rule. SHLD-31 and RFC 2018 section 8 across outgoing
  -- segments: held out-of-order data stays reported (SACK) in later
  -- segments. Should cover: TcpLayerTop.lean.
  TcpProtoSpec.RetainOutOfOrderSendOk => not covered
  -- Connection log rule: reads SND.UNA before and after the segment, the
  -- agreed timestamps and the configuration's clock. RFC 7323 section 4.1:
  -- "A TSecr value received in a segment MAY be used to update the averaged
  -- RTT measurement only if the segment advances the left edge of the send
  -- window". Should cover: TcpLayerTop.lean (via RecvOk).
  TcpProtoSpec.RttmOk => not covered
