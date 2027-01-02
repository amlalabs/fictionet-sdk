import RfcAcceptance
import Library
import Sockets.Spec.Core
import TcpLayer.Effect.Arrive.RetryPassiveSyn
import TcpLayer.Effect.User.SendRefusal
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.ResetInTurn
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Step.Congestion.CongestionStepRfc
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Dispatch.FindDispatchRfc
import TcpLayer.Step.Dispatch.ListenRfc
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Step.Icmp
import TcpLayer.Lemmas.Segment.Out.SegmentOutRfc
import TcpLayer.Lemmas.SynSent.ArriveSynSentRfc
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Step.User.SetUserTimeoutKeepAliveReadback
import TcpProtoSpec
import TcpProtoSpec.Endpoint
import TcpWireSpec
import TcpLayer.Effect.Seq.Constants
import RfcAcceptance
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Acceptance.SliceFixtures
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Acceptance.UserFixtures
import TcpSegmentCheck
import LayerTcpAcceptance.Segments
import LayerTcpAcceptance.ChosenReply
import LayerTcpAcceptance.Calls
import LayerTcpAcceptance.SynUnacked
import LayerTcpAcceptance.RowStorage

/-! # RFC acceptance: the TCP layer

The top theorems of `crates/layers/tcp`, each checked against the TCP spec
(`rfc/tcp`, `TcpProtoSpec`). The mutant answers wrong on a segment Table 6
accepts. See `core/verification/README.md`, "The RFC acceptance test".
The other theorems are in `LayerTcpAcceptanceCongestion`,
`LayerTcpAcceptanceTier1` and `LayerTcpAcceptanceTop`; the examples are in
`LayerTcpAcceptance/`. -/


open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpSegmentCheck

namespace TcpLayerAcceptance

#rfc_acceptance TcpLayerAcceptable.acceptable_rfc
  (witness := ⟨4294967296#u64, 0#u64, 0#u32, 0#u64, emptyAck, by decide, by decide, by decide,
    by decide, by decide, by decide, trivial⟩)
  (mutant arrive.acceptable := fun _ _ _ _ => ok false)
  (refutes := fun claim => by
    have h := claim 4294967296#u64 0#u64 0#u32 0#u64 emptyAck (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    rw [Result.ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 729215280684056763)



/-! ## The user calls (`TcpLayerUser`) -/


#rfc_acceptance TcpLayerUser.calls_sockets
  (witness := ⟨Unit, Unit, heldRow, 0, ⟨by simp [heldRow], by simp [heldRow]⟩, by simp [heldRow], trivial⟩)
  (mutant user.Conn.send_refusal := fun _ => ok (some .ConnectionClosing))
  (refutes := fun claim => by
    have h := (claim heldRow 0 ⟨by simp [heldRow], by simp [heldRow]⟩ (by simp [heldRow])).1
    simp only [heldRow, Sockets.afterCommand] at h
    exact absurd h (by simp))
  (pin := 4100333074937009902)


#rfc_acceptance TcpLayerUser.calls_rfc
  (witness := ⟨Unit, Unit, Unit, closedRow, .ipv4 0 0, testAgreed, [], 0, no_refusals _ _, fun _ => by decide,
    by simp [closedRow], by simp [closedRow], by simp [closedRow], by simp [closedRow],
    by simp [closedRow], [], none, trivial⟩)
  (mutant user.Conn.send_refusal := fun _ => ok (some .ConnectionClosing))
  (refutes := fun claim => by
    have h := (claim closedRow (.ipv4 0 0) testAgreed ([] : List (TcpProtoSpec.Entry Unit)) 0
      (no_refusals _ _) (fun _ => by decide) (by simp [closedRow]) (by simp [closedRow]) (by simp [closedRow])
      (by simp [closedRow]) (by simp [closedRow]) [] none).1 .ConnectionClosing rfl
    have := h ([], TcpProtoSpec.Entry.refused 0 (TcpProtoSpec.UserCall.send [] false true)
      TcpProtoSpec.CallError.connectionClosing) (by simp [TcpProtoSpec.prefixes, TcpProtoSpec.prefixesAux])
    simp at this)
  (pin := 17549256858140064647)


#rfc_acceptance TcpLayerUser.open_active_rfc
  (witness := ⟨Unit, Unit, Unit, closedRow, .ipv4 1 3758096385, testAgreed, [], 0, none, groupEnds,
    no_refusals _ _, by simp [closedRow], by simp [groupEnds], by simp [groupEnds], rfl, trivial⟩)
  (mutant user.Conn.open_active_refusal := fun _ _ => ok none)
  (refutes := fun claim => by
    have h := (claim closedRow (.ipv4 1 3758096385) testAgreed ([] : List (TcpProtoSpec.Entry Unit))
      0 none groupEnds (no_refusals _ _) (by simp [closedRow]) (by simp [groupEnds])
      (by simp [groupEnds]) rfl).2 (Or.inl rfl) (by decide)
    simp at h)
  (pin := 10906269090983839608)


#rfc_acceptance TcpLayerUser.send_after_close_rfc
  (witness := ⟨Unit, Unit, Unit, heldRow, [], 0, [], by
      intro pe h; simp [TcpProtoSpec.prefixes, TcpProtoSpec.prefixesAux] at h,
    by simp, by simp [heldRow, TcpEffect.send_refusal_eq, TcpEffect.sendRefusal], trivial⟩)
  (mutant user.Conn.send_refusal := fun _ => ok none)
  (refutes := fun claim => by
    have h := claim closingRow [TcpProtoSpec.Entry.user (Message := Unit) 0 .close] 0 []
      (by intro pe hpe; simp [TcpProtoSpec.prefixes, TcpProtoSpec.prefixesAux] at hpe; subst hpe; trivial)
      (by simp [closingRow]) rfl
    have := h ([TcpProtoSpec.Entry.user 0 .close],
      TcpProtoSpec.Entry.user 0 (TcpProtoSpec.UserCall.send [] false true))
      (by simp [TcpProtoSpec.prefixes, TcpProtoSpec.prefixesAux])
    simp [TcpProtoSpec.Entry.closeCall] at this)
  (pin := 2449686452980099144)

/-! ## The arrival -/


#rfc_acceptance TcpLayerArrive.arrive_rfc
  (witness := by
    obtain ⟨d, sg, r, c', h1, h2, h3⟩ := witness_arrive
    exact ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, row, fun _ _ => ⟨_, rfl, rfl⟩, v4, sl ackBytes, ackSeg, d, sg, r, c', ack_decodes, h1, h2,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      (fun h => by cases h), by decide, fun _ => by decide, h3, trivial⟩)
  (mutant arrive.Conn.arrive_open := fun _ _ _ _ c _ _ => ok (.None, c))
  (refutes := fun claim => by
    obtain ⟨d, sg, r, c', h1, h2, -⟩ := witness_arrive
    have h := (claim asRef asMut asRefRuns asMutRuns row (fun _ _ => ⟨_, rfl, rfl⟩) v4 (sl ackBytes) ackSeg d sg .None row ack_decodes h1 h2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun h => by cases h) (by decide) (fun _ => by decide) rfl).2.1 (by decide +kernel) (by decide)
      (fun hz => by rcases hz.2.2.1 with ⟨h0, _⟩ | ⟨h0, _⟩ <;> (revert h0; decide))
    rcases h.2 (fun x => by have := x.1; simp [row] at this) with ⟨-, h2⟩ | ⟨lifted, -, hretry⟩
    swap
    · rw [TcpEffect.retry_passive_syn_of_other_state asRef asMut asRefRuns asMutRuns row sg lifted false false
        (by intro h; simp [row] at h)] at hretry
      simp at hretry
    have hpacedF : decide (row.incarnation.recv_cold.invalid_ack_at.val ≤ row.now.val ∧
        row.now.val - row.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val) = false := by
      simp [row, defRecvCold, seq.FAR_val]
    simp only [hpacedF, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h2
    have hcr : ∀ c0 : conn.Conn (Slice U8) (Slice assemble.Run),
        c0.incarnation.state ≠ .SynReceived →
        arrive.Conn.crossing_syn_ack_arrived asRef asMut asRefRuns asMutRuns c0 sg = ok c0 :=
      fun c0 hns => TcpLayerArrive.crossing_arrived_inactive asRef asMut asRefRuns asMutRuns c0 sg (Or.inl hns)
    have hst0 : ∀ b : Bool,
        ({ (if b = true then { row with incarnation.recv_cold.invalid_ack_at := row.now } else row) with
          incarnation.ack_owed := true, owes := true } :
          conn.Conn (Slice U8) (Slice assemble.Run)).incarnation.state ≠ .SynReceived := by
      intro b; cases b <;> (intro h; simp [row] at h)
    rw [hcr _ (hst0 _), ite_self] at h2
    have := congrArg conn.Conn.owes (TcpLayerArrive.ok_inj h2)
    simp [row] at this)
  (pin := 5372175866450641801)


/-! ## The segment out -/


#rfc_acceptance TcpLayerSegmentOut.segment_out_rfc
  (witness := by
    obtain ⟨b, out', hb, hw⟩ := witness_out
    exact ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, rowT, ackPlan, b, sl (List.replicate 20 0#u8), out',
      by decide, by decide, by decide, by decide, rowT_hsum, rowT_hml, ⟨sl [], rfl⟩,
      rowT_not_lost, plan_T, hb, hw, trivial⟩)
  (mutant output.Conn.write := fun _ _ _ _ _ _ out => ok (true, out))
  (refutes := fun claim => by
    obtain ⟨b, out', hb, -⟩ := witness_out
    obtain ⟨s, hs, -⟩ := claim asRef asMut asRefRuns asMutRuns rowT ackPlan b
      (sl (List.replicate 20 0#u8)) (sl (List.replicate 20 0#u8)) (by decide) (by decide)
      (by decide) (by decide) rowT_hsum rowT_hml ⟨sl [], rfl⟩ rowT_not_lost plan_T hb rfl
    revert hs
    simp [rowT, rowA, v4, TcpProtoSpec.decode, TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt,
      TcpProtoSpec.fixedHeaderLen, TcpProtoSpec.maxSegmentLen])
  (pin := 13265546966267332442)


#rfc_acceptance TcpLayerSegmentOut.segment_written_rfc
  (witness := by
    obtain ⟨b, out', hb, hw⟩ := witness_out
    exact ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, rowT, ackPlan, b, sl (List.replicate 20 0#u8), out',
      by decide, by decide, by decide, rowT_hsum, rowT_hml, ⟨sl [], rfl⟩, hb, hw, trivial⟩)
  (mutant output.Conn.write := fun _ _ _ _ _ _ out => ok (true, out))
  (refutes := fun claim => by
    obtain ⟨b, out', hb, -⟩ := witness_out
    obtain ⟨s, hs, -⟩ := claim asRef asMut asRefRuns asMutRuns rowT ackPlan b (sl (List.replicate 20 0#u8))
      (sl (List.replicate 20 0#u8)) (by decide) (by decide) (by decide)
      rowT_hsum rowT_hml ⟨sl [], rfl⟩ hb rfl
    revert hs
    simp [rowT, rowA, v4, TcpProtoSpec.decode, TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt,
      TcpProtoSpec.fixedHeaderLen, TcpProtoSpec.maxSegmentLen])
  (pin := 9364833413816587069)


/-! ## The host (`TcpLayerHost`) -/


#rfc_acceptance TcpLayerHost.syn_ignored_rfc
  (witness := ⟨groupSynDatagram, toGroup, 2#u8, groupSyn, rfl, trivial⟩)
  (mutant syn_ignored := fun _ _ _ => ok false)
  (refutes := fun claim => by
    obtain ⟨_, -, read⟩ := claim groupSynDatagram toGroup 2#u8 groupSyn rfl
    have flags := Library.ok_inj read
    revert flags
    decide +kernel)
  (pin := 4329291816957415239)


/-! ## ICMP errors (`TcpLayerIcmp`) -/


#rfc_acceptance TcpLayerIcmp.icmp_rfc
  (witness := ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, Unit, row, row, quenchMsg, false, 0#u32,
    0#u16, 0#u16, .Kept, quenchErr, rfl, rfl, rfl, quench_kept, trivial⟩)
  (mutant icmp.Conn.icmp_error_with_quote := fun _ _ _ _ c _ _ _ _ _ => ok (.Abort, c))
  (refutes := fun claim => by
    have h := (claim asRef asMut asRefRuns asMutRuns row row quenchMsg false 0#u32 0#u16 0#u16 .Abort quenchErr
      rfl rfl rfl rfl).1
      (by decide)
    exact absurd h.1 (by simp))
  (pin := 8738201997065118057)


/-! ## Host dispatch, CLOSED and LISTEN (`TcpLayerDispatch`) -/


#rfc_acceptance TcpLayerDispatch.write_reset_rfc
  (witness := ⟨Unit, Slice U8, Slice assemble.Run, Slice (Option (conn.Conn (Slice U8) (Slice assemble.Run))), Slice Owed, testMem,
    lawfulOwed, testHost, sl (List.replicate 20 0#u8), ackSegR, emptyAck, .Reset 0#u32,
    by simp [testHost, lawfulOwed, sl1], by simp [testHost, lawfulOwed, sl1],
    0#usize, testHost_chosen, by simp [testHost], owedRst, testHost_reply,
    by simp [sl, Slice.length, owedRst], rfl,
    rfl, rfl, by decide,
    by simp [ackSegR, emptyAck], by simp [ackSegR], by decide, ack_reset_for,
    ⟨by simp [owedRst, emptyAck], by simp [owedRst, emptyAck]⟩, trivial⟩)
  (mutant Tcp.write_reset := fun _ s out => ok (s, out))
  (refutes := fun claim => by
    obtain ⟨s', out', r, hwr, henc, -⟩ := claim (mem := testMem) lawfulOwed testHost
      (sl (List.replicate 20 0#u8)) ackSegR emptyAck (.Reset 0#u32)
      (by simp [testHost, lawfulOwed, sl1]) (by simp [testHost, lawfulOwed, sl1])
      testHost_chosen (by simp [testHost]) testHost_reply (by simp [sl, Slice.length, owedRst]) rfl
      rfl rfl (by decide)
      (by simp [ackSegR, emptyAck]) (by simp [ackSegR]) (by decide) ack_reset_for
      ⟨by simp [owedRst, emptyAck], by simp [owedRst, emptyAck]⟩
    obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hwr)
    have hdec := henc.1
    revert hdec
    simp [owedRst, v4, sl, TcpProtoSpec.decode, TcpProtoSpec.parseHeader,
      TcpProtoSpec.byteAt, TcpProtoSpec.fixedHeaderLen, TcpProtoSpec.maxSegmentLen])
  (pin := 8664673866953622053)


#rfc_acceptance TcpLayerDispatch.closed_rfc
  (witness := ⟨Unit, Slice U8, Slice assemble.Run, Slice (Option (conn.Conn (Slice U8) (Slice assemble.Run))), Slice Owed, testMem,
    lawfulOwed, ackSegR, plainAckArr, by decide, rfl, rfl, by decide,
    by simp [ackSegR, plainAckArr, emptyAck], by simp [ackSegR], trivial⟩)
  (mutant arrive.reset_for := fun _ => ok .None)
  (refutes := fun claim => by
    obtain ⟨rep, hrep, hnone, -⟩ := claim (mem := testMem) lawfulOwed ackSegR plainAckArr
      (by decide) rfl rfl (by decide) (by simp [ackSegR, plainAckArr, emptyAck]) (by simp [ackSegR])
    have e := TcpLayerArrive.ok_inj hrep
    subst e
    have hcl := hnone rfl
    simp [TcpProtoSpec.ClosedOk, TcpProtoSpec.discardsSyn, plainAckArr, emptyAck] at hcl
    exact absurd hcl (by decide))
  (pin := 13899620899903163585)


#rfc_acceptance TcpLayerDispatch.listen_rfc
  (witness := ⟨0, Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, listenRow,
    Array.repeat 32#usize 0#u8, dummyDecoded, ackSegR, row.ends, 0#u64,
    plainAckArr, .Reset 0#u32, listenRow, 20#usize, by decide, rfl,
    ⟨rfl, rfl, rfl, rfl, by decide, rfl⟩, dummy_ack_segment, listen_ack_reply, trivial⟩)
  (mutant fictionet_layer_tcp.listen := fun _ _ _ _ r _ _ _ _ _ _ _ => ok (.None, r))
  (refutes := fun claim => by
    have h := (claim (mmsS := 0) asRef asMut asRefRuns asMutRuns listenRow (Array.repeat 32#usize 0#u8)
      dummyDecoded ackSegR row.ends 0#u64 plainAckArr .None listenRow 20#usize (by decide) rfl
      ⟨rfl, rfl, rfl, rfl, by decide, rfl⟩ dummy_ack_segment rfl).2.1 (by decide) (by decide)
    exact absurd h.1 (by simp))
  (pin := 17466484535006652421)


#rfc_acceptance TcpLayerDispatch.find_dispatch_rfc
  (witness := ⟨Unit, Slice U8, Slice assemble.Run, Slice (Option (conn.Conn (Slice U8) (Slice assemble.Run))), Slice Owed, testMem,
    testHost, [some row], v4, 0#u16, 0#u16, row.ends, rfl, plainRstArr, by decide, 1#usize,
    testHost_count, rfl,
    fun _ _ => by simp [testMem, sliceRows, testHost, sl1], trivial⟩)
  (mutant Tcp.find_for := fun _ _ _ _ _ => ok none)
  (refutes := fun claim => by
    obtain ⟨res, hfind, hpost⟩ := claim (mem := testMem) testHost [some row] v4 0#u16 0#u16 row.ends rfl
      plainRstArr (by decide) 1#usize testHost_count rfl
      (fun _ _ => by simp [testMem, sliceRows, testHost, sl1])
    have e := TcpLayerArrive.ok_inj hfind
    subst e
    have hd := hpost none (by
      simp only [TcpProtoSpec.ClosedOk, plainRstArr, rstSeg]
      have : (TcpProtoSpec.Flags.ofNat 4).rst = true := by decide
      simp [this])
    exact hd.1 (by simp [row]))
  (pin := 17949586466894891075)


/-! ## SYN-SENT arrival (`TcpLayerSynSent`) -/


#rfc_acceptance TcpLayerSynSent.arrive_syn_sent_rfc
  (witness := ⟨.ipv4 0 0, Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, synSentRow,
    { synSentRow with owes := true },
    dummyDecoded, ackSegR, sl [], 0#u8, .Reset 0#u32, testLocalCfg, testAgreed, synSentLog, badAckRx,
    by decide, by decide, rfl, rfl, rfl, by decide, by decide, rfl, by decide, by decide, by decide,
    rfl, rfl, by decide, by simp [ackSegR, badAckRx, plainAckArr, emptyAck], by simp [ackSegR],
    20#usize, ⟨rfl, rfl, rfl, rfl, by decide, rfl⟩, dummy_ack_segment, by decide, by decide,
    (fun offered => (syn_sent_no_timestamp_offer offered).elim),
    (fun _ => syn_sent_no_unsent_echo),
    syn_sent_bad_ack, trivial⟩)
  (mutant arrive.Conn.arrive_syn_sent := fun _ _ _ _ c _ _ _ _ _ _ => ok (.None, { c with owes := true }))
  (refutes := fun claim => by
    obtain ⟨act, hact, _, hrst, _, _⟩ := claim (net := .ipv4 0 0) asRef asMut asRefRuns asMutRuns synSentRow { synSentRow with owes := true }
      dummyDecoded ackSegR (sl []) 0#u8 .None testLocalCfg testAgreed synSentLog badAckRx
      (by decide) (by decide) rfl rfl rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide)
      rfl rfl (by decide) (by simp [ackSegR, badAckRx, plainAckArr, emptyAck]) (by simp [ackSegR])
      20#usize ⟨rfl, rfl, rfl, rfl, by decide, rfl⟩ dummy_ack_segment (by decide) (by decide)
      (fun offered => (syn_sent_no_timestamp_offer offered).elim)
      (fun _ => syn_sent_no_unsent_echo) rfl
    have h1 : TcpProtoSpec.rstEchoAccepted testLocalCfg testAgreed synSentLog
        { badAckRx with d := { badAckRx.d with action := act } } = true := by
      cases act <;> decide
    have hp : TcpProtoSpec.phase testAgreed synSentLog = .synSent := by decide
    have hcond : ({ badAckRx with d := { badAckRx.d with action := act } }.seg.header.flags.ack = true ∧
        (TcpProtoSpec.le32 { badAckRx with d := { badAckRx.d with action := act } }.seg.header.ack
            ((TcpProtoSpec.sndState testAgreed synSentLog).iss.getD 0) = true ∨
         TcpProtoSpec.lt32 (TcpProtoSpec.sndState testAgreed synSentLog).nxt
            { badAckRx with d := { badAckRx.d with action := act } }.seg.header.ack = true)) := by
      cases act <;> decide
    have hr : ({ badAckRx with d := { badAckRx.d with action := act } }.seg.header.flags.rst = false) := by
      cases act <;> decide
    unfold TcpProtoSpec.ActionOk at hact
    simp only [h1, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hp, hcond, hr] at hact
    have reset := (hrst hact).1
    rw [ack_reset_for] at reset
    have impossible := TcpLayerArrive.ok_inj reset
    cases impossible)
  (pin := 376460166366504929)


/-! ## Congestion control (`TcpLayerCongestion`) -/


#rfc_acceptance TcpLayerCongestion.initial_window_rfc
  (witness := ⟨1460#u64, 4380#u64, iw_1460, trivial⟩)
  (mutant congestion.initial_window := fun _ => ok 0#u64)
  (refutes := fun claim => by
    have h := claim 1460#u64 0#u64 rfl
    revert h
    decide)
  (pin := 17421434232664968616)


#rfc_acceptance TcpLayerCongestion.loss_threshold_rfc
  (witness := ⟨10000#u64, 1460#u64, 5000#u64, lt_10000, trivial⟩)
  (mutant congestion.loss_threshold := fun _ _ => ok 0#u64)
  (refutes := fun claim => by
    have h := claim 10000#u64 1460#u64 0#u64 rfl
    revert h
    decide)
  (pin := 5869681412220659675)


#rfc_acceptance TcpLayerCongestion.congestion_step_rfc
  (witness := ⟨Unit, testAgreed, testCong, trivial⟩)
  (mutant congestion.timeout := fun c _ _ _ => ok { c with cwnd := 100000#u64 })
  (refutes := fun claim => by
    let txSyn : TcpProtoSpec.Tx :=
      { t := 0, bytes := [], seg := synSeg, ect := false, dontFragment := false,
        pathProbeLimit := none,
        loc := { rcvWnd := 0, ipOptionSize := 0, sndUp := none, held := fun _ => false } }
    let sm : TcpProtoSpec.SendMore :=
      { diffserv := 0, ttl := 64, sourceRoute := none,
        localAddress := .v4 0#32 }
    have h := (claim testAgreed testCong).2.2.1 0#u64 0#u64 { testCong with cwnd := 100000#u64 } false
      ([TcpProtoSpec.Entry.sent (Message := Unit) txSyn sm, TcpProtoSpec.Entry.timerExpired 1])
      1 rfl (by decide) (by decide) (by decide) rfl
    have hcwnd := h.2.1
    revert hcwnd
    decide)
  (pin := 14791925554165308231)


/-! ## Ingress dispatch and reset egress (`TcpLayerCalls`) -/


#rfc_acceptance TcpLayerCalls.take_dispatch_rfc
  (witness := ⟨Unit, Slice U8, Slice assemble.Run, Unit, Slice Owed, topMem,
    lawfulOwed, emptyRows_lawful, buffer_lawful, topHost, topHost, [], 0#usize, plainDatagram, unicastNetwork, sl [],
    .Taken, 0#u8, 0#u64, 0#u32, .Dropped, rfl, rfl, fun _ h => absurd h (by simp), fun _ h => absurd h (by simp),
    fun _ h => absurd h (by simp), fun _ h => absurd h (by simp),
    by decide +kernel,
    plain_syns_of, top_take_empty_dropped, trivial⟩)
  (mutant Tcp.take := fun _ s _ _ _ _ _ _ => ok (.Closed, s))
  (refutes := fun claim => by
    have h := claim (mem := topMem) lawfulOwed emptyRows_lawful buffer_lawful topHost topHost [] 0#usize
      plainDatagram unicastNetwork (sl []) .Taken 0#u8 0#u64 0#u32 .Closed rfl rfl
      (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp))
      (fun _ h => absurd h (by simp)) (by decide +kernel) plain_syns_of rfl
    rcases h with ⟨_, hdrop, _, _⟩ | ⟨_, hacc, _⟩
    · cases hdrop
    · have h20 := hacc.1; simp [TcpProtoSpec.fixedHeaderLen, sl] at h20)
  (pin := 3675042274606068000)


#rfc_acceptance TcpLayerCalls.prepare_emit_reset_rfc
  (witness := ⟨Unit, Slice U8, Slice assemble.Run, Unit, Slice Owed, topMem, lawfulOwed, owingHost, 0#u64,
    sl (List.replicate 20 0#u8), ackSegR, emptyAck, .Reset 0#u32, owedRst, owing_start, owing_len, owing_some, rfl,
    owing_oldest, sl20_length, rfl, rfl, rfl, by decide, rfl, by decide, by decide, ack_reset_for, ⟨rfl, rfl⟩, rfl,
    trivial⟩)
  (mutant Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit :=
    fun _ s _ out => ok (s, out))
  (refutes := fun claim => by
    obtain ⟨-, hdr, s1, -, -, -, -, s2, out', r, hemit, -, henc, -⟩ :=
      claim (mem := topMem) lawfulOwed (s := owingHost) 0#u64 (sl (List.replicate 20 0#u8)) ackSegR emptyAck (.Reset 0#u32)
        owing_start owing_len owing_some rfl owing_oldest sl20_length rfl rfl rfl (by decide) rfl (by decide)
        (by decide) ack_reset_for ⟨rfl, rfl⟩ rfl
    obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hemit)
    have hdec := henc.1
    revert hdec
    simp [owedRst, v4, sl, TcpProtoSpec.decode, TcpProtoSpec.parseHeader,
      TcpProtoSpec.byteAt, TcpProtoSpec.fixedHeaderLen, TcpProtoSpec.maxSegmentLen])
  (pin := 7212928489724974412)

/-! The mutant sends no reply again once one has gone. -/
#rfc_acceptance TcpLayerCalls.prepare_emit_reset_after_row_rfc
  (witness := by
    obtain ⟨-, _, s1, prepared, -⟩ := TcpLayerCalls.prepare_emit_reset_rfc (mem := topMem) lawfulOwed
      (s := owingHost) 0#u64 (sl (List.replicate 20 0#u8)) ackSegR emptyAck (.Reset 0#u32)
      owing_start owing_len owing_some rfl owing_oldest sl20_length rfl rfl rfl (by decide) rfl (by decide)
      (by decide) ack_reset_for ⟨rfl, rfl⟩ rfl
    exact ⟨Unit, Slice U8, Slice assemble.Run, Unit, Slice Owed, topMem, lawfulOwed, owingHost, 0#u64,
      sl (List.replicate 20 0#u8), ackSegR, emptyAck, .Reset 0#u32, owedRst, owing_start, owing_len, owing_some,
      rfl, owing_oldest, sl20_length, rfl, rfl, rfl, by decide, rfl, by decide, by decide, ack_reset_for, ⟨rfl, rfl⟩,
      emptyRows_lawful, _, s1, prepared, trivial⟩)
  (mutant Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare :=
    fun mem s now => if s.reply_last then ok (none, s) else
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now)
  (refutes := fun claim => by
    obtain ⟨_, _, sends, -⟩ | ⟨_, _, sends, -⟩ :=
      claim (mem := topMem) lawfulOwed (s := { owingHost with reply_last := true }) 0#u64
        (sl (List.replicate 20 0#u8)) ackSegR emptyAck (.Reset 0#u32)
        owing_start owing_len owing_some rfl owing_oldest sl20_length rfl rfl rfl (by decide) rfl (by decide)
        (by decide) ack_reset_for ⟨rfl, rfl⟩ emptyRows_lawful rfl
    · cases (Prod.mk.inj (TcpLayerArrive.ok_inj sends)).1
    · cases sends)
  (pin := 3753523589517103697)


end TcpLayerAcceptance
