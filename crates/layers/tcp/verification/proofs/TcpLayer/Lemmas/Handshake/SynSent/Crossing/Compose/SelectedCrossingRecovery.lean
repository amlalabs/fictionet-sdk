import TcpLayer.Lemmas.Data.EcnRefused
import TcpLayer.Lemmas.Row.Recovery.Base.HoldAgreed
import TcpLayer.Lemmas.Row.Recovery.Base.TimerAgreed
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Compose.SelectedCrossingRecovery.RowOk

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopFrame
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerTopHandshakeSynSentCrossingStep (crossingInc crossingInc_entries crossingInc_proto)
open TcpLayerTopHandshakeSynSentCrossingArrive (SynSentCrossingGuard crossingRx crossingAgreed
  CrossingRowOk)
open TcpLayerArrive (bind_ok_inv ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentCrossingCompose

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The recovery state across a crossing `<SYN>`: timeout recovery exactly when
the SYN-SENT row was in it. -/
theorem crossing_recovery_timeout_iff {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14) (after : conn.Conn B E)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      ok (.None, after)) :
    after.congestion.recovery = .Timeout ↔ c.congestion.recovery = .Timeout := by
  rw [(crossing_congestion_opened bR bM eR eM c mss ws sack_perm seg bytes shift v noAck noRst
    synSet room positive hshift after run).2.1]
  show (match c.incarnation.congestion.recovery with
    | .Timeout => (.Timeout : congestion.Recovery) | _ => .None) = .Timeout ↔
      c.incarnation.congestion.recovery = .Timeout
  cases c.incarnation.congestion.recovery <;> simp

/-- Read all post-crossing fields from the selected bare SYN and its native row. -/
theorem selected_crossing_row_reads {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {log : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn B E} {inc : Inc Msg}
    {a : Agreed} {x : Rx} {more : RecvMore}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {v clock : U64}
    (matched : RowMatchesInc deviceMtu lwB lwE log nm row inc) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (old : TcpLayerTopRowReads.RowReads deviceMtu row inc)
    (maxEq : row.send.max.val = row.send.iss.val + 1)
    (unaIss : row.send.una = row.send.iss)
    (notReopened : row.reopen.from_tw = false) (noProc : NoProc inc.proto)
    (noFin : ourFinSeq inc.proto = none)
    (oursInitial : ∀ o ∈ ourSyns inc.proto, o.isInitialSyn = true)
    (resent : 1 < ((ourSyns inc.proto).filter (·.isInitialSyn)).length →
      row.congestion.recovery = .Timeout)
    (oldClock : row.now.val ≤ clock.val)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (header : TcpSegmentRfc.hdrOf decoded.fields = x.seg.header)
    (hx : x = TcpLayerTopHandshakeSynSentCrossingArrive.crossingRx { row with now := clock }
      x.t x.bytes x.arrival (decoded.options.timestamps.map fun ts => UInt32.ofNat ts.value.val))
    (noAck : ((sg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((sg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok v)
    (positive : v ≠ 0#u64) (shiftBound : row.agreed.receive_shift.val ≤ 14)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg bytes row.agreed.receive_shift =
        ok (.None, after)) :
    TcpLayerTopRowReads.RowReads deviceMtu after (crossingInc inc a x more) := by
  have fresh := old.syn_sent state
  have seeds := selected_crossing_awaited_reads (a := a) (more := more)
    matched state sent fresh noProc oursInitial
    oldClock decode segment header hx noAck noRst synSet room positive shiftBound run
  obtain ⟨spec, -, hdr, _, _, _, _, _, _, _, _, flags, wireSeq, -⟩ :=
    TcpLayerTopCloseArriveCommon.decode_received_ok_spec_facts decode segment
  have headerRead : x.seg.header = spec.header := header.symm.trans hdr
  have syn : x.seg.isSyn = true := by
    change x.seg.header.flags.syn = true
    rw [headerRead, flags]
    exact (ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.SYN))).trans synSet
  have ack : x.seg.header.flags.ack = false := by
    rw [headerRead, flags]
    exact (ok_inj ((TcpLayerArrive.has_ack sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.ACK))).trans noAck
  have initial : x.seg.isInitialSyn = true := by
    simp [Segment.isInitialSyn, show x.seg.header.flags.syn = true from syn, ack]
  have processed : x.d.action = .process := by rw [congrArg Rx.d hx]; rfl
  obtain ⟨after', nativeRun, st, -, -, -, nowRead, -, ackOwed, -, -, iss, una, maxRead,
    -, nextRead, -, -, _, _, irs, -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts bR bM eR eM
      { row with now := clock } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet
      room positive shiftBound
      (TcpLayerTopHandshakeSynSentCrossingRow.crossing_reads_window bR bM eR eM
        noAck noRst synSet room positive shiftBound run)
  rw [run] at nativeRun
  obtain rfl := (Prod.mk.inj (ok_inj nativeRun)).2
  have kept := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_hrow bR bM eR eM row clock
    oldClock decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
    sg bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound after run
  obtain ⟨challenge, seen, marker, enabled⟩ := crossing_read_frames bR bM eR eM row clock
    decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
    sg bytes v noAck noRst synSet room positive shiftBound state sent fresh.ecn_off after run
  have four : HasFourTuple row.state := by rw [state]; trivial
  have hmax : after.send.max.val = after.send.iss.val + 1 := by rw [maxRead, iss]; exact maxEq
  have unsent := TcpLayerTopRowReads.unsent_of_not (row := after) (Or.inr (by
    intro he
    have hv := congrArg UScalar.val he
    omega))
  obtain ⟨probesOff, probesOn, -⟩ := TcpLayerTopHandshakeSynSentCrossingSync.crossing_sync_native
    bR bM eR eM row clock decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet room
    positive shiftBound state after run
  have probeAnswered : after.probe_answered = row.probe_answered := kept .probeAnswered (by decide)
  have ece := kept .ecnState (by decide)
  simp only [Part.Same] at ece
  have loss := kept .sendColdLoss (by decide)
  simp only [Part.Same] at loss
  have opened := crossing_congestion_opened bR bM eR eM { row with now := clock }
    decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg bytes
    row.agreed.receive_shift v noAck noRst synSet room positive shiftBound after run
  -- the crossing SYN keeps SYN-SENT's `early_fin = FAR`: no FIN is kept
  have earlyFar : after.recv_cold.early_fin = seq.FAR := by
    obtain ⟨-, -, -, -, -, -, efinN, -⟩ := crossing_more_native bR bM eR eM row clock
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound state
      after run
    exact efinN.trans fresh.early_far
  have noPeerAck : crossingAckSeen (inc.proto ++ [.received x]) = false :=
    TcpProtoSpec.Progress.crossingAckSeen_false_of _ (fun r member hpr => by
      rw [TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx, List.mem_append] at member
      rcases member with oldRx | current
      · exact absurd hpr (noProc r oldRx)
      · obtain rfl := List.mem_singleton.mp current
        exact ack)
  -- the crossing row has sent no SYN,ACK yet: every SYN of ours is an initial SYN
  have noSynAck : (ourSyns (crossingInc inc a x more).proto).any (·.isSynAck) = false := by
    rw [crossingInc_proto, TcpLayerTopDataRfcRx.ourSyns_snoc_received]
    apply List.any_eq_false.mpr
    intro s hs h
    have hi := oursInitial s hs
    simp only [Segment.isInitialSyn, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hi
    simp only [Segment.isSynAck, hi.2, Bool.and_false, Bool.false_eq_true] at h
  have fsa := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_first_syn_ack bR bM eR eM row
    clock decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg
    bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound after run
  have firstAck : after.send_cold.first_syn_ack = .Owed := by
    rw [fsa]
    simp only [show row.incarnation.send.iss < row.incarnation.send.max from sent, ↓reduceIte]
  have peerSetup (on : after.agreed.ecn = .On) : x.seg.isEcnSetup = true := by
    have native := crossing_more_native bR bM eR eM row clock decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg bytes
      row.agreed.receive_shift v noAck noRst synSet room positive shiftBound state after run
    have bits := native.2.2.2.2.2.2.2.1 on
    rcases bits with oldOn | ⟨hece, hcwr⟩
    · rw [fresh.ecn_off] at oldOn
      cases oldOn
    have wireEce : x.seg.header.flags.ece = true := by
      rw [headerRead, flags]
      exact (wire_bit sg.flags arrive.ECE 6 (by simp [arrive.ECE_eq])).trans hece
    have wireCwr : x.seg.header.flags.cwr = true := by
      rw [headerRead, flags]
      exact (wire_bit sg.flags arrive.CWR 7 (by simp [arrive.CWR_eq])).trans hcwr
    simp [Segment.isEcnSetup, Segment.isEcnSetupSyn, initial, wireEce, wireCwr]
  have peers := TcpLayerTopHandshakeSynSentAgreedOk.peerSyns_snoc_syn noProc processed syn
  have refusal := TcpLayerEcnRefused.ecnRefused_snoc_first (x := x)
    (TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc noProc)
  refine TcpLayerTopRowReads.RowReads.of_states [.SynReceived] (TcpLayerTopRowReads.state_mem_single (show after.state = .SynReceived from st)) ?_
  states_rest
  case first_syn_ack =>
    intro _
    exact ⟨fun _ _ _ => by rw [firstAck, noSynAck]; rfl,
      fun _ => ⟨(fun e => by cases st.symm.trans e), fun _ _ => noSynAck⟩⟩
  case fin_past_iss =>
    exact TcpLayerTopRowReads.finPastIss_of_same old.fin_past_iss (fun _ => four) (kept .sendFin (by decide)) iss maxRead
  case mss_pos =>
    exact fun _ => crossing_mssPos bR bM eR eM row clock decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg bytes row.agreed.receive_shift
      v noAck noRst synSet room positive shiftBound state after run
  case iss_guard =>
    exact crossing_issGuard bR bM eR eM row clock oldClock decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg bytes row.agreed.receive_shift
      v noAck noRst synSet room positive shiftBound state after run old
  case fast_recover_lt_ru =>
    exact TcpLayerTopRowReads.fastRecoverLtRu_of_not_fast
      (by rw [opened.2.1]; cases row.incarnation.congestion.recovery <;> decide)
  case timer_resend_cursor =>
    exact TcpLayerTopRowReads.timeoutResendCursor_of_unacked old.timer_resend_cursor four unaIss
      (una.trans (unaIss.trans iss.symm))
      (TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_resend bR bM eR eM row
        clock decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg
        bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound after run)
      (by rw [opened.2.1]; cases row.incarnation.congestion.recovery <;> decide)
      (fun _ => (Nat.le_of_eq (congrArg UScalar.val (nextRead.trans (unaIss.symm.trans una.symm)))).trans
        (Nat.le_succ _))
  case fast_una_le =>
    exact TcpLayerTopRowReads.fastUnaLe_of_not_fast
      (by rw [opened.2.1]; cases row.incarnation.congestion.recovery <;> decide)
  case cwnd_le_largest =>
    exact TcpLayerTopRowReads.cwndLeLargest_of_iw opened.2.2.1
      (Nat.le_trans opened.2.2.2.2.2.2.1 (by decide))
      (by rw [opened.2.2.2.2.2.1]; decide)
  case cwnd_floor =>
    -- the crossing opens ssthresh at the largest window and cwnd at least SMSS; SND.UNA and the
    -- probe position are kept
    intro _
    obtain ⟨-, -, ord0⟩ := old.cwnd_floor four
    refine ⟨?_, fun _ => opened.2.2.2.2.2.2.2.2, ?_⟩
    · rw [opened.2.2.2.2.2.1]; have := opened.2.2.2.2.2.2.1; omega
    · rw [TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_probe_at bR bM eR eM row clock
        oldClock decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound after run, una, iss]
      exact ord0
  case ka_off_probes =>
    intro _ off
    cases hid : row.idle
    · have ka : after.keep_alive_ms = row.keep_alive_ms := kept .keepAliveMs (by decide)
      change after.incarnation.probes_unanswered = 0#u8
      rw [probesOff hid]
      exact old.ka_off_probes four (ka.symm.trans off)
    · exact (probesOn hid).1
  case ecn_off_quiet =>
    exact TcpLayerTopRowReads.ecnOffQuiet_of_clear (ece.1.trans fresh.ece_clear)
  case ecn_may_mark =>
    intro _ _ _ on
    have hen := enabled on
    have allSetup : ∀ s ∈ ourSyns inc.proto, s.isEcnSetup = true := by
      intro s h
      simpa [hen] using (matched.syn_sent_syns state s h).2.2.1
    have oursNe : ourSyns inc.proto ≠ [] := by
      intro empty
      have ph := TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row matched state sent
      simp [TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_noProc _ noProc, empty] at ph
    have ourSetup : (txs inc.proto).any (·.seg.isEcnSetup) = true := by
      obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ oursNe
      have hset := allSetup s hs
      unfold ourSyns at hs
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hs).1
      exact List.any_eq_true.mpr ⟨t, ht, hset⟩
    have noOurNonSetup : (txs inc.proto).any (·.seg.isNonEcnSetup) = false := by
      apply List.any_eq_false.mpr
      intro t ht
      by_cases hs : t.seg.isSyn = true
      · have hm : t.seg ∈ ourSyns inc.proto := List.mem_filter.mpr
          ⟨List.mem_map.mpr ⟨t, ht, rfl⟩, hs⟩
        simp [Segment.isNonEcnSetup, allSetup t.seg hm]
      · simp [Segment.isNonEcnSetup, Bool.eq_false_iff.mpr hs]
    rw [crossingInc_proto, ecnMayMark, refusal, peers,
      TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx]
    have peerNot : x.seg.isNonEcnSetup = false := by simp [Segment.isNonEcnSetup, peerSetup on]
    simp [ourSetup, noOurNonSetup, peerSetup on, peerNot]
  case ecn_unrefused =>
    intro _ on
    rw [crossingInc_proto, refusal, peers]
    simp [Segment.isNonEcnSetup, peerSetup on]
  case challenge_sync =>
    intro _
    obtain ⟨oldWindow, count⟩ := old.challenge_sync four
    rw [challenge]
    refine ⟨by rw [nowRead]; exact oldWindow.trans oldClock, ?_⟩
    intro rb key
    have zeroBound := count rb key
    rw [TcpLayerTopHandshakeSynSentAgreedEventCommon.challengeCountSince_noProc
      _ _ _ _ noProc] at zeroBound
    exact zeroBound.trans (Nat.zero_le _)
  case probe_sync =>
    intro _
    obtain ⟨oldSeen, oldAnswered⟩ := old.probe_sync four
    have same : TcpLayerTopRowReads.effProbeAny a (inc.proto ++ [.received x]) =
        TcpLayerTopRowReads.effProbeAny inc.agreed inc.proto :=
      (effProbeAny_crossing a (x := x) noProc).2.trans
        (effProbeAny_crossing inc.agreed (x := x) noProc).1.symm
    rw [seen, probeAnswered, crossingInc_proto]
    refine ⟨?_, oldAnswered⟩
    change (row.retrans.probe_seen = true ↔
      TcpLayerTopRowReads.effProbeAny a (inc.proto ++ [.received x]) = true)
    rw [same]
    exact oldSeen
  case crossing_taken =>
    exact TcpLayerTopRowReads.crossingTaken_of_awaited marker
  case crossing_awaited =>
    exact TcpLayerTopRowReads.crossingAwaited_of_none (by
      rw [crossingInc_proto,
        TcpLayerTopHandshakeSynSentAgreedOk.peerSyns_snoc_syn noProc processed syn]
      simp [Segment.isSynAck, ack]) (by rw [crossingInc_proto]; exact noPeerAck)
  case unsent_wnd =>
    exact unsent.1
  case unsent_crossing =>
    exact unsent.2
  case awaited_syns =>
    have seqRead : x.seg.header.seq = UInt32.ofNat sg.seq.val := by
      rw [headerRead]
      exact wireSeq
    exact TcpLayerTopRowReadsAwaited.awaitedSyns_of_crossing noProc
      (crossingInc_proto inc a x more) processed initial seqRead irs iss maxRead fresh.our_syn
  case reopened_settled =>
    exact TcpLayerTopRowReads.reopenedSettled_of_not_from_tw
      ((kept .reopenFromTw (by decide)).trans notReopened)
  case fin_ack_owed =>
    exact TcpLayerTopRowReads.finAckOwed_of_owed ackOwed
  case awaited_fresh =>
    exact seeds.1
  case synrecv_max =>
    exact TcpLayerTopRowReads.synRecvMaxLe_of_le (by omega)
  case awaited_open =>
    exact seeds.2.1
  case awaited_quiet =>
    exact seeds.2.2
  case syn_unseen =>
    exact fun _ =>
      TcpLayerTopRowSynUnacked.unseen_of_step
        (old.syn_unseen (by rw [state]; exact conn.State.noConfusion)) (fun _ => four)
        (fun same => by rw [← una, ← iss]; exact same)
        (fun probe => by rw [← seen]; exact probe)
  case synack_head =>
    exact fun _ _ => by
      change TcpLayerTopRowSynUnacked.SynAckHeadLog a (crossingInc inc a x more).proto
      rw [crossingInc_proto]
      have phaseNew : phase a inc.proto = .synSent :=
        (TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_agreed inc.agreed a noProc).symm.trans
          (TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row matched state sent)
      have owed : owedReplies a (inc.proto ++ [.received x]) = [.synAck] := by
        rw [TcpLayerTopHandshakeSynSentEstFields.owedReplies_synAck noProc processed, fresh.no_owed]
        simp [demandedReply, processed, phaseNew, ack]
      constructor
      · intro _
        exact (TcpLayerTopHandshakeSynSentDropSpec.ourFinSeq_snoc_rx x inc.proto).trans noFin
      · intro _ _
        rw [owed]
        exact ⟨rfl, by simp⟩
  case shift_off =>
    exact fun _ _ =>
      send_shift_off_after_active_crossing bR bM eR eM row clock decoded.options.mss
        decoded.options.window_scale decoded.options.sack_permitted sg bytes
        row.agreed.receive_shift v noAck noRst synSet room positive shiftBound state after run
  case synack_ack =>
    exact TcpLayerTopRowReads.synAckAck_of_ack ackOwed firstAck
  case seat_reads =>
    exact TcpLayerTopRowReads.seatReads_of_sent (by
      intro he
      have hv := congrArg UScalar.val he
      omega)
  case isn_due_passive =>
    exact TcpLayerTopRowReads.isnDuePassive_of_sent (by
      intro he
      have hv := congrArg UScalar.val he
      omega)
  case syn_recv_unheld =>
    -- the crossing keeps SYN-SENT's clear ECN hold
    exact fun _ => by
      have ecnKept : after.ecn.timer_hold = row.ecn.timer_hold := (kept .ecnState (by decide)).2.2.2.1
      rw [ecnKept]; exact fresh.hold_clear
  case syn_timers_quiet =>
    -- the crossing keeps SYN-SENT's delayed-ACK and persist deadlines; `heard` keeps or
    -- zeroes the probes
    intro _
    obtain ⟨ack0, per0, prb0⟩ := old.syn_timers_quiet (Or.inl state)
    have ackKept : after.timers.ack = row.timers.ack := kept .timersAck (by decide)
    have perKept := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_persist bR bM eR eM row
      clock decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg
      bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound after run
    refine ⟨ackKept.trans ack0, perKept.trans per0, ?_⟩
    cases hid : row.idle
    · change after.incarnation.probes_unanswered = 0#u8
      rw [probesOff hid]; exact prb0
    · exact (probesOn hid).1
  case syn_recv_fresh =>
    exact TcpLayerTopRowReads.synRecvFresh_of_cong
      { mss_eq := opened.1
        not_fast := by rw [opened.2.1]; cases row.incarnation.congestion.recovery <;> decide
        prev_loss_zero := loss.2.2.2.2.2.2.trans fresh.prev_loss_zero
        iw_cap := opened.2.2.1
        early_far := earlyFar
        recover_iss := fun _ => by
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrecIss, -⟩ :=
            TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_native bR bM eR eM row clock
              decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg
              bytes row.agreed.receive_shift v noAck noRst synSet room positive shiftBound state
              unaIss after run
          rw [hrecIss]
          exact (kept .sendIss (by decide)).symm }
  case rto_armed =>
    exact fun _ hold lt => by
      have ecnKept : after.ecn.ece_owed = row.ecn.ece_owed ∧
          after.ecn.cwr_owed = row.ecn.cwr_owed ∧
          after.ecn.reduced_until = row.ecn.reduced_until ∧
          after.ecn.timer_hold = row.ecn.timer_hold ∧
          after.ecn.hold_end = row.ecn.hold_end := kept .ecnState (by decide)
      have unaKept : after.send.una = row.send.una := kept .sendUna (by decide)
      have maxKept : after.send.max = row.send.max := kept .sendMax (by decide)
      have rtKept : after.timers.retransmit = row.timers.retransmit :=
        kept .timersRetransmit (by decide)
      have rttKept : after.rtt = row.rtt := kept .rtt (by decide)
      have nowKept : row.now.val ≤ after.now.val := kept .now (by decide)
      rw [ecnKept.2.2.2.1] at hold
      rw [unaKept, maxKept] at lt
      exact TcpLayerTopRowReads.rtoDisj_of_same rtKept (congrArg (·.rto) rttKept) nowKept
        (old.rto_armed four hold lt)
  case syn_recv_lost =>
    exact fun _ => by
      -- RFC 5681 section 3.1: a lost SYN is our initial SYN resent, after which `agree` opens
      -- at one SMSS
      refine ⟨fun ha => (by rw [noSynAck] at ha; cases ha), fun hl => ?_⟩
      rw [crossingInc_proto] at hl
      exact opened.2.2.2.1 state
        (resent (TcpLayerTopHandshakeSynSentEstBurst.synLost_synAck (x := x) noProc oursInitial hl))

#print axioms selected_crossing_row_reads

/-- Recovery records for the selected sent SYN after processing the peer's
crossing SYN. The old row's recover value is the seated ISS. -/
theorem selected_crossing_recovery {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {log : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn B E} {inc : Inc Msg}
    {a : Agreed} {x : Rx} {more : RecvMore}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {clock shiftValue : U64} {shift : U8}
    (matched : RowMatchesInc deviceMtu lwB lwE log nm row inc)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (maxOne : row.send.max.val ≤ row.send.iss.val + 1) (unaIss : row.send.una = row.send.iss)
    (old : TcpLayerTopRowRecovery.RowRecovery row inc)
    (oldOff : row.agreed.stamps = .Off) (recoverIss : row.congestion.recover = row.send.iss)
    (noProc : NoProc inc.proto)
    (action : x.d.action = .process) (ackOff : x.seg.header.flags.ack = false)
    (initial : x.seg.isInitialSyn = true)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok shiftValue)
    (positive : shiftValue ≠ 0#u64) (shiftBound : shift.val ≤ 14)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack
      seg bytes shift = ok (.None, after))
    (retransmitKept : after.timers.retransmit = row.timers.retransmit)
    (holdKept : after.ecn.timer_hold = row.ecn.timer_hold)
    (oursInit : ∀ s ∈ ourSyns inc.proto, s.isInitialSyn = true)
    (notFast : row.congestion.recovery ≠ .Fast) :
    TcpLayerTopRowRecovery.RowRecovery after (crossingInc inc a x more) := by
  let result := crossingInc inc a x more
  have four : HasFourTuple row.state := by rw [state]; trivial
  have send := TcpLayerTopHandshakeSynSentEstFields.synSentSnd_of_match matched state sent maxOne unaIss
  have notEstablished := TcpLayerTopHandshakeSynSentCrossingFields.not_established_crossing
    (a' := a) send noProc action ackOff initial
  obtain ⟨after', selectedRun, stateAfter, _, _, _, _, _, _, _, _, issAfter, una, maximum, finAfter,
      nextAfter, _⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts bR bM eR eM
      { row with now := clock } mss ws sack seg bytes shift shiftValue noAck noRst syn room
      positive shiftBound
      (TcpLayerTopHandshakeSynSentCrossingRow.crossing_reads_window bR bM eR eM
        noAck noRst syn room positive shiftBound run)
  rw [run] at selectedRun
  obtain rfl := (Prod.mk.inj (ok_inj selectedRun)).2
  obtain ⟨_, _, _, _, _, rtt, _, retrans, _, _, _, _, _, _, _, _, _, _, _, recover, _, _,
      rxtAfter, resendAfter⟩ :=
    TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_native bR bM eR eM row clock
      mss ws sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound state unaIss after run
  obtain ⟨position, stall, timeouts, rtoPoint⟩ := crossing_retry_log
    (a := a) (more := more) send noProc action ackOff initial
  have timers :
    TcpLayerTopRowRecovery.RtoEst after result ∧
    TcpLayerTopRowRecovery.LastSendLe after result ∧
    (earliestRtoPosition result.agreed (entries result.log) = some (UInt32.ofNat after.send.una.val) ∧
      ordinaryRtoStallSince result.agreed (entries result.log) (UInt32.ofNat after.send.una.val) =
        some after.retrans.retry_since.val ∧
      after.retrans.retransmissions.val =
        min (retransmissionTimeouts result.agreed (entries result.log) (UInt32.ofNat after.send.una.val))
          U8.max) ∧
    (∀ rp, rtoRecoveryPoint result.agreed (entries result.log) = some rp →
      rp = UInt32.ofNat (after.congestion.recover.val + 1) ∧
      after.send.una.val ≤ after.congestion.recover.val ∧
      after.congestion.recover.val + 1 ≤ after.send.max.val) := by
    refine ⟨TcpLayerTopRowRecovery.rtoEst_of_same old.rto_est_sync (fun _ => four) rtt ?_,
      TcpLayerTopRowRecovery.lastSendLe_of_same old.last_send_sync (fun _ => four)
        (crossing_last_send_native bR bM eR eM row clock mss ws sack seg bytes shift shiftValue
          noAck noRst syn room positive shiftBound state after run) ?_, ?_, ?_⟩
    · change (rtoAfter tcpEndpointConfig.rto a (entries result.log)).estimate = _
      rw [crossingInc_entries,
        TcpLayerTopHandshakePreEstRxTrace.rtoAfter_snoc_rx_not_est tcpEndpointConfig.rto a
          (entries inc.log) x more notEstablished,
        ← TcpLayerTopHandshakeSynSentAgreedRttFns.rtoAfter_noProc inc.agreed a tcpEndpointConfig.rto
          (q := entries inc.log) noProc]
    · change TcpLayerTopRowRecovery.lastTextSendAt (entries (crossingInc inc a x more).log) = _
      unfold TcpLayerTopRowRecovery.lastTextSendAt
      rw [crossingInc_entries, TcpLayerTopHandshakeListenSynTrace.proj_append_entry]
      change ((txs (inc.proto ++ [.received x])).filter _).getLast?.map _ =
        ((txs inc.proto).filter _).getLast?.map _
      have sameTx : txs (inc.proto ++ [.received x]) = txs inc.proto := by
        simp [txs, List.filterMap_append, Event.tx?]
      rw [sameTx]
    · have before := old.retrans_origin_sync four (by rw [unaIss]; exact sent)
      have selectedUna : after.send.una = row.send.iss := una.trans unaIss
      rw [selectedUna]
      refine ⟨position, stall.trans ?_, ?_⟩
      · rw [retrans, ← unaIss]; exact before.2.1
      · rw [retrans, timeouts, ← unaIss]; exact before.2.2
    · intro rp point
      rw [rtoPoint] at point
      have bound := TcpLayerTopHandshakeSynSentEstPreLog.synSent_rtoRecoveryPoint
        old state sent maxOne unaIss rp point
      rw [recover, una, maximum, unaIss]
      exact ⟨bound, Nat.le_refl _, Nat.succ_le_of_lt sent⟩
  obtain ⟨_, _, _, marker, _, active, _⟩ :=
    TcpLayerTopHandshakeSynSentCrossingSync.crossing_sync_native bR bM eR eM row clock
      mss ws sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound state after run
  have keepMarker (off : after.agreed.stamps = .Off) : after.karn = row.karn := by
    change after.incarnation.karn = row.incarnation.karn
    rw [marker, active off]
  obtain ⟨estimate, lastSend, origin, rto⟩ := timers
  have hfh : after.retrans.first_handoff = .None := by
    rw [retrans]
    exact (old.deferred_origin four).flight_no_handoff (by rw [unaIss]; exact sent)
  have deferred : TcpLayerTopRowRecovery.DeferredOriginRowInv after result := by
    refine
      { unheld_deferred := fun _ _ _ h4 _ _ => by
          rw [una, maximum, unaIss] at h4
          exact absurd (congrArg UScalar.val h4) (Nat.ne_of_lt sent)
        flight_no_handoff := fun _ => hfh
        non_live_no_handoff := fun _ => hfh
        fin_acked_no_handoff := fun _ => hfh
        syn_prefix_sync := ?_
        idle_probe_sync := fun _ _ hd => by rw [hfh] at hd; cases hd
        idle_probe_far := TcpLayerTopRowRecovery.IdleProbeFar.of_flight
          (by rw [una, maximum, unaIss]; exact sent) }
    show ∀ pre, pre <+: entries (crossingInc inc a x more).log → ∀ o,
      deferredRtoOrigin a pre = some o → o.syn = !(sndState a (proj pre)).synAcked
    rw [crossingInc_entries]
    refine TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_snoc_received a _ x more ?_
    intro pre hpre o ho
    have hnp' : NoProc (proj pre) :=
      TcpLayerTopHandshakeSynSentAgreedCongFns.np_prefix noProc
        (by obtain ⟨r, hr⟩ := hpre; exact ⟨r, hr⟩)
    rw [← TcpLayerTopHandshakeSynSentAgreedUserTimers.deferredRtoOrigin_noProc inc.agreed a hnp']
      at ho
    rw [← TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc inc.agreed a _ hnp']
    exact (old.deferred_origin four).syn_prefix_sync pre hpre o ho
  have r1New : TcpLayerTopRowRecovery.R1Row after result := by
    obtain ⟨-, recoveryEq, -⟩ := crossing_congestion_opened bR bM eR eM { row with now := clock }
      mss ws sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound after run
    obtain ⟨_, _, _, settingsEq, _⟩ :=
      TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_native bR bM eR eM row clock
        mss ws sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound state unaIss
        after run
    have afterNotFast : after.congestion.recovery ≠ .Fast := by
      intro h
      change after.incarnation.congestion.recovery = .Fast at h
      rw [recoveryEq] at h
      split at h <;> cases h
    have prior := old.r1.agreed_noProc a noProc
    have hy : TcpLayerTopRowRecovery.r1Pos after = UInt32.ofNat row.send.iss.val := by
      show UInt32.ofNat after.send.una.val = _; rw [una, unaIss]
    have hy0 : TcpLayerTopRowRecovery.r1Pos row = UInt32.ofNat row.send.iss.val := by
      show UInt32.ofNat row.send.una.val = _; rw [unaIss]
    have ent : entries result.log = entries inc.log ++ [Entry.received x more] :=
      crossingInc_entries inc a x more
    have protoAfter : proj (entries inc.log ++ [Entry.received x more]) = inc.proto ++ [.received x] := by
      rw [TcpLayerTopHandshakeListenSynTrace.proj_append_entry]; rfl
    have sndAfter := TcpLayerTopHandshakeSynSentCrossingFields.sndState_crossingInc
      (a' := a) send noProc action ackOff initial
    have sndPrior := TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc inc.agreed a _ noProc
    have issEq : after.send.iss = row.send.iss := issAfter
    have ext : ∀ k, sameR1Stall a (entries inc.log) (UInt32.ofNat row.send.iss.val) k
          (entries inc.log).length →
        sameR1Stall a (entries inc.log ++ [Entry.received x more]) (UInt32.ofNat row.send.iss.val) k
          (entries inc.log ++ [Entry.received x more]).length := by
      intro k st
      refine TcpLayerTopRowRecovery.sameR1Stall_snoc_keep (fun _ => ?_) ?_ ?_ ?_ st
      · rw [protoAfter, sndAfter]
        change (sndState inc.agreed inc.proto).una = (sndState a inc.proto).una
        rw [sndPrior]
      · rw [protoAfter, sndAfter]
        change outstanding (sndState a inc.proto) _ = true →
          outstanding { sndState inc.agreed inc.proto with
            wnd := some (x.seg.header.seq, x.seg.header.ack, peerWindow x.seg 0)
            effWnd := peerWindow x.seg 0
            maxWnd := max (sndState inc.agreed inc.proto).maxWnd (peerWindow x.seg 0) } _ = true
        rw [← sndPrior]
        exact id
      · intro r m h
        cases h
        exact fun hc => by rw [ackOff] at hc; cases hc.1
      · intro _
        have hpos := position
        have hst := stall
        change earliestRtoPosition a (entries (crossingInc inc a x more).log) = _ at hpos
        change ordinaryRtoStallSince a (entries (crossingInc inc a x more).log) _ = _ at hst
        rw [ent] at hpos hst
        refine ⟨hpos, hst.trans ?_⟩
        have e := TcpLayerTopHandshakeSynSentAgreedRttRules.take_ordinaryRtoStallSince a inc.agreed
          noProc (entries inc.log).length (UInt32.ofNat row.send.iss.val)
        rw [List.take_length] at e
        exact e.symm
    refine ⟨fun _ _ _ => ?_, fun _ _ _ _ nsa => ?_, fun _ => ?_, fun _ run adv on => ?_,
      fun _ _ acked _ _ => ?_⟩
    · rw [una, unaIss, recover]
      exact ⟨Nat.le_refl _, afterNotFast⟩
    · refine absurd ⟨by rw [una, unaIss, issEq], by rw [issEq, maximum]; exact sent, ?_, ?_⟩ nsa
      · rw [show result.proto = inc.proto ++ [.received x] from crossingInc_proto inc a x more]
        unfold peerSyn
        rw [List.find?_isSome]
        refine ⟨x, by rw [TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx]; simp, ?_⟩
        have hsyn : x.seg.header.flags.syn = true := by
          unfold Segment.isInitialSyn at initial; simp at initial; exact initial.1
        simp [Segment.isSyn, hsyn, action]
      · rw [show result.proto = inc.proto ++ [.received x] from crossingInc_proto inc a x more]
        have same : ourSyns (inc.proto ++ [.received x]) = ourSyns inc.proto := by
          unfold ourSyns; rw [TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx]
        rw [same, List.any_eq_false]
        intro s hs
        have hi := oursInit s hs
        unfold Segment.isInitialSyn at hi
        unfold Segment.isSynAck
        simp at hi ⊢
        exact fun _ => hi.2
    · change TcpLayerTopRowRecovery.ReportInStall a (entries result.log)
        (TcpLayerTopRowRecovery.r1Pos after)
      rw [ent, hy]
      have old0 := prior.report four
      change TcpLayerTopRowRecovery.ReportInStall a (entries inc.log)
        (TcpLayerTopRowRecovery.r1Pos row) at old0
      rw [hy0] at old0
      exact old0.append (by simp) ext
    · have run0 : row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred :=
        Or.inl (by rw [unaIss]; exact sent)
      rw [retrans] at adv
      rw [show after.settings = row.settings from settingsEq] at on
      obtain ⟨k, t, st, hr, rep⟩ := prior.advised four run0 adv on
      change sameR1Stall a (entries inc.log) (TcpLayerTopRowRecovery.r1Pos row) k
        (entries inc.log).length at st
      change reached a ((entries inc.log).take k) (TcpLayerTopRowRecovery.r1Pos row) t
        (thresholds tcpEndpointConfig a ((entries inc.log).take k)
          (TcpLayerTopRowRecovery.r1Pos row)).1 = true at hr
      change (entries inc.log)[k]? = some _ at rep
      rw [hy0] at st hr
      have hk := TcpLayerTopRowRecovery.sameR1Stall_lt st
      change ∃ k t, sameR1Stall a (entries result.log) (TcpLayerTopRowRecovery.r1Pos after) k
          (entries result.log).length ∧ _ ∧ _
      rw [ent, hy]
      exact ⟨k, t, ext k st, by rw [List.take_append_of_le_length (Nat.le_of_lt hk)]; exact hr,
        by rw [List.getElem?_append_left hk]; exact rep⟩
    · exact absurd (by rw [una, unaIss, issEq]) acked
  refine
    { r1 := r1New
      recover_cover := TcpLayerTopRowRecovery.RecoverCover.of_recover (by
        have hm : after.incarnation.send.max.val = row.incarnation.send.max.val :=
          congrArg UScalar.val maximum
        have hr : after.incarnation.congestion.recover.val = row.incarnation.send.iss.val :=
          congrArg UScalar.val recover
        have hmo : row.incarnation.send.max.val ≤ row.incarnation.send.iss.val + 1 := maxOne
        show after.incarnation.send.max.val ≤ after.incarnation.congestion.recover.val + 1
        omega)
      iw_count := TcpLayerTopRowIwCount.IwCount.of_not_est (by
        change established a (crossingInc inc a x more).proto = false
        rw [crossingInc_proto]; exact notEstablished)
      lt_credit := TcpLayerTopRowIwCount.LtCredit.of_not_est (by
        change established a (crossingInc inc a x more).proto = false
        rw [crossingInc_proto]; exact notEstablished)
      newreno_sync := ?_
      limited_sync := ?_
      retrans_origin_sync := fun _ _ => origin
      rto_sync := fun _ _ => rto
      handoff_sync := ?_
      syn_resent_timeout := by
        intro impossible
        change after.incarnation.state = .SynSent at impossible
        rw [stateAfter] at impossible
        cases impossible
      karn_unsampled := crossing_karn_unsampled old.karn_unsampled state noProc oldOff keepMarker una maximum
      rto_est_sync := estimate
      last_send_sync := lastSend
      deferred_origin := fun _ => deferred
      rxt_high := fun _ hep z lo hi hz => by
        change (lossEpisode a (entries (crossingInc inc a x more).log)).1.isSome = true at hep
        change episodeRetransmitted a (entries (crossingInc inc a x more).log)
          (UInt32.ofNat z) = true at hz
        rw [crossingInc_entries] at hep hz
        obtain ⟨hep0, hz0⟩ := TcpLayerTopRowRecovery.episodeRetransmitted_snoc_nosent
          (fun _ _ h => by cases h) hz
        have np : NoProc (proj (entries inc.log)) := noProc
        rw [TcpLayerTopHandshakeSynSentAgreedCongFns.lossEpisode_eqA a inc.agreed np] at hep0
        rw [episodeRetransmitted_noProc a inc.agreed np] at hz0
        change after.incarnation.send.una.val ≤ z at lo
        change z < after.incarnation.send.max.val at hi
        rw [una] at lo
        rw [maximum] at hi
        rcases old.rxt_high four hep0 z lo hi hz0 with l | ⟨p, hp, pz, e⟩
        · left
          change z < after.incarnation.send_cold.rxt.val
          rw [show after.incarnation.send_cold.rxt = row.send_cold.rxt from rxtAfter]; exact l
        · right
          refine ⟨p, ?_, pz, ?_⟩
          · change after.incarnation.send.fin = _; rw [finAfter]; exact hp
          · change z = after.incarnation.send.una.val ∨ z = after.incarnation.send_cold.rxt.val
            rw [una, show after.incarnation.send_cold.rxt = row.send_cold.rxt from rxtAfter]
            exact e
      lost_owed := fun _ _ l => by
        change after.incarnation.resend = _ at l
        rw [resendAfter] at l
        exact absurd (old.lost_owed four (by rw [unaIss]; exact sent) l) notFast
      timer_start := .of_append (TcpLayerTopRowRecovery.TimerStart.agreed_noProc (a' := a) old.timer_start noProc) rfl
        (crossingInc_entries inc a x more) (fun _ member => nomatch member)
        (fun _ => ⟨four, by rw [state]; nofun⟩) una maximum (by rw [retrans]) (by rw [retrans]) retransmitKept
        (by rw [rtt]) (.arrival (TcpLayerTopHandshakeSynSentCrossingStep.acksNew_of_no_ack _ _ ackOff) (by simp))
      hold_start := old.hold_start.first_processed noProc (crossingInc_entries inc a x more)
        ⟨four, by rw [state]; nofun⟩ una maximum (by rw [retrans]) retransmitKept holdKept (by rw [rtt])
      una_since_far := old.una_since_far.of_same (fun _ => four) (by rw [una])
        (by rw [maximum]) (by rw [retrans]) (by rw [retrans]) retransmitKept
      flight_cover := TcpLayerTopRowRecovery.flightCover_of_syn_only
        (by
          show after.incarnation.send.max.val ≤ after.incarnation.send.iss.val + 1
          rw [maximum, issAfter]; exact maxOne)
        (by
          show after.incarnation.send.iss.val ≤ after.incarnation.send.una.val
          rw [una, issAfter]; exact Nat.le_of_eq (congrArg UScalar.val unaIss).symm)
      fast_gate := crossing_fastGate bR bM eR eM row clock mss ws sack seg bytes shift shiftValue
        noAck noRst syn room positive shiftBound state unaIss (Nat.le_of_lt sent) maxOne
        old.fast_gate after run
      spec_round := by
        intro _ establishedAfter _ _
        change established a (crossingInc inc a x more).proto = true at establishedAfter
        rw [crossingInc_proto, notEstablished] at establishedAfter
        cases establishedAfter
      go_back := TcpLayerTopRowRecovery.GoBackCover.of_caught (by
        have hn : after.incarnation.send.next.val = row.incarnation.send.iss.val :=
          congrArg UScalar.val nextAfter
        have hu : after.incarnation.send.una.val = row.incarnation.send.una.val :=
          congrArg UScalar.val una
        have w : row.incarnation.send.una.val = row.incarnation.send.iss.val :=
          congrArg UScalar.val unaIss
        show after.incarnation.send.next.val ≤ after.incarnation.send.una.val
        omega)
      go_back_pending := by
        intro _ z hz1 _ hz2
        have hn : after.incarnation.send.next.val = row.incarnation.send.iss.val :=
          congrArg UScalar.val nextAfter
        have hm : after.incarnation.send.max.val = row.incarnation.send.max.val :=
          congrArg UScalar.val maximum
        have hi : after.incarnation.send.iss.val = row.incarnation.send.iss.val :=
          congrArg UScalar.val issAfter
        change after.incarnation.send.next.val ≤ z at hz1
        change z < after.incarnation.send.max.val at hz2
        have hmo : row.incarnation.send.max.val ≤ row.incarnation.send.iss.val + 1 := maxOne
        have peerIn : (peerSyn (crossingInc inc a x more).proto).isSome = true := by
          rw [crossingInc_proto]
          unfold peerSyn rxs
          rw [List.filterMap_append, List.find?_append]
          cases (List.filterMap Event.rx? inc.proto).find?
              (fun r => r.seg.isSyn && r.d.action == .process) with
          | some r => rfl
          | none =>
            have hs : x.seg.isSyn = true := by
              unfold Segment.isInitialSyn at initial
              unfold Segment.isSyn
              simp only [Bool.and_eq_true] at initial
              exact initial.1
            simp [Event.rx?, hs, action]
        refine Or.inr (Or.inl ⟨by show z = after.incarnation.send.iss.val; omega, ?_, peerIn⟩)
        rw [crossingInc_proto, TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx, List.any_eq_false]
        intro s hs hsa
        have hinit := oursInit s hs
        unfold Segment.isInitialSyn at hinit
        unfold Segment.isSynAck at hsa
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hinit hsa
        rw [hinit.2] at hsa
        cases hsa.2
      dup_idle := TcpLayerTopRowRecovery.dupIdle_of_flight (by
        intro e
        have v : after.incarnation.send.una.val = after.incarnation.send.max.val :=
          congrArg UScalar.val e
        have hu : after.incarnation.send.una.val = row.incarnation.send.una.val :=
          congrArg UScalar.val una
        have hm : after.incarnation.send.max.val = row.incarnation.send.max.val :=
          congrArg UScalar.val maximum
        have w : row.incarnation.send.una.val = row.incarnation.send.iss.val :=
          congrArg UScalar.val unaIss
        have s : row.incarnation.send.iss.val < row.incarnation.send.max.val := sent
        omega)
      resent_sync := resentSync_crossing old.resent_sync four noProc issAfter una maximum
        (TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_resent_end bR bM eR eM row clock mss ws
          sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound after run)
        (crossing_recovery_timeout_iff bR bM eR eM { row with now := clock } mss ws sack seg bytes
          shift shiftValue noAck noRst syn room positive shiftBound after run)
        (fun y => by
          rw [TcpLayerTopHandshakeSynSentCrossingFields.sndState_crossingInc (a' := a) send noProc
            action ackOff initial]; rfl)
        (TcpLayerTopHandshakeSynSentCrossingStep.acksNew_of_no_ack _ _ ackOff) }
  · intro _ _
    have same := crossing_newreno_log (a := a) (more := more) noProc ackOff
    change newRenoRecoveryEnd a (entries result.log) = _ at same
    change (∀ e, newRenoRecoveryEnd a (entries result.log) = some e → _) ∧
      (newRenoRecoveryEnd a (entries result.log) = none → _)
    rw [same, recover, una, maximum, unaIss]
    obtain ⟨someEnd, noEnd⟩ := old.newreno_sync four sent
    refine ⟨fun e h => ⟨?_, Nat.le_succ _, Or.inl (Nat.succ_le_of_lt sent)⟩, fun h => ?_⟩
    · rw [← recoverIss]
      exact (someEnd e h).1
    · have impossible := noEnd h
      rw [recoverIss, unaIss] at impossible
      omega
  · intro _ establishedAfter
    change established a (crossingInc inc a x more).proto = true at establishedAfter
    rw [crossingInc_proto, notEstablished] at establishedAfter
    cases establishedAfter
  · intro _ empty
    rw [una, maximum, unaIss] at empty
    rw [← empty] at sent
    exact (Nat.lt_irrefl _ sent).elim

#print axioms selected_crossing_recovery

end TcpLayerTopHandshakeSynSentCrossingCompose
