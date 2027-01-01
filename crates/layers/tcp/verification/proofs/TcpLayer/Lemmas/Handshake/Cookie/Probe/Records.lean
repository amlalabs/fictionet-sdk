import TcpLayer.Lemmas.Row.Recovery.Base.HoldAgreed
import TcpLayer.Lemmas.Row.Recovery.KarnOnce.OutstandingWitness
import TcpLayer.Lemmas.Handshake.Cookie.Probe.Ctx
import TcpLayer.Lemmas.Handshake.Cookie.Probe.Facts
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Reads.Main
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Reads.Rest
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Match.Retrans
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Match
import TcpLayer.Lemmas.Handshake.Cookie.Records.RecoveryLog
import TcpLayer.Lemmas.Handshake.Cookie.Records.Karn
import TcpLayer.Lemmas.Handshake.Cookie.Final.AcceptR1
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.RowRecordsSynRecvNonProc
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveOblRecordsOfRowsSame
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Inv.PathRetry.RowRetry

/-!
# The final row's records after a seated window probe

RFC 4987 §3.6 with RFC 9293 §3.10.7.4: the row records of the final row
(`RowRecords`: recovery, reads, path and congestion, SACK) and its retry
records (`RowRetry`) against the record's final log `probeOf`.

We construct `RowRecords` on `c0 := { c with incarnation.ack_owed := false }`
against the seated log `seatInc` (`c0` agrees with `c` on every field except
`ack_owed`, where `false` satisfies `SynAckAckOwed` vacuously), then lift
directly to `c'` against `probeOf` via `rowRecords_synRecv_nonProc`.
`RowRetry` follows from `RowPathRetry.of_idle` since `c'.flight` is cleared
and the rebuilt <SYN,ACK>'s sequence number is outstanding on `probeOf`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerCookieSeatedPremises TcpLayerCookieShape TcpLayerCookieRecords
open TcpLayerTopDataGeneralProcRow (ProcRowOk)

set_option autoImplicit false

namespace TcpLayerCookieProbe

variable {M Bf Rn Rw Ow : Type}

private theorem start_sending_retry_since {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row row' : conn.Conn B E}
    (run : user.Conn.start_sending bR bM eR eM row = ok row') :
    row'.incarnation.retrans.retry_since = row.now := by
  match TcpEffect.start_sending_to_run bR bM eR eM run with
  | .started (seatIss := seat) (settleIdle := settle) (startIdle := idle) (refreshColdMask := refresh) .. =>
    obtain ⟨_, mask⟩ := TcpLayerTier1.refresh_cold_mask_eq bR bM eR eM _
    rw [mask] at refresh
    obtain rfl := Result.ok_injective refresh
    rw [TcpEffect.start_idle_eq] at idle
    obtain rfl := Result.ok_injective idle
    rw [TcpLayerSettleIdle.settle_idle_eq] at settle
    obtain rfl := Result.ok_injective settle
    cases (TcpEffect.seat_iss_effect bR bM eR eM _ _ _).mp seat <;> rfl

private theorem agree_keeps_retry_since {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row row' : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {stamps : Option (U32 × U32)} {sack : fictionet_proto_tcp.segment.Permitted} {shift : U8}
    (run : arrive.Conn.agree bR bM eR eM row mss ws stamps sack shift = ok row') :
    row'.retrans.retry_since = row.retrans.retry_since := by
  cases (TcpEffect.agree_effect bR bM eR eM row mss ws stamps sack shift row').mp run with
  | agreed _ _ _ _ href =>
    obtain ⟨_, mask, _⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
    rw [mask] at href
    cases TcpLayerArrive.ok_inj href
    rfl

private theorem accept_syn_with_mtu_retry_since {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row row' : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg}
    {ends : conn.Ends} {now : U64} {mtu : U32}
    (run : user.Conn.accept_syn_with_mtu bR bM eR eM row mss ws sack seg ends now mtu = ok row') :
    row'.retrans.retry_since = now := by
  cases (TcpEffect.accept_syn_with_mtu_effect bR bM eR eM row mss ws sack seg ends now mtu row').mp run with
  | @accepted _ _ _ _ _ _ _ _ started agreedRow _ _ eceBit cwrBit _ _ _ _ startSending _ _ _ _ agree
      _ _ refreshColdMask offerSynWindow =>
    obtain ⟨_, rfl⟩ := TcpLayerArrive.offer_syn_window_result bR bM eR eM _ _ offerSynWindow
    obtain ⟨_, maskRun⟩ := TcpLayerTier1.refresh_cold_mask_eq bR bM eR eM
      (TcpEffect.synReceivedRow agreedRow (TcpEffect.synAgreed agreedRow eceBit cwrBit)
        (core.convert.num.FromU64U16.from seg.window))
    obtain rfl := Result.ok_injective (refreshColdMask.symm.trans maskRun)
    exact (agree_keeps_retry_since agree).trans (start_sending_retry_since startSending)

private theorem seatedFacts_ackOwed_false {B E : Type} {c : conn.Conn B E}
    (f : SeatedFacts c) : SeatedFacts { c with incarnation.ack_owed := false } :=
  { state := f.state, una := f.una, max := f.max, isn := f.isn, sendFin := f.sendFin,
    recvFin := f.recvFin, probeSeen := f.probeSeen,
    probeAnswered := f.probeAnswered, probes := f.probes, firstSynAck := f.firstSynAck,
    crossing := f.crossing, prevLoss := f.prevLoss, timerHold := f.timerHold,
    eceOwed := f.eceOwed, ecn := f.ecn, timerAck := f.timerAck, timerPersist := f.timerPersist,
    timerRetransmit := f.timerRetransmit, rto := f.rto, recovery := f.recovery,
    congMss := f.congMss, cwnd := f.cwnd, ssthresh := f.ssthresh, mssLe := f.mssLe,
    receiveMssLt := f.receiveMssLt, mssPos := f.mssPos, earlyFin := f.earlyFin,
    recover := f.recover, scaling := f.scaling, sendShift := f.sendShift,
    challengeWindow := f.challengeWindow, challengeCount := f.challengeCount, fromTw := f.fromTw }

/-- **The final row's records after a seated window probe.** -/
theorem probe_records {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {deviceMtu : Aeneas.Std.U32} {s0 : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32}
    {accepted : conn.Conn Bf Rn} {free : U64} {seatedRow : conn.Conn Bf Rn} {sent : U64} {nm : Nat}
    {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat} {p : Pair Address}
    {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx} {ym : RecvMore}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {c' : conn.Conn Bf Rn} {init : List (Inc Msg)}
    (ctx : ProbeCtx mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted
      free seatedRow sent nm inc net tag localMss p a r rm s sm y bytes sack sackLen ce c') :
    TcpLayerTopRowsInvPlus.RowRecords deviceMtu (runsLaw laws) c' (probeOf inc p a r rm s sm y ym) ∧
    TcpLayerPathRetry.RowRetry (runsLaw laws) c' (init ++ [probeOf inc p a r rm s sm y ym]) := by
  set c := TcpEffect.cookieSynAckSent seatedRow sent eff with hcdef
  set c0 : conn.Conn Bf Rn := { c with incarnation.ack_owed := false } with hc0def
  set incB := seatInc inc p a r rm s sm with hincB
  set inc' := probeOf inc p a r rm s sm y ym with hinc'
  obtain ⟨start, hstart, hsent, hc⟩ := ctx.run.closed
  have acc := ctx.run.acceptedFacts
  have f0 : SeatedFacts c0 := seatedFacts_ackOwed_false ctx.run.seatedFacts
  have hprotoB : incB.proto = [.received r, .sent s] := ctx.op.proto
  have clean : ∀ e ∈ entries inc.log, TcpLayerCookieTrace.ListenEntry e := fun e he =>
    TcpLayerCookieTrace.listenEntry_of_listenEntryOk (ctx.op.clean.2.2.1 e he)
  have sh := ctx.op.shape
  have hst0 : c0.state = .SynReceived := f0.state
  have hnow0 : c0.now = eff := by
    obtain ⟨-, -, -, -, -, now0, -⟩ :=
      TcpLayerCookieSeated.seated_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) ctx.run.listening ctx.run.accept
        ctx.run.seatIss ctx.run.synAckEnd
    exact now0
  have hcold0 : c0.send_cold = conn.SendCold.EMPTY := by
    show c.send_cold = conn.SendCold.EMPTY
    rw [hcdef, hc]; exact ctx.run.acceptedCold
  have hnone0 : c0.retrans.first_handoff = .None := by
    show c.retrans.first_handoff = .None
    rw [hcdef, hc]; exact acc.firstHandoff
  have hret0 : c0.retrans.retransmissions = 0#u8 := by
    show c.retrans.retransmissions = 0#u8
    rw [hcdef, hc]; exact acc.retransmissions
  have hr1_0 : c0.retrans.r1_advised = false := by
    show c.retrans.r1_advised = false
    rw [hcdef, hc]
    change accepted.retrans.r1_advised = false
    exact TcpLayerCookieFinal.accept_syn_with_mtu_r1_advised ctx.run.accept
  have hretry0 : c0.retrans.retry_since = eff := by
    show c.retrans.retry_since = eff
    rw [hcdef, hc]
    change accepted.retrans.retry_since = eff
    exact accept_syn_with_mtu_retry_since ctx.run.accept
  have hresend0 : c0.incarnation.resend = .No := by show c.incarnation.resend = .No; rw [hcdef]; rfl
  have hnext0 : c0.send.next = c0.send.max := by
    show c.send.next = c.send.max
    rw [hcdef, hc]; rfl
  have hsackOff0 : c0.agreed.sack = .Off := by
    show c.agreed.sack = .Off
    rw [hcdef, hc]; exact acc.sack
  have hps0 : c0.retrans.probe_since = seq.FAR := by
    show c.retrans.probe_since = seq.FAR
    rw [hcdef, hc]; exact acc.probeSince
  have hlogB : entries incB.log = entries inc.log ++ [.received r rm, .sent s sm] :=
    seatInc_entries inc p a r rm s sm
  have hlog' : entries inc'.log = entries incB.log ++ [.received y ym] := by
    rw [hinc', probeOf, TcpLayerCookieRecords.openInc_entries, hlogB]
  have noTimerB : ∀ e ∈ entries incB.log, ∀ t, e ≠ .timerExpired t := by
    intro e he t hte
    subst hte
    rw [hlogB] at he
    rcases List.mem_append.mp he with h | h
    · have hl := clean _ h
      simp [TcpLayerCookieTrace.ListenEntry] at hl
    · simp at h
  have noLowB : ∀ e ∈ entries incB.log, ∀ t q b, e ≠ .lowerDeferred t q b := by
    intro e he t q b hle
    subst hle
    rw [hlogB] at he
    rcases List.mem_append.mp he with h | h
    · have hl := clean _ h
      simp [TcpLayerCookieTrace.ListenEntry] at hl
    · simp at h
  have hdefB : deferredRtoOrigin incB.agreed (entries incB.log) = none :=
    deferredRtoOrigin_none_of _ _ noLowB
  have hseatCtx := ctx.run.seat ctx.op.toSeating hstart hsent ctx.localPort
  have hissq : UInt32.ofNat c0.send.iss.val = s.seg.header.seq := by
    have : c0.send.iss = start := by show c.send.iss = start; rw [hcdef, hc]; rfl
    rw [this]; exact hseatCtx.iss_u32
  have hunaq : UInt32.ofNat c0.send.una.val = s.seg.header.seq := by
    rw [f0.una]; exact hissq
  have hretransZero : ∀ q, retransmissionTimeouts incB.agreed (entries incB.log) q = 0 := by
    intro q
    unfold retransmissionTimeouts
    apply TcpLayerCookieTrace.foldl_inv (fun n => n = 0) _ 0 _ rfl
    rintro ⟨pre, e⟩ hpe acc0 hacc0
    subst hacc0
    have he := TcpLayerCookieTrace.prefixes_mem hpe
    dsimp only
    cases hpos : (earliestRtoPosition incB.agreed (pre ++ [e]) != some q)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases e with
      | timerExpired t => exact absurd rfl (noTimerB _ he t)
      | received _ _ => simp
      | _ => rfl
    · simp only [↓reduceIte]
  have hnestB : established incB.agreed incB.proto = false := by
    rw [hprotoB]; exact TcpLayerCookieTrace.established_rs _ sh
  -- 1. `RowReads deviceMtu c0 incB`
  have hreads0 : RowReads deviceMtu c0 incB := by
    refine .of_states [.SynReceived] (TcpLayerTopRowReads.state_mem_single f0.state) ?_
    states_rest
    case ka_off_probes => exact f0.ka_off_probes
    case ecn_off_quiet => exact f0.ecn_off_quiet
    case ecn_may_mark => exact f0.ecn_may_mark incB
    case ecn_unrefused => exact f0.ecn_unrefused incB
    case challenge_sync => exact f0.challenge_sync incB
    case probe_sync => exact f0.probe_sync sh hprotoB
    case crossing_taken => exact SeatedFacts.crossing_taken sh hprotoB
    case crossing_awaited => exact f0.crossing_awaited incB
    case unsent_wnd => exact f0.unsent_wnd
    case unsent_crossing => exact f0.unsent_crossing
    case awaited_syns => exact f0.awaited_syns incB
    case reopened_settled => exact f0.reopened_settled
    case fin_ack_owed => exact f0.fin_ack_owed
    case awaited_fresh => exact f0.awaited_fresh incB
    case synrecv_max => exact f0.synrecv_max
    case awaited_open => exact f0.awaited_open incB
    case awaited_quiet => exact f0.awaited_quiet hprotoB ctx.op.synAckEct
    case syn_unseen => exact f0.syn_unseen
    case synack_head => exact SeatedFacts.synack_head sh hprotoB
    case shift_off => exact f0.shift_off
    case synack_ack => exact fun _ _ => ⟨fun _ h => (by rw [f0.firstSynAck] at h; cases h), fun _ _ _ hack => nomatch hack⟩
    case seat_reads => exact f0.seat_reads incB
    case isn_chosen => exact .of_sent f0.max_ne
    case syn_recv_fresh => exact f0.syn_recv_fresh
    case rto_armed => exact f0.rto_armed
    case syn_recv_lost => exact f0.syn_recv_lost sh hprotoB
    case fin_past_iss => exact f0.fin_past_iss
    case fast_una_le => exact f0.fast_una_le
    case cwnd_le_largest => exact f0.cwnd_le_largest
    case iss_guard => exact f0.iss_guard
    case isn_due_passive => exact f0.isn_due_passive
    case mss_pos => exact f0.mss_pos
    case fast_recover_lt_ru => exact f0.fast_recover_lt_ru
    case syn_recv_unheld => exact f0.syn_recv_unheld
    case syn_timers_quiet => exact f0.syn_timers_quiet
    case timer_resend_cursor => exact f0.timer_resend_cursor
    case cwnd_floor => exact f0.cwnd_floor
    case first_syn_ack => exact f0.first_syn_ack sh hprotoB
  -- 2. `RowPathCong deviceMtu c0 incB`
  have hpath0 : RowPathCong deviceMtu c0 incB := by
    have hfar : c0.send_cold.path_mss = seq.FAR := by
      rw [hcold0]; simp [conn.SendCold.EMPTY_eq]
    refine RowPathCong.fresh
      (csend := fun _ _ => f0.congMss)
      (csendTw := fun _ => f0.congMss)
      (opening := fun syn => by rw [hst0] at syn; cases syn)
      hfar (fun cfg => ?_)
    rw [hprotoB]
    exact TcpLayerTopRowPath.pathLimit_append_quiet cfg [] [.received r, .sent s]
      (fun e he _ _ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> exact ⟨nofun, nofun⟩)
  -- 3. `RowSackCong (runsLaw laws) c0 incB`
  have hsack0 : RowSackCong (runsLaw laws) c0 incB := by
    have hslen : c0.sacked.len.val = 0 := by
      have h0 : c0.sacked.len = 0#usize := by
        show c.sacked.len = 0#usize
        rw [hcdef, hc]; exact acc.sackedLen
      rw [h0]; rfl
    have noSack : r.seg.hasSackPermitted = false := by rw [ctx.op.synSeg]; rfl
    refine RowSackCong.of_empty hslen (fun _ => ?_)
      (FirstOwed.of_not_first (by change c0.incarnation.resend ≠ .First; rw [hresend0]; nofun))
      (fun _ => by rw [hcold0]; simp [conn.SendCold.EMPTY_eq])
      (fun _ => .of_zero (by rw [hcold0]; simp [conn.SendCold.EMPTY_eq]))
    apply TcpLayerTopRowSack.sackReport_not_agreed
    change sackAgreed incB.proto = false
    rw [hprotoB]
    simp [sackAgreed, peerSyn, rxs, Event.rx?, Segment.isSyn, sh.r_flags, Cookie.synOnly,
      sh.r_taken, noSack]
  -- 4. `RowRecovery c0 incB`
  have hrec0 : RowRecovery c0 incB := by
    have hnewreno : newRenoRecoveryEnd incB.agreed (entries incB.log) = some (s.seg.header.seq + 1) := by
      rw [hlogB]
      exact newRenoRecoveryEnd_seated incB.agreed clean sh rm sm
    have heOut : earliestOutstanding incB.agreed incB.proto = some s.seg.header.seq := by
      rw [hprotoB]
      obtain ⟨hissRS, hunaRS, hnxtRS, -⟩ := TcpLayerCookieTrace.sndState_rs incB.agreed sh
      unfold earliestOutstanding
      dsimp only
      rw [hissRS, hunaRS, hnxtRS]
      simp
    have hstall : stalledSince incB.agreed (entries incB.log) (UInt32.ofNat c0.send.una.val) =
        some eff.val := by
      have hretSync := seat_retrans_sync (ackOwed := false) hseatCtx
        (TcpLayerCookieFinal.accept_syn_with_mtu_r1_advised ctx.run.accept)
      have hm := hretSync (by rw [hseatCtx.state]; trivial) (by show start.val < sent.val; omega)
      have hunaStart : c0.send.una = start := by
        rw [f0.una]; show c.send.iss = start; rw [hcdef, hc]; rfl
      rw [hunaStart]
      have h1 : stalledSince incB.agreed (entries incB.log) (UInt32.ofNat start.val) = some accepted.retrans.una_since.val := hm.1
      rw [acc.unaSince] at h1
      exact h1
    have hrtoEst : RtoEst c0 incB := by
      intro _
      have hc_none : (RttProofs.tcp c0.rtt).estimate = none := by
        show (RttProofs.tcp c.rtt).estimate = none
        rw [hcdef, hc]
        show (RttProofs.tcp accepted.rtt).estimate = none
        simp [RttProofs.tcp, acc.estimate]
      have hl_none : (rtoAfter tcpEndpointConfig.rto incB.agreed (entries incB.log)).estimate = none := by
        have happ := TcpLayerTopRowsInvPlusArrive.rtoAfter_estimate_append
          tcpEndpointConfig.rto incB.agreed [] (entries incB.log)
          (fun e he => by
            rw [hlogB] at he
            rcases List.mem_append.mp he with h | h
            · have hok := ctx.op.clean.2.2.1 e h
              cases e with
              | rtt _ _ => simp [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk] at hok
              | rttCleared _ => simp [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk] at hok
              | _ => exact ⟨fun _ _ h0 => (by cases h0), fun _ h0 => (by cases h0)⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl <;> exact ⟨fun _ _ h0 => (by cases h0), fun _ h0 => (by cases h0)⟩)
        rw [List.nil_append] at happ; exact happ
      rw [hc_none, hl_none]; trivial
    have hlossNone : (lossEpisode incB.agreed (entries incB.log)).1 = none := by
      apply TcpLayerCookieTrace.lossEpisode_fst_none
      intro t q he
      rw [hlogB] at he
      rcases List.mem_append.mp he with h | h
      · have hl := clean _ h
        simp [TcpLayerCookieTrace.ListenEntry] at hl
      · simp at h
    have hnotResent : ∀ q, timerResentPosition incB.agreed (entries incB.log) q = (false, false) := by
      intro q
      unfold timerResentPosition
      apply TcpLayerCookieTrace.foldl_inv (fun b : Bool × Bool => b = (false, false)) _ (false, false) _ rfl
      rintro ⟨pre, e⟩ hpe ⟨b1, b2⟩ hb
      dsimp only at hb ⊢
      cases hb
      have he := TcpLayerCookieTrace.prefixes_mem hpe
      cases e with
      | timerExpired t => exact absurd rfl (noTimerB _ he t)
      | received _ _ => simp
      | _ => rfl
    exact
      { newreno_sync := fun _ _ =>
          ⟨fun e he => by
            rw [hnewreno] at he
            cases he
            refine ⟨?_, by rw [f0.recover, f0.una]; omega, Or.inl (by rw [f0.recover, f0.max])⟩
            rw [f0.recover]
            have h1 : UInt32.ofNat (c0.send.iss.val + 1) = UInt32.ofNat c0.send.iss.val + 1 := by
              apply UInt32.toNat_inj.mp
              rw [UInt32.toNat_ofNat', UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_one]
              rw [show (2 : Nat) ^ 32 = 4294967296 from rfl]
              omega
            rw [h1, hissq],
           fun he => by rw [hnewreno] at he; cases he⟩
        limited_sync := fun _ hest => by rw [hnestB] at hest; cases hest
        retrans_origin_sync := fun _ _ => by
          refine ⟨?_, ?_, ?_⟩
          · simp only [earliestRtoPosition, hdefB, Option.map_none, Option.or_none]
            change earliestOutstanding incB.agreed incB.proto = _
            rw [heOut, hunaq]
          · unfold ordinaryRtoStallSince
            rw [hdefB, hstall, hretry0]
            simp
          · rw [hret0, hretransZero]
            simp
        rto_sync := fun _ _ rp hrp => by
          rw [rtoRecoveryPoint_none_of _ _ noTimerB] at hrp; cases hrp
        handoff_sync := fun _ _ =>
          ⟨fun hd => (by rw [hnone0] at hd; cases hd), fun _ => hdefB⟩
        syn_resent_timeout := fun h => by rw [hst0] at h; cases h
        karn_unsampled := fun _ _ i z n hi hflag => by
          have hreb : incB.own.any Ev.isRebuilt = true := by
            simp [incB, seatInc, Ev.isRebuilt]
          have hmem : Entry.sent z n ∈ entries incB.log := List.mem_of_getElem? hi
          rw [hlogB] at hmem
          rcases List.mem_append.mp hmem with hl | hr
          · have hli := clean _ hl
            simp [TcpLayerCookieTrace.ListenEntry] at hli
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with h | h
            · cases h
            · cases h
              rw [hreb, TcpLayerCookieTrace.s_syn sh] at hflag
              rcases hflag with h0 | h0 <;> cases h0
        rto_est_sync := hrtoEst
        last_send_sync := lastSendLe_of_none (by
          unfold lastTextSendAt
          change ((txs incB.proto).filter _).getLast?.map _ = none
          rw [hprotoB]
          simp [txs, Event.tx?, sh.s_data])
        deferred_origin := fun _ =>
          { unheld_deferred := fun _ _ _ heq _ _ => by
              have hv := congrArg UScalar.val heq
              rw [f0.una] at hv; have hm := f0.max; omega
            flight_no_handoff := fun _ => hnone0
            non_live_no_handoff := fun _ => hnone0
            fin_acked_no_handoff := fun _ => hnone0
            syn_prefix_sync := fun pre hpre o ho => by
              rw [deferredRtoOrigin_none_of _ pre
                (fun e he => noLowB e (hpre.sublist.subset he))] at ho
              cases ho
            idle_probe_sync := fun _ _ hd => by rw [hnone0] at hd; cases hd
            idle_probe_far := IdleProbeFar.of_far hps0 }
        timer_start := by
          have rtt : c0.rtt = accepted.rtt := by
            change c.rtt = _
            rw [hcdef, hc]
            rfl
          have whole := (seat_rto_sync (ackOwed := false) hseatCtx
            (by rw [hseatCtx.state]; trivial)).2.2
          have log : entries incB.log = (entries inc.log ++ [.received r rm]) ++ .sent s sm :: [] := by
            rw [hlogB]; simp
          refine ⟨fun _ _ => ?_,
            fun _ deferred => (nomatch hnone0.symm.trans deferred), fun _ _ counted => ?_⟩
          rotate_left
          · refine absurd (Nat.le_zero.mp (retransmissionTimeouts_append_le _ [] _ _ fun e member t => ?_)) counted.ne'
            rintro rfl
            rw [hlogB] at member
            rcases List.mem_append.mp member with old | new
            · exact nomatch clean _ old
            · simp at new
          refine TimerFrom.set (row := c0) (now := eff.val) log ?_
            (Nat.le_of_eq (ctx.op.synAckAt.trans ctx.op.ackAt).symm) rfl (fun _ member => nomatch member)
            (.inr fun _ _ member => nomatch member) (by rw [rtt]; exact whole) ?_
          · refine ⟨TcpLayerCookieTrace.s_rst sh, ?_⟩
            rw [hunaq, TcpLayerTopRowRecoveryKarnOnce.occupies_iff, UInt32.sub_self]
            simp [Segment.segLen, TcpLayerCookieTrace.s_syn sh]
          · rw [f0.timerRetransmit, hnow0]
            exact (saturated_le eff _).trans (Nat.add_le_add_left (by rw [TcpEffect.rtoMs_val]; exact Nat.min_le_left _ _) _)
        hold_start := .of_free (fun _ => by
            rw [hlogB]
            exact .first_processed (by rw [TcpLayerCookieTrace.proj_listen clean]; exact fun _ member => nomatch member) (by simp)) f0.timerHold
          fun put => nomatch hnone0.symm.trans put
        una_since_far := fun _ _ hfar => by
          rw [hretry0] at hfar
          exact absurd (congrArg UScalar.val hfar) (Nat.ne_of_lt ctx.clock)
        flight_cover := fun _ k hlo hhi hne _ => by
          rw [f0.una] at hlo; rw [f0.max] at hhi; omega
        resent_sync := fun _ => by
          have htre : c0.send_cold.timer_resent = assemble.Run.EMPTY := by
            rw [hcold0]; simp [conn.SendCold.EMPTY_eq]
          refine ⟨fun k _ _ _ => ?_, by rw [htre]; simp [assemble.Run.EMPTY], fun _ => htre, ?_, ?_⟩
          · rw [htre, hnotResent]
            simp [InRun, assemble.Run.EMPTY]
          · rw [hnotResent, f0.recovery]
            simp
          · intro hto; rw [f0.recovery] at hto; cases hto
        dup_idle := dupIdle_of_flight (by
          intro heq
          have hv := congrArg UScalar.val heq
          rw [f0.una] at hv; have hm := f0.max; omega)
        fast_gate := FastGate.of_not_fast
          (fun _ hne => absurd hnext0 hne)
          (fun _ _ ho => by rw [hsackOff0] at ho; cases ho)
          (fun _ => LimitedOk.of_zero (by rw [hcold0]; simp [conn.SendCold.EMPTY_eq]))
          (by rw [f0.recovery]; nofun)
        go_back := fun _ hlt => by rw [hnext0] at hlt; exact absurd hlt (Nat.lt_irrefl _)
        go_back_pending := fun _ z hlo _ hhi => by rw [hnext0] at hlo; omega
        rxt_high := fun _ hsome => by rw [hlossNone] at hsome; cases hsome
        lost_owed := fun _ _ hl => by rw [hresend0] at hl; cases hl
        spec_round := fun _ _ _ hfast => by rw [f0.recovery] at hfast; cases hfast
        r1 :=
          { guard := fun _ _ hpos => by rw [hretransZero] at hpos; omega
            advice := fun _ _ hge => by rw [hretransZero] at hge; omega
            report := fun _ k0 t0 _ htk => absurd rfl (noTimerB _ (List.mem_of_getElem? htk) t0)
            advised := fun _ _ hr1 => by rw [hr1_0] at hr1; cases hr1
            clock := fun _ _ hne => absurd f0.una hne }
        iw_count := fun _ _ hest => by rw [hnestB] at hest; cases hest
        lt_credit := fun _ _ hest => by rw [hnestB] at hest; cases hest
        recover_cover := fun _ i t hit => absurd rfl (noTimerB _ (List.mem_of_getElem? hit) t) }
  -- 5. Lift `RowRecords c0 incB` -> `RowRecords c' inc'` via `rowRecords_synRecv_nonProc`
  have hrow_owing : c' = TcpLayerTopDataGeneralClassify.owing { c0 with now := eff } true true
      c0.challenge c0.ecn.ece_owed c0.cold_mask
      (if y.seg.segLen = 0 then eff else c0.incarnation.recv_cold.invalid_ack_at) := by
    rw [ctx.ack.rowEq, hnow0]
    rfl
  have hy_syn : y.seg.header.flags.syn = false := by
    rw [ctx.op.ackSeg.flags]; exact (TcpLayerCookieTag.ack_only_flags sg.flags ctx.ack.bits).2.1
  have hnc : crossingSynAck incB.proto y = false := by
    apply crossingSynAck_false_of_tests
    unfold crossingSynAckTests
    rw [hprotoB]
    simp [txs, Event.tx?, Segment.isInitialSyn, sh.s_flags, Cookie.synAckOnly]
  have hrecs' : TcpLayerTopRowsInvPlus.RowRecords deviceMtu (runsLaw laws) c' inc' := by
    rw [hrow_owing]
    exact TcpLayerTopRowsInvPlusArriveSynRecv.rowRecords_synRecv_nonProc (deviceMtu := deviceMtu)
      (laws := laws) (row := c0) (inc := incB) (inc' := inc') (x := y) (m := ym)
      eff true true c0.challenge c0.ecn.ece_owed c0.cold_mask
      (if y.seg.segLen = 0 then eff else c0.incarnation.recv_cold.invalid_ack_at)
      ⟨hrec0, hreads0, hpath0, hsack0⟩ hst0 (by rw [hnow0])
      (by rw [ctx.op.answered]; nofun)
      (Or.inr (Or.inl ctx.op.answered))
      hnc (fun _ => TcpLayerEcnRefused.refusesEcn_of_no_syn hy_syn) rfl hlog' rfl
      (by rw [hprotoB, TcpLayerCookieTrace.peerSyn_rs sh]; rfl)
      (fun _ => by unfold passiveSynRetry; simp [hy_syn])
      (fun _ => rfl)
      (fun _ => Or.inl ctx.op.answered)
      (Or.inl rfl) rfl hnestB
      (by simp [incB, inc', probeOf, openInc, seatInc, Ev.isRebuilt])
  -- 6. `RowRetry (runsLaw laws) c' (init ++ [inc'])`
  have hcleared : c'.flight = TcpEffect.flightCleared ({ row with now := eff } : conn.Conn Bf Rn).flight := by
    rw [ctx.ack.rowEq]
    show c.flight = _
    rw [hcdef, hc]; exact acc.flight
  have hretry' : TcpLayerPathRetry.RowRetry (runsLaw laws) c' (init ++ [inc']) := by
    refine TcpLayerPathRetry.RowRetry.snoc fun _ =>
      TcpLayerPathRetry.RowPathRetry.of_idle ?_
        (by rw [hcleared]) (by rw [hcleared]) (.of_empty (by rw [hcleared]; rfl))
    refine
      { outstanding := fun pos hlo hhi => by
          have huna' : c'.send.una = c0.send.una := by rw [ctx.ack.rowEq]
          have hmax' : c'.send.max = c0.send.max := by rw [ctx.ack.rowEq]
          rw [huna', f0.una] at hlo
          rw [hmax', f0.max] at hhi
          have hpos : pos = c0.send.iss.val := by omega
          subst hpos
          rw [hissq]
          have hproto' : proj (entries inc'.log) = [.received r, .sent s, .received y] := by
            rw [hlog', TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received,
              show proj (entries incB.log) = incB.proto from rfl, hprotoB]; rfl
          rw [hproto']
          have hsnd : sndState inc'.agreed [.received r, .sent s, .received y] =
              sndState incB.agreed [.received r, .sent s] := by
            rw [show [Event.received r, .sent s, .received y] = [.received r, .sent s] ++ [.received y] from rfl,
              TcpLayerCookieTrace.sndState_snoc']
            simp [sndStep, ctx.op.answered]
            rfl
          rw [hsnd]
          obtain ⟨hissRS, hunaRS, hnxtRS, -⟩ := TcpLayerCookieTrace.sndState_rs incB.agreed sh
          unfold TcpProtoSpec.outstanding
          rw [hissRS, hunaRS, hnxtRS]
          rw [← TcpProtoSpec.SerialEquivalence.inRange32_eq]
          unfold TcpProtoSpec.Before.inRange32
          have h1 : (s.seg.header.seq + 1 - s.seg.header.seq).toNat = 1 := by
            rw [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_one]
            have hlt := s.seg.header.seq.toNat_lt
            rw [show (2 : Nat) ^ 32 = 4294967296 from rfl]
            omega
          simp [h1]
        dataLast := fun i pos hi => by
          rw [hcleared] at hi
          simp at hi
        finLast := fun _ _ _ hfin => by
          rw [hcleared] at hfin
          exact absurd rfl hfin }
  exact ⟨hrecs', hretry'⟩

end TcpLayerCookieProbe
