import FictionetLayerTcp
import TcpLayer.Lemmas.Row.Recovery.Base.HoldAgreed
import TcpLayer.Lemmas.Handshake.Listen.AcceptSynWithMtuFlight
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Endpoint
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFullSpec
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynStamps
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.EndpointTraceUntimedAndNoPendingSnocListenSyn
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.FirstSynAck
import TcpLayer.Lemmas.Row.Reads.Frame.Frame
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.Frame
import TcpLayer.Lemmas.Row.Recovery.FastGate.Frames.OfSameOrNo
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.RowsInvPlus.Accept.CrossingSynSentExtraOfFresh
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveOblRecordsOfRowsSame
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Conn.SendColdEmpty
import TcpLayer.Lemmas.PathRetry.Seated
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeConnSpecs
open TcpLayerTopRowsInvPlus TcpLayerTopArriveOver TcpLayerTopRowReads
open TcpLayerTopRowRecovery TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArrive

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- `RowRecovery` for the accepted `SYN-RECEIVED` row (`RowRecovery.of_presyn`). -/
theorem rowRecovery_accept_syn (laws : TcpStorageLaws mem) {row row' : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64} {ts_off : U32}
    {bound : conn.Bound} {inc inc' : Inc Msg} {rx : Rx} {more : RecvMore}
    (hlis : row.state = .Listen)
    (hacc : user.Conn.accept_syn_with_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mss ws sack_perm sg ends eff deviceMtu = ok row')
    (hhandoff : row'.retrans.first_handoff = conn.FirstHandoff.None)
    (hent_ok : ∀ e ∈ entries inc.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e)
    (hproto0 : inc.proto = [])
    (hlog' : entries inc'.log = entries inc.log ++ [.received rx more])
    (hproto' : inc'.proto = [.received rx]) :
    RowRecovery
      { row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } } inc' := by
  let finalRow : conn.Conn Bf Rn :=
    { row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } }
  obtain ⟨actual, ⟨hrun, _, _, _, _, _, _, _, _, _, _, _, _, hiss, huna, hnxt, hmax,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hret, _⟩, -, hsc0, -, -, -, -,
      hsackIff, -⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_full_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row mss ws sack_perm sg ends eff deviceMtu
  rw [hacc] at hrun; obtain rfl := ok_inj hrun
  obtain ⟨acceptedFacts, hrtt_none, _, _, _, _, ⟨_, hrecov0, _⟩, _⟩ :=
    TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_estimator_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row row' mss ws sack_perm sg ends eff deviceMtu hlis hacc
  obtain ⟨_, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, hth0, _, hkarn, _, _, _, _, _, _, _, hps_far, _⟩ := acceptedFacts
  let tr0 := entries inc.log
  have hquiet0 : ∀ e ∈ tr0, TcpLayerTopRowRecovery.Quiet e := by
    intro e he
    have hok := hent_ok e he
    cases e with
    | user _ call =>
      cases call <;> simp [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk, UserCall.isSetting] at hok
      all_goals exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
    | refused _ _ _ => exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
    | _ => simp [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk] at hok
  have hlim0 : limitedSent inc'.agreed tr0 = 0 := by
    have h := TcpLayerTopRowRecovery.append_reaction_of_snoc (limitedSent inc'.agreed)
      (TcpLayerTopRowRecovery.limitedSent_snoc_reaction inc'.agreed) [] tr0 (fun e he => Or.inl (hquiet0 e he))
    rw [List.nil_append] at h; exact h
  have hpre_proj : proj tr0 = [] := hproto0
  have huna_rx : (sndState inc'.agreed (proj tr0 ++ [.received rx])).una =
      (sndState inc'.agreed (proj tr0)).una := by
    rw [hpre_proj, List.nil_append]
    simp [sndState, sndStep, SndState.init, withPrefix, withPrefixAux]
  have hno_ack : acksNew inc'.agreed (proj tr0) rx = false := by
    unfold acksNew
    rw [huna_rx, TcpLayerTopHandshakePreEstRxTrace.lt32_self_false]
  have hlim : limitedSent inc'.agreed (entries inc'.log) = 0 := by
    rw [hlog', limitedSent_snoc_received_old inc'.agreed tr0 rx more hno_ack, hlim0]
  have hdef0 : deferredRtoOrigin inc'.agreed tr0 = none := by
    have h := TcpLayerTopRowRecovery.append_reaction_of_snoc (deferredRtoOrigin inc'.agreed)
      (fun tr e hr => by
        rcases hr with hq | ⟨_, _, rfl⟩
        · exact TcpLayerTopRowRecovery.deferredRtoOrigin_snoc_quiet inc'.agreed tr e hq
        · unfold deferredRtoOrigin
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil])
      [] tr0 (fun e he => Or.inl (hquiet0 e he))
    rw [List.nil_append] at h; exact h
  have hdef : deferredRtoOrigin inc'.agreed (entries inc'.log) = none := by
    rw [hlog']
    exact deferredRtoOrigin_snoc_received_none inc'.agreed tr0 rx more
      (by rw [hpre_proj]; rfl) hdef0
  have hrtoEst : TcpLayerTopRowRecovery.RtoEst finalRow inc' := by
    intro _
    have hc_none : (RttProofs.tcp finalRow.rtt).estimate = none := by
      change (RttProofs.tcp row'.rtt).estimate = none
      simp [RttProofs.tcp, hrtt_none]
    have hl_none : (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate = none := by
      have happ := rtoAfter_estimate_append tcpEndpointConfig.rto inc'.agreed [] (entries inc'.log)
        (fun e he => by
          rw [hlog', List.mem_append, List.mem_singleton] at he
          rcases he with hset | rfl
          · have hok := hent_ok e hset
            cases e with
            | rtt _ _ => simp [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk] at hok
            | rttCleared _ => simp [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk] at hok
            | _ => exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h)⟩
          · exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h)⟩)
      rw [List.nil_append] at happ; exact happ
    rw [hc_none, hl_none]; trivial
  have hlastSend : TcpLayerTopRowRecovery.LastSendLe finalRow inc' :=
    TcpLayerTopRowRecovery.lastSendLe_of_none (by
      unfold lastTextSendAt
      change ((txs inc'.proto).filter _).getLast?.map _ = none
      rw [hproto']; rfl)
  exact TcpLayerTopRowRecovery.RowRecovery.of_presyn
    (notEst := by
      have hf := sndState_synAcked_false_of_ourSyns_nil inc'.agreed inc'.proto (by rw [hproto']; rfl)
      unfold established; rw [hf]; simp)
    (by change row'.send.max.val ≤ row'.send.iss.val; rw [hmax, hiss])
    hlim
    (by change row'.send.max.val ≤ row'.send.una.val; rw [hmax, huna])
    hhandoff hth0
    hdef
    (by rw [hproto']; exact Nat.zero_le 1)
    (TcpLayerTopRowRecovery.karnUnsampled_of_no_sends (by
      rw [hlog']
      intro e he z m' h'
      rcases List.mem_append.mp he with h | h
      · exact (hquiet0 e h).not_sent z m' h'
      · simp only [List.mem_singleton] at h
        subst h
        cases h'))
    hrtoEst
    hlastSend
    (TcpLayerTopRowRecovery.DeferredOriginRowInv.of_clear hhandoff
      (Or.inl (by change row'.timers.retransmit = seq.FAR; exact hret))
      (by
        intro pre hpre
        rw [hlog'] at hpre
        rcases TcpLayerTopRowRecovery.prefix_snoc_cases hpre with hp | rfl
        · obtain ⟨suf, hsuf⟩ := hp
          have h := TcpLayerTopRowRecovery.append_quiet_of_snoc (deferredRtoOrigin inc'.agreed)
            (TcpLayerTopRowRecovery.deferredRtoOrigin_snoc_quiet inc'.agreed) [] pre
            (fun e he => hquiet0 e (by
              change e ∈ entries inc.log
              rw [← hsuf]
              exact List.mem_append_left suf he))
          rw [List.nil_append] at h
          rw [h]
          simp [deferredRtoOrigin, prefixes, prefixesAux]
        · rw [← hlog']; exact hdef)
      (TcpLayerTopRowRecovery.IdleProbeFar.of_far hps_far))
    (TcpLayerTopRowRecovery.UnaSinceFar.of_disarmed
      (by change row'.timers.retransmit = seq.FAR; exact hret))
    (TcpLayerTopRowRecovery.ResentSync.of_fresh
      (by change row'.send.max.val ≤ row'.send.una.val; rw [hmax, huna])
      (by change row'.send_cold.timer_resent = assemble.Run.EMPTY; rw [hsc0]; simp [conn.SendCold.EMPTY_eq])
      (by rw [hlog']; exact TcpLayerTopRowRecovery.timerResentPosition_bit_quiet_received _ _ _ _ hquiet0 _)
      (by change row'.congestion.recovery ≠ .Timeout; rw [hrecov0]; exact fun h0 => nomatch h0))
    (TcpLayerTopRowRecovery.dupIdle_of_zero (by
      have hdup0 : dupAcks inc'.agreed tr0 = 0 := by
        have h := TcpLayerTopRowRecovery.append_reaction_of_snoc (dupAcks inc'.agreed)
          (TcpLayerTopRowRecovery.dupAcks_snoc_reaction inc'.agreed) [] tr0
          (fun e he => Or.inl (hquiet0 e he))
        rw [List.nil_append] at h
        rw [h]; rfl
      have hno_dup : isDuplicateAck inc'.agreed (proj tr0) rx = false := by
        unfold isDuplicateAck; rw [hpre_proj]
        simp [sndState, SndState.init, withPrefix, withPrefixAux]
      rw [hlog', TcpProtoSpec.dupAcks_snoc_received inc'.agreed tr0 rx more, hno_ack, hno_dup, hdup0]
      rfl))
    (TcpLayerTopRowRecovery.FastGate.of_not_fast
      (fun _ hne => absurd (by change row'.send.next = row'.send.max; rw [hnxt, hmax]) hne)
      (fun _ _ ho => hsackIff.mpr ho)
      (fun _ => TcpLayerTopRowRecovery.LimitedOk.of_zero (by
        change row'.send_cold.limited_credit = 0#u8; rw [hsc0]; simp [conn.SendCold.EMPTY_eq]))
      (by change row'.congestion.recovery ≠ .Fast; rw [hrecov0]; exact fun h0 => nomatch h0))
    (by
      intro _ _ _ fast
      change row'.congestion.recovery = .Fast at fast
      rw [hrecov0] at fast
      cases fast)
    (by
      have noIss := TcpLayerTopDataArriveRfcCore.sndState_iss_none_of_ourSyns_nil inc'.agreed inc'.proto
        (by rw [hproto']; rfl)
      unfold earliestOutstanding
      simp [noIss])
    (by
      rw [hlog']
      exact .first_processed (by rw [hpre_proj]; exact fun _ member => nomatch member) (by simp))

/-- `RowReads` for the accepted `SYN-RECEIVED` row. -/
theorem rowReads_accept_syn (laws : TcpStorageLaws mem) {row row' : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64} {ts_off : U32}
    {rx : Rx} {more : RecvMore} {inc' : Inc Msg}
    (hlis : row.state = .Listen)
    (hacc : user.Conn.accept_syn_with_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mss ws sack_perm sg ends eff deviceMtu = ok row')
    (hmss0 : row'.agreed.send_mss ≠ 0#u64)
    (hhandoff : row'.retrans.first_handoff = conn.FirstHandoff.None)
    (hprobe_seen : row'.retrans.probe_seen = false)
    (there : .received rx more ∈ entries inc'.log)
    (creates : (Entry.received rx more : Entry Msg).creates = true) (htime : rx.t ≤ eff.val)
    (hproto' : inc'.proto = [.received rx])
    (hece_off : row'.agreed.ecn = conn.Ecn.Off → row'.ecn.ece_owed = false)
    (hchal_win : row'.challenge.window_ms.val ≤ row'.now.val)
    (hchal_cnt : row'.challenge.count = 0#u32)
    (hlogNone : lastReductionOffset inc'.agreed (entries inc'.log) = none)
    (setup : HasFourTuple row'.state → row'.agreed.ecn = .On → row'.send.una = row'.send.iss →
      (peerSyns inc'.proto).any (·.isEcnSetupSyn) = true)
    (hopened : row.opened = conn.Opened.Passive) :
    row'.state = .SynReceived ∧ RowReads deviceMtu
      { row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } } inc' := by
  let finalRow : conn.Conn Bf Rn :=
    { row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } }
  obtain ⟨actual, ⟨hrun, hst, _, _, _, hnow, _, _, _, _, hisnDue, _, _, hiss, hunaC, _, hmax, _, hsfin0, _, _, _, _, _, _, _, _, _, _, _, hfin0, _, _, _, _, _, hper0, _, hack0, _⟩, hedge, hcold, -⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_full_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row mss ws sack_perm sg ends eff deviceMtu
  rw [hacc] at hrun; obtain rfl := ok_inj hrun
  obtain ⟨acceptedFacts, _, _, _, earlyFar, hshiftOff, ⟨congMss, congRecovery, congWindow, congSs⟩, _⟩ :=
    TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_estimator_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row row' mss ws sack_perm sg ends eff deviceMtu hlis hacc
  obtain ⟨_, _, _, _, _, accCongWf, _, _, _, _,
      _, _, _, _, _, _, _, _, hprb0,
      _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, hth0, hred0, _, _, _, _, _, _,
      _, _, _, _, hpa_no, _⟩ := acceptedFacts
  have noInitial : (ourSyns inc'.proto).any (·.isInitialSyn) = false := by
    rw [hproto']; simp [ourSyns, txs, Event.tx?]
  have notAwaited : finalRow.incarnation.send_cold.crossing ≠ .Awaited := by
    change row'.send_cold.crossing ≠ .Awaited
    rw [hcold]; simp [conn.SendCold.EMPTY_eq]
  obtain ⟨wnd, marker⟩ := TcpLayerTopRowsInvPlusAccept.unsent_of_tsOffset ts_off
    (TcpLayerTopRowsInvPlusAccept.unsent_of_empty hedge
      (by change row'.send_cold.crossing = _; rw [hcold]))
  have hpos : 0 < row'.congestion.mss.val := by
    rw [congMss]
    rcases Nat.eq_zero_or_pos row'.agreed.send_mss.val with h0 | h0
    · exact absurd (UScalar.eq_of_val_eq (by rw [h0]; rfl)) hmss0
    · exact h0
  -- The accepted row is in SYN-RECEIVED.
  refine ⟨hst, RowReads.of_states [.SynReceived] (state_mem_single hst) ?_⟩
  states_rest
  case fin_past_iss =>
    exact finPastIss_of_not_sent (fun at' h => by
      change row'.send.fin = conn.Fin.Sent at' at h; rw [hsfin0] at h; cases h)
  case fast_recover_lt_ru =>
    exact fastRecoverLtRu_of_not_fast (by rw [congRecovery]; intro h; cases h)
  case fast_una_le =>
    exact fastUnaLe_of_not_fast (by rw [congRecovery]; intro h; cases h)
  case timer_resend_cursor =>
    exact timeoutResendCursor_of_not_timeout (by rw [congRecovery]; intro h; cases h)
  case cwnd_le_largest =>
    exact cwndLeLargest_of_iw (Nat.le_of_eq congWindow) accCongWf.1 (by rw [congSs]; decide)
  case cwnd_floor =>
    -- the accept opens ssthresh at the largest window and cwnd at the initial window
    intro _
    have hiw := TcpLayerTopRowReads.le_initialWindow finalRow.congestion.mss.val
    have hm := accCongWf.1
    exact ⟨by rw [congSs]; exact Nat.le_trans hm (by decide), fun _ => by rw [congWindow]; exact hiw⟩
  case iss_guard =>
    exact TcpLayerTopRowReads.issGuard_of_iw (row := finalRow) hth0 hpos congWindow
  case mss_pos =>
    exact TcpLayerTopRowReads.mssPos_of_pos (row := finalRow) hpos
  case ka_off_probes =>
    exact kaOffProbes_of_zero hprb0
  case ecn_off_quiet =>
    exact fun _ hoff => hece_off hoff
  case ecn_may_mark =>
    exact fun _ _ ready _ => by
      have sent := ready hst
      change row'.send.iss.val < row'.send.max.val at sent
      rw [hiss, hmax] at sent
      exact (Nat.lt_irrefl _ sent).elim
  case ecn_unrefused =>
    intro _ on
    have first := setup (by rw [hst]; trivial) on (hunaC.trans hiss.symm)
    rw [hproto'] at first ⊢
    exact TcpLayerEcnRefused.ecnRefused_first_setup (p := []) rfl
      (fun s inPeers => by
        simp [peerSyns, withPrefix, withPrefixAux, rxs, Event.rx?] at inPeers
        rcases inPeers with h | h <;> exact h.2.2) first
  case challenge_sync =>
    exact challengeSync_of_zero hchal_win hchal_cnt
  case probe_sync =>
    exact TcpLayerTopRowReads.probeSync_of_fresh hprobe_seen (by rw [hpa_no]; nofun)
      (by rw [hproto']; exact TcpLayerTopRowReads.effProbeSent_received_one _ _)
  case crossing_taken =>
    exact crossingTaken_of_no_initialSyn noInitial
  case crossing_awaited =>
    exact crossingAwaited_of_not_awaited notAwaited
  case unsent_wnd =>
    exact wnd
  case unsent_crossing =>
    exact marker
  case awaited_syns =>
    exact awaitedSyns_of_not_awaited notAwaited
  case reopened_settled =>
    exact reopenedSettled_of_not_awaited notAwaited
  case fin_ack_owed =>
    exact finAckOwed_of_not_fin (by change row'.recv.fin = false; exact hfin0)
  case awaited_fresh =>
    exact awaitedFresh_of_not_awaited notAwaited
  case synrecv_max =>
    exact synRecvMaxLe_of_le (by change row'.send.max.val ≤ row'.send.iss.val + 1; rw [hmax, hiss]; omega)
  case awaited_open =>
    exact awaitedOpen_of_not_awaited notAwaited
  case awaited_quiet =>
    exact awaitedQuiet_of_not_awaited notAwaited (by rw [hproto']; rfl)
  case syn_unseen =>
    exact synUnseen_of_probe_false (by change row'.retrans.probe_seen = false; exact hprobe_seen)
  case synack_head =>
    exact synackHead_of_head (by
      unfold TcpLayerTopRowSynUnacked.SynAckOwedHead
      rw [hproto']
      exact TcpLayerTopRowSynUnacked.head_single_received _ _)
  case shift_off =>
    exact fun _ _ off => hshiftOff off
  case synack_ack =>
    exact synAckAck_of_max (by change row'.send.max = row'.send.iss; rw [hmax, hiss])
  case first_syn_ack =>
    exact firstSynAck_of_gone_unsent
      (by change row'.send_cold.first_syn_ack = .Gone; rw [hcold]; simp [conn.SendCold.EMPTY_eq])
      (Or.inr (by change row'.send.max = row'.send.iss; rw [hmax, hiss]))
  case isn_chosen =>
    exact .of_due hisnDue there creates
      (by change rx.t ≤ row'.now.val; rw [hnow]; exact htime)
  case seat_reads =>
    exact seatReads_of_zero (by change row'.ecn.reduced_until = 0#u64; exact hred0)
      (by change row'.retrans.first_handoff = .None; exact hhandoff)
      (by change row'.ecn.timer_hold = false; exact hth0) hlogNone
      (by have h := TcpLayerTopRowReads.lt_initialWindow hpos; rw [← congWindow] at h; exact h)
  case syn_recv_unheld =>
    exact synRecvUnheld_of_clear (by change row'.ecn.timer_hold = false; exact hth0)
  case syn_timers_quiet =>
    exact synTimersQuiet_of_vals (by change row'.timers.ack = seq.FAR; exact hack0)
      (by change row'.timers.persist = seq.FAR; exact hper0)
      (by change row'.probes_unanswered = 0#u8; exact hprb0)
  case isn_due_passive =>
    exact isnDuePassive_of_passive (by
      change row'.opened = conn.Opened.Passive
      rw [TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_opened mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) row row' mss ws sack_perm sg ends eff
        deviceMtu hacc]
      exact hopened)
  case syn_recv_fresh =>
    exact synRecvFresh_of_cong
      { mss_eq := congMss
        not_fast := by rw [congRecovery]; intro h; cases h
        prev_loss_zero := by change row'.send_cold.prev_loss_end = 0#u64; rw [hcold]; simp [conn.SendCold.EMPTY_eq]
        iw_cap := Nat.le_of_eq congWindow
        early_far := earlyFar
        recover_iss := fun h => h.elim (fun due => absurd hisnDue due) (fun lt => by
          have lt' : row'.send.iss.val < row'.send.max.val := lt
          have e1 := congrArg UScalar.val hmax
          have e2 := congrArg UScalar.val hiss
          have e3 := congrArg UScalar.val hunaC
          exfalso
          omega) }
  case rto_armed =>
    exact rtoArmed_of_una_eq_max
      (by change row'.send.una = row'.send.max; rw [hunaC, hmax])
  case syn_recv_lost =>
    exact synRecvLost_of_fresh (by rw [hproto']; rfl)
      (by rw [hproto']; exact synLost_single _) 

/-- `RowSackCong` for the accepted `SYN-RECEIVED` row (`sacked.len = 0`). -/
theorem rowSackCong_accept_syn {row row' : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64} {ts_off : U32} {inc' : Inc Msg} {rx : Rx}
    (hacc : user.Conn.accept_syn_with_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mss ws sack_perm sg ends eff deviceMtu = ok row')
    (hproto' : inc'.proto = [.received rx]) :
    RowSackCong (runsLaw laws)
      { row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } } inc' := by
  obtain ⟨actual, ⟨hrun, _, _, _, _, _, _, _, _, _, _, _, _, _, huna0, _, hmax0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsk_len, _⟩, _, hcold, _⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_full_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row mss ws sack_perm sg ends eff deviceMtu
  rw [hacc] at hrun; obtain rfl := ok_inj hrun
  exact RowSackCong.of_empty (first := TcpLayerTopRowSack.FirstOwed.of_none_out (Nat.le_of_eq (by change row'.send.max.val = row'.send.una.val; rw [hmax0, huna0]))) (by change row'.sacked.len.val = 0; rw [hsk_len]; rfl)
    (fun _ => TcpLayerTopRowSack.sackReport_not_agreed _ _ _ (by
      change sackAgreed inc'.proto = false
      rw [hproto']
      exact TcpLayerTopRowSackMerge.sackAgreed_received rx))
    (fun _ => by change row'.send_cold.sack_dups = 0#u8; rw [hcold, conn.SendCold.EMPTY_eq])
    (fun _ => .of_zero (by change row'.send_cold.rxt = 0#u64; rw [hcold, conn.SendCold.EMPTY_eq]))

/-- `RowPathCong` for the accepted `SYN-RECEIVED` row (`RowPathCong.fresh`). -/
theorem rowPathCong_accept_syn (laws : TcpStorageLaws mem) {row row' : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64} {ts_off : U32}
    {rx : Rx} {inc' : Inc Msg}
    (hlis : row.state = .Listen)
    (hacc : user.Conn.accept_syn_with_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mss ws sack_perm sg ends eff deviceMtu = ok row')
    (hproto' : inc'.proto = [.received rx]) :
    RowPathCong deviceMtu
      { row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } } inc' := by
  obtain ⟨actual, ⟨hrun, hstSR, -⟩, -, hcold, -⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_full_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row mss ws sack_perm sg ends eff deviceMtu
  rw [hacc] at hrun; obtain rfl := ok_inj hrun
  have hfar : ({ row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } } :
      conn.Conn Bf Rn).send_cold.path_mss = seq.FAR := by
    change row'.send_cold.path_mss = seq.FAR
    rw [hcold]; simp [conn.SendCold.EMPTY_eq]
  obtain ⟨-, -, -, -, -, -, ⟨congMss, -⟩, -⟩ :=
    TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_estimator_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row row' mss ws sack_perm sg ends eff deviceMtu hlis hacc
  exact TcpLayerTopRowPath.RowPathCong.fresh (csend := fun _ _ => congMss) (csendTw := fun _ => congMss) (opening := fun syn => by change row'.state = _ at syn; rw [hstSR] at syn; cases syn) hfar (fun cfg => by
    rw [hproto']
    simpa using TcpLayerTopRowPath.pathLimit_append_quiet cfg [] [.received rx]
      (fun e he _ _ => by simp at he; subst he; exact ⟨nofun, nofun⟩))

/-- `RowRecords` for the accepted `SYN-RECEIVED` row. -/
theorem rowRecords_accept_syn {row row' : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64} {ts_off : U32}
    {bound : conn.Bound} {inc inc' : Inc Msg} {rx : Rx} {more : RecvMore}
    (hlis : row.state = .Listen)
    (hacc : user.Conn.accept_syn_with_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mss ws sack_perm sg ends eff deviceMtu = ok row')
    (hmss0 : row'.agreed.send_mss ≠ 0#u64)
    (hhandoff : row'.retrans.first_handoff = conn.FirstHandoff.None)
    (hprobe_seen : row'.retrans.probe_seen = false)
    (hent_ok : ∀ e ∈ entries inc.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e)
    (hproto0 : inc.proto = [])
    (hlog' : entries inc'.log = entries inc.log ++ [.received rx more])
    (creates : (Entry.received rx more : Entry Msg).creates = true) (htime : rx.t ≤ eff.val)
    (hproto' : inc'.proto = [.received rx])
    (hece_off : row'.agreed.ecn = conn.Ecn.Off → row'.ecn.ece_owed = false)
    (hchal_win : row'.challenge.window_ms.val ≤ row'.now.val)
    (hchal_cnt : row'.challenge.count = 0#u32)
    (setup : HasFourTuple row'.state → row'.agreed.ecn = .On → row'.send.una = row'.send.iss →
      (peerSyns inc'.proto).any (·.isEcnSetupSyn) = true)
    (hopened : row.opened = conn.Opened.Passive) :
    row'.state = .SynReceived ∧ RowRecords deviceMtu (runsLaw laws)
      { row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } } inc' := by
  obtain ⟨state, reads⟩ := rowReads_accept_syn laws (ts_off := ts_off) hlis hacc hmss0 hhandoff hprobe_seen
    (hlog' ▸ List.mem_append_right _ (List.mem_singleton_self _)) creates htime hproto' hece_off hchal_win hchal_cnt
     (by
       -- the LISTEN log holds only calls (`ListenEntryOk`), then the SYN: no reduction
       rw [hlog']
       refine TcpLayerTopRowReads.lastReductionOffset_append_noRed _ _ _ ?_
         (TcpLayerTopRowReads.noRed_cons True.intro TcpLayerTopRowReads.noRed_nil)
       have h0 := TcpLayerTopRowReads.lastReductionOffset_append_noRed inc'.agreed [] (entries inc.log)
         rfl (fun e he => by
           have hok := hent_ok e he
           cases e with
           | wire w => exact False.elim hok
           | timerExpired _ => exact False.elim hok
           | lossDetected _ _ => exact False.elim hok
           | congestion _ _ => exact False.elim hok
           | _ => trivial)
       rw [List.nil_append] at h0
       exact h0) setup hopened
  exact ⟨state, rowRecovery_accept_syn laws hlis hacc hhandoff hent_ok hproto0 hlog' hproto', reads,
    rowPathCong_accept_syn laws hlis hacc hproto', rowSackCong_accept_syn hacc hproto'⟩

/-- `LastRecords` for the accepted `SYN-RECEIVED` row against `init ++ [inc']`. -/
theorem lastRecords_accept_syn {row row' : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64} {ts_off : U32}
    {bound : conn.Bound} {init : List (Inc Msg)} {inc inc' : Inc Msg} {rx : Rx} {more : RecvMore}
    (hlis : row.state = .Listen)
    (hacc : user.Conn.accept_syn_with_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mss ws sack_perm sg ends eff deviceMtu = ok row')
    (hmss0 : row'.agreed.send_mss ≠ 0#u64)
    (hhandoff : row'.retrans.first_handoff = conn.FirstHandoff.None)
    (hprobe_seen : row'.retrans.probe_seen = false)
    (hent_ok : ∀ e ∈ entries inc.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e)
    (hproto0 : inc.proto = [])
    (hlog' : entries inc'.log = entries inc.log ++ [.received rx more])
    (creates : (Entry.received rx more : Entry Msg).creates = true) (htime : rx.t ≤ eff.val)
    (hproto' : inc'.proto = [.received rx])
    (hece_off : row'.agreed.ecn = conn.Ecn.Off → row'.ecn.ece_owed = false)
    (hchal_win : row'.challenge.window_ms.val ≤ row'.now.val)
    (hchal_cnt : row'.challenge.count = 0#u32)
    (setup : HasFourTuple row'.state → row'.agreed.ecn = .On → row'.send.una = row'.send.iss →
      (peerSyns inc'.proto).any (·.isEcnSetupSyn) = true)
    (hopened : row.opened = conn.Opened.Passive) :
    LastRecords deviceMtu (runsLaw laws)
      { row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } }
      (init ++ [inc']) := by
  obtain ⟨state, records⟩ :=
    rowRecords_accept_syn (ts_off := ts_off) hlis hacc hmss0 hhandoff hprobe_seen hent_ok hproto0 hlog' creates htime hproto' hece_off
      hchal_win hchal_cnt setup hopened
  have seated : row'.flight = TcpEffect.flightCleared row.flight ∧ row'.send.una = row'.send.max := by
    obtain ⟨actual, actualRun, _, _, _, _, _, _, _, _, _, _, _, _, _, una, _, max, _⟩ :=
      TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) row mss ws sack_perm sg ends eff deviceMtu
    rw [hacc] at actualRun
    obtain rfl := ok_inj actualRun
    exact ⟨(TcpLayerListenMtu.accept_syn_with_mtu_flight hacc).1, una.trans max.symm⟩
  exact LastRecords.snoc records
    (fun _ waiting => by
      change row'.state = .FinWait2 at waiting
      rw [state] at waiting
      cases waiting)
    (TcpLayerPathRetry.RowRetry.snoc fun _ =>
      TcpLayerPathRetry.RowPathRetry.of_cleared seated.2 seated.1)

/-- The accepted listener keeps its live records when it inherits the donor floor
and refreshes the cold mask. -/
theorem lastRecords_finish_listener_handoff {accepted recipient : conn.Conn Bf Rn}
    {L : List (Inc Msg)} {previousMax : U64}
    (records : LastRecords deviceMtu (runsLaw laws) accepted L)
    (state : accepted.state = .SynReceived) (unsent : accepted.send.max = accepted.send.iss)
    (refreshed : conn.Conn.refresh_cold_mask
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { accepted with reopen := { from_tw := true, prev_max := previousMax } } = ok recipient) :
    LastRecords deviceMtu (runsLaw laws) recipient L := by
  let inheriting := { accepted with reopen := { from_tw := true, prev_max := previousMax } }
  obtain ⟨mask, shape⟩ := TcpLayerTier1.refresh_cold_mask_result _ _ _ _ inheriting recipient refreshed
  have run : conn.Conn.refresh_cold_mask
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      inheriting = ok { inheriting with incarnation.cold_mask := mask } :=
    refreshed.trans (congrArg Result.ok shape)
  have limited := TcpLayerTopTimersTickRow.refresh_cold_mask_lim_of _ _ _ _ inheriting mask run
  have initialWindow := TcpLayerTopTimersTickRow.refresh_cold_mask_iw_of _ _ _ _ inheriting mask run
  rw [shape]
  refine records.of_kept (fun _ _ ⟨recovery, reads, path, sack⟩ => ?_)
  refine ⟨rowRecovery_frame recovery [] (by rr_parts_by []) RFld.all
      (fun f _ => RFld.logKept_same rfl f) (by rr_fields), ?_,
    path.of_same (RowPathCong.same_state rfl) rfl rfl rfl rfl (fun _ => rfl),
    sack.of_same_hist id rfl (fun _ _ => rfl) rfl (Nat.le_refl _) sack.first_owed sack.sack_dups_le (Nat.le_refl _)⟩
  refine RowReads.frame reads [.reopenFromTw] (by parts_same) [] (by xparts_same)
    RObs.all (RObs.kept_of_eq rfl _) [.SynReceived] (by
      change accepted.state ∈ [.SynReceived]
      simp [state]) ?_
  reads_rest
  case isn_chosen => exact fun _ _ fresh => nomatch fresh
  case reopened_settled =>
    exact reopenedSettled_of_not_awaited (reads.unsent_crossing state unsent)
  case isn_due_passive =>
    exact isnDuePassive_of_reopened rfl

/-- Read the listener's stored SYN facts from the same native acceptance
used to install the row. -/
theorem lastRecords_accept_syn_of_run {row accepted : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64} {ts_off : U32}
    {init : List (Inc Msg)} {inc inc' : Inc Msg} {rx : Rx} {more : RecvMore}
    (listens : row.state = .Listen)
    (run : user.Conn.accept_syn_with_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } mss ws sack_perm sg ends eff deviceMtu = ok accepted)
    (usable : accepted.agreed.send_mss ≠ 0#u64)
    (clean : ∀ e ∈ entries inc.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk row.bound e)
    (protoOld : inc.proto = [])
    (logNew : entries inc'.log = entries inc.log ++ [.received rx more])
    (creates : (Entry.received rx more : Entry Msg).creates = true) (htime : rx.t ≤ eff.val)
    (protoNew : inc'.proto = [.received rx])
    (setup : HasFourTuple accepted.state → accepted.agreed.ecn = .On → accepted.send.una = accepted.send.iss →
      (peerSyns inc'.proto).any (·.isEcnSetupSyn) = true)
    (opened : row.opened = .Passive) :
    LastRecords deviceMtu (runsLaw laws)
      { accepted with incarnation.send_cold.ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset accepted ts_off }
      (init ++ [inc']) := by
  have runFields := (TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_estimator_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) { row with now := eff } accepted mss ws
    sack_perm sg ends eff deviceMtu listens run).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    challenge, _, ece, _⟩ := runFields
  obtain ⟨probe, -, marker, -⟩ := TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_retrans_and_repair
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) { row with now := eff } accepted mss ws
    sack_perm sg ends eff deviceMtu listens run
  have window : accepted.challenge.window_ms.val ≤ accepted.now.val := by
    rw [challenge]
    simp [conn.ChallengeLimit.DEFAULT_eq]
  have challengeZero : accepted.challenge.count = 0#u32 := by
    rw [challenge]
    rewrite [conn.ChallengeLimit.DEFAULT_eq]; rfl
  exact lastRecords_accept_syn listens run usable marker probe clean protoOld logNew creates htime protoNew
    (fun _ => ece) window challengeZero setup opened

/-- The records of the row that a passive-SYN accept installs. -/
theorem lastRecords_installed {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack_perm : fictionet_proto_tcp.segment.Permitted} {sg : arrive.Seg} {ends : conn.Ends} {eff : U64}
    {ts_off : U32} {init : List (Inc Msg)} {inc inc' : Inc Msg} {rx : Rx} {more : RecvMore}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (slot : SlotSome mem s at_ row)
    (listens : row.state = .Listen)
    (slot' : SlotSome mem s' at_
      { row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } })
    (newCs : cs' (slotRecordId at_ row) = init ++ [inc'])
    (run : user.Conn.accept_syn_with_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } mss ws sack_perm sg ends eff deviceMtu = ok row')
    (usable : row'.agreed.send_mss ≠ 0#u64)
    (clean : ∀ e ∈ entries inc.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk row.bound e)
    (protoOld : inc.proto = []) (logNew : entries inc'.log = entries inc.log ++ [.received rx more])
    (creates : (Entry.received rx more : Entry Msg).creates = true) (htime : rx.t ≤ eff.val)
    (protoNew : inc'.proto = [.received rx])
    (after : RowsInv mem laws config key cookieKey deviceMtu s' cs' l') :
    row'.state = .SynReceived ∧ slotRecordId at_ row' = slotRecordId at_ row ∧
      LastRecords deviceMtu (runsLaw laws)
        { row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } }
        (init ++ [inc']) := by
  obtain ⟨_, ⟨ran, accepted, generation, -⟩, -, -⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_full_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) { row with now := eff } mss ws sack_perm sg ends eff
      deviceMtu
  obtain rfl := ok_inj (run.symm.trans ran)
  have sameId : slotRecordId at_ row' = slotRecordId at_ row := by unfold slotRecordId; rw [generation]
  obtain ⟨-, _, -, matchedOld, -⟩ := (rows.slot_wf at_ row slot).listener listens
  obtain ⟨last, isLast, matched, _⟩ := ((after.slot_wf at_ _ slot').connected (by
    show HasFourTuple row'.state
    rw [accepted]
    trivial)).matched
  change (cs' (slotRecordId at_ row')).getLast? = _ at isLast
  rw [sameId, newCs, List.getLast?_concat] at isLast
  obtain rfl := Option.some.inj isLast
  exact ⟨accepted, sameId, lastRecords_accept_syn_of_run listens run usable clean protoOld logNew creates htime protoNew
    matched.ecn_setup_syn_ack (TcpLayerTopRowReads.opened_passive_of_listen matchedOld listens)⟩

/-- `RecordsInv` preserved across passive-SYN accept (`LISTEN + SYN -> SYN-RECEIVED`). -/
theorem recordsInv_accept_syn {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64} {ts_off : U32}
    {init : List (Inc Msg)} {inc inc' : Inc Msg} {rx : Rx} {more : RecvMore}
    (hold : RecordsInv deviceMtu laws s cs)
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ =
      ok (some { row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } }))
    (hcs'_nm : cs' (slotRecordId at_ row) = init ++ [inc'])
    (hcs'_other : ∀ n, n ≠ slotRecordId at_ row → n ∈ names (toHostLog l) → cs' n = cs n)
    (cs_rest : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n ∨ cs' n = [])
    (hacc : user.Conn.accept_syn_with_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } mss ws sack_perm sg ends eff deviceMtu = ok row')
    (hmss0 : row'.agreed.send_mss ≠ 0#u64)
    (hent_ok : ∀ e ∈ entries inc.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk row.bound e)
    (hproto0 : inc.proto = [])
    (hlog' : entries inc'.log = entries inc.log ++ [.received rx more])
    (creates : (Entry.received rx more : Entry Msg).creates = true) (htime : rx.t ≤ eff.val)
    (hproto' : inc'.proto = [.received rx])
    {l' : List (CallsEv Msg)} (after : RowsInv mem laws config key cookieKey deviceMtu s' cs' l') :
    RecordsInv deviceMtu laws s' cs' := by
  have ⟨places, counted, below, _⟩ := hslot
  obtain ⟨accepted, hid, records⟩ := lastRecords_installed hrows hslot hlis
    ⟨places, count.trans counted, below, at_row⟩ hcs'_nm hacc hmss0 hent_ok hproto0 hlog' creates htime hproto' after
  refine recordsInv_step_named hold hrows count other hcs'_other cs_rest hslot at_row (fun _ => ?_)
    (fun _ => .of_four (by
      show HasFourTuple row'.state
      rw [accepted]
      trivial))
  change LastRecords _ _ _ (cs' (slotRecordId at_ row'))
  rw [hid, hcs'_nm]
  exact records

end

#print axioms rowRecovery_accept_syn
#print axioms rowReads_accept_syn
#print axioms rowRecords_accept_syn
#print axioms lastRecords_accept_syn
#print axioms lastRecords_installed
#print axioms recordsInv_accept_syn
#print axioms lastRecords_finish_listener_handoff
end TcpLayerTopRowsInvPlusArrive
