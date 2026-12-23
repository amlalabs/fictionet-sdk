import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Deadlines
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Observation
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Class.S.OutOfPartsIss
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match.CloseGoRecvFields
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTsSync
import TcpLayer.Lemmas.Close.Arrive.LastSend
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Ecn.PeerFinEntryEcnSync
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.FinWait1.PeerFinAdvOfSynUnacked
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.State
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCongSyncAny
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EstAdvProcOutGen
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransWalk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TailAckKeepOfGeometry
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TakesTextIssLtUnaOfFast
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.Adv.Tail
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Host.Rto.AdvancingAckSentBefore
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Inputs.AdvReactionOkOpenAll
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.RttInputs.OpenRttInputs
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Go.TakesText.AdvKeptAckAdv
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.Fw1IssMaxLe
import TcpLayer.Lemmas.Handshake.SynRecv.Go.React
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Rtt
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.SndShift
import TcpLayer.Lemmas.Stream.Closed.Rx
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.EnterSackRecoveryEceLe
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

/-! # FIN-WAIT-1 at SND.UNA = ISS, the ACK of our SYN (`TcpLayerTopDataArriveOtherGoFw1IssAdv`)

A CLOSE in SYN-RECEIVED leaves the row in FIN-WAIT-1 with SND.UNA = ISS: our SYN and FIN are in
flight, nothing else (RFC 9293 section 3.10.4). RFC 9293 section 3.10.7.4, FIN-WAIT-1 STATE: "In
addition to the processing for the ESTABLISHED state", so an ACK of our SYN (SEG.ACK = ISS + 1)
synchronizes our side and keeps FIN-WAIT-1, and an ACK of our SYN and FIN (SEG.ACK = ISS + 2)
enters FIN-WAIT-2; any text is taken as in ESTABLISHED.

`otherGoFw1IssAdvStep_holds` proves `OtherGoFw1IssAdvStep` through the advancing producer
`est_adv_procOut_gen`, whose ACK of our SYN (`IssAdv`) reads the old log's establishment only
through its `hissGen` premise: the fields the SYN-RECEIVED facts give (`IssAdvRow`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut segRel_of_take)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopRowsInvPlus (RowRecords)
open TcpLayerTopDataArriveQuietInputs
open TcpLayerTopDataArriveQuietResidual
  (OtherGoKeptStepOf OtherGoFw1IssAdvStep Fw1IssAdvSlice est_adv_procOut_gen tail_ack_keep_of_geometry)
open TcpLayerTopDataGeneralGoTakesText
  (TakesText TextAckKept AdvKept IssAdv takesText_recv_fin)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataArriveOtherGoFw1IssAdv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- **FIN-WAIT-1 at SND.UNA = ISS, an ACK of our SYN, or of our SYN and FIN**
(`Fw1IssAdvSlice`): the row is `AdvKept` through `IssAdv`; the peer's FIN is not taken
(`takesText_recv_fin`); then the advancing producer `est_adv_procOut_gen`. -/
theorem otherGoFw1IssAdvStep_holds : (OtherGoFw1IssAdvStep cookieKey deviceMtu) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce ack hcase
    hrel hR hRows hNB hDue hslot hopen hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun
    hlift hsack hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨hfw1, hui, hadv, hverdCase⟩ := hcase
  have ht : TakesText c.state := Or.inr (Or.inl hfw1)
  have hrfin : c.recv.fin = false :=
    takesText_recv_fin hRows hslot hmatch0 hrec.2.1.recv_fin_state ht
  have hia : IssAdv c sg := ⟨hfw1, hui, fun a ha => by
    rw [hlift] at ha
    obtain rfl := TcpLayerArrive.ok_inj ha
    exact hadv⟩
  have hk : AdvKept c sg := by
    refine ⟨Or.inr hfw1, fun _ => fun a ha => ⟨fun _ hna => ?_, fun h2 => ?_⟩, Or.inr hia⟩
    · rw [hlift] at ha
      obtain rfl := TcpLayerArrive.ok_inj ha
      exact absurd hadv hna
    · rw [hfw1] at h2; cases h2
  obtain ⟨net0, -, -, het0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
    (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _))
  have hs_le : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hrel.clock_inv.clock_eq]
    exact TcpLayerTopDataKept.latest_le_clock l now
  have hc_le : c.now.val ≤ s'.clock.val := by rw [hnow, hclk]
  have hret_imp : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    rw [hrr]; intro h0; cases h0
  obtain ⟨hseg, hbytes, _, _⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  obtain ⟨ce0, hrun0, hce0, hceB0, hverd, geom⟩ :=
    TcpLayerTopDataArriveQuietResidual.run_of_verdict_case
      env hseg hrst hsyn hack hce hce_back hact hgo hrun hverdCase
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  -- the row: FIN-WAIT-1 at SND.UNA = ISS, our SYN and FIN all that was sent
  have hft : HasFourTuple c.state := by rw [hfw1]; trivial
  have hnss : c.state ≠ .SynSent := by rw [hfw1]; intro h0; cases h0
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [hcs_nm]; simp
  have hmem : inc ∈ cs (slotRecordId at_ c) := List.mem_of_getLast? hlast
  have huiv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hui
  obtain ⟨ack1, hl1, hlo, hhi⟩ := open_go_ack_lift env hgo
  rw [hlift] at hl1
  obtain rfl := TcpLayerArrive.ok_inj hl1
  have hiss_max : c.send.iss.val < c.send.max.val := by omega
  have hmax2 := TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_max_le hRows hslot hmatch0 hfw1 hui
  have hph : phase inc.agreed inc.proto = .synchronized := by
    rw [hmatch0.phase_eq]; simp only [rowPhase, hfw1]
  have hshift := TcpLayerTopSndShift.snd_shift_sync hR hlast hmatch0 hft hnss hph
    hrec.2.1.shift_off
  have hwf := hRows.slot_wf at_ c hslot
  have hun_nx := (hwf.connected hft).una_le_next
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have o_rlo := (hwf.connected hft).rto_min
  have o_rhi := (hwf.connected hft).rto_max
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  -- the ACK check's row `c2` and the receive tail's `c'`
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨a0, st0, r0, hs0, hl0, houtAck, hi0, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl
  rw [hgo] at hs0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hs0)
  rw [hlift] at hl0
  obtain rfl := TcpLayerArrive.ok_inj hl0
  have ackInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out houtAck (by intro h; cases h)
  have iss2 : c2.send.iss = c.send.iss := (hi0 ackInside).iss_kept
  have una2 : c2.send.una = ack := by
    rw [(hi0 ackInside).una_after]; simp [hadv]
  have max2 : c2.send.max = c.send.max := (hi0 ackInside).max_kept
  obtain ⟨t_rt, -, -, -, t_send, t_now, t_st, t_rtt, -, t_retrans, -, -, -, -, -, t_agr, t_cold,
    t_view, t_karn, -, -, -, -, t_has, t_last⟩ :=
    TcpLayerTopDataGeneralGoAdvTail.go_tail_keep (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun0 hk.takesText hk.kept
      hrfin geom (hfin.untaken) hverd hbytes
  obtain ⟨tailCong, -, -⟩ := tail_ack_keep_of_geometry hRows hslot hmatch0 env
    hseg hrst hsyn hack hgo hrun0 hk hrfin geom (hfin.untaken) hverd hbytes
  have k_una : c'.send.una = ack := by rw [t_send]; exact una2
  have k_iss : c'.send.iss = c.send.iss := by rw [t_send]; exact iss2
  have k_max : c'.send.max = c.send.max := by rw [t_send]; exact max2
  have hstA : c'.state = TcpLayerTopDataGeneralGoTakesText.ackedState c ack :=
    t_st.trans (TcpLayerTopDataGeneralGoTakesText.ack_go_state (bufLaw laws) (runsLaw laws) env
      hk.takesText hgo hlift)
  have ht' : TakesText c'.state := by
    rw [hstA]; exact TcpLayerTopDataGeneralGoTakesText.takesText_ackedState hk.takesText
  have hft' : HasFourTuple c'.state := ht'.hasFourTuple
  have hc'im : c'.send.iss.val < c'.send.max.val := by rw [k_iss, k_max]; exact hiss_max
  -- `snd_sync` of the processed row: the ACK of our SYN (`go_snd_sync_syn`)
  have hsndX : ∀ (x : Rx) (es : List (Entry Msg)) (l' : List (CallsEv Msg)) (nm' : Nat),
      x.arrival = arv → x.d.action = .process →
      (∀ e ∈ es, TcpLayerTopDataGeneralGoAckObs.ReactEntry e) →
      Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
        (procInc inc (Entry.received x m :: es)) :=
    fun x es l' nm' hxa hxact hes =>
      TcpLayerTopCloseArriveClosingGoMatch.go_snd_sync_syn (bufLaw laws) (runsLaw laws)
        (l' := l') (nm' := nm') (x := x) (m := m) (es := es) env hmatch0 hft hui hiss_max hshift
        hseg hsyn hack hxa hxact hgo t_send hes (by rw [k_una]; exact hadv)
  -- `alive_sync` of the processed row (`est_proc_alive_sync`, ISS-free)
  have haliveX : ∀ (x : Rx) (es : List (Entry Msg)) (l' : List (CallsEv Msg)),
      x.arrival = arv → x.d.action = .process → x.t = c.now.val →
      (∀ e ∈ es, TcpLayerTopDataGeneralGoAckObs.ReactEntry e) →
      Fld.alive_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
        (procInc inc (Entry.received x m :: es)) := by
    intro x es l' harr_x hact_x hxt hes
    exact est_proc_alive_sync (l' := l') (x := x) (m := m) (es := es)
      hR hRows hslot hcs_nm hmatch0 hrec.2.1 env hseg hrst hsyn hack hgo hrun0 hk.takesText
      hk.kept hrfin geom hfin.untaken hverd hbytes harr_x hact_x hxt hes
  -- SND.UNA after the receive, and the log it establishes
  have hafter : ∀ q,
      (sndState inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process
        (ce0 && ecnOn c) q (sampOf c sg.stamps ack tv))])).una = UInt32.ofNat ack.val ∧
      established inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process
        (ce0 && ecnOn c) q (sampOf c sg.stamps ack tv))]) = true := by
    intro q
    have h := (hsndX (openRx c c.now.val bts arv .process (ce0 && ecnOn c) q
      (sampOf c sg.stamps ack tv)) [] l (slotRecordId at_ c) rfl rfl
      (fun _ h0 => nomatch h0)) hft' hc'im
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc _ m [],
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil] at h
    refine ⟨by have h2 := h.2.1; rw [k_una] at h2; exact h2, ?_⟩
    have hsa' : (sndState inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process
        (ce0 && ecnOn c) q (sampOf c sg.stamps ack tv))])).synAcked = true := by
      have h1 := h.2.2.2.1
      rw [k_una, k_iss] at h1
      exact h1.trans (decide_eq_true (by omega))
    obtain ⟨hpeer, -⟩ := TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce0 && ecnOn c) q (sampOf c sg.stamps ack tv)) hsyn
    unfold established; rw [hpeer, env.peer_syn, hsa']; rfl
  simp only [TcpLayerTopDataGeneralGoHost.ackView, Prod.mk.injEq] at t_view
  have hcc : c'.cc = c2.cc := t_view.2.2.2.2.2.1
  have hntw : c.state ≠ .TimeWait := by rw [hfw1]; intro h0; cases h0
  -- the old log is not established: our SYN is unacknowledged (SND.UNA = ISS)
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hnest : established inc.agreed inc.proto = false := by
    unfold established; rw [hss0.2.2.2.1, hui]; simp
  obtain ⟨net', hnet', -, htr⟩ := (hR.1 _ hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
  rw [hnet] at hnet'
  obtain rfl := Option.some.inj hnet'
  have records := htr.congestion_records
  have noCong : ∀ j, congestionNow ((entries inc.log).take j) = none :=
    TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established records hnest
  have hnoCong : congestionNow (entries inc.log) = none := by
    have h0 := noCong (entries inc.log).length
    rwa [List.take_length] at h0
  have noLoss := TcpLayerTopDataGeneralGoReactInputs.noLoss_before_establishment records hnest
    hmatch0.no_pending_obl
  -- the congestion state of SYN-RECEIVED (`RowReads.fw1_syn_cong`), and the ACK check on it
  -- (`closing_iss_ack_cong`): our FIN at ISS + 1 is all the ACK can cover past our SYN
  obtain ⟨hcong0, hlost0⟩ := hrec.2.1.fw1_syn_cong (Or.inl hfw1) hui
  have hlt62 : c.recv.next.val < 2 ^ 62 := by
    rw [← show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide]
    exact env.next_lim
  obtain ⟨pos, hpos, -⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hlt62)
  have hfin_flight := TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot hcs_nm
    hmatch0 (Or.inr (Or.inr hfw1))
  have hcover : ack.val ≤ c.send.iss.val + 1 ∨
      ∃ at' : U64, c.send.fin = .Sent at' ∧ at'.val ≤ c.send.iss.val + 1 := by
    have hlen := hmatch0.syn_unacked_no_text hft hui hfw1
    have hmb := hRows.send_max_le_buf at_ c hslot hft
    have hlenv : c.send_buffer.len.val = 0 := by
      have h0 := congrArg UScalar.val hlen
      have hz : (0#usize : Usize).val = 0 := rfl
      omega
    unfold textStart at hmb
    cases hf : c.send.fin with
    | Sent at' =>
      have := (hfin_flight at' hf).2
      exact Or.inr ⟨at', rfl, by omega⟩
    | None =>
      left
      simp only [hf] at hmb
      omega
    | Queued =>
      left
      simp only [hf] at hmb
      omega
  have ackKept := hi0 ackInside
  have n_rec : c2.congestion.recover = c.congestion.recover :=
    (TcpLayerTopCloseArrivePeerFinResidual.peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env hfw1 hui
      hgo hlift hpos hlo hhi hadv).2.2.2.2.2.1
  obtain ⟨n_mss, n_dup, n_nf, n_prev, n_cwnd, n_ep⟩ :=
    TcpLayerTopCloseArriveClosingGoClassS.closing_iss_ack_cong (bufLaw laws) (runsLaw laws) hgo
      (Or.inl hfw1) hui env.sacked env.send_buf env.flight.planning.bounds env.cong env.iss_lo env.max_lim env.send_shift
      env.rtt_valid env.rtt_bounded hfl hcong0.not_fast hcong0.prev_loss_zero hmax2 hlift hpos
      hlo hhi hadv hcover
  -- at SND.UNA = ISS there is no ECN-Echo cut (`handle_ece`'s guard, RFC 3168 section 6.1.1)
  have hnc : ¬ eceCut c sg :=
    TcpLayerTopDataGeneralGoSameAckFields.not_eceCut_of_una_iss huiv
  have hrb := open_go_records_bundle (now := c.now) (bts := bts) (arv := arv) (m := m) (sg := sg)
    hrel hR hRows hslot (Or.inl (by simp [IsOpenDataState, hfw1])) hcs_nm hmatch0 hrec hnet hsyn
  -- no ECN timer hold while our SYN is unacknowledged (`RowReads.iss_guard`)
  have hwhold : ack = c.send.max → c.ecn.timer_hold = true →
      c2.timers.retransmit = c.timers.retransmit → c2.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c.now.val ∧
        min (t_arm + max 1000 c2.rtt.rto.val) seq.FAR.val ≤ c2.timers.retransmit.val := by
    intro _ hold
    rw [(hrec.2.1.iss_guard (Or.inr (Or.inr (Or.inl hfw1))) hui).1] at hold
    cases hold
  -- a Karn marker the run clears with Timestamps off is covered by this ACK
  -- (`arrive_ack_with_karn_kept_syn`; RFC 6298 section 3)
  have hwkarn : c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.karn.seq.val ≤ ack.val := by
    intro off cleared wasActive
    have offBefore : c.agreed.stamps = .Off := by rw [← ackKept.agreed_kept, ← t_agr]; exact off
    have kept := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept_syn _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len ack pos env.send_buf env.flight.planning env.sacked
      env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl c2 (Or.inr (Or.inl hfw1)) hui hadv hhi hlift
      hpos hgo
    by_contra covered
    have active := kept offBefore wasActive (Nat.lt_of_not_le covered)
    rw [← t_karn, cleared] at active
    cases active
  let cv : CongestionVars :=
    ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
  -- `AdvReactionOk`: the first congestion record, within the initial window of its SMSS and at
  -- one SMSS after a lost SYN or SYN,ACK (RFC 5681 section 3.1), no `cwndReduced`
  -- (`synRecv_adv_reaction_none`)
  have hreact : ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce0 && ecnOn c) q (sampOf c sg.stamps ack tv))
        m (rttOf c sg.stamps ack tv) optUrg (some cv) false (inc.own.any Ev.isRebuilt) := by
    intro q optUrg
    obtain ⟨-, hrtt⟩ := TcpLayerTopDataGeneralGoRttInputs.open_rtt_inputs (config := config)
      (key := key) hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
    have hsynx : (openRx c c.now.val bts arv .process (ce0 && ecnOn c) q
        (sampOf c sg.stamps ack tv)).seg.header.flags.syn = false := hsyn
    have hsyn' : (openRx c c.now.val bts arv .process (ce0 && ecnOn c) q
        (sampOf c sg.stamps ack tv)).seg.isSyn = false := by
      simpa [Segment.isSyn] using hsynx
    have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
      have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
        intro ev hev te hte
        have h1 := hrel.clock_inv.host_time_le ev hev te hte
        have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
          rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
        rw [hnow]; omega
      exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
        hmem
    have tsAfter : tsOkNow inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv
        .process (ce0 && ecnOn c) q (sampOf c sg.stamps ack tv))]) =
        tsOkNow inc.agreed inc.proto := by
      unfold tsOkNow handshakeSeen
      rw [TcpLayerTopCloseArriveTwRfc.peerSyn_snoc_tw (Or.inl hsyn'),
        TcpLayerTopCloseArriveTwRfc.peerSyns_snoc_tw (Or.inl hsyn')
          (TcpLayerTopCloseArriveClosingGo.crossingSynAck_false_of_no_syn _ _ hsynx),
        TcpLayerTopDataRfcRx.ourSyns_snoc_received]
    have hports := TcpLayerTopDataGeneralGo.connectionPortsOk_snoc_rx
      (x := openRx c c.now.val bts arv .process (ce0 && ecnOn c) q (sampOf c sg.stamps ack tv))
      hR hmatch0.in_names hmem ⟨hdst, hsrc⟩
    unfold ConnectionPortsOk at hports
    dsimp only at hports
    have honce := TcpLayerTopDataGeneralGoRttInputs.honce_open
      (x := openRx c c.now.val bts arv .process (ce0 && ecnOn c) q (sampOf c sg.stamps ack tv))
      (m := m) hmatch0 hrec.1 hft htr env.ts_now tsAfter env.snd_una env.snd_nxt env.una_le_max
      (by have := env.flight_le; omega) hadv hhi (hafter q).1 htime hseg rfl
      (TcpLayerTopDataGeneralGoRttInputs.ts_offset_of_pair hRows hslot hft (hmatch0.pair_eq hft)
        hnet hdst hsrc)
      (fun y hy => hports y (by rw [List.filterMap_append]; exact List.mem_append_left _ hy) _
        (by
          rw [List.filterMap_append]
          exact List.mem_append_right _
            (List.mem_filterMap.mpr ⟨.received _, List.mem_singleton_self _, rfl⟩)))
      htv
    have hcap0 : c.congestion.mss.val ≤
        smssCap (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed (entries inc.log) :=
      TcpLayerTopRowPath.RowPathCong.smss_le_smssCap_of_cap hmatch0 hrec.2.2.1 hrb.routes_empty hft
        hntw hnss (by show (peerSyn inc.proto).isSome = true; rw [env.peer_syn])
        (by rw [hcong0.mss_eq]; exact (hmatch0.agreed_sync hft hnss).1)
        config.receive_bytes key net hnet
    exact TcpLayerTopHandshakeSynRecvGoReact.synRecv_adv_reaction_none config.receive_bytes
      key net (m := m) (optRtt := rttOf c sg.stamps ack tv) (optUrg := optUrg) (cv := cv)
      htr hmatch0 hnest (hafter q).2 (.of_no_syn hsynx) hrr
      (by show c'.congestion.mss.val ≤ _; rw [tailCong, n_mss]; exact hcap0)
      (by
        show c'.congestion.cwnd.val ≤ initialWindow c'.congestion.mss.val
        rw [tailCong, n_mss]; exact le_trans n_cwnd hcong0.iw_cap)
      (fun hl => by
        show c'.congestion.cwnd.val ≤ c'.congestion.mss.val
        rw [tailCong, n_mss]; exact le_trans n_cwnd (hlost0 hl))
      (fun r hr => hrtt bts (ce0 && ecnOn c) q r hr) honce
  obtain ⟨c5, c6, hout, _⟩ := est_adv_procOut_gen (s' := s')
    (hloss := fun _ _ h => nomatch h)
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts hrep hdisc
    hce0 hceB0 hnet hloc hdst hsrc hret_imp hingress hrst hsyn hack (hfin.untaken) hk hrfin
    geom (fun _ => het0.2.2.2.2.1) hverd hgo hrun0 hlift hadv htv hs_le hc_le
    (some cv) false [] hreact (fun _ h0 => nomatch h0) (fun _ h0 => nomatch h0)
    (fun _ _ => TcpLayerTopDataGeneralGoReact.reactionStep_nil config.receive_bytes key net
      inc.agreed inc.start.isReopened _)
    (fun q optUrg huna' _ hrto => by
      have heq : burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg (some cv) false ++ [] =
          TcpLayerTopDataGeneralGoAdvCong.headEs c.now.val (rttOf c sg.stamps ack tv) optUrg ++
            [Entry.congestion c.now.val cv] ++ TcpLayerTopDataProcBurst.optCwnd false c.now.val := by
        simp [burstEs, TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry]
      rw [heq] at hrto ⊢
      refine ⟨?_, ?_, ?_⟩
      · -- `cong_sync`: the first congestion record (`synRecv_go_cong_sync`)
        have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by
          rw [hss0.1]; rfl
        have hnew : acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce0 && ecnOn c) q (sampOf c sg.stamps ack tv)) = true := by
          rw [TcpLayerTopCloseArrivePeerFinInputs.peerFin_go_acks_new (mem := mem) (laws := laws)
            env hiss_some hseg hack hgo hlift]
          exact decide_eq_true hadv
        have hlastw : c'.last_rx_ack_window.val = (openRx c c.now.val bts arv .process (ce0 && ecnOn c) q (sampOf c sg.stamps ack tv)).seg.header.window.toNat := by
          rw [t_last, ackKept.last_rx_ack_window]
          change sg.window.val = arv.segment.header.window.toNat
          rw [hseg.window, UInt16.toNat_ofNat']
          have hb : sg.window.val < 65536 := sg.window.hBounds
          exact (Nat.mod_eq_of_lt hb).symm
        exact TcpLayerTopHandshakeSynRecvGoCong.synRecv_go_cong_sync hmatch0.butKarn hrec.1.rto_sync hft hnss
          hcong0.mss_eq hcong0.prev_loss_zero noLoss noCong hui
          (by have := env.flight_le; omega) rfl hack hnew (by rw [k_una]; exact huna')
          (by rw [k_una]; exact hadv) (by rw [k_una, k_max]; exact hhi) k_max
          (congrArg conn.Agreed.send_mss (t_agr.trans ackKept.agreed_kept))
          (congrArg conn.Agreed.stamps (t_agr.trans ackKept.agreed_kept))
          (t_view.2.2.2.2.2.2.1.trans ackKept.ends_kept) (by rw [tailCong]; exact n_mss)
          (by rw [tailCong]; exact n_dup) (by rw [tailCong]; exact n_nf)
          (by rw [t_cold, n_prev, hcong0.prev_loss_zero])
          (fun _ => by rw [tailCong]; exact n_rec) (t_has.trans ackKept.has_rx_ack_window) hlastw
      · -- `ecn_sync` (`peerFin_adv_ecn_sync`): the old log holds no congestion record
        obtain ⟨-, tecn, -, -, -⟩ := TcpLayerTopDataGeneralGoSameAckFields.go_slice_ecn_tail
          (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge'
          hseg hrst hsyn hack hgo hrun0 hk.takesText hk.kept hrfin geom (hfin.untaken) hverd hbytes
        have hfinmax : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' → at'.val < c.send.max.val :=
          fun at' hs => by have := (hfin_flight at' hs).2; omega
        have hrto1 := hrto
        dsimp only [Fld.holds] at hrto1
        have hrto' := (hrto1 hft').1
        rw [TcpLayerTopDataGeneralGoLog.procInc_entries] at hrto'
        have h := TcpLayerTopCloseArrivePeerFinResidual.peerFin_adv_ecn_sync
          (l' := l ++ procEv (slotRecordId at_ c) inc.pair (openRx c c.now.val bts arv .process (ce0 && ecnOn c) q (sampOf c sg.stamps ack tv)) m ::
            advRest (slotRecordId at_ c) c.now.val (rttOf c sg.stamps ack tv) optUrg (some cv) false [])
          (nm' := slotRecordId at_ c') (x := (openRx c c.now.val bts arv .process (ce0 && ecnOn c) q (sampOf c sg.stamps ack tv))) (m := m) (ce := ce0)
          (t := c.now.val) (optRtt := rttOf c sg.stamps ack tv) (optUrg := optUrg) (cv := cv)
          env hmatch0 (Or.inr (Or.inl hfw1)) hseg hsyn hgo (fun h0 => by rw [← t_st]; exact h0)
          t_agr t_send t_rtt tecn (fun _ => t_rt) (Or.inr hnoCong) rfl rfl rfl hlift hadv huna'
          hrb.ecn_off_quiet hrb.ecn_may_mark
          (by rw [decide_eq_false hnc]; exact hrto') (fun h0 => n_nf h0.1) ht'.ne_synSent
          hrec.2.1.fin_past_iss hfinmax (by show c'.congestion.cwnd.val = _; rw [tailCong])
        rw [decide_eq_false hnc] at h
        exact h
      · -- `cubic_sync`: no CUBIC epoch (the old log is not established, and the ACK check
        -- starts none)
        dsimp only [Fld.holds, rowCubicSync]
        intro _ _ hon
        rw [hcc] at hon
        have h0 := (hmatch0.cubic_sync hft hntw (n_ep hon)).1
        rw [hnest] at h0
        cases h0)
    (fun _ _ => TcpLayerTopStreamClosedRxCut.sc_burst_noCong noCong
      (TcpLayerTopStreamClosedRx.twLive_false_of_row hmatch0 hft hntw) hnest)
    (fun _ => ⟨hwhold, hwkarn, fun q optUrg => by
      -- the reaction entries after the run's sample
      have hsplitB : burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg (some cv) false ++ [] =
          TcpLayerTopDataProcBurst.optEntry (rttOf c sg.stamps ack tv) (Entry.rtt c.now.val) ++
            (TcpLayerTopDataProcBurst.optEntry optUrg
              (fun n => Entry.report c.now.val (.urgent n)) ++ [Entry.congestion c.now.val cv]) := by
        simp [burstEs, TcpLayerTopDataProcBurst.optEntry]
      have hesB : ∀ e ∈ burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg (some cv) false ++ [],
          TcpLayerTopDataGeneralGoAckObs.ReactEntry e :=
        TcpLayerTopDataGeneralGoAdvReact.burstEs_reactEntry c.now.val (rttOf c sg.stamps ack tv)
          optUrg (some cv) false (fun _ h0 => nomatch h0)
      have hes2 : ∀ e ∈ TcpLayerTopDataProcBurst.optEntry optUrg
          (fun n => Entry.report c.now.val (.urgent n)) ++ [Entry.congestion c.now.val cv],
          TcpLayerTopDataGeneralGoAckObs.ReactEntry e := fun e he =>
        hesB e (by rw [hsplitB]; exact List.mem_append_right _ he)
      have hes2_rtt : ∀ e : Entry Msg, e ∈ TcpLayerTopDataProcBurst.optEntry optUrg
          (fun n => Entry.report c.now.val (.urgent n)) ++ [Entry.congestion c.now.val cv] →
          e.isRtt = false := by
        intro e he
        rcases List.mem_append.mp he with h0 | h0
        · cases hu : optUrg with
          | none => simp [hu, TcpLayerTopDataProcBurst.optEntry] at h0
          | some n =>
            simp only [hu, TcpLayerTopDataProcBurst.optEntry, List.mem_singleton] at h0
            rw [h0]; rfl
        · rw [List.mem_singleton] at h0; rw [h0]; rfl
      -- `rto_sync` and the estimator containment (`establishing_ack_rto_sync`, RFC 6298
      -- section 5.7): `begin_data`, then the ACK's sample, kept by the receive tail
      obtain ⟨_step2, c2', hrun2, syn⟩ :=
        TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_syn_observation_spec _ _ _ _
          (bufLaw laws) (runsLaw laws) c sg sack sack_len ack hlift
          (TcpEffect.AckInside.of_window_unacked hui hlo hhi) env.state env.cold
          env.send_buf env.flight.planning env.sacked env.iss_lo
          (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
          env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
          (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
          env.cong env.rtt_valid env.rtt_bounded hfl
      rw [hgo] at hrun2
      obtain ⟨-, hc2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun2)
      obtain ⟨xr, valid, cfg, began, obs, xnow, xkarn, xagr, xoff⟩ := syn hui hadv
      rw [← hc2, show c2.incarnation.rtt = c'.rtt from t_rtt.symm] at obs
      have htvx : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst xr = ok tv := by
        rw [TcpLayerTopHandshakeSynRecvGoRtt.tx_tsval_congr _ _ _ _ xnow xoff]; exact htv
      have hnative : rttOf c sg.stamps ack tv =
          (TcpLayerTopCloseArriveAckSpec.ackRttSample xr sg.stamps ack tv).map
            fun s0 => s0.acknowledged_at.val - s0.sent_at.val := by
        rw [TcpLayerTopHandshakeSynRecvGoRtt.ackRttSample_congr sg.stamps ack tv xnow xkarn xagr]
        exact TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of hadv htv tv htv
      have hrtoE := TcpLayerTopHandshakeSynRecvGoRtt.establishing_ack_rto_sync
        (l' := l ++ procEv (slotRecordId at_ c) inc.pair (openRx c c.now.val bts arv .process (ce0 && ecnOn c) q (sampOf c sg.stamps ack tv)) m ::
          advRest (slotRecordId at_ c) c.now.val (rttOf c sg.stamps ack tv) optUrg (some cv) false [])
        (nm' := slotRecordId at_ c') (x := (openRx c c.now.val bts arv .process (ce0 && ecnOn c) q (sampOf c sg.stamps ack tv))) (m := m) (t := c.now.val)
        hmatch0.butKarn hft hnest (hafter q).2 hes2 hes2_rtt began cfg obs htvx hnative
        (hNB.rtt_min_floor at_ c hslot).2 hrb.w_rtt_contained
      rw [← hsplitB] at hrtoE
      -- the RTO range of the processed row (`begin_data_rto_range`, then the sample)
      have hrange : 1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 := by
        obtain ⟨lo, hi⟩ := TcpLayerTopCloseArriveUnaSpec.begin_data_rto_range began o_rlo o_rhi
        exact TcpLayerTopDataGeneralGoHost.rto_range_of_ack_observation (sg := sg) (row := c') obs
          (cfg.trans (hNB.rtt_min_floor at_ c hslot).2) lo hi
      -- `retrans_timer_ge_lastSend` (RFC 6298 section 5.3): the run restarts the timer at now
      -- plus the RTO, turns it off, or leaves nothing outstanding (`AckAdvancingTimers`); SND.UNA's
      -- last send is an old send, at most now, its RTO at most the row's (`lastSend_rto_le`)
      have hretT : Fld.retrans_timer_ge_lastSend.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair (openRx c c.now.val bts arv .process (ce0 && ecnOn c) q (sampOf c sg.stamps ack tv)) m ::
            advRest (slotRecordId at_ c) c.now.val (rttOf c sg.stamps ack tv) optUrg (some cv) false [])
          (slotRecordId at_ c') c'
          (procInc inc (Entry.received (openRx c c.now.val bts arv .process (ce0 && ecnOn c) q (sampOf c sg.stamps ack tv)) m ::
            (burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg (some cv) false ++ []))) := by
        obtain ⟨⟨-, -, -, a_rt, -, -⟩, -, -, -⟩ :=
          (TcpLayerTopDataGeneralGoTakesText.advKept_ack_adv (bufLaw laws) (runsLaw laws) env hgo
            ⟨hk.1, hk.kept⟩ hlift ⟨hlo, hhi⟩ (fun he => by rw [hfw1] at he; cases he)).2.2.1 hadv
        have hrto1 := hrtoE.1
        dsimp only [Fld.holds] at hrto1
        have hrr0 := (hrto1 hft').1
        rw [hsplitB]
        have hlog := TcpLayerTopDataGeneralGoLog.procInc_entries inc
          (Entry.received (openRx c c.now.val bts arv .process (ce0 && ecnOn c) q (sampOf c sg.stamps ack tv)) m ::
            (TcpLayerTopDataProcBurst.optEntry (rttOf c sg.stamps ack tv) (Entry.rtt c.now.val) ++
              (TcpLayerTopDataProcBurst.optEntry optUrg
                (fun n => Entry.report c.now.val (.urgent n)) ++ [Entry.congestion c.now.val cv])))
        rw [hsplitB] at hrr0
        have hshape' := TcpLayerTopCloseArriveClosingGoTiming.shapeOk_receive_react _ (openRx c c.now.val bts arv .process (ce0 && ecnOn c) q (sampOf c sg.stamps ack tv)) m
          c.now.val (rttOf c sg.stamps ack tv) _ htr.1 hes2
        have hnosent : ∀ e : Entry Msg, e ∈ Entry.received (openRx c c.now.val bts arv .process (ce0 && ecnOn c) q (sampOf c sg.stamps ack tv)) m ::
            (TcpLayerTopDataProcBurst.optEntry (rttOf c sg.stamps ack tv) (Entry.rtt c.now.val) ++
              (TcpLayerTopDataProcBurst.optEntry optUrg
                (fun n => Entry.report c.now.val (.urgent n)) ++ [Entry.congestion c.now.val cv])) →
            ∀ x' n', e ≠ .sent x' n' := by
          intro e he x' n' heq
          subst heq
          rcases List.mem_cons.mp he with h0 | h0
          · cases h0
          · rcases List.mem_append.mp h0 with h0 | h0
            · cases hr : rttOf c sg.stamps ack tv <;>
                simp [hr, TcpLayerTopDataProcBurst.optEntry] at h0
            · rcases hes2 _ h0 with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ <;>
                cases h'
        dsimp only [Fld.holds]
        intro _ running houts t0 r0 last
        rw [hlog] at hrr0
        have hr0 := TcpLayerTopCloseArriveClosingGoTiming.lastSend_rto_le _ _ hshape' _ t0 r0
          (by rw [← hlog]; exact last)
        have hrr : r0 ≤ (c'.rtt.rto.val : Rat) := hr0.trans hrr0
        obtain ⟨_r1, h1⟩ := TcpLayerTopCloseArriveClosingGoTiming.lastSend_time_keep _ _ _ _ t0 _
          hnosent r0 (by rw [← hlog]; exact last)
        obtain ⟨e, he, het⟩ := TcpLayerTopDataGeneralGoAdvRtt.lastSend_time _ _ _ _ h1
        have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
          have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
            intro ev hev te hte
            have h1 := hrel.clock_inv.host_time_le ev hev te hte
            have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
              rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
            rw [hnow]; omega
          exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
            hmem
        have sentBy : t0 ≤ c.now.val := het ▸ htime e he
        rcases a_rt with afar | deadline | ⟨full, -, -, -⟩
        · exact absurd (t_rt.trans afar) running
        · rw [core.num.U64.saturating_add_val_eq, TcpEffect.rtoMs_val]
            at deadline
          have hfar : seq.FAR.val = 18446744073709551615 := by
            simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
          have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
            simp [U64.max, U64.numBits]
          rw [hmax, hfar] at deadline
          have notFar : c2.timers.retransmit.val ≠ 18446744073709551615 := by
            intro hv
            apply running
            rw [t_rt]
            apply UScalar.eq_of_val_eq
            rw [hv, hfar]
          have hrtt : c'.rtt.rto.val = c2.rtt.rto.val := by rw [t_rtt]
          have below : c2.timers.retransmit.val < 18446744073709551616 := by
            have := UScalar.hmax c2.timers.retransmit
            rw [UScalarTy.U64_numBits_eq] at this
            exact this
          have restart : t0 + c'.rtt.rto.val ≤ c2.timers.retransmit.val := by
            have _rtt_1 : c'.rtt.rto.val = c'.incarnation.rtt.rto.val := rfl
            have _rtt_2 : c2.rtt.rto.val = c2.incarnation.rtt.rto.val := rfl
            have hrt_def : c2.incarnation.timers.retransmit.val = c2.timers.retransmit.val := rfl
            omega
          have cast : ((t0 + c'.rtt.rto.val : Nat) : Rat) ≤ (c2.timers.retransmit.val : Rat) :=
            Nat.cast_le.mpr restart
          push_cast at cast
          rw [t_rt]
          linarith
        · rw [k_una, k_max, full] at houts
          exact absurd houts (Nat.lt_irrefl _)
      refine ⟨⟨(hafter q).2, hrange, hsndX _ _ _ _ rfl rfl hesB, hrtoE.1, hretT,
        ?_, hrtoE.2⟩, (hafter q).1, haliveX _ _ _ rfl rfl rfl hesB⟩
      -- `last_send_rto`: the last send's RTO is at most the RTO now (`close_go_last_send_rto`)
      rw [hsplitB]
      exact TcpLayerTopCloseArriveClosingGoTiming.close_go_last_send_rto (bufLaw laws) (runsLaw laws)
        htr.1 hes2⟩)
  exact ⟨ce0 && ecnOn c, _, _, _, _, _, hout⟩

#print axioms otherGoFw1IssAdvStep_holds

end TcpLayerTopDataArriveOtherGoFw1IssAdv
