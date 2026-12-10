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
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Class.S.OutOfPartsIss
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match.CloseGoRecvFields
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Pin
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.State
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Iss
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Iss.Adv
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Sync.KeptJoinStateSyncFwOpen
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.DataQuietGoPlusStepOfArms
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransWalk
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.KeptJoinFw
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.OpenRttInputs
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.Go.Urgent
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.Fw1IssMaxLe
import TcpLayer.Lemmas.Handshake.SynRecv.Go.React
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.SndShift
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

/-! # The FIN-WAIT-1 at SND.UNA = ISS kept-join arm of `other_go` (`TcpLayerTopDataArriveOtherGoKeptFinWaitIssStep`)

`otherGoKeptJoinFw1IssAdvPart`: the `ProcOut` of an ACK of our SYN (and FIN) whose text reaches a
retained FIN on the row a CLOSE in SYN-RECEIVED left (RFC 9293 section 3.10.4), from the first
congestion record (`synRecv_adv_reaction_none`) and `fw1_iss_kept_adv_procRowOk`.
`otherGoKeptJoinFw1Iss` proves `TcpLayerTopDataArriveQuietResidual.OtherGoKeptJoinFw1IssStep`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut segRel_of_take)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopRowsInvPlus (RowRecords)
open TcpLayerTopDataArriveQuietResidual (OtherGoKeptStepOf other_go_procOut_of_procRowOk
  KeptJoinFw1QuietSlice OtherGoKeptJoinFw1QuietStep)
open TcpLayerTopDataGeneralGoSameAckCong (quietReaction)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc_entries)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs (FinTailKeep peerFin_bare_snd_sync peerFin_go_acks_new
  rxUrgentOffset_none_of_no_urg)
open TcpLayerTopCloseArrivePeerFinResidual
open TcpLayerTopCloseArriveFinStep (StateSyncAt)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopDataGeneralGoTakesText (TakesText TextAckKept finAckedBy ackedState
  takesText_recv_fin textAckKept_of_not_advancing close_fin_flight)
open TcpLayerTopDataGeneralGoKeptJoinFw (KeptFinWaitMove OurFinAcked)
open TcpLayerTopDataArriveOtherGoKeptFinWait (KeptJoinTextFw kept_join_step_fw)
open TcpLayerTopDataArriveOtherGoKeptFinWaitSync (ack_go_fin_una kept_join_recv_fw_open
  kept_join_state_sync_fw_open)
open TcpLayerTopDataArriveOtherGoKeptFinWaitTimers (kept_join_timers_fw kept_join_ring_fw)
open TcpLayerTopDataArriveOtherGoKeptFinWaitTs (kept_join_ts_sync_fw)
open TcpLayerTopDataArriveOtherGoKeptQuiet (kept_quiet_adv_reaction_ok)

open TcpLayerTopDataArriveOtherGoKeptFinWaitQuiet (fw1_quiet_closing)
open TcpLayerTopDataArriveOtherGoKeptFinWaitAdv
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered)
open TcpLayerTopDataArriveOtherGoKeptFinWaitIss

open TcpLayerTopDataArriveOtherGoKeptFinWaitIssAdv

set_option autoImplicit false

namespace TcpLayerTopDataArriveOtherGoKeptFinWaitIssStep

variable {cookieKey : Option TcpCookieKey}

/-- **FIN-WAIT-1 at SND.UNA = ISS, an ACK of our SYN (and FIN), text reaching a retained FIN**: the
`ProcOut` of the receive, the row in CLOSING or TIME-WAIT. -/
theorem otherGoKeptJoinFw1IssAdvPart_kept [noCookie : NoCookieKey cookieKey] : OtherGoKeptStepOf cookieKey
    (fun _ _ _ _ _ _ laws c _ _ arv sg ack =>
      (c.state = .FinWait1 ∧ c.send.una = c.send.iss ∧ KeptJoinTextFw laws c arv sg) ∧
        c.send.una.val < ack.val)
    (fun _ _ => TcpLayerTopDataArriveQuietResidual.KeptFinStepOk) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m
    sg bytes netR decoded sack sack_len ce ack hsl
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfinOk hingress hact hgo hrun
    hlift hsackArg hclk _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨hslice, hadv⟩ := hsl
  have hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment := hfinOk
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hfw1 : c.state = .FinWait1 := hslice.1
  have hui : c.send.una = c.send.iss := hslice.2.1
  have huiv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hui
  have htext : KeptJoinTextFw laws c arv sg := hslice.2.2
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw1]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hiss_max : c.send.iss.val < c.send.max.val :=
    TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot (Or.inr (Or.inl hfw1))
      (by rw [hcs_nm]; simp) hmatch0
  have ht : TakesText c.state := Or.inr (Or.inl hfw1)
  have hrfin : c.recv.fin = false :=
    takesText_recv_fin hRows hslot hmatch0 hrec.2.1.recv_fin_state ht
  have hkf1 : TextAckKept c sg := by
    refine fun _ a ha => ⟨fun _ hna => ?_, fun h2 => ?_⟩
    · rw [hlift] at ha
      obtain rfl := TcpLayerArrive.ok_inj ha
      exact absurd hadv hna
    · rw [hfw1] at h2; cases h2
  have hflight := close_fin_flight hR hRows hslot hcs_nm hmatch0 (Or.inr (Or.inr hfw1))
  have hack_le : ack.val ≤ c.send.max.val := by
    obtain ⟨ack', hlift', _, hle'⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
    rw [hlift] at hlift'
    obtain rfl := TcpLayerArrive.ok_inj hlift'
    exact hle'
  obtain ⟨htk, hmove, -, -, -, -, -, -, hrepU, -⟩ :=
    kept_join_step_fw hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hkf1 hrfin htext
  have hst_or : c'.state = .Closing ∨ c'.state = .TimeWait := by
    rcases hmove with ⟨-, -, e, -⟩ | ⟨-, e, -⟩
    · exact Or.inl e
    · exact Or.inr e
  have hft' : HasFourTuple c'.state := by rcases hst_or with h0 | h0 <;> rw [h0] <;> trivial
  have hnss' : c'.state ≠ .SynSent := by
    rcases hst_or with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
      (by rw [hcs_nm]; simp)
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
  let u := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg
  let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf c sg.stamps ack tv)
  have hpins := (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val))
  -- SND.UNA = ISS: the facts the ACK of our SYN reads (`Fw1IssAdv`)
  have hnss : c.state ≠ .SynSent := by rw [hfw1]; intro h0; cases h0
  have hntw0 : c.state ≠ .TimeWait := by rw [hfw1]; intro h0; cases h0
  have hnest : established inc.agreed inc.proto = false := by
    unfold established; rw [hss0.2.2.2.1, hui]; simp
  have hlast0 : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [hcs_nm]; simp
  have hmem0 : inc ∈ cs (slotRecordId at_ c) := List.mem_of_getLast? hlast0
  obtain ⟨net', hnet', -, htr⟩ := (hR.1 _ hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem0
  replace htr := htr.cookie_eq (TcpLayerCookie.own_rebuilt_false hR hmatch0.in_names hmem0)
  rw [hnet] at hnet'
  obtain rfl := Option.some.inj hnet'
  obtain ⟨hcong0I, hlost0I⟩ := hrec.2.1.fw1_syn_cong (Or.inl hfw1) hui
  have hmax2I := TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_max_le hRows hslot hmatch0 hfw1 hui
  have hflI : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hlt62 : c.recv.next.val < 2 ^ 62 := by
    rw [← show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide]
    exact env.next_lim
  obtain ⟨pos, hpos, -⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hlt62)
  obtain ⟨ackL0, hliftL0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have hackE0 : ackL0 = ack := by rw [hlift] at hliftL0; exact (TcpLayerArrive.ok_inj hliftL0).symm
  rw [hackE0] at hlo0 hhi0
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
      have := (hflight at' hf).2
      exact Or.inr ⟨at', rfl, by omega⟩
    | None =>
      left
      simp only [hf] at hmb
      omega
    | Queued =>
      left
      simp only [hf] at hmb
      omega
  obtain ⟨n_mss, -, n_nf, -, n_cwnd, -⟩ :=
    TcpLayerTopCloseArriveClosingGoClassS.closing_iss_ack_cong (bufLaw laws) (runsLaw laws) hgo
      (Or.inl hfw1) hui env.sacked env.send_buf env.flight.planning.bounds env.cong env.iss_lo env.max_lim env.send_shift
      env.rtt_valid env.rtt_bounded hflI hcong0I.not_fast hcong0I.prev_loss_zero hmax2I hlift hpos
      hlo0 hhi0 hadv hcover
  have hnc : ¬ eceCut c sg := TcpLayerTopDataGeneralGoSameAckFields.not_eceCut_of_una_iss huiv
  have hnEn : ¬ advEntered c c2 ack := fun h0 => n_nf h0.1
  obtain ⟨hpinC, hpinR, hpinX⟩ := hpins.2.1 hadv hnEn
  have hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val :=
    TcpLayerTopSndShift.snd_shift_sync hR hlast0 hmatch0 hft hnss env.phase hrec.2.1.shift_off
  obtain ⟨-, una2, -⟩ := ack_go_fin_una (laws := laws) env ht hgo hlift
  have k_una : c'.send.una = ack := by rw [htk.send, una2]; simp [hadv]
  obtain ⟨a0, st0, r0, hs0, hl0, hout, hi0, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflI
  rw [hgo] at hs0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hs0)
  rw [hlift] at hl0
  obtain rfl := TcpLayerArrive.ok_inj hl0
  have ackInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have k_iss : c'.send.iss = c.send.iss := by
    rw [htk.send]; exact (hi0 ackInside).iss_kept
  have k_max : c'.send.max = c.send.max := by
    rw [htk.send]; exact (hi0 ackInside).max_kept
  have hsnd1 := TcpLayerTopCloseArriveClosingGoMatch.go_snd_sync_syn (bufLaw laws) (runsLaw laws)
    (l' := l) (nm' := slotRecordId at_ c) (x := x) (m := m) (es := []) env hmatch0 hft hui
    hiss_max hshift hseg hsyn hack rfl rfl hgo htk.send (fun _ h0 => nomatch h0)
    (by rw [k_una]; exact hadv) hft' (by rw [k_iss, k_max]; exact hiss_max)
  rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc _ m [],
    show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil] at hsnd1
  have hunaA : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val := by
    have h2 := hsnd1.2.1; rw [k_una] at h2; exact h2
  have hestA : established inc.agreed (inc.proto ++ [.received x]) = true := by
    have hsa' : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
      have h1 := hsnd1.2.2.2.1
      rw [k_una, k_iss] at h1
      exact h1.trans (decide_eq_true (by omega))
    obtain ⟨hpeer, -⟩ := TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsyn
    unfold established; rw [hpeer, env.peer_syn, hsa']; rfl
  let cv : CongestionVars :=
    ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
  -- `AdvReactionOk`: the first congestion record, within the initial window of its SMSS and at one
  -- SMSS after a lost SYN or SYN,ACK (RFC 5681 section 3.1), no `cwndReduced`
  -- (`synRecv_adv_reaction_none`)
  have hreact0 : AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
      (entries inc.log) x m (rttOf c sg.stamps ack tv) u (some cv) false := by
    obtain ⟨-, hrtt⟩ := TcpLayerTopDataGeneralGoRttInputs.open_rtt_inputs (config := config)
      (key := key) hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
    have hsynx : x.seg.header.flags.syn = false := hsyn
    have hsyn' : x.seg.isSyn = false := by simpa [Segment.isSyn] using hsynx
    have tsAfter : tsOkNow inc.agreed (inc.proto ++ [.received x]) = tsOkNow inc.agreed inc.proto := by
      unfold tsOkNow handshakeSeen
      rw [TcpLayerTopCloseArriveTwRfc.peerSyn_snoc_tw (Or.inl hsyn'),
        TcpLayerTopCloseArriveTwRfc.peerSyns_snoc_tw (Or.inl hsyn')
          (TcpLayerTopCloseArriveClosingGo.crossingSynAck_false_of_no_syn _ _ hsynx),
        TcpLayerTopDataRfcRx.ourSyns_snoc_received]
    have hports := TcpLayerTopDataGeneralGo.connectionPortsOk_snoc_rx (x := x)
      hR hmatch0.in_names hmem0 ⟨hdst, hsrc⟩
    unfold ConnectionPortsOk at hports
    dsimp only at hports
    have honce := TcpLayerTopDataGeneralGoRttInputs.honce_open (x := x)
      (m := m) hmatch0 hrec.1 hft htr env.ts_now tsAfter env.snd_una env.snd_nxt env.una_le_max
      (by have := env.flight_le; omega) hadv hack_le hunaA htime hseg rfl
      (TcpLayerTopDataGeneralGoRttInputs.ts_offset_of_pair hRows hslot hft (hmatch0.pair_eq hft)
        hnet hdst hsrc)
      (fun y hy => hports y (by rw [List.filterMap_append]; exact List.mem_append_left _ hy) _
        (by
          rw [List.filterMap_append]
          exact List.mem_append_right _
            (List.mem_filterMap.mpr ⟨.received _, List.mem_singleton_self _, rfl⟩)))
      htv
    have hcap0 : c.congestion.mss.val ≤
        smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log) :=
      TcpLayerTopRowPath.RowPathCong.smss_le_smssCap_of_cap hmatch0 hrec.2.2.1 hrb.routes_empty hft
        hntw0 hnss (by show (peerSyn inc.proto).isSome = true; rw [env.peer_syn])
        (by rw [hcong0I.mss_eq]; exact (hmatch0.agreed_sync hft hnss).1)
        config.receive_bytes key net hnet
    exact TcpLayerTopHandshakeSynRecvGoReact.synRecv_adv_reaction_none config.receive_bytes
      key net (m := m) (optRtt := rttOf c sg.stamps ack tv) (optUrg := u) (cv := cv)
      htr hmatch0 hnest hestA hsynx hrr
      (by show c'.congestion.mss.val ≤ _; rw [htk.congestion, n_mss]; exact hcap0)
      (by
        show c'.congestion.cwnd.val ≤ initialWindow c'.congestion.mss.val
        rw [htk.congestion, n_mss]; exact le_trans n_cwnd hcong0I.iw_cap)
      (fun hl => by
        show c'.congestion.cwnd.val ≤ c'.congestion.mss.val
        rw [htk.congestion, n_mss]; exact le_trans n_cwnd (hlost0I hl))
      (fun r hr => hrtt bts (ce && ecnOn c) [] r hr) honce
  have hreact : AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
      (entries inc.log) x m (rttOf c sg.stamps ack tv) u (pinCong c c2 c' ack)
      (pinCwndRed c c2 ack sg) := by
    rw [hpinC, hpinR, decide_eq_false hnc]; exact hreact0
  have hstep : ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m ::
        burstEs c.now.val (rttOf c sg.stamps ack tv) u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg))
      (pinReaction c c2 c' ack sg c.now.val) := by
    rw [hpinX]
    exact TcpLayerTopDataGeneralGoReact.reactionStep_nil config.receive_bytes key net
      inc.agreed inc.start.isReopened _
  have hurg_ok : ∀ n, u = some n →
      phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length := by
    exact (TcpLayerTopDataGeneralGo.go_urgent_report_log (bufLaw laws) (runsLaw laws) (c6 := c')
      (x := x) hmatch0.butKarn hft (by rw [hfw1]; intro h0; cases h0) (by rw [env.phase]; intro h0; cases h0)
      hrfin hseg (phase_synchronized_of_established hestA) rfl (fun ht => (hrepU.1 ht).2)).1
  have hurg_new : phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, u = some n ∧ n = uOff - (receivedStream (entries inc.log)).length := by
    exact (TcpLayerTopDataGeneralGo.go_urgent_report_log (bufLaw laws) (runsLaw laws) (c6 := c')
      (x := x) hmatch0.butKarn hft (by rw [hfw1]; intro h0; cases h0) (by rw [env.phase]; intro h0; cases h0)
      hrfin hseg (phase_synchronized_of_established hestA) rfl (fun ht => (hrepU.1 ht).2)).2
  have hsome : ∀ n, u = some n → TcpLayerTopDataGeneralGo.UrgentSet c.reports c'.reports n := by
    intro n hn0
    have hn : TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n := hn0
    unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport at hn
    cases ht : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg
    · rw [ht] at hn; cases hn
    · simp only [ht, ↓reduceIte, Option.some.injEq] at hn
      obtain ⟨e1, -⟩ := hrepU.1 ht
      exact TcpLayerTopDataGeneralGo.UrgentSet.of_reports e1 hn
  have hnone' : u = none →
      c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c := by
    intro hn0
    have hn : TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = none := hn0
    have hrep' : c'.reports = c.reports := by
      unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport at hn
      cases ht : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg
      · exact hrepU.2 ht
      · simp only [ht, ↓reduceIte, reduceCtorEq] at hn
    unfold rowPendingReports; rw [hrep']; exact ⟨rfl, rfl⟩
  obtain ⟨hst', hok, hestR⟩ := fw1_iss_kept_adv_procRowOk (s' := s') hrel hR hRows hNB hDue hslot
    hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst hsrc
    hrr hrst hsyn hack hfin hact hgo hrun hlift htv hbts hfw1 hui htext hadv hclk hurg_ok hurg_new hreact
    hstep
  subst hbts
  exact ⟨ce && ecnOn c, [], sampOf c sg.stamps ack tv, _, _, u,
    other_go_procOut_of_procRowOk (hloss :=
      TcpLayerTopCloseArrivePeerFinResidual.pinReaction_loss_una c c2 c' ack sg c.now.val) [] u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg)
      (pinReaction c c2 c' ack sg c.now.val)
      hrel hR hRows hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg rfl hrep hdisc hce hce_back
      hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hingress hact hgo hrun hlift htv
      (fun hf hu hoff => TcpLayerTopRowReads.finWait1_una_iss_send_shift_off_of_reads hrec.2.1 hf hu hoff)
      (TcpLayerTopCloseArrivePeerFinInputs.receiveQueueOk_nil _ _ _ rfl)
      hurg_ok hurg_new hreact (fun e he => (hpins.1 e he).1) hstep
      hnone' hsome hok hft' hestR⟩

/-- `otherGoKeptJoinFw1IssAdvPart_kept` for the `other_go` FIN premise (`FinOk`). -/
theorem otherGoKeptJoinFw1IssAdvPart [noCookie : NoCookieKey cookieKey] : OtherGoKeptStepOf cookieKey
    (fun _ _ _ _ _ _ laws c _ _ arv sg ack =>
      (c.state = .FinWait1 ∧ c.send.una = c.send.iss ∧ KeptJoinTextFw laws c arv sg) ∧
        c.send.una.val < ack.val) :=
  TcpLayerTopDataArriveQuietResidual.OtherGoKeptStepOf.of_keptStep otherGoKeptJoinFw1IssAdvPart_kept

#print axioms otherGoKeptJoinFw1IssAdvPart

/-- **The FIN-WAIT-1 at SND.UNA = ISS kept-join arm of `other_go`** (`KeptJoinFw1IssSlice`): an ACK
of nothing new (`otherGoKeptJoinFw1IssNonAdv`, the row to CLOSING) or of our SYN, or SYN and FIN
(`otherGoKeptJoinFw1IssAdvPart`, the row to CLOSING or TIME-WAIT). -/
theorem otherGoKeptJoinFw1Iss_kept [noCookie : NoCookieKey cookieKey] : OtherGoKeptStepOf cookieKey
    @TcpLayerTopDataArriveQuietResidual.KeptJoinFw1IssSlice (fun _ _ => TcpLayerTopDataArriveQuietResidual.KeptFinStepOk) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m
    sg bytes netR decoded sack sack_len ce ack hslice
  by_cases hadv : c.send.una.val < ack.val
  · exact otherGoKeptJoinFw1IssAdvPart_kept ⟨hslice, hadv⟩
  · exact TcpLayerTopDataArriveOtherGoKeptFinWaitIss.otherGoKeptJoinFw1IssNonAdv_kept ⟨hslice, hadv⟩

/-- `otherGoKeptJoinFw1Iss_kept` for the `other_go` FIN premise (`FinOk`). -/
theorem otherGoKeptJoinFw1Iss [noCookie : NoCookieKey cookieKey] : (TcpLayerTopDataArriveQuietResidual.OtherGoKeptJoinFw1IssStep cookieKey) :=
  match cookieKey, noCookie with
  | _, ⟨rfl⟩ =>
    (TcpLayerTopDataArriveQuietResidual.OtherGoKeptStepOf.of_keptStep otherGoKeptJoinFw1Iss_kept)

#print axioms otherGoKeptJoinFw1Iss


end TcpLayerTopDataArriveOtherGoKeptFinWaitIssStep
