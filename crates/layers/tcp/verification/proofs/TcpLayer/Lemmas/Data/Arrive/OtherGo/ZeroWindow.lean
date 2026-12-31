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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.CongSync.PeerFinReactionStepPinned
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.OtherGo.EceCut.EstAdvCutReactionOk
import TcpLayer.Lemmas.Data.Arrive.OtherGo.EceCut.OtherGoEstAdvCutStepHolds
import TcpLayer.Lemmas.Data.Arrive.OtherGo.EceCut.OtherGoEstQuietCutStepHolds
import TcpLayer.Lemmas.Data.Arrive.OtherGo.SackEntry
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.DataQuietGoPlusStepOfArms
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EstAdvProcOutNoCut
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransSyncAny
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransWalk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TailAckKeepOfGeometry
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TakesTextIssLtUnaOfFast
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Congestion
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.React.ReactFrame
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.ReducedWindowCut
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # ESTABLISHED arrivals of the zero-window allowance (`TcpLayerTopDataArriveOtherGoZeroWindow`)

RFC 9293 section 3.10.7.4, first check: "If the RCV.WND is zero, no segments will be acceptable,
but special allowance should be made to accept valid ACKs, URGs, and RSTs." On an ESTABLISHED row
the receive verdict `.outsideWindow` is that allowance (`ActionOk` forces RCV.WND = 0 and SEG.SEQ
at RCV.NXT or RCV.NXT + 1, `outsideWindow_zeroWindow_of_actionOk`). The run ignores the CE mark
outside the window (RFC 3168 section 6.1.5; `TcpEffect.arrive_open_general_with_ce_unaccepted`), so it is the run with
`ce = false`, skips `note_timestamp`, takes no text and leaves an ACK owed
(`TcpLayerTopDataGeneralGo.go_slice_recv_tail`). A zero window holds no retained FIN. The
accepted producers take both verdicts (`AcceptOrZeroWindow`); `otherGoEstZeroWindowStep_holds`
proves `TcpLayerTopDataArriveQuietResidual.OtherGoEstZeroWindowStep` by ACK class.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut segRel_of_take)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep reactCall)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered)
open TcpLayerTopDataGeneralGoSameAckReact (quietEntry_react urgent_quiet_entries quietReaction_quiet)
open TcpLayerTopDataProcBurst (optEntry)
open TcpLayerTopRowsInvPlus (RowRecords LiveRecords)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (boardSeqs)
open TcpLayerTopDataArriveQuietInputs
open TcpLayerTopDataArriveQuietResidual

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveOtherGoZeroWindow

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}


/-- **The ESTABLISHED zero-window arm of `other_go`** (`EstZeroWindowSlice`): the zero-window
facts from `ActionOk`, the run with `ce = false`, then the accepted producers by ACK class with
the verdict `AcceptOrZeroWindow` and the CE mark not honored. -/
theorem otherGoEstZeroWindowStep_holds : (OtherGoEstZeroWindowStep cookieKey deviceMtu) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce ack hcase
    hrel hR hRows hNB hDue hslot hopen hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun
    hlift hsack hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨hest, hout, hnoEntry⟩ := hcase
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  have hfk : TcpLayerTopDataGeneralGoTakesText.FinKept c sg :=
    TcpLayerTopDataGeneralGoTakesText.FinKept.of_established hest
  have hrfin : c.recv.fin = false := hRows.est_recv_fin at_ c hslot hest
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  obtain ⟨hseg, hbytes, _, _⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  obtain ⟨hw0, hseqz⟩ := outsideWindow_zeroWindow_of_actionOk (config := config.places (slotRecordId at_ c)) (key := key)
    env c.now.val bts arv false [] none (hact false [] none) hout hrst hsyn hack
  have hverd : AcceptOrZeroWindow c arv.segment false := Or.inr ⟨hout, rfl, hw0, hseqz⟩
  have hrun' := TcpLayerTopDataArriveQuietResidual.run_ce_false env hseg hrst hsyn hack hverd (rxInWin_of_outside hout) hgo hrun
  have hceF : false = true → arv.ce = true := fun h0 => by cases h0
  have hceB : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → false = true :=
    fun _ hv => by rw [hout] at hv; cases hv
  -- A zero window holds no retained FIN.
  have hnoKept : ¬ TcpLayerArrive.KeptFin c := by
    have hw := hw0
    unfold rxRcvWnd at hw
    change ¬ (c.recv.next.val ≤ c.recv_cold.early_fin.val ∧ c.recv_cold.early_fin.val < c.recv.edge.val)
    omega
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  have hs_le : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hrel.clock_inv.clock_eq]
    exact TcpLayerTopDataKept.latest_le_clock l now
  have hc_le : c.now.val ≤ s'.clock.val := by rw [hnow, hclk]
  have hret_imp : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    rw [hrr]; intro h0; cases h0
  have geom : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg :=
    Or.inl hnoKept
  have history : TcpLayerArrive.KeptFin c → ValidTraceUntimed
      (ownConfig (fun _ => tcpNamedConfigOf config.receive_bytes deviceMtu key) (slotRecordId at_ c)) () _ 0
      inc.agreed inc.proto :=
    TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) hnoKept
  have hcutFast : eceCut c sg → c.congestion.recovery ≠ .Fast := fun hcut hf =>
    TcpLayerTopReducedWindowCut.not_eceCut_of_fast hrec.records.2.1 hft hf hcut
  obtain ⟨net0, -, -, het0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
    (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _))
  by_cases hadv : c.send.una.val < ack.val
  · have hno_ent : ¬ advEntered c c2 ack := fun e => hnoEntry ⟨hadv, e⟩
    obtain ⟨tailCong, tailSend, tailFour⟩ := tail_ack_keep_of_geometry hRows hslot hmatch0 env
      hseg hrst hsyn hack hgo hrun' (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin geom (hfin.untaken) hverd hbytes
    by_cases hcut : eceCut c sg
    · -- An advancing ACK with an ECN-Echo cut (outside fast recovery: `not_eceCut_of_fast`).
      have hnf := hcutFast hcut
      have hreact := TcpLayerTopDataArriveOtherGoEceCut.est_adv_cut_reaction_ok (bts := bts) (m := m)
        (tv := tv) hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hsyn hack hnet hdst
        hsrc hrr hgo hrun' (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin tailCong
        tailSend tailFour (TcpLayerTopDataGeneralGoTakesText.KeptFinOk.of_untaken hfin.untaken) hverd
        hbytes hlift hadv htv hnf
        hno_ent hcut
      rw [decide_eq_true hcut] at hreact
      subst hbts
      obtain ⟨c5, c6, hout', _⟩ := TcpLayerTopDataArriveOtherGoEceCut.est_adv_procOut_cut (s' := s')
        hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg rfl hrep hdisc
        hceF hceB hnet hloc hdst hsrc hret_imp hingress hrst hsyn hack (hfin.untaken)
        (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin
        geom (fun _ => het0.2.2.2.2.1) hverd hgo hrun' hlift hadv htv hno_ent hcut hnf hs_le hc_le
        hreact
      exact ⟨false && ecnOn c, _, _, _, _, _, hout'⟩
    -- An advancing ACK that enters no fast recovery, no ECN-Echo cut.
    have hncut := hcut
    have hreact : ∀ q (optUrg : Option Nat),
        AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
          (openRx c c.now.val (tcpOcts bytes.val) arv .process (false && ecnOn c) q
            (sampOf (runsLaw laws) c sg.stamps ack tv))
          m (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg
          (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
          false (inc.own.any Ev.isRebuilt) := by
      by_cases hfast : c.congestion.recovery = .Fast
      · exact fun q optUrg => TcpLayerTopDataArriveQuietResidual.adv_fast_reaction_ok_any hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hsyn hack hnet hdst hsrc hrr hgo tailCong tailSend (TcpLayerTopCloseArrivePeerFinInputs.peerFin_iss_lt_una_of_not_finWait1 hRows hslot env (by simp [IsOpenDataState, hest]) (by rw [hest]; intro h0; cases h0)) hlift hadv htv hfast hno_ent
      exact fun q optUrg => TcpLayerTopDataArriveQuietResidual.adv_open_reaction_ok_any optUrg hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hsyn hack hnet hdst hsrc hrr hgo tailCong tailSend (TcpLayerTopCloseArrivePeerFinInputs.peerFin_iss_lt_una_of_not_finWait1 hRows hslot env (by simp [IsOpenDataState, hest]) (by rw [hest]; intro h0; cases h0)) hlift hadv htv hfast hno_ent hncut
    subst hbts
    have hni : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg := TcpLayerTopDataGeneralGoTakesText.IssAdv.not_of_established hest
    have hni : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg := TcpLayerTopDataGeneralGoTakesText.IssAdv.not_of_established hest
    obtain ⟨c5, c6, hout', _⟩ := est_adv_procOut_no_cut (s' := s')
      hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg rfl hrep hdisc
      hceF hceB hnet hloc hdst hsrc hret_imp hingress hrst hsyn hack (hfin.untaken) (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin
      geom history hverd hgo hrun' hlift hadv htv hno_ent hncut hs_le hc_le hreact
    exact ⟨false && ecnOn c, _, _, _, _, _, hout'⟩
  -- SEG.ACK at most SND.UNA.
  have hle_ack : ack.val ≤ c.send.una.val := Nat.le_of_not_lt hadv
  have hnoadv := TcpLayerTopCloseArrivePeerFinResidual.peerFin_noadv_of_le env hseg hlift hle_ack
  obtain ⟨lifted, liftRun, _, exactAck⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
  rw [hlift] at liftRun
  have hackLifted : ack = lifted := TcpLayerArrive.ok_inj liftRun
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨cg, c3, frame, -, -, h6, h7, -, hround, -, -, oldRound, sameRound, _⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim
      env.cong env.cold (Nat.le_trans env.iss_lo env.iss_le_una)
      (Nat.le_of_lt env.max_lim) (Or.inl hest) hgo hlift hle_ack
  -- An ACK below SND.UNA takes no SACK entry: the recovery state is `handle_ece`'s, kept.
  have oldKept : ack.val < c.send.una.val → c2.congestion.recovery = c.congestion.recovery := by
    intro old
    have hne : ack ≠ c.send.una := fun e => by rw [e] at old; exact Nat.lt_irrefl _ old
    rcases h7 with ⟨h7a, -⟩ | ⟨_, e, -⟩
    · rw [h7a, (h6 (fun e => absurd e hne)).1]
      exact frame.recovery_kept
    · exact absurd e hne
  by_cases hquietCut : eceCut c sg ∧ (ack.val < c.send.una.val ∨
      (arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
        ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
          TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
          ((sg.flags &&& arrive.FIN) != 0#u8) = false) ∧
        c2.congestion.recovery = c.congestion.recovery))
  · -- A quiet ACK with an ECN-Echo cut (outside fast recovery: `not_eceCut_of_fast`).
    obtain ⟨hcut, whichAck0⟩ := hquietCut
    have whichAck : ack.val < c.send.una.val ∨
        (arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
          ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
            TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
            ((sg.flags &&& arrive.FIN) != 0#u8) = false)) :=
      whichAck0.imp id (fun h => ⟨h.1, h.2.1⟩)
    have hnf := hcutFast hcut
    have hrecKept : c2.congestion.recovery = c.congestion.recovery :=
      whichAck0.elim oldKept (fun h => h.2.2)
    have hsentKept := hround hnf hrecKept
    obtain ⟨-, guard⟩ := quiet_slice_noadv_guard env hseg hlift whichAck
    subst hbts
    obtain ⟨u, _, hout', _⟩ := TcpLayerTopDataArriveOtherGoEceCut.est_quiet_cut_procOut (hkiss := hkiss) (s' := s')
      hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
      hceF hceB hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack (hfin.untaken) (Or.inl hest)
      (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin geom
      (fun _ => het0.2.2.2.2.1) hverd hnoadv hgo hrun' guard hrecKept hsentKept hcut hs_le hc_le
      (fun u _ => same_ack_retrans_sync_any (hkiss := hkiss) hR hRows hslot hcs_nm hmatch0 env hseg hrst hsyn hack
        hgo hrun' (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
        hrfin geom (hfin.untaken) hverd hbytes hnoadv rfl rfl rfl
        (fun e he => quietEntry_react (urgent_quiet_entries _ u _
          (quietReaction_quiet c c' c.now.val (decide (eceCut c sg))) e he)))
    exact ⟨false && ecnOn c, _, none, _, _, u, hout'⟩
  by_cases hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val
  · have hackEq : ack = c.send.una := hackLifted.trans (exactAck.mp hak)
    by_cases hthird : sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false
    · -- The third duplicate ACK.
      subst hbts
      obtain ⟨u, _, hout', _⟩ := est_same_ack_third_procOut_from_row (hkiss := hkiss) (s' := s')
        hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
        hceF hceB hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack (TcpLayerTopDataGeneralGoReact.fin_false_of_bne hseg hthird.2.2.2)
        (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
        hrfin geom history hverd hak hgo hrun' ⟨hthird.1, hthird.2.1, hthird.2.2.1⟩ hs_le hc_le
      exact ⟨false && ecnOn c, _, none, _, _, u, hout'⟩
    by_cases hrecKept : c2.congestion.recovery = c.congestion.recovery
    · -- Not the third duplicate ACK, recovery kept, no ECN-Echo cut.
      have hncut : ¬ eceCut c sg := fun hcut => hquietCut ⟨hcut, Or.inr ⟨hak, hthird, hrecKept⟩⟩
      obtain ⟨-, guard⟩ := quiet_slice_noadv_guard env hseg hlift (Or.inr ⟨hak, hthird⟩)
      have hsent := sameRound hackEq hrecKept (hmatch0.repair_sack_sync hft)
      subst hbts
      obtain ⟨u, _, hout', _⟩ := est_same_ack_quiet_no_eceCut_procOut (s' := s')
        hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
        hceF hceB hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack (hfin.untaken)
        (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin geom
        history hverd hnoadv hgo hrun' (fun h _ => guard h) hrecKept hsent hncut hs_le hc_le
        (fun u _ =>
          same_ack_retrans_sync_any (hkiss := hkiss) hR hRows hslot hcs_nm hmatch0 env hseg hrst hsyn hack hgo
            hrun' (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
            hrfin geom (hfin.untaken) hverd hbytes hnoadv rfl rfl rfl
            (fun e he => quietEntry_react (urgent_quiet_entries _ u _
              (quietReaction_quiet c c' c.now.val (decide (eceCut c sg))) e he)))
      exact ⟨false && ecnOn c, _, none, _, _, u, hout'⟩
    -- Not the third duplicate ACK, the recovery state changed: SACK entry.
    subst hbts
    obtain ⟨u, _, hout', _⟩ := TcpLayerTopDataArriveOtherGoSackEntry.est_same_ack_sack_entry_procOut (hkiss := hkiss)
      (s' := s')
      hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
      hceF hceB hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack (hfin.untaken) (Or.inl hest)
      (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
      hrfin geom (fun _ => het0.2.2.2.2.1) hverd hak hgo hrun' hsack hthird hrecKept hs_le hc_le
    exact ⟨false && ecnOn c, _, none, _, _, u, hout'⟩
  -- An ACK below SND.UNA: recovery state kept, no ECN-Echo cut.
  have hold : ack.val < c.send.una.val := by
    rcases Nat.lt_or_eq_of_le hle_ack with h0 | h0
    · exact h0
    · exact absurd (exactAck.mpr (hackLifted.symm.trans (UScalar.eq_of_val_eq h0))) hak
  have hrecKept := oldKept hold
  have hncut : ¬ eceCut c sg := fun hcut => hquietCut ⟨hcut, Or.inl hold⟩
  obtain ⟨-, guard⟩ := quiet_slice_noadv_guard env hseg hlift (Or.inl hold)
  subst hbts
  obtain ⟨u, _, hout', _⟩ := est_same_ack_quiet_no_eceCut_procOut (s' := s')
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
    hceF hceB hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack (hfin.untaken)
    (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin geom
    history hverd hnoadv hgo hrun' (fun h _ => guard h) hrecKept (oldRound hold) hncut hs_le hc_le
    (fun u _ =>
      same_ack_retrans_sync_any (hkiss := hkiss) hR hRows hslot hcs_nm hmatch0 env hseg hrst hsyn hack hgo
        hrun' (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
        hrfin geom (hfin.untaken) hverd hbytes hnoadv rfl rfl rfl
        (fun e he => quietEntry_react (urgent_quiet_entries _ u _
          (quietReaction_quiet c c' c.now.val (decide (eceCut c sg))) e he)))
  exact ⟨false && ecnOn c, _, none, _, _, u, hout'⟩

#print axioms otherGoEstZeroWindowStep_holds

/-- **The arms of `other_go` at an ACK of nothing new on a row that takes text**
(`TakesTextQuietSlice`): ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 past our SYN, accepted with
`TailGeometry` or outside the window under the zero-window allowance (the run with `ce = false`,
`TcpLayerTopDataArriveQuietResidual.run_ce_false`; a zero window holds no retained FIN). The row keeps its state and the peer's FIN
is not taken (`textAckKept_of_not_advancing`, `takesText_recv_fin`); by ACK class: an ECN-Echo
cut (`est_quiet_cut_procOut`), the third duplicate ACK, a SACK entry, or a quiet
ACK keeping the recovery state (an ACK below SND.UNA always keeps it: `same_ack_congestion`). -/
theorem otherGoTakesTextQuietStep_holds : (OtherGoTakesTextQuietStep cookieKey deviceMtu) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce ack hcase
    hrel hR hRows hNB hDue hslot hopen hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun
    hlift hsack hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨ht, hiu, hna0, hverdCase⟩ := hcase
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun _ => hiu
  -- FIN-WAIT-2 has SND.UNA = SND.MAX (`finWait2_una_eq_max`), so its ACKs never advance.
  have hna : ¬ c.send.una.val < ack.val := by
    rcases hna0 with h0 | hfw2
    · exact h0
    · obtain ⟨hum, -, -⟩ := TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot
        hcs_nm hmatch0 hfw2
      obtain ⟨ack', hlift', _, hack_le⟩ := open_go_ack_lift env hgo
      rw [hlift] at hlift'
      obtain rfl := TcpLayerArrive.ok_inj hlift'
      rw [hum]; omega
  have hft : HasFourTuple c.state := ht.hasFourTuple
  have hrfin : c.recv.fin = false :=
    TcpLayerTopDataGeneralGoTakesText.takesText_recv_fin hRows hslot hmatch0
      hrec.records.2.1.recv_fin_state ht
  have hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg :=
    TcpLayerTopDataGeneralGoTakesText.textAckKept_of_not_advancing hR hRows hslot hcs_nm hmatch0
      (fun a ha => by
        rw [hlift] at ha
        obtain rfl := TcpLayerArrive.ok_inj ha
        exact hna)
  obtain ⟨hseg, hbytes, _, _⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  obtain ⟨net0, -, -, het0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
    (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _))
  -- The run, CE mark and verdict the accepted producers take.
  obtain ⟨ce0, hrun0, hce0, hceB0, hverd, geom⟩ := TcpLayerTopDataArriveQuietResidual.run_of_verdict_case
    env hseg hrst hsyn hack hce hce_back hact hgo hrun hverdCase
  have hs_le : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hrel.clock_inv.clock_eq]
    exact TcpLayerTopDataKept.latest_le_clock l now
  have hc_le : c.now.val ≤ s'.clock.val := by rw [hnow, hclk]
  have hret_imp : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    rw [hrr]; intro h0; cases h0
  have hle_ack : ack.val ≤ c.send.una.val := Nat.le_of_not_lt hna
  have hnoadv := TcpLayerTopCloseArrivePeerFinResidual.peerFin_noadv_of_le env hseg hlift hle_ack
  obtain ⟨lifted, liftRun, _, exactAck⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
  rw [hlift] at liftRun
  have hackLifted : ack = lifted := TcpLayerArrive.ok_inj liftRun
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hopen6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases ht with h0 | h0 | h0
    · exact Or.inl h0
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (Or.inl h0))
  obtain ⟨cg, c3, frame, -, -, h6, h7, -, hround, -, -, oldRound, sameRound, _⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim
      env.cong env.cold (Nat.le_trans env.iss_lo env.iss_le_una)
      (Nat.le_of_lt env.max_lim) hopen6 hgo hlift hle_ack
  -- An ACK below SND.UNA takes no SACK entry: the recovery state is `handle_ece`'s, kept.
  have oldKept : ack.val < c.send.una.val → c2.congestion.recovery = c.congestion.recovery := by
    intro old
    have hne : ack ≠ c.send.una := fun e => by rw [e] at old; exact Nat.lt_irrefl _ old
    rcases h7 with ⟨h7a, -⟩ | ⟨_, e, -⟩
    · rw [h7a, (h6 (fun e => absurd e hne)).1]
      exact frame.recovery_kept
    · exact absurd e hne
  by_cases hquietCut : eceCut c sg ∧ (ack.val < c.send.una.val ∨
      (arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
        ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
          TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
          ((sg.flags &&& arrive.FIN) != 0#u8) = false) ∧
        c2.congestion.recovery = c.congestion.recovery))
  · -- A quiet ACK with an ECN-Echo cut (outside fast recovery: `not_eceCut_of_fast`).
    obtain ⟨hcut, whichAck0⟩ := hquietCut
    have whichAck : ack.val < c.send.una.val ∨
        (arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
          ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
            TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
            ((sg.flags &&& arrive.FIN) != 0#u8) = false)) :=
      whichAck0.imp id (fun h0 => ⟨h0.1, h0.2.1⟩)
    have hnf : c.congestion.recovery ≠ .Fast := fun hf =>
      TcpLayerTopReducedWindowCut.not_eceCut_of_fast hrec.records.2.1 hft hf hcut
    have hrecKept : c2.congestion.recovery = c.congestion.recovery :=
      whichAck0.elim oldKept (fun h0 => h0.2.2)
    have hsentKept := hround hnf hrecKept
    obtain ⟨-, guard⟩ := quiet_slice_noadv_guard env hseg hlift whichAck
    subst hbts
    obtain ⟨u, _, hout', _⟩ := TcpLayerTopDataArriveOtherGoEceCut.est_quiet_cut_procOut (hkiss := hkiss) (s' := s')
      hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
      hce0 hceB0 hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack (hfin.untaken) ht hkf1 hrfin geom
      (fun _ => het0.2.2.2.2.1) hverd hnoadv hgo hrun0 guard hrecKept hsentKept hcut hs_le hc_le
      (fun u _ => same_ack_retrans_sync_any (hkiss := hkiss) hR hRows hslot hcs_nm hmatch0 env hseg hrst hsyn hack
        hgo hrun0 ht hkf1 hrfin geom (hfin.untaken) hverd hbytes hnoadv rfl rfl rfl
        (fun e he => quietEntry_react (urgent_quiet_entries _ u _
          (quietReaction_quiet c c' c.now.val (decide (eceCut c sg))) e he)))
    exact ⟨ce0 && ecnOn c, _, none, _, _, u, hout'⟩
  by_cases hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val
  · have hackEq : ack = c.send.una := hackLifted.trans (exactAck.mp hak)
    by_cases hthird : sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false
    · -- The third duplicate ACK.
      subst hbts
      obtain ⟨u, _, hout', _⟩ := est_same_ack_third_procOut_from_row (hkiss := hkiss) (s' := s')
        hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
        hce0 hceB0 hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack (TcpLayerTopDataGeneralGoReact.fin_false_of_bne hseg hthird.2.2.2) ht hkf1
        hrfin geom (fun _ => het0.2.2.2.2.1) hverd hak hgo hrun0 ⟨hthird.1, hthird.2.1, hthird.2.2.1⟩ hs_le hc_le
      exact ⟨ce0 && ecnOn c, _, none, _, _, u, hout'⟩
    by_cases hrecKept : c2.congestion.recovery = c.congestion.recovery
    · -- Not the third duplicate ACK, recovery kept, no ECN-Echo cut.
      have hncut : ¬ eceCut c sg := fun hcut => hquietCut ⟨hcut, Or.inr ⟨hak, hthird, hrecKept⟩⟩
      obtain ⟨-, guard⟩ := quiet_slice_noadv_guard env hseg hlift (Or.inr ⟨hak, hthird⟩)
      have hsent := sameRound hackEq hrecKept (hmatch0.repair_sack_sync hft)
      subst hbts
      obtain ⟨u, _, hout', _⟩ := est_same_ack_quiet_no_eceCut_procOut (s' := s')
        hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
        hce0 hceB0 hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack (hfin.untaken)
        ht hkf1 hrfin geom (fun _ => het0.2.2.2.2.1) hverd hnoadv hgo hrun0 (fun h _ => guard h) hrecKept hsent
        hncut hs_le hc_le
        (fun u _ =>
          same_ack_retrans_sync_any (hkiss := hkiss) hR hRows hslot hcs_nm hmatch0 env hseg hrst hsyn hack hgo
            hrun0 ht hkf1 hrfin geom (hfin.untaken) hverd hbytes hnoadv rfl rfl rfl
            (fun e he => quietEntry_react (urgent_quiet_entries _ u _
              (quietReaction_quiet c c' c.now.val (decide (eceCut c sg))) e he)))
      exact ⟨ce0 && ecnOn c, _, none, _, _, u, hout'⟩
    -- Not the third duplicate ACK, the recovery state changed: SACK entry.
    subst hbts
    obtain ⟨u, _, hout', _⟩ := TcpLayerTopDataArriveOtherGoSackEntry.est_same_ack_sack_entry_procOut (hkiss := hkiss)
      (s' := s')
      hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
      hce0 hceB0 hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack (hfin.untaken) ht hkf1
      hrfin geom (fun _ => het0.2.2.2.2.1) hverd hak hgo hrun0 hsack hthird hrecKept hs_le hc_le
    exact ⟨ce0 && ecnOn c, _, none, _, _, u, hout'⟩
  -- An ACK below SND.UNA: recovery state kept, no ECN-Echo cut.
  have hold : ack.val < c.send.una.val := by
    rcases Nat.lt_or_eq_of_le hle_ack with h0 | h0
    · exact h0
    · exact absurd (exactAck.mpr (hackLifted.symm.trans (UScalar.eq_of_val_eq h0))) hak
  have hrecKept := oldKept hold
  have hncut : ¬ eceCut c sg := fun hcut => hquietCut ⟨hcut, Or.inl hold⟩
  obtain ⟨-, guard⟩ := quiet_slice_noadv_guard env hseg hlift (Or.inl hold)
  subst hbts
  obtain ⟨u, _, hout', _⟩ := est_same_ack_quiet_no_eceCut_procOut (s' := s')
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
    hce0 hceB0 hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack (hfin.untaken)
    ht hkf1 hrfin geom (fun _ => het0.2.2.2.2.1) hverd hnoadv hgo hrun0 (fun h _ => guard h) hrecKept
    (oldRound hold) hncut hs_le hc_le
    (fun u _ =>
      same_ack_retrans_sync_any (hkiss := hkiss) hR hRows hslot hcs_nm hmatch0 env hseg hrst hsyn hack hgo
        hrun0 ht hkf1 hrfin geom (hfin.untaken) hverd hbytes hnoadv rfl rfl rfl
        (fun e he => quietEntry_react (urgent_quiet_entries _ u _
          (quietReaction_quiet c c' c.now.val (decide (eceCut c sg))) e he)))
  exact ⟨ce0 && ecnOn c, _, none, _, _, u, hout'⟩

#print axioms otherGoTakesTextQuietStep_holds

end TcpLayerTopDataArriveOtherGoZeroWindow
