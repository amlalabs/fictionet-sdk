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
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.OtherGo.EceCut.EstAdvCutReactionOk
import TcpLayer.Lemmas.Data.Arrive.OtherGo.EceCut.OtherGoEstAdvCutStepHolds
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransWalk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TailAckKeepOfGeometry
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TakesTextIssLtUnaOfFast
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.AdvCongSyncSliceEntry
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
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
import TcpLayer.Effect.Seq.Constants

/-! # FIN-WAIT-1: an ACK covering our FIN with a SACK entry or an ECN-Echo cut (`TcpLayerTopDataArriveOtherGoFw1FinAcked`)

RFC 9293 section 3.10.7.4, FIN-WAIT-1 STATE: "In addition to the processing for the ESTABLISHED
state, if the FIN segment is now acknowledged, then enter FIN-WAIT-2". Our FIN is the last
octet we sent (`close_fin_flight`), so an ACK covering it reaches SND.MAX.

* The SACK entry (`advEntered`, RFC 6675 section 5) leaves SND.UNA below SND.MAX
  (`adv_entry_row`; the native `enter_sack_recovery` returns at SND.UNA >= SND.MAX): it does not
  happen on an ACK covering our FIN.
* An ECN-Echo cut (RFC 3168 section 6.1.2): the row is outside fast recovery
  (`not_eceCut_of_fast`), the reaction is `est_adv_cut_reaction_ok` and the `ProcOut`
  `est_adv_procOut_cut`, whose state field reads the ACK check's FIN-WAIT-2 row.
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
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopRowsInvPlus (RowRecords LiveRecords)
open TcpLayerTopDataArriveQuietInputs
open TcpLayerTopDataArriveQuietResidual

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataArriveOtherGoFw1FinAcked

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- **FIN-WAIT-1, an advancing ACK past our SYN that covers our FIN, with a SACK entry or an
ECN-Echo cut** (`Fw1FinAckedMarkSlice`): the SACK entry stops below SND.MAX, so it is not taken
(`adv_entry_row`); the ECN-Echo cut is `est_adv_procOut_cut` on the `AdvKept` row (the ACK
advances, so `TextAckKept` holds; ISS < SND.UNA gives `TextIss`). -/
theorem otherGoFw1FinAckedMarkStep_holds : (OtherGoFw1FinAckedMarkStep cookieKey deviceMtu) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce ack hcase
    hrel hR hRows hNB hDue hslot hopen hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun
    hlift hsack hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨hfw1, hiu, hadv, hacked, hmark, hverdCase⟩ := hcase
  have hk : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg := by
    refine ⟨Or.inr hfw1, fun _ => fun a ha => ⟨fun _ hna => ?_, fun h2 => ?_⟩, Or.inl fun _ => hiu⟩
    · rw [hlift] at ha
      obtain rfl := TcpLayerArrive.ok_inj ha
      exact absurd hadv hna
    · rw [hfw1] at h2; cases h2
  have ht : TcpLayerTopDataGeneralGoTakesText.TakesText c.state := hk.takesText
  have hft : HasFourTuple c.state := ht.hasFourTuple
  -- our FIN is the last octet sent, so the ACK covering it is at SND.MAX
  have hfinFlight := TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot hcs_nm
    hmatch0 (Or.inr (Or.inr hfw1))
  have hack_le : ack.val ≤ c.send.max.val := by
    obtain ⟨ack', hlift', _, hle'⟩ := open_go_ack_lift env hgo
    rw [hlift] at hlift'
    obtain rfl := TcpLayerArrive.ok_inj hlift'
    exact hle'
  have hge : c.send.max.val ≤ ack.val := by
    unfold TcpLayerTopDataGeneralGoTakesText.finAckedBy at hacked
    split at hacked
    · rename_i at' hf
      have := (hfinFlight at' hf).2
      simp only [hadv, ↓reduceIte, decide_eq_true_eq] at hacked
      omega
    · cases hacked
  -- no SACK entry: it leaves SND.UNA below SND.MAX (`adv_entry_row`)
  have hno_ent : ¬ advEntered c c2 ack := by
    intro hent
    have hnsr : c.state ≠ .SynReceived := by rw [hfw1]; intro h0; cases h0
    have hntw : c.state ≠ .TimeWait := by rw [hfw1]; intro h0; cases h0
    have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
    have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
    have hestL : established inc.agreed inc.proto = true := by
      unfold established
      rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
    have hsaved := est_adv_saved_loss_flight hR hcs_nm hmatch0 hft hestL
    obtain ⟨-, -, -, -, -, -, hlt, -⟩ :=
      TcpLayerTopDataGeneralGoAdvCongCc.adv_entry_row
        (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
        (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
        hnsr hntw hiu env.next_lim env.send_shift hgo hlift hadv hack_le env.cold
        (fun hF => by
          have hLv : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
          have := env.max_lim; have := hsaved hF
          have : max c.send_cold.loss_flight.val 1 ≤ 1073741821 := by omega
          omega) hent
    omega
  have hcut : eceCut c sg := hmark.resolve_left hno_ent
  -- the ECN-Echo cut (`est_adv_procOut_cut`)
  have hrfin : c.recv.fin = false := TcpLayerTopDataGeneralGoTakesText.takesText_recv_fin hRows hslot
    hmatch0 hrec.records.2.1.recv_fin_state ht
  have hnf : c.congestion.recovery ≠ .Fast := fun hfast =>
    TcpLayerTopReducedWindowCut.not_eceCut_of_fast hrec.records.2.1 hft hfast hcut
  obtain ⟨net0, -, -, het0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
    (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hseg, hbytes, _, _⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  obtain ⟨ce0, hrun0, hce0, hceB0, hverd, geom⟩ := run_of_verdict_case
    env hseg hrst hsyn hack hce hce_back hact hgo hrun hverdCase
  have hs_le : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hrel.clock_inv.clock_eq]
    exact TcpLayerTopDataKept.latest_le_clock l now
  have hc_le : c.now.val ≤ s'.clock.val := by rw [hnow, hclk]
  have hret_imp : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    rw [hrr]; intro h0; cases h0
  obtain ⟨tailCong, tailSend, tailFour⟩ := tail_ack_keep_of_geometry hRows hslot hmatch0 env
    hseg hrst hsyn hack hgo hrun0 hk hrfin geom hfin.untaken hverd hbytes
  have hreact := TcpLayerTopDataArriveOtherGoEceCut.est_adv_cut_reaction_ok (bts := bts) (m := m)
    (tv := tv) hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hsyn hack hnet hdst hsrc
    hrr hgo hrun0 hk hrfin tailCong tailSend tailFour
    (TcpLayerTopDataGeneralGoTakesText.KeptFinOk.of_untaken hfin.untaken) hverd hbytes hlift hadv htv hnf hno_ent
    hcut
  rw [decide_eq_true hcut] at hreact
  subst hbts
  obtain ⟨c5, c6, hout, _⟩ := TcpLayerTopDataArriveOtherGoEceCut.est_adv_procOut_cut (s' := s')
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg rfl hrep hdisc
    hce0 hceB0 hnet hloc hdst hsrc hret_imp hingress hrst hsyn hack hfin.untaken hk hrfin
    geom (fun _ => het0.2.2.2.2.1) hverd hgo hrun0 hlift hadv htv hno_ent hcut hnf hs_le hc_le
    hreact
  exact ⟨ce0 && ecnOn c, _, _, _, _, _, hout⟩

#print axioms otherGoFw1FinAckedMarkStep_holds

end TcpLayerTopDataArriveOtherGoFw1FinAcked
