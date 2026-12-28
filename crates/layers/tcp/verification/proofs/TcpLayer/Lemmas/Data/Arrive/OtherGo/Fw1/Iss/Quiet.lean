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
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.CongSync.PeerFinReactionStepPinned
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.DataQuietGoPlusStepOfArms
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EstAdvCubicCwBound
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransSyncAny
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransWalk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TakesTextIssLtUnaOfFast
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Congestion
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.React.ReactFrame
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # FIN-WAIT-1 at SND.UNA = ISS, an ACK of nothing new (`TcpLayerTopDataArriveOtherGoFw1IssQuiet`)

RFC 9293 section 3.10.4: a CLOSE in SYN-RECEIVED queues our FIN and enters FIN-WAIT-1 with our
SYN still unacknowledged (SND.UNA = ISS). An ACK that does not pass SND.UNA leaves the row in
FIN-WAIT-1 and its log unestablished (RFC 9293 section 3.10.7.4). The ACK check runs
`accept_ack` alone and counts no duplicate (`fw1_iss_quiet_ack`), so the recovery state is kept,
no ECN-Echo cut is taken (RFC 3168 section 6.1.1, `not_eceCut_of_una_iss`) and the quiet
reaction is empty; `est_same_ack_quiet_no_eceCut_procOut` gives the `ProcOut`, with the stall
clock from `same_ack_retrans_sync_iss`. `otherGoFw1IssQuietStep_holds` proves
`TcpLayerTopDataArriveQuietResidual.OtherGoFw1IssQuietStep`.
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
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopDataGeneralGoSameAckReact (quietEntry_react urgent_quiet_entries quietReaction_quiet)
open TcpLayerTopDataProcBurst (optEntry)
open TcpLayerTopRowsInvPlus (RowRecords LiveRecords)
open TcpLayerTopDataArriveQuietInputs
open TcpLayerTopDataArriveQuietResidual

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveOtherGoFw1IssQuiet

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- **The FIN-WAIT-1 arms of `other_go` at SND.UNA = ISS on an ACK of nothing new**
(`Fw1IssQuietSlice`): accepted with `TailGeometry` or outside the window under the zero-window
allowance (the run with `ce = false`, `run_of_verdict_case`). The row keeps its state and the
peer's FIN is not taken (`textAckKept_of_not_advancing`, `takesText_recv_fin`); the ACK check
keeps the recovery state (`fw1_iss_quiet_ack`) and reads the round's send count
(`same_ack_congestion`); no ECN-Echo cut at SND.UNA = ISS (`not_eceCut_of_una_iss`), and no
third duplicate ACK is counted there, so `est_same_ack_quiet_no_eceCut_procOut` applies. -/
theorem otherGoFw1IssQuietStep_holds : (OtherGoFw1IssQuietStep cookieKey deviceMtu) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce ack hcase
    hrel hR hRows hNB hDue hslot hopen hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun
    hlift hsack hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨hfw1, hui, hna, hverdCase⟩ := hcase
  have huiv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hui
  have ht : TcpLayerTopDataGeneralGoTakesText.TakesText c.state := Or.inr (Or.inl hfw1)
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
  obtain ⟨ce0, hrun0, hce0, hceB0, hverd, geom⟩ := run_of_verdict_case
    env hseg hrst hsyn hack hce hce_back hact hgo hrun hverdCase
  have hs_le : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hrel.clock_inv.clock_eq]
    exact TcpLayerTopDataKept.latest_le_clock l now
  have hc_le : c.now.val ≤ s'.clock.val := by rw [hnow, hclk]
  have hret_imp : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    rw [hrr]; intro h0; cases h0
  have hle_ack : ack.val ≤ c.send.una.val := Nat.le_of_not_lt hna
  have hnoadv := TcpLayerTopCloseArrivePeerFinResidual.peerFin_noadv_of_le env hseg hlift hle_ack
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hopen6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := Or.inr (Or.inl hfw1)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, oldRound, sameRound⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim
      env.cong env.cold (Nat.le_trans env.iss_lo env.iss_le_una)
      (Nat.le_of_lt env.max_lim) hopen6 hgo hlift hle_ack
  -- At SND.UNA = ISS `accept_ack` alone runs: the recovery state is kept
  obtain ⟨-, -, -, -, hrecKept, -⟩ :=
    fw1_iss_quiet_ack hR hRows hslot hcs_nm hmatch0 hrec env ht hui hseg hnoadv hgo
  have hsent : TcpLayerTopDataGeneralGoReactCong.SackRoundRead c c2 := by
    rcases Nat.lt_or_eq_of_le hle_ack with hold | heq
    · exact oldRound hold
    · exact sameRound.1 (UScalar.eq_of_val_eq heq) hrecKept (hmatch0.repair_sack_sync hft)
  -- SND.UNA = ISS: no ECN-Echo cut (`handle_ece`'s guard, RFC 3168 section 6.1.1)
  have hncut : ¬ eceCut c sg := TcpLayerTopDataGeneralGoSameAckFields.not_eceCut_of_una_iss huiv
  subst hbts
  obtain ⟨u, _, hout', _⟩ := est_same_ack_quiet_no_eceCut_procOut (s' := s')
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
    hce0 hceB0 hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack hfin.untaken
    ht hkf1 hrfin geom (fun _ => het0.2.2.2.2.1) hverd hnoadv hgo hrun0
    (fun _ past => absurd past (by omega)) hrecKept hsent hncut hs_le hc_le
    (fun u _ =>
      same_ack_retrans_sync_iss hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun0 ht hkf1
        hrfin geom hfin.untaken hverd hbytes hnoadv rfl rfl rfl
        (fun e he => quietEntry_react (urgent_quiet_entries _ u _
          (quietReaction_quiet c c' c.now.val (decide (eceCut c sg))) e he)) hui)
  exact ⟨ce0 && ecnOn c, _, none, _, _, u, hout'⟩

#print axioms otherGoFw1IssQuietStep_holds

end TcpLayerTopDataArriveOtherGoFw1IssQuiet
