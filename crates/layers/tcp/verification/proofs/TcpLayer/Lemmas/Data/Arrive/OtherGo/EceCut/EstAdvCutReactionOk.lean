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
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Rfc.ActiveCloseOfOurFinSeqSomePeerFinSeqNone
import TcpLayer.Lemmas.Close.Arrive.Rfc.SnocReceivedCloseReads
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Cubic.Sync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.Fw1JoinGeomCase
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransWalk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TailAckKeepOfGeometry
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TakesTextIssLtUnaOfFast
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AdvOpenCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvCongSyncOfAckViewCc
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Iff
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Slice.SameAckEcnSyncLoss
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.EceCutReaction
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.ReducedWindowCut
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.Base
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoHost (ackView takeSeg takeSeg_spec go_slice_ack_view_with_retransmit)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep reactionStep_nil reactCall)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs tailEs advRest)
open TcpLayerTopDataGeneralGoAdvCong (headEs)
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered)
open TcpLayerTopDataGeneralGoSameAckFields (eceBlock eceGuard eceCut SameAckFirst same_ack_ecn_row
  ece_bit)
open TcpLayerTopDataGeneralGoSameAckCong (quietReaction)
open TcpLayerTopDataGeneralGoSameAckReact (QuietReact quietReact_reaction quietReact_react
  quietReaction_quiet lossSuffix_quiet react_kept react_frame procInc_cons_split reads_kept
  QuietEntry quietEntry_react urgent_quiet_entries)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf open_ts_sample w_rtt_native_of)
open TcpLayerTopDataGeneralGoReactInputs (no_further_reactions)
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple)
open TcpLayerTopRowsInvPlus (RowRecords LiveRecords)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (boardSeqs)
open TcpLayerTopDataArriveQuietInputs
open TcpLayerTopDataArriveQuietResidual

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveOtherGoEceCut

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-! # The ESTABLISHED advancing ACK with an ECN-Echo cut (`TcpLayerTopDataArriveOtherGoEceCut`)

RFC 3168 section 6.1.2: an advancing ACK outside a SACK entry whose ECN-Echo `handle_ece` cuts
on (`eceCut`). The ACK check holds cwnd under ECN-Echo (`advance_una_cold`) and then cuts:
cwnd and ssthresh at most the row's, the SMSS kept (`adv_ece_congestion`). The burst carries the
cut's congestion record and `cwndReduced`.

* `adv_cut_reaction_ok_core`: `AdvReactionOk` without `cwndReduced` for a record that keeps the
  SMSS and lowers or keeps cwnd and ssthresh (`CongestionStepOk`'s ACK-of-new-data branch).
* `adv_cut_reaction_ok_any`: with `cwndReduced` (`adv_reaction_ece_cut`), on any open-data,
  CLOSING or LAST-ACK row past our SYN; `est_adv_cut_reaction_ok` on ESTABLISHED.
* `est_adv_cut_cubic_sync`: `rowCubicSync` after the cut (the CUBIC epoch ends or the row's CUBIC
  state and cwnd are kept).
* `est_adv_procOut_cut`: `ProcOut` (`est_adv_procOut_no_cut` with the cut's burst).
* `otherGoEstAdvCutStep_holds`: the arm `EstAdvCutSlice` of `other_go`. In fast recovery an
  ECN-Echo is no cut (`not_eceCut_of_fast`).
-/

/-! ## The reaction -/

open TcpLayerTopDataGeneralGoAdvCongCc (cubicOn_head) in
open TcpLayerTopDataGeneralGoAdvCong (adv_ca_acked adv_repair_acked congestionNow_head) in
/-- **`AdvReactionOk` without `cwndReduced` for an advancing ACK outside fast recovery whose
record lowers or keeps cwnd and ssthresh** (either controller): `CongestionStepOk`'s branch for
an ACK of new data outside a loss episode bounds cwnd from above only (`adv_cubic_record`), and a
record no larger than the row's adds no growth to a congestion-avoidance or repair budget
(`adv_record_ca_cubic`, `record_repair_cubic`). The ACK is no repair (no loss episode). -/
theorem adv_cut_reaction_ok_core {config : RowPlaces}
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState} {net : Network} {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat}
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hft : HasFourTuple c.state) (hiu : c.send.iss.val < c.send.una.val)
    (hestL : established inc.agreed inc.proto = true)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hms : c'.congestion.mss = c.congestion.mss)
    (hss : c'.congestion.ssthresh.val ≤ c.congestion.ssthresh.val)
    (hcw : c'.congestion.cwnd.val ≤ c.congestion.cwnd.val)
    (hre : c'.congestion.round_end = c.congestion.round_end ∨
      c'.congestion.round_end = c.send.max)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hcap : c.congestion.mss.val ≤ smssCap (tcpLocalConfigOf config.receive_bytes deviceMtu key) net
      inc.agreed (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg))
    (hrtt : ∀ r, optRtt = some r → ReceiveRttWitness inc.agreed (entries inc.log) x r)
    (honce : ∀ i s0 n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent s0 n) →
      (inc.own.any Ev.isRebuilt = false ∨ s0.seg.header.flags.syn = false) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s0.seg = true →
      sentOnce inc.agreed (entries inc.log) i s0 →
      (∃ y, occupies s0.seg y = true ∧
        outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
        lt32 y (sndState inc.agreed (proj (entries inc.log) ++ [Event.received x])).una = true) →
      RttSamplingPossible inc.agreed (entries inc.log ++ [.received x m]) i
        (entries inc.log).length →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, optRtt = some r) :
    AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed (entries inc.log)
      x m optRtt optUrg
      (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
      false (inc.own.any Ev.isRebuilt) := by
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hspan : c.send.max.val - c.send.una.val < 4294967296 := by have := env.flight_le; omega
  obtain ⟨record, -, hep⟩ := adv_cubic_record (m := m) (optRtt := optRtt)
    (optUrg := optUrg) (nw := c'.congestion) (x := x)
    (tcpLocalConfigOf config.receive_bytes deviceMtu key) net hmatch0 hft hestL hnf hnew
    (fun hlt => absurd hcw (Nat.not_le.mpr hlt)) hms hss hcap
    (fun hlt => absurd hcw (Nat.not_le.mpr hlt))
  obtain ⟨⟨pc, hpc, hpcw, -, -⟩, -⟩ := hmatch0.cong_sync hft hestL
  refine ⟨adv_ca_acked hmatch0 hft hestL hss0.2.1 hss0.2.2.1 env.una_le_max hspan,
    adv_repair_acked hmatch0 hft hestL hss0.2.1 hss0.2.2.1 env.una_le_max hspan,
    hrtt, fun cv hc => ?_, fun h => absurd h (by simp), fun h => ?_, honce⟩
  · obtain rfl := (Option.some.inj hc).symm
    refine ⟨record,
      adv_record_ca_cubic (x := x) (m := m) (optRtt := optRtt)
        (optUrg := optUrg) (nw := c'.congestion) hmatch0 hft hestL (Or.inr hcw) hre hss0.2.1
        hss0.2.2.1 env.una_le_max hspan,
      fun _ _ _ _ _ _ _ _ _ pc1 hpc1 => ?_,
      record_repair_cubic (x := x) (m := m) (optRtt := optRtt)
        (optUrg := optUrg) (nw := c'.congestion) hmatch0 hft hestL (Or.inr hcw) hre hss0.2.1
        hss0.2.2.1 env.una_le_max hspan⟩
    have hnow3 : congestionNow (entries inc.log ++ Entry.received x m ::
        headEs x.t optRtt optUrg) = some pc := by
      rw [congestionNow_head]; exact hpc
    change congestionNow (entries inc.log ++ Entry.received x m ::
        headEs x.t optRtt optUrg) = some pc1 at hpc1
    rw [hnow3] at hpc1
    obtain rfl := Option.some.inj hpc1
    show c'.congestion.cwnd.val ≤ pc.cwnd + c'.congestion.mss.val
    omega
  · unfold repairs at h
    rw [hep] at h
    cases h

#print axioms adv_cut_reaction_ok_core

open TcpLayerTopDataGeneralGoAdvCongCc (adv_ece_congestion) in
/-- **The ACK check's congestion state on an advancing ACK with an ECN-Echo cut, outside fast
recovery and with no SACK entry**, on any open-data, CLOSING or LAST-ACK row (`OpenEnv`): the
SMSS kept, cwnd and ssthresh at most the row's,
`round_end` kept or at SND.MAX, and either the CUBIC epoch over or the CUBIC state and cwnd
kept (`adv_ece_congestion`, `adv_ack_congestion_cases_ece`). -/
theorem est_adv_cut_congestion
    {c c2 : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hnf : c.congestion.recovery ≠ .Fast) (hno_ent : ¬ advEntered c c2 ack)
    (hcut : eceCut c sg) :
    c2.congestion.mss = c.congestion.mss ∧
      c2.congestion.ssthresh.val ≤ c.congestion.ssthresh.val ∧
      c2.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧
      (c2.congestion.round_end = c.congestion.round_end ∨
        c2.congestion.round_end = c.send.max) ∧
      c2.congestion.recovery ≠ .Fast ∧
      ((c.cc.cubic.epoch_active = true → c.settings.algorithm = .Cubic) →
        c2.cc.cubic.epoch_active = true →
          (∃ began, c2.cc.cubic = { c.cc.cubic with limited_since := began }) ∧
          c2.congestion.cwnd = c.congestion.cwnd) := by
  obtain ⟨ack', hlift', _, hle⟩ := open_go_ack_lift env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have notTimeWait : c.state ≠ .TimeWait := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hquiet : c2.congestion.recovery ≠ .Fast :=
    not_fast2_of_not_fast_and_not_advEntered hnf hno_ent
  have hon := TcpLayerTopEceCutReaction.eceCut_ecn_on hcut
  have hece : (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = true := by
    have hb := hcut.1
    unfold eceBlock at hb
    rw [← ece_bit]
    exact ((Bool.and_eq_true _ _).mp hb).2
  -- the cut needs our SYN acknowledged before this ACK
  have past : c.send.iss.val < c.send.una.val :=
    Nat.lt_of_le_of_ne env.iss_le_una fun same => hcut.2 (Or.inl same.symm)
  obtain ⟨ce, frame, -, round, hc2, -⟩ :=
    TcpEffect.ackCongestion_of_past_iss (ack := ack) past ▸ adv_ece_congestion (runsLaw laws) env.iss_le_una env.sacked hlim env.cong notSynReceived notTimeWait
      env.next_lim env.send_shift hgo hlift hadv hle hnf hon hece hquiet
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, cubic, -⟩ :=
    TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_congestion_cases_ece (runsLaw laws) env.iss_le_una env.sacked hlim
      env.cong notSynReceived notTimeWait env.next_lim env.send_shift hgo hlift hadv hle hnf hon
      hece
  have fmss := frame.mss_kept
  have fcw := frame.cwnd_le
  have fss := frame.ssthresh_le
  refine ⟨by rw [hc2]; exact fmss, by rw [hc2]; exact fss, by rw [hc2]; exact fcw,
    by rw [hc2]; exact round, by rw [hc2]; simp, fun halg hep => ?_⟩
  obtain ⟨h1, h2, -⟩ := cubic halg hep
  exact ⟨h1, h2⟩

#print axioms est_adv_cut_congestion

/-- **The advancing ECN-Echo cut's record within the cut** (RFC 3168 section 6.1.2): outside fast
recovery and with no SACK entry, the row the ACK check leaves carries `handle_ece`'s cut values
(`adv_ack_congestion_cases_ece`'s last clause, `handle_ece_cut_cong`): SMSS kept, cwnd within
`cutCwnd` of the flight, ssthresh at most its loss threshold. -/
theorem est_adv_cut_bound
    {c c2 : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hnf : c.congestion.recovery ≠ .Fast) (hno_ent : ¬ advEntered c c2 ack)
    (hcut : eceCut c sg) :
    c2.congestion.mss = c.congestion.mss ∧
      c2.congestion.cwnd.val ≤ TcpLayerTopStreamClosedRxCutBase.cutCwnd c.settings.algorithm
        c.congestion.cwnd.val (c.send.max.val - c.send.una.val) c.congestion.mss.val ∧
      c2.congestion.ssthresh.val ≤ lossThresholdFor
        (TcpLayerTopCloseArriveUnaSpec.isCubic c.settings.algorithm)
        (c.send.max.val - c.send.una.val) c.congestion.mss.val := by
  obtain ⟨ack', hlift', _, hle⟩ := open_go_ack_lift env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have notTimeWait : c.state ≠ .TimeWait := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hquiet : c2.congestion.recovery ≠ .Fast :=
    not_fast2_of_not_fast_and_not_advEntered hnf hno_ent
  have hon := TcpLayerTopEceCutReaction.eceCut_ecn_on hcut
  have hece : (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = true := by
    have hb := hcut.1
    unfold eceBlock at hb
    rw [← ece_bit]
    exact ((Bool.and_eq_true _ _).mp hb).2
  obtain ⟨ce, bE, aE, -, -, -, beforeCong, -, -, -, -, -, tail, branch, -, -, cut, _⟩ :=
    TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_congestion_cases_ece (runsLaw laws) env.iss_le_una env.sacked hlim
      env.cong notSynReceived notTimeWait env.next_lim env.send_shift hgo hlift hadv hle hnf hon
      hece
  rcases branch with ⟨_, _, same⟩ | ⟨_, _, entered⟩
  · have hg := hcut.2
    unfold eceGuard at hg
    simp only [not_or] at hg
    obtain ⟨hne, hg1, hg2⟩ := hg
    obtain ⟨cm, cw, css⟩ := cut (fun h => h.elim hg1 hg2) hne
    rw [tail.1, same, beforeCong]
    exact ⟨cm, cw, css⟩
  · exact (hquiet ((congrArg congestion.Congestion.recovery tail.1).trans entered.2.2.2.2.1)).elim

#print axioms est_adv_cut_bound

/-- **`AdvReactionOk` of an advancing ACK with an ECN-Echo cut on any open-data, CLOSING or
LAST-ACK row past our SYN**, outside fast recovery and with no SACK entry, for the decision of
any CE mark and queue and every urgent report: the cut's record (`est_adv_cut_congestion`,
`adv_cut_reaction_ok_core`, the facts every advancing ACK reads from `adv_base_any`) and
`cwndReduced`, which a processed ECN-Echo on a connection that may mark justifies in a window not
yet reduced (`adv_reaction_ece_cut`, `eceCut_facts`), the log not in LAST-ACK after the receive
(`hlast`, the caller's: `lastAck_of_fin_unsent` while our FIN is unsent). -/
theorem adv_cut_reaction_ok_any
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ack : U64} {tv : U32} {ceHon : Bool} {q : List UInt32}
    (optUrg : Option Nat)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (htailCong : c'.congestion = c2.congestion) (htailSend : c'.send = c2.send)
    (hiu : c.send.iss.val < c.send.una.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hno_ent : ¬ advEntered c c2 ack)
    (hcut : eceCut c sg)
    (hlast : lastAck inc.agreed (inc.proto ++ [.received
      (openRx c c.now.val bts arv .process ceHon q (sampOf (runsLaw laws) c sg.stamps ack tv))]) = false) :
    AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process ceHon q (sampOf (runsLaw laws) c sg.stamps ack tv))
      m (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg
      (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
      (decide (eceCut c sg)) (inc.own.any Ev.isRebuilt) := by
  have hft : HasFourTuple c.state := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnss : c.state ≠ .SynSent := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hnsr : c.state ≠ .SynReceived := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  obtain ⟨hestL, -, -, hnew, hrtt, hcap, honce⟩ := adv_base_any (net := net) (m := m) ceHon q hrel
    hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hsyn hack hnet hdst hsrc hrr hgo htailSend
    hiu hlift hadv htv
  obtain ⟨cmss, css, ccw, cround, -, -⟩ :=
    est_adv_cut_congestion env hgo hlift hadv hnf hno_ent hcut
  have initial := adv_cut_reaction_ok_core (config := config.places (slotRecordId at_ c)) (key := key) (net := net) (m := m)
    (optRtt := rttOf (runsLaw laws) c sg.stamps ack tv) (optUrg := optUrg) hmatch0 env hft hiu hestL hnf
    (by rw [htailCong]; exact cmss) (by rw [htailCong]; exact css) (by rw [htailCong]; exact ccw)
    (by rw [htailCong]; exact cround) hnew (hcap optUrg) hrtt honce
  refine TcpLayerTopEceCutReaction.adv_reaction_ece_cut initial (fun hc => ?_)
  obtain ⟨net', -, -, htr⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
    (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨hece, hmay, hred⟩ := TcpLayerTopEceCutReaction.eceCut_facts (seg := arv.segment)
    hmatch0 hrec.records.2.1 hft hnss
    (TcpLayerTopRowReads.ecnMayMarkReady_of_not_synRecv hnsr)
    rfl rfl rfl
    (TcpLayerTopReducedWindowCut.sentNew_le_of_trace (net := net') htr hmatch0 hft
      (Nat.lt_of_lt_of_le hiu env.una_le_max) env.una_le_max env.flight_le)
    hseg hc
  exact ⟨TcpLayerTopEceCutReaction.canReduce_of_row hmatch0 rfl
    (fun h => absurd (hlast.symm.trans h) Bool.false_ne_true), hece, hmay, hred⟩

#print axioms adv_cut_reaction_ok_any

/-- A receive on a row that takes text (ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2) before the peer's
FIN leaves the log outside LAST-ACK: with our FIN unsent `ourFinSeq` stays none; with it sent the
close was active (`activeClose_of_ourFinSeq_some_peerFinSeq_none`, the peer's FIN not taken:
`rcv_sync`), and a receive keeps `activeClose` and `ourFinSeq`. -/
theorem lastAck_takesText_receive {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx}
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (ht : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hrfin : c.recv.fin = false) :
    lastAck inc.agreed (inc.proto ++ [.received x]) = false := by
  have hft : HasFourTuple c.state := ht.hasFourTuple
  have hnss : c.state ≠ .SynSent := TcpLayerTopDataGeneralGoTakesText.TakesText.ne_synSent ht
  obtain ⟨-, -, -, -, -, hpeer, -⟩ := hm.rcv_sync hft hnss
  rw [hrfin] at hpeer
  have hpf : peerFinSeq inc.agreed inc.proto = none := by
    cases hp : peerFinSeq inc.agreed inc.proto with
    | none => rfl
    | some _ => rw [hp] at hpeer; cases hpeer
  unfold lastAck
  rw [TcpLayerTopCloseArriveRfc.activeClose_snoc_received,
    TcpLayerTopCloseArriveRfc.ourFinSeq_snoc_received]
  cases hof : ourFinSeq inc.proto with
  | none => simp
  | some fs =>
    rw [TcpLayerTopCloseArriveRfc.activeClose_of_ourFinSeq_some_peerFinSeq_none _ _ hof hpf]
    simp

#print axioms lastAck_takesText_receive

/-- **`AdvReactionOk` of an advancing ACK with an ECN-Echo cut on a row the ACK keeps in its
state** (`AdvKept`: ESTABLISHED, or FIN-WAIT-1 leaving our FIN unacknowledged), outside fast
recovery and with no SACK entry, for every queue and urgent report: `adv_cut_reaction_ok_any`,
past our SYN (`advKept_iss_lt_una`), the log outside LAST-ACK after the receive
(`lastAck_takesText_receive`). -/
theorem est_adv_cut_reaction_ok
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (_hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hk : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (htailCong : c'.congestion = c2.congestion) (htailSend : c'.send = c2.send)
    (_htailFour : HasFourTuple c'.state)
    (_hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment) (_hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (_hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hno_ent : ¬ advEntered c c2 ack)
    (hcut : eceCut c sg) :
    ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf (runsLaw laws) c sg.stamps ack tv))
        m (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg
        (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
        (decide (eceCut c sg)) (inc.own.any Ev.isRebuilt) := by
  have hni : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg := fun hi =>
    TcpLayerTopDataGeneralGoSameAckFields.not_eceCut_of_una_iss (congrArg UScalar.val hi.2.1) hcut
  intro q optUrg
  have hiu : c.send.iss.val < c.send.una.val :=
    TcpLayerTopDataArriveQuietResidual.advKept_iss_lt_una hRows hslot env hk hni
  exact adv_cut_reaction_ok_any optUrg hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg
    hsyn hack hnet hdst hsrc hrr hgo htailCong htailSend hiu hlift hadv htv hnf hno_ent hcut
    (lastAck_takesText_receive hmatch0 hk.takesText hrfin)

#print axioms est_adv_cut_reaction_ok

/-! ## The fields -/

/-- **`rowCubicSync` after an ESTABLISHED advancing ACK with an ECN-Echo cut**, outside fast
recovery and with no SACK entry, whose burst carries the cut's congestion record and
`cwndReduced`: the cut either ends the CUBIC epoch (`cubic_on_ece`) or, at one SMSS, keeps the
row's CUBIC epoch and cwnd (`est_adv_cut_congestion`); the log's `W_est` bound does not drop
(the record keeps cwnd, `cubicCaBounds_snoc_congestion_ge`; `cwndReduced` is no receive,
record or timeout). -/
theorem est_adv_cut_cubic_sync {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {sg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat}
    (_reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (_last : cs (slotRecordId at_ c) = init ++ [inc])
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (state : c.state = .Established ∨ c.state = .FinWait1) (_issued : c.send.iss.val < c.send.una.val)
    (establishedOld : established inc.agreed inc.proto = true)
    (establishedRx : established inc.agreed (inc.proto ++ [.received x]) = true)
    (go : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (advances : c.send.una.val < ack.val) (_within : ack.val ≤ c.send.max.val)
    (noEntry : ¬ advEntered c c2 ack) (nonFast : c.congestion.recovery ≠ .Fast)
    (cut : eceCut c sg)
    (congestion : c'.congestion = c2.congestion) (cc : c'.cc = c2.cc)
    (algorithm : c'.settings.algorithm = c.settings.algorithm)
    (iss : c'.send.iss = c.send.iss) (una : c'.send.una = ack)
    (_unaRx : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val) :
    rowCubicSync c' (procInc inc (Entry.received x m :: (headEs x.t optRtt optUrg ++
      [.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩,
        .wire (.cwndReduced x.t)]))) := by
  have four : HasFourTuple c.state := by rcases state with h0 | h0 <;> rw [h0] <;> trivial
  have live : c.state ≠ .TimeWait := by rcases state with h0 | h0 <;> rw [h0] <;> exact nofun
  obtain ⟨-, -, -, -, quiet2, kept⟩ :=
    est_adv_cut_congestion env go lifted advances nonFast noEntry cut
  cases active : c'.cc.cubic.epoch_active with
  | false => exact TcpLayerTopCubicSync.rowCubicSync_of_epoch_false active
  | true =>
  have active2 : c2.cc.cubic.epoch_active = true := by rw [← cc]; exact active
  obtain ⟨⟨began, sameCubic⟩, sameWindow⟩ :=
    kept (fun a => (matched.cubic_sync four live a).2.1) active2
  obtain ⟨⟨old, oldRecord, oldWindow, -, -⟩, -⟩ := matched.cong_sync four establishedOld
  let head : List (Entry Msg) := headEs x.t optRtt optUrg
  let cv : CongestionVars :=
    ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
  have quietHead (e : Entry Msg) (member : e ∈ head) :
      (∀ y n, e ≠ .received y n) ∧ (∀ k cv, e ≠ .congestion k cv) ∧
      (∀ k, e ≠ .timerExpired k) ∧ (∀ k cv, e ≠ .idleRestart k cv) := by
    obtain ⟨kind, noRecord⟩ :=
      TcpLayerTopDataGeneralGoAdvCong.headEs_quiet3 x.t optRtt optUrg e member
    rcases kind with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact ⟨(fun _ _ => nofun), noRecord, (fun _ => nofun), (fun _ _ => nofun)⟩
    · exact ⟨(fun _ _ => nofun), noRecord, (fun _ => nofun), (fun _ _ => nofun)⟩
    · exact (noRecord _ _ rfl).elim
  have beforeRecord : congestionNow (entries inc.log ++ Entry.received x m :: head) = some old := by
    rw [show entries inc.log ++ Entry.received x m :: head =
        (entries inc.log ++ [Entry.received x m]) ++ head by simp,
      TcpLayerTopDataGeneralGoAdvCong.congestionNow_append_noCong _ head
        (fun e member => (quietHead e member).2.1) (fun e member => (quietHead e member).2.2.2),
      TcpLayerTopDataProcSnd.congestionNow_snoc_rx]
    exact oldRecord
  let inc' := procInc inc (Entry.received x m :: (head ++
      [.congestion x.t cv, .wire (.cwndReduced x.t)]))
  have log : entries inc'.log =
      ((entries inc.log ++ Entry.received x m :: head) ++ [.congestion x.t cv]) ++
        [.wire (.cwndReduced x.t)] := by
    rw [show inc' = procInc inc (Entry.received x m :: (head ++
        [.congestion x.t cv, .wire (.cwndReduced x.t)])) from rfl,
      TcpLayerTopDataGeneralGoLog.procInc_entries]
    simp [List.append_assoc]
  have establishedNew : established inc'.agreed inc'.proto = true := by
    change established inc.agreed (proj (entries inc'.log)) = true
    rw [log, show ((entries inc.log ++ Entry.received x m :: head) ++ [.congestion x.t cv]) ++
        [.wire (.cwndReduced x.t)] =
        (entries inc.log ++ [Entry.received x m]) ++
          (head ++ [.congestion x.t cv, .wire (.cwndReduced x.t)]) by simp]
    apply TcpLayerTopDataGeneralGoAdvRtt.established_append_react
    · intro e member
      rcases List.mem_append.mp member with headMember | tailMember
      · simp only [head, headEs, List.mem_append] at headMember
        rcases headMember with sample | urgent
        · cases optRtt with
          | none => simp [optEntry] at sample
          | some rtt => exact Or.inl ⟨x.t, rtt, List.mem_singleton.mp sample⟩
        · exact TcpLayerTopDataGeneralGo.reactEntry_optUrgent optUrg x.t e urgent
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at tailMember
        rcases tailMember with eq | eq
        · exact Or.inr (Or.inr (Or.inl ⟨_, _, eq⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, eq⟩)))
    · rw [TcpProtoSpec.SendStream.proj_append]
      exact establishedRx
  have keepCwnd : c.congestion.cwnd.val ≤ c'.congestion.cwnd.val :=
    Nat.le_of_eq (congrArg UScalar.val
      (sameWindow.symm.trans (congrArg (fun g => g.cwnd) congestion).symm))
  have grows : old.cwnd ≤ cv.cwnd := by
    show old.cwnd ≤ c'.congestion.cwnd.val
    rw [oldWindow]; exact keepCwnd
  have bounds : (cubicCaBounds inc.agreed (entries inc.log)).2 ≤
      (cubicCaBounds inc'.agreed (entries inc'.log)).2 := by
    show (cubicCaBounds inc.agreed (entries inc.log)).2 ≤
      (cubicCaBounds inc.agreed (entries inc'.log)).2
    rw [log, TcpLayerTopCubicSync.cubicCaBounds_append_quiet _ _ [.wire (.cwndReduced x.t)]
        (fun e member => by
          rw [List.mem_singleton] at member
          subst member
          exact ⟨fun _ _ => nofun, fun _ _ => nofun, fun _ => nofun⟩),
      TcpLayerTopCubicSync.cubicCaBounds_snoc_congestion_ge _ _ x.t cv old beforeRecord grows,
      show entries inc.log ++ Entry.received x m :: head =
        (entries inc.log ++ [Entry.received x m]) ++ head by simp,
      TcpLayerTopCubicSync.cubicCaBounds_append_quiet _ _ head
        (fun e member => ⟨(quietHead e member).1, (quietHead e member).2.1,
          (quietHead e member).2.2.1⟩)]
    exact TcpLayerTopCubicSync.cubicCaBounds_snoc_received_mono _ _ _ _
  change rowCubicSync c' inc'
  exact TcpLayerTopCubicSync.rowCubicSync_keep (row := c) (inc' := inc') matched.cubic_sync
    (.of_pause (began := began) (by rw [cc, sameCubic])) (fun _ => four) (fun _ => live)
    (fun _ _ => ⟨establishedNew, algorithm, by rw [congestion]; exact quiet2, iss,
      by rw [una]; exact advances.le, keepCwnd, bounds⟩)

#print axioms est_adv_cut_cubic_sync

/-! ## A quiet ACK (SEG.ACK at most SND.UNA) with an ECN-Echo cut -/

open TcpLayerTopCloseArriveUnaSpec (DuplicateFirstGuard) in
/-- **A quiet ACK that is not the native third duplicate ACK starts no fast recovery in the
log** (RFC 5681 section 3.2, RFC 6582 section 3.2): `entersFastRecovery` needs a duplicate ACK
(so SEG.ACK = SND.UNA, `isDuplicateAck_open`), two earlier duplicates and no NewReno recovery
end; the row then counts two duplicates (`cong_sync`), lies past `recover + 1`
(`RowRecovery.newrenoNone`) and outside fast recovery, and the duplicate is duplicate-shaped
(`same_ack_dup_iff`): the native guard of the third duplicate ACK holds, against `hquietc`. -/
theorem not_entersFastRecovery_of_quiet
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState} {x : Rx} {sg : arrive.Seg}
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (hrecov : TcpLayerTopRowRecovery.RowRecovery c inc)
    (hft : HasFourTuple c.state) (hiu : c.send.iss.val < c.send.una.val)
    (hestL : established inc.agreed inc.proto = true)
    (hseg : SegRel sg x.seg) (hact : x.d.action = .process)
    (hack : x.seg.header.flags.ack = true) (hsyn : x.seg.header.flags.syn = false)
    (hquietc : x.seg.header.ack = UInt32.ofNat c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧ DuplicateFirstGuard c sg.window ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false))
    (hnf : c.congestion.recovery ≠ .Fast) :
    entersFastRecovery inc.agreed (entries inc.log) x = false := by
  cases henter : entersFastRecovery inc.agreed (entries inc.log) x with
  | false => rfl
  | true =>
    exfalso
    have hiss : (sndState inc.agreed inc.proto).iss.isSome = true := by
      rw [(hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)).1]; rfl
    unfold entersFastRecovery at henter
    simp only [Bool.and_eq_true, decide_eq_true_eq] at henter
    obtain ⟨⟨⟨hdup, hcnt⟩, hep⟩, hnr⟩ := henter
    change isDuplicateAck inc.agreed inc.proto x = true at hdup
    have hdup' := hdup
    rw [TcpLayerTopDataProcSnd.isDuplicateAck_open _ _ _ hact hack hiss
      (by unfold established at hestL; exact ((Bool.and_eq_true _ _).mp hestL).2) hsyn
      (TcpLayerTopDataProcSnd.isDuplicateAck_noFin hdup)]
      at hdup'
    simp only [Bool.and_eq_true, beq_iff_eq] at hdup'
    have hak : x.seg.header.ack = UInt32.ofNat c.send.una.val := hdup'.1.2.trans env.snd_una
    obtain ⟨htext, hnofin, hflight, hseen, hwin⟩ :=
      (TcpLayerTopDataGeneralGoReactCong.same_ack_dup_iff (bufLaw laws) (runsLaw laws) env
        hmatch0 hft hseg hiu hact hack hsyn hak).mp hdup
    obtain ⟨_, _, _, hge3, hcount_sync, _, _⟩ := hmatch0.cong_sync hft hestL
    have hlt3 : c.congestion.duplicate_acks.val < 3 := by
      by_contra hge
      have := hge3.mp (by omega)
      omega
    have htwo : c.congestion.duplicate_acks.val = 2 := (hcount_sync hlt3).trans hcnt
    have hcov := hrecov.newrenoNone hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
      (Option.isNone_iff_eq_none.mp hnr)
    exact hquietc hak ⟨htext, hflight, ⟨hseen, hwin, hnf, htwo,
      show c.congestion.recover.val < c.send.una.val - 1 by omega⟩, hnofin⟩

#print axioms not_entersFastRecovery_of_quiet

end TcpLayerTopDataArriveOtherGoEceCut
