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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.Fw1JoinGeomCase
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AdvOpenCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.Host.SameAckFields
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.React.Inputs.AdvReactionOkOpenAll
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwAck
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Sync.CrossingRetransSync
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith
import TcpLayer.Effect.Arrive.TakeWindow
import TcpLayer.Effect.Arrive.UpdateWindowScaled
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet segRel_of_take)
open TcpLayerTopDataGeneralGoHost (ackView takeSeg takeSeg_spec go_slice_ack_view_with_retransmit)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep deviceMtu reactionStep_nil reactCall lossSuffix)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk CrossingAckCompatible burstEs tailEs advRest
  go_slice_reads_open_compatible procOut_of_adv)
open TcpLayerTopDataGeneralGoAdvCong (OpenAck headEs open_ack_step adv_open_congestion)
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered entryReaction)
open TcpLayerTopDataGeneralGoSameAckFields (eceBlock eceGuard eceCut SameAckFirst)
open TcpLayerTopDataGeneralGoSameAckCong (quietReaction)
open TcpLayerTopDataGeneralGoReactInputs (routes_of_rel hcap_open adv_reaction_rest_open
  adv_reaction_ok_open_all no_further_reactions)
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (below_of_dgArrival takeSeg_facts)
open TcpLayerTopCloseArrivePeerFin
  (open_data_state_ne open_data_state6 open_data_has_four_tuple open_data_sync_state
   open_data_open_with_state open_data_rowPhase open_data_ack_always_go
   take_general_open_ticked take_general_open_ticked_closed arrivalClock_val)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerStepClock (effNow)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
  (RowRecords deviceMtu LastRecords deviceMtu RecordsInv deviceMtu RowsInvPlus TcpTopInvPlus)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (boardSeqs)
open TcpLayerTopDataArriveQuietInputs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveQuietResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section DischargedSubObligations

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **A row that takes text in fast recovery has its SYN acknowledged**: SND.UNA = ISS only in
SYN-SENT, SYN-RECEIVED, FIN-WAIT-1 and CLOSING (`RowsInv.syn_una_iss_sync`), and the FIN-WAIT-1 row
a CLOSE in SYN-RECEIVED left keeps SYN-RECEIVED's congestion state, outside fast recovery
(`RowReads.fw1_syn_cong`; RFC 5681 section 2: a duplicate ACK needs SND.UNA > ISS). -/
theorem takesText_iss_lt_una_of_fast {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hrec : RowRecords deviceMtu (runsLaw laws) c inc)
    (ht : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (hfast : c.congestion.recovery = .Fast) :
    c.send.iss.val < c.send.una.val := by
  have hft : HasFourTuple c.state := ht.hasFourTuple
  by_contra hge
  have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
  have hfw1 : c.state = .FinWait1 := by
    rcases (hRows.syn_una_iss_sync at_ c hslot hft).2 heq with h0 | h0 | h0 | h0 <;>
      rcases ht with e | e | e <;> rw [e] at h0 <;> first | exact e | cases h0
  exact (hrec.2.1.fw1_syn_cong (Or.inl hfw1) heq).1.not_fast hfast

#print axioms takesText_iss_lt_una_of_fast

open TcpLayerTopDataGeneralGoAdvCongCc (cubicOn_head avoid_tail_zero) in
open TcpLayerTopDataGeneralGoAdvCong (headEs_quiet3 congestionNow_head maxSmss_append_le
  reactionEnd_le_last le_of_round_cases sum_map_le) in
open TcpLayerTopDataGeneralGoSameAckCong (get_at_arrival get_after_arrival index_split) in
open TcpLayerTopDataGeneralGoReactInputs (RecordRepairClause) in
/-- **`RecordRepairClause` for CUBIC (`cubicOn (entries inc.log) = true`)** when `round_end` is
kept or moved to `c.send.max`. -/
theorem record_repair_cubic {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {nw : congestion.Congestion}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hcw : cubicOn (entries inc.log) = true ∨ nw.cwnd.val ≤ c.congestion.cwnd.val)
    (hre : nw.round_end = c.congestion.round_end ∨ nw.round_end = c.send.max)
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296) :
    RecordRepairClause inc.agreed (entries inc.log) x m optRtt optUrg
      ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ := by
  unfold RecordRepairClause
  set cv : CongestionVars := ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ with hcv
  intro tr3 i j s n x0 m0 hi hgi hrep i' hii' hi'j hj hgi' hss x' m' hgj hre_end hy hprem
  set tr := entries inc.log with htr
  set hs : List (Entry Msg) := headEs x.t optRtt optUrg with hhs
  have htr3 : tr3 = tr ++ Entry.received x m :: hs := rfl
  have hjL : j = tr.length := by
    rcases Nat.lt_trichotomy j tr.length with h | h | h
    · have := reactionEnd_le_last tr hs x m j h
      rw [← htr3, hre_end] at this
      rw [htr3, List.length_append, List.length_cons] at this
      omega
    · exact h
    · exfalso
      rw [htr3] at hgj
      obtain ⟨k, rfl⟩ : ∃ k, j = tr.length + 1 + k := ⟨j - tr.length - 1, by omega⟩
      rw [get_after_arrival] at hgj
      rcases (headEs_quiet3 (M := Msg) x.t optRtt optUrg _ (List.mem_of_getElem? hgj)).1 with
        ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  subst hjL
  have hi'L : i' < tr.length := hi'j
  have hiL : i < tr.length := by omega
  have htakeJ : tr3.take tr.length = tr := by rw [htr3]; exact List.take_left' rfl
  have hget' : tr[i']? = some (.sent s n) := by
    rw [htr3, List.getElem?_append_left hi'L] at hgi'; exact hgi'
  have hgetr : tr[i]? = some (.received x0 m0) := by
    rw [htr3, List.getElem?_append_left hiL] at hgi; exact hgi
  have hrep' : repairs inc.agreed (tr.take i) x0 = true := by
    rw [htr3, List.take_append_of_le_length (Nat.le_of_lt hiL)] at hrep; exact hrep
  have hss' : streamSend inc.agreed (proj (tr.take i')) s.seg = true := by
    rw [htr3, List.take_append_of_le_length (Nat.le_of_lt hi'L)] at hss; exact hss
  have hprem' : ∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
      (match e' with
       | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
       | .congestion _ c' =>
           reactionEnd tr i ≤ k →
           ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True) := by
    intro k hk1 hk2 e' he
    have h := hprem k hk1 (by rw [htr3, List.length_append]; simp; omega) e'
      (by rw [htr3, List.getElem?_append_left hk2]; exact he)
    cases e' <;> try exact h
    intro hre' pc' hpc'
    exact h (by rw [htr3, repairHist_reactionEnd_append _ _ _ (by omega)]; exact hre') pc'
      (by rw [htr3, List.take_append_of_le_length (by omega)]; exact hpc')
  obtain ⟨y, hocc, hstay3, -⟩ := hy
  have hstay : ∀ k, i' < k → k ≤ tr.length →
      outstanding (sndState inc.agreed (proj (tr.take k))) y = true := fun k hk1 hk2 => by
    have h := hstay3 k hk1 hk2
    rwa [htr3, List.take_append_of_le_length hk2] at h
  have hout := hstay tr.length hi'L (Nat.le_refl _)
  rw [List.take_of_length_le (Nat.le_refl _)] at hout
  obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat _ _ _ y hU hN hle
    hspan hout
  obtain ⟨⟨pc, hpc, hpcw, -, -⟩, -, -, -, -, -, -, -, -, -, -, -, -, rep⟩ :=
    hm.cong_sync hft hestL
  unfold rowRepairHistory at rep
  dsimp only at rep
  obtain ⟨-, hsum⟩ := rep i x0 m0 hiL hgetr hrep' hprem'
  have old := hsum i' s n hii' hi'L hget' hss' yN h1 h2 hocc hstay
  have hlen0 : (tr ++ Entry.received x m :: hs).length = tr.length + 1 + hs.length := by
    simp only [List.length_append, List.length_cons]; omega
  have hnow0 : congestionNow (tr ++ Entry.received x m :: hs) = some pc := by
    rw [hhs, congestionNow_head]; exact hpc
  have hcub0 : cubicOn (tr ++ Entry.received x m :: hs) = cubicOn tr :=
    cubicOn_head tr x m x.t _ _
  have hA : (nw.round_end.val ≤ yN →
      (((List.range ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv]).length).filter
        (fun k => decide (i' < k ∧ k ≤ ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv]).length - 1))).map
        fun k =>
          match ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv])[k]?,
            congestionNow (((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv]).take k) with
          | some (Entry.congestion _ c0), some pc =>
            if cubicOn (((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv]).take k) = false
            then c0.cwnd - pc.cwnd else 0
          | _, _ => 0).sum = 0) ∧
    (yN < nw.round_end.val →
      (((List.range ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv]).length).filter
        (fun k => decide (i' < k ∧ k ≤ ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv]).length - 1))).map
        fun k =>
          match ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv])[k]?,
            congestionNow (((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv]).take k) with
          | some (Entry.congestion _ c0), some pc =>
            if cubicOn (((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv]).take k) = false
            then c0.cwnd - pc.cwnd else 0
          | _, _ => 0).sum ≤
        maxSmssInRange ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv]) i'
          (((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv]).length - 1)) := by
    refine avoid_tail_zero tr.length (tr ++ Entry.received x m :: hs).length _ i' yN
      c.congestion.round_end.val nw.round_end.val _ _ _ _ (by simp; omega) hi'L
      (by rw [hlen0]; omega) (fun k hk => ?_) (fun k hk1 hk2 => ?_) old
      (maxSmss_append_le tr (Entry.received x m :: hs ++ [Entry.congestion x.t cv]) i' |>.trans
        (by rw [List.append_assoc])) ?_
      (hre.imp (congrArg UScalar.val) (fun h => by rw [h]; exact h2))
    · rw [List.append_assoc, List.getElem?_append_left hk,
        List.take_append_of_le_length (Nat.le_of_lt hk)]; rfl
    · rw [List.getElem?_append_left hk2]
      rcases index_split hk1 with rfl | ⟨j0, rfl⟩
      · rw [get_at_arrival]
      · rw [get_after_arrival]
        rw [hlen0] at hk2
        have hj0 : j0 < hs.length := by omega
        obtain ⟨e, he⟩ : ∃ e, hs[j0]? = some e := ⟨hs[j0], List.getElem?_eq_getElem hj0⟩
        rw [he]
        rcases (headEs_quiet3 (M := Msg) x.t optRtt optUrg _ (List.mem_of_getElem? he)).1 with
          ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, h⟩
        · rfl
        · rfl
        · exact absurd h ((headEs_quiet3 (M := Msg) x.t optRtt optUrg _
            (List.mem_of_getElem? he)).2 _ _)
    · have hgetL : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv])[
          (tr ++ Entry.received x m :: hs).length]? = some (Entry.congestion x.t cv) := by
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have htakeL : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv]).take
          (tr ++ Entry.received x m :: hs).length = tr ++ Entry.received x m :: hs :=
        List.take_left' rfl
      rcases hcw with hcub | hlow
      · simp only [hgetL, htakeL, hnow0, hcub0, hcub, Bool.true_eq_false, ↓reduceIte]
      · simp only [hgetL, htakeL, hnow0]
        split_ifs
        · show nw.cwnd.val - pc.cwnd = 0
          omega
        · rfl
  have hS := le_of_round_cases hA
  rw [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hS
  rw [htr3]
  refine Nat.le_trans (sum_map_le _ _ _ fun k _ => ?_) hS
  generalize congestionNow (((tr ++ Entry.received x m :: hs) ++
    [Entry.congestion x.t cv]).take k) = q
  generalize ((tr ++ Entry.received x m :: hs) ++
    [Entry.congestion x.t cv])[k]? = o
  rcases o with _ | e
  · exact Nat.le_refl _
  · cases e <;> try exact Nat.le_refl _
    rcases q with _ | pc <;> exact Nat.le_refl _

open TcpLayerTopDataGeneralGoAdvCongCc (CcAck cubicOn_head) in
open TcpLayerTopDataGeneralGoAdvCong (adv_ca_acked adv_repair_acked) in
/-- **`AdvReactionOk` for a CUBIC advancing ACK outside fast recovery, in any state with a
four-tuple past ISS**, from the run's facts: the ACK check's congestion step (`hcc`), the new
acknowledgment (`hnew`), the SMSS cap, the RTT witness, the window bound (`hcw_bound`) and
`honce`. The decision `x` is any receive (its CE mark and queue are free). -/
theorem adv_cubic_reaction_ok_frame
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState} {net : Network} {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat}
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hft : HasFourTuple c.state) (hiu : c.send.iss.val < c.send.una.val)
    (hestL : established inc.agreed inc.proto = true)
    (hcub_alg : c.settings.algorithm = .Cubic)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hms : c'.congestion.mss = c.congestion.mss)
    (hss : c'.congestion.ssthresh.val ≤ c.congestion.ssthresh.val)
    (hre : c'.congestion.round_end = c.congestion.round_end ∨ c'.congestion.round_end = c.send.max)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hcap : c.congestion.mss.val ≤ smssCap (tcpLocalConfigOf config.receive_bytes deviceMtu key) net
      inc.agreed (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg))
    (hrtt : ∀ r, optRtt = some r → ReceiveRttWitness inc.agreed (entries inc.log) x r)
    (hcw_bound : c.congestion.cwnd.val < c'.congestion.cwnd.val →
      (c'.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val ∨
        (c.congestion.ssthresh.val < c.congestion.cwnd.val ∧
          c'.congestion.cwnd.val ≤ (cubicCaBounds inc.agreed
            (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg)).2)) ∧
      (c.congestion.ssthresh.val < c.congestion.cwnd.val →
        c'.congestion.cwnd.val ≤ (cubicCaBounds inc.agreed
          (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg)).1))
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
  have hcub : cubicOn (entries inc.log) = true := by
    have h := hmatch0.settings_sync.2.1
    rw [hcub_alg] at h
    exact h
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hspan : c.send.max.val - c.send.una.val < 4294967296 := by have := env.flight_le; omega
  obtain ⟨record, -, hep⟩ := adv_cubic_record (m := m) (optRtt := optRtt)
    (optUrg := optUrg) (nw := c'.congestion) (x := x)
    (tcpLocalConfigOf config.receive_bytes deviceMtu key) net hmatch0 hft hestL hnf hnew (fun _ => hcub) hms hss hcap
    hcw_bound
  refine ⟨adv_ca_acked hmatch0 hft hestL hss0.2.1 hss0.2.2.1 env.una_le_max hspan,
    adv_repair_acked hmatch0 hft hestL hss0.2.1 hss0.2.2.1 env.una_le_max hspan,
    hrtt, fun cv hc => ?_, fun h => absurd h (by simp), fun h => ?_, honce⟩
  · obtain rfl := (Option.some.inj hc).symm
    refine ⟨record,
      adv_record_ca_cubic (x := x) (m := m) (optRtt := optRtt)
        (optUrg := optUrg) (nw := c'.congestion) hmatch0 hft hestL (Or.inl hcub) hre hss0.2.1 hss0.2.2.1
        env.una_le_max hspan,
      fun _ _ _ _ _ _ _ hcub_false => ?_,
      record_repair_cubic (x := x) (m := m) (optRtt := optRtt)
        (optUrg := optUrg) (nw := c'.congestion) hmatch0 hft hestL (Or.inl hcub) hre hss0.2.1 hss0.2.2.1
        env.una_le_max hspan⟩
    exfalso
    have hcub3 : cubicOn (entries inc.log ++ Entry.received x m ::
        headEs x.t optRtt optUrg) = cubicOn (entries inc.log) :=
      cubicOn_head (entries inc.log) x m x.t _ _
    change cubicOn (entries inc.log ++ Entry.received x m ::
        headEs x.t optRtt optUrg) = false at hcub_false
    rw [hcub3, hcub] at hcub_false
    cases hcub_false
  · unfold repairs at h
    rw [hep] at h
    cases h

#print axioms adv_cubic_reaction_ok_frame

open TcpLayerTopDataGeneralGoAdvCongCc (CcAck) in
/-- `adv_cubic_reaction_ok_frame` from the ACK check's congestion step `hcc` (`ccAck_frame`). -/
theorem adv_cubic_reaction_ok_core
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState} {net : Network} {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat}
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hft : HasFourTuple c.state) (hiu : c.send.iss.val < c.send.una.val)
    (hestL : established inc.agreed inc.proto = true)
    (hcub_alg : c.settings.algorithm = .Cubic)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hcc : CcAck c.settings.algorithm c.congestion c'.congestion c.send.una.val c.send.max.val)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hcap : c.congestion.mss.val ≤ smssCap (tcpLocalConfigOf config.receive_bytes deviceMtu key) net
      inc.agreed (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg))
    (hrtt : ∀ r, optRtt = some r → ReceiveRttWitness inc.agreed (entries inc.log) x r)
    (hcw_bound : c.congestion.cwnd.val < c'.congestion.cwnd.val →
      (c'.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val ∨
        (c.congestion.ssthresh.val < c.congestion.cwnd.val ∧
          c'.congestion.cwnd.val ≤ (cubicCaBounds inc.agreed
            (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg)).2)) ∧
      (c.congestion.ssthresh.val < c.congestion.cwnd.val →
        c'.congestion.cwnd.val ≤ (cubicCaBounds inc.agreed
          (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg)).1))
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
  obtain ⟨hms, hss, hre⟩ := ccAck_frame hcc
  exact adv_cubic_reaction_ok_frame hmatch0 env hft hiu hestL hcub_alg hnf hms
    hss hre hnew hcap hrtt hcw_bound honce

#print axioms adv_cubic_reaction_ok_core

open TcpLayerArrive (bind_ok_inv ok_inj) in
theorem take_window_rk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E} {p u a w : U64}
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok d) :
    d.now = x.now ∧ d.send.iss = x.send.iss ∧ d.send.una = x.send.una ∧
    (d.send.window ≠ 0#u64 →
      d.retrans = x.retrans ∧ d.outstanding_since = x.outstanding_since) ∧
    (x.send.una.val ≤ x.send.iss.val →
      { d.retrans with probe_since := seq.FAR } = { x.retrans with probe_since := seq.FAR } ∧
      d.outstanding_since = x.outstanding_since) := by
  match (TcpEffect.take_window_effect iR iM eR eM x p u a w d).mp h with
  | .matched (self1 := y) (update_ok := hy) .. =>
    obtain rfl := ok_inj (hy.symm.trans (TcpEffect.update_window_scaled_eq iR iM eR eM x p a w))
    have kept : (TcpEffect.updateWindowScaled x p a w).now = x.now ∧
        (TcpEffect.updateWindowScaled x p a w).send.iss = x.send.iss ∧
        (TcpEffect.updateWindowScaled x p a w).send.una = x.send.una ∧
        (TcpEffect.updateWindowScaled x p a w).retrans = x.retrans ∧
        (TcpEffect.updateWindowScaled x p a w).outstanding_since = x.outstanding_since := by
      dsimp only [TcpEffect.updateWindowScaled]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨clock, iss, una, retrans, outstanding⟩ := kept
    exact ⟨clock, iss, una, fun _ => ⟨retrans, outstanding⟩,
      fun _ => ⟨by rw [retrans], outstanding⟩⟩
  | .shrunk_nonzero (self1 := y) (update_ok := hy) .. =>
    obtain rfl := ok_inj (hy.symm.trans (TcpEffect.update_window_scaled_eq iR iM eR eM x p a w))
    have kept : (TcpEffect.updateWindowScaled x p a w).now = x.now ∧
        (TcpEffect.updateWindowScaled x p a w).send.iss = x.send.iss ∧
        (TcpEffect.updateWindowScaled x p a w).send.una = x.send.una ∧
        (TcpEffect.updateWindowScaled x p a w).retrans = x.retrans ∧
        (TcpEffect.updateWindowScaled x p a w).outstanding_since = x.outstanding_since := by
      dsimp only [TcpEffect.updateWindowScaled]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨clock, iss, una, retrans, outstanding⟩ := kept
    exact ⟨clock, iss, una, fun _ => ⟨retrans, outstanding⟩,
      fun _ => ⟨by rw [retrans], outstanding⟩⟩
  | .shrunk_zero (self1 := y) (update_ok := hy) (zwp_ok := h) .. =>
    obtain rfl := ok_inj (hy.symm.trans (TcpEffect.update_window_scaled_eq iR iM eR eM x p a w))
    have kept : (TcpEffect.updateWindowScaled x p a w).now = x.now ∧
        (TcpEffect.updateWindowScaled x p a w).send.iss = x.send.iss ∧
        (TcpEffect.updateWindowScaled x p a w).send.una = x.send.una ∧
        (TcpEffect.updateWindowScaled x p a w).retrans = x.retrans ∧
        (TcpEffect.updateWindowScaled x p a w).outstanding_since = x.outstanding_since := by
      dsimp only [TcpEffect.updateWindowScaled]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨clock, iss, una, retrans, outstanding⟩ := kept
    obtain ⟨_, run, fields, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_frame_spec iR iM eR eM
      (TcpEffect.takeWindowWithWindow (TcpEffect.updateWindowScaled x p a w) 0#u64)
    have result := ok_inj (h.symm.trans run)
    refine ⟨by rw [result, fields]; exact clock, by rw [result, fields]; exact iss,
      by rw [result, fields]; exact una, fun nonzero => ?_, fun unacked => ?_⟩
    · rw [result, fields] at nonzero
      exact absurd rfl nonzero
    · obtain ⟨_, beforeSyn, -⟩ :=
        TcpLayerTopCloseArriveSyncSpec.zwp_acked_before_syn_ack iR iM eR eM
          (TcpEffect.takeWindowWithWindow (TcpEffect.updateWindowScaled x p a w) 0#u64)
          (by change (TcpEffect.updateWindowScaled x p a w).send.una.val ≤
            (TcpEffect.updateWindowScaled x p a w).send.iss.val; rw [una, iss]; exact unacked)
      rw [beforeSyn] at h
      rw [← ok_inj h]
      exact ⟨by
        change { (TcpEffect.updateWindowScaled x p a w).retrans with probe_since := seq.FAR } =
          { x.retrans with probe_since := seq.FAR }
        rw [retrans], outstanding⟩

/-- A processed ACK that leaves SND.UNA unchanged preserves the stall
before SYN acknowledgment. After SYN acknowledgment, it restarts the stall
when either send window is zero, as RFC 9293 section 3.8.6.1 requires.
Before SYN acknowledgment the receive clears the inactive probe clock when
the resulting send window is zero. -/
theorem same_ack_retrans_sync_row {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {rs : List (Entry Msg)}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hft : HasFourTuple c.state) (hntw : c.state ≠ .TimeWait)
    (hiu : c.send.iss.val ≤ c.send.una.val) (hum : c.send.una.val ≤ c.send.max.val)
    (hflight : c.send.max.val - c.send.una.val ≤ 1073741826)
    (huna : c'.send.una = c.send.una) (hmax : c'.send.max = c.send.max)
    (hidle : c'.idle = c.idle)
    (hsa1 : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked =
      decide (c.send.iss.val < c.send.una.val))
    (huna1 : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c.send.una.val)
    (hzw1 : zeroWindowRegime inc.agreed (inc.proto ++ [.received x]) =
      (decide (c.send.iss.val < c.send.una.val) && decide (c'.send.window = 0#u64)))
    (hack_x : x.seg.header.flags.ack = true) (hsyn_x : x.seg.header.flags.syn = false)
    (hact_x : x.d.action = .process) (hxt : x.t = c.now.val)
    (hrs : ∀ e ∈ rs, ReactEntry e)
    (hzero : c.send.iss.val < c.send.una.val →
      (c.send.window = 0#u64 ∨ c'.send.window = 0#u64) →
      c'.retrans.una_since = c.now ∧ c'.retrans.probe_since = seq.FAR ∧
      c'.retrans.r1_advised = false ∧ c'.outstanding_since = c.now)
    (hnz : c.send.window ≠ 0#u64 → c'.send.window ≠ 0#u64 →
      c'.retrans = c.retrans ∧ c'.outstanding_since = c.outstanding_since)
    (hpreSyn : c.send.una.val ≤ c.send.iss.val →
      c'.retrans.una_since = c.retrans.una_since ∧
      c'.retrans.r1_advised = c.retrans.r1_advised ∧
      c'.outstanding_since = c.outstanding_since ∧
      (c'.send.window = 0#u64 → c'.retrans.probe_since = seq.FAR)) :
    Fld.retrans_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m :: rs)) := by
  dsimp only [Fld.holds]
  intro _ hfl'
  have hfl : c.send.una.val < c.send.max.val := by rwa [huna, hmax] at hfl'
  let y := UInt32.ofNat c.send.una.val
  have hy' : UInt32.ofNat c'.send.una.val = y := by rw [huna]
  have hss0 := hm.snd_sync hft (Nat.lt_of_le_of_lt hiu hfl)
  have hsa0 : (sndState inc.agreed (proj (entries inc.log))).synAcked =
      decide (c.send.iss.val < c.send.una.val) := hss0.2.2.2.1
  have hbaseUna : (sndState inc.agreed (proj (entries inc.log))).una = y := hss0.2.1
  have hout0 : outstanding (sndState inc.agreed (proj (entries inc.log))) y = true := by
    change outstanding (sndState inc.agreed inc.proto) y = true
    exact TcpLayerTopFrame.outstanding_una_of _ _ _ (by rw [hss0.1]; rfl)
      hss0.2.1 hss0.2.2.1 hfl hflight
  have huna1' : (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una = y := huna1
  obtain ⟨hiss1, hnxt1⟩ :=
    TcpLayerTopDataGeneralGoHost.sndState_snoc_rx_iss_nxt inc.agreed (proj (entries inc.log)) x
  have hout1 : outstanding (sndState inc.agreed (proj (entries inc.log) ++ [.received x])) y = true := by
    unfold outstanding at hout0 ⊢
    rw [hiss1, hnxt1, huna1']
    rw [hbaseUna] at hout0
    exact hout0
  have hzw0_eq : zeroWindowRegime inc.agreed (proj (entries inc.log)) =
      (decide (c.send.iss.val < c.send.una.val) && decide (c.send.window = 0#u64)) := by
    by_cases acked : c.send.iss.val < c.send.una.val
    · have hzw :=
        zeroWindowRegime_of_row_snd_sync (lwB := lwB) (lwE := lwE) (l := l) (nm := nm)
          hm.snd_sync hft hntw acked hum
      change zeroWindowRegime inc.agreed (proj (entries inc.log)) = _ at hzw
      simpa only [decide_eq_true acked, Bool.true_and] using hzw
    · unfold zeroWindowRegime
      simp only [hsa0, decide_eq_false acked, Bool.false_and]
  have hzw1_eq : zeroWindowRegime inc.agreed (proj (entries inc.log ++ [Entry.received x m])) =
      (decide (c.send.iss.val < c.send.una.val) && decide (c'.send.window = 0#u64)) := by
    rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx]
    exact hzw1
  have hentries : entries (procInc inc (Entry.received x m :: rs)).log =
      (entries inc.log ++ [Entry.received x m]) ++ rs := by
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries]; simp
  have hagreed : (procInc inc (Entry.received x m :: rs)).agreed = inc.agreed := rfl
  have hout1' : outstanding (sndState inc.agreed (proj (entries inc.log ++ [Entry.received x m]))) y = true := by
    rwa [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx]
  obtain ⟨hstall_rs, hprobe_rs⟩ :=
    retrans_obs_append_quiet inc.agreed (entries inc.log ++ [Entry.received x m]) rs y hrs hout1'
  obtain ⟨_, hstall_rx, _, _, _⟩ :=
    TcpLayerTopDataProcRetransObs.retrans_obs_snoc_received inc.agreed (entries inc.log) x m
  rw [hagreed, hentries, hy']
  by_cases hz : c.send.iss.val < c.send.una.val ∧
      (c.send.window = 0#u64 ∨ c'.send.window = 0#u64)
  · obtain ⟨huna_s, hprobe_s, hr1_s, hos_s⟩ := hzero hz.1 hz.2
    have hzeroNow : (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
        zeroWindowRegime inc.agreed (proj (entries inc.log ++ [Entry.received x m]))) = true := by
      rw [hzw0_eq, hzw1_eq]
      rcases hz.2 with h0 | h1
      · simp [hz.1, h0]
      · simp [hz.1, h1]
    have hzw : (x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
          zeroWindowRegime inc.agreed (proj (entries inc.log ++ [Entry.received x m])))) = true := by
      rw [hack_x, hact_x, hzeroNow]; rfl
    rw [hstall_rs, hprobe_rs, hstall_rx y,
      TcpLayerTopInv.rtoProbeSince_snoc_received_zw inc.agreed (entries inc.log) x m y hzw]
    rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx] at hzeroNow
    simp only [hout1, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      hack_x, hact_x, beq_self_eq_true, Bool.true_and, hzeroNow, Bool.or_true]
    refine ⟨by rw [huna_s, hxt], fun _ => by rw [hos_s, huna_s], fun _ => by rw [hprobe_s]; simp,
      fun hr1 => by rw [hr1_s] at hr1; cases hr1⟩
  · have hzeroNow : (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
        zeroWindowRegime inc.agreed (proj (entries inc.log ++ [Entry.received x m]))) = false := by
      rw [hzw0_eq, hzw1_eq]
      by_cases acked : c.send.iss.val < c.send.una.val
      · have noZero : ¬ (c.send.window = 0#u64 ∨ c'.send.window = 0#u64) :=
          fun zero => hz ⟨acked, zero⟩
        simp only [not_or] at noZero
        simp [acked, noZero.1, noZero.2]
      · simp [acked]
    have kept : c'.retrans.una_since = c.retrans.una_since ∧
        c'.retrans.r1_advised = c.retrans.r1_advised ∧
        c'.outstanding_since = c.outstanding_since ∧
        (c'.send.window = 0#u64 →
          rtoProbeSince inc.agreed ((entries inc.log ++ [Entry.received x m]) ++ rs) y =
            (if c'.retrans.probe_since = seq.FAR then none else some c'.retrans.probe_since.val)) := by
      by_cases acked : c.send.iss.val < c.send.una.val
      · have hw0 : c.send.window ≠ 0#u64 := fun zero => hz ⟨acked, Or.inl zero⟩
        have hw1 : c'.send.window ≠ 0#u64 := fun zero => hz ⟨acked, Or.inr zero⟩
        obtain ⟨same, outstanding⟩ := hnz hw0 hw1
        exact ⟨congrArg conn.RetransLimits.una_since same, congrArg conn.RetransLimits.r1_advised same,
          outstanding, fun zero => (hw1 zero).elim⟩
      · obtain ⟨stall, advice, outstanding, probe⟩ := hpreSyn (Nat.le_of_not_gt acked)
        refine ⟨stall, advice, outstanding, fun zero => ?_⟩
        rw [probe zero]
        simp only [↓reduceIte]
        apply TcpLayerTopHandshakeSynSentCrossingSync.rtoProbeSince_none_syn_unacked
        rw [TcpLayerTopDataRfc.proj_append, TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx,
          TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _
            (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hrs)]
        exact hsa1.trans (decide_eq_false acked)
    obtain ⟨stall, advice, outstanding, probe⟩ := kept
    have huna_ne_false : ((sndState inc.agreed (proj (entries inc.log))).una !=
        (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una) = false := by
      rw [huna1', hbaseUna]; exact bne_self_eq_false _
    have hret0 := hm.retrans_sync hft hfl
    rw [hstall_rs, hstall_rx y]
    rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx] at hzeroNow
    simp only [hout1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hack_x, hact_x,
      beq_self_eq_true, Bool.true_and, hzeroNow, huna_ne_false, Bool.false_or]
    refine ⟨by rw [stall]; exact hret0.1,
      fun hon => by rw [outstanding, stall]; exact hret0.2.1 (hidle.symm.trans hon),
      probe, fun hr1 hrep' => ?_⟩
    rw [advice] at hr1
    have hrep1 := (TcpLayerTopDataProcSnd.settings_observers_snoc_process_open inc.agreed
      tcpEndpointConfig (entries inc.log) x m hact_x hsyn_x hm.not_ended).2.2.2.2.2.1
    have hrep2 : reportsOn tcpEndpointConfig ((entries inc.log ++ [Entry.received x m]) ++ rs) =
        reportsOn tcpEndpointConfig (entries inc.log ++ [Entry.received x m]) := by
      unfold reportsOn settingsNow
      rw [Settings.read_append]
      apply congrArg Settings.reports
      apply Settings.read_of_noSettings
      intro e he
      rcases hrs e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
    rw [hrep2, hrep1] at hrep'
    obtain ⟨k, t, hstall, hreach, hget⟩ := hret0.2.2.2 hr1 hrep'
    have hk0 : k < (entries inc.log).length := hstall.elim (·.1) (·.1)
    have hk_lt1 : k < (entries inc.log ++ [Entry.received x m]).length :=
      Nat.lt_trans hk0 (by simp)
    have zw0 := (Bool.or_eq_false_iff.mp hzeroNow).1
    have zw1 := (Bool.or_eq_false_iff.mp hzeroNow).2
    have heo : earliestOutstanding inc.agreed (proj (entries inc.log ++ [Entry.received x m])) =
        earliestOutstanding inc.agreed (proj (entries inc.log)) := by
      rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx]
      unfold earliestOutstanding
      dsimp only
      rw [hiss1, hnxt1, huna1', hbaseUna]
    have horigin : deferredRtoOrigin inc.agreed (entries inc.log ++ [Entry.received x m]) =
        deferredRtoOrigin inc.agreed (entries inc.log) :=
      TcpLayerTopInv.deferredRtoOrigin_snoc_received_keep _ _ x m heo (by
        rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx, zw0, zw1]; simp)
    have hstalled : stalledSince inc.agreed (entries inc.log ++ [Entry.received x m]) y =
        stalledSince inc.agreed (entries inc.log) y := by
      rw [hstall_rx y]
      simp only [hout1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hack_x, hact_x,
        beq_self_eq_true, Bool.true_and, hzeroNow, huna_ne_false, Bool.false_or]
    have one := TcpLayerTopRowRecovery.sameR1Stall_snoc_win (e := Entry.received x m)
      (fun _ => by rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx, huna1', hbaseUna])
      (fun _ => by rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx]; exact hout1)
      (fun _ _ _ _ _ => by rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx]; exact ⟨zw0, zw1⟩)
      (fun pos => by
        refine ⟨?_, ?_⟩
        · unfold earliestRtoPosition at pos ⊢
          rw [heo, horigin]; exact pos
        · unfold ordinaryRtoStallSince
          rw [horigin, hstalled])
      hstall
    refine ⟨k, t, ?_, ?_, ?_⟩
    · exact TcpLayerTopTimersTickRtoRmiLog.sameR1Stall_append_stallQuiet inc.agreed _ rs y k
        (fun e he => by
          refine ⟨?_, fun _ _ h => ?_, fun _ _ h => ?_, fun _ _ _ h => ?_⟩
          · exact react_nonTxRx (hrs e he)
          all_goals
            rcases hrs e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
              cases h)
        hout1' one
    · rw [List.take_append_of_le_length (Nat.le_of_lt hk_lt1),
        List.take_append_of_le_length (Nat.le_of_lt hk0)]
      exact hreach
    · rw [List.getElem?_append_left hk_lt1, List.getElem?_append_left hk0]
      exact hget

/-- The quiet same-ACK slice of `other_go`'s dispatcher (an ACK below SND.UNA, or SEG.ACK = SND.UNA
that is not the third duplicate ACK): the ACK advances nothing, and an ACK at SND.UNA is not the
third duplicate ACK. -/
theorem quiet_slice_noadv_guard {c : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {ack : U64}
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment) (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (whichAck : ack.val < c.send.una.val ∨
      (arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
        ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
          TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
          ((sg.flags &&& arrive.FIN) != 0#u8) = false))) :
    lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false ∧
      (arv.segment.header.ack = UInt32.ofNat c.send.una.val →
        ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
          TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
          ((sg.flags &&& arrive.FIN) != 0#u8) = false)) := by
  have nonAdvancingOld (old : ack.val < c.send.una.val) :
      lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false := by
    have limit : c.send.una.val < 2 ^ 62 := by
      rw [← show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide]
      exact Nat.lt_of_le_of_lt env.una_le_max env.max_lim
    obtain ⟨lifted, run, value⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack limit)
    rw [hlift] at run
    obtain rfl := TcpLayerArrive.ok_inj run
    rw [value] at old
    rw [hseg.ack, TcpLayerArrive.lt32_nat, decide_eq_false_iff_not]
    simp only [TcpLayerArrive.ofNat32]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist at old
    split at old <;> omega
  have hnoadv := whichAck.elim nonAdvancingOld
    (fun same => TcpLayerTopDataGeneralGo.not_lt32_of_eq same.1)
  refine ⟨hnoadv, ?_⟩
  intro same
  rcases whichAck with old | ⟨_, quiet⟩
  · obtain ⟨lifted, run, _, exactAck⟩ :=
      TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
    rw [hlift] at run
    have positionEq : ack = c.send.una :=
      (TcpLayerArrive.ok_inj run).trans (exactAck.mp same)
    exact ((Nat.ne_of_lt old) (congrArg UScalar.val positionEq)).elim
  · exact quiet

end DischargedSubObligations

#print axioms record_repair_cubic
section RunVerdict

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The run of an arrival outside the receive window is the run with `ce = false`
(`TcpEffect.arrive_open_general_with_ce_unaccepted`): the receive test does not accept it. -/
theorem run_ce_false {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs) {sg : arrive.Seg} {seg : Segment} (hseg : SegRel sg seg)
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ce : Bool} {reply : arrive.Reply} {c' : conn.Conn B E}
    (hrst : seg.header.flags.rst = false) (hsyn : seg.header.flags.syn = false)
    (hack : seg.header.flags.ack = true)
    (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c seg false) (hout : TcpLayerTopDataGeneralRx.rxInWin c seg = false)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len false =
      ok (reply, c') := by
  obtain ⟨hpass, hAcc⟩ := TcpLayerTopDataGeneralGo.go_checks_any lwB lwE env hseg hsyn hverd
  have hfl : seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  obtain ⟨L, W, isAcc, -, -, -, -, hL, hW, hacc, -⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail_shape iR iM eR eM c sg bytes sack sack_len ce
      reply c' c2 hrun hr' hpass hsyn' hack' hgo
  have hA : isAcc = false := (hAcc L W isAcc hL hW hacc).trans hout
  subst hA
  rw [← TcpEffect.arrive_open_general_with_ce_unaccepted iR iM eR eM hL hW hacc]
  exact hrun

#print axioms run_ce_false

/-- **The run and verdict of an accepted arrival with `TailGeometry`, or of one outside the window
under the zero-window allowance**: accepted, the run itself; outside the window, `ActionOk` forces
RCV.WND = 0 (`outsideWindow_zeroWindow_of_actionOk`), so no FIN is retained and the run is the one
with `ce = false` (`run_ce_false`, RFC 3168 section 6.1.5: the CE mark of an unacceptable segment
is not taken). -/
theorem run_of_verdict_case {net : TcpProtoSpec.Network}
    {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hverdCase : (rxVerd c arv.segment = .accept ∧
        TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg) ∨
      rxVerd c arv.segment = .outsideWindow) :
    ∃ ce0 : Bool,
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce0 =
          ok (arrive.Reply.None, c') ∧
      (ce0 = true → arv.ce = true) ∧
      (arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce0 = true) ∧
      TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce0 ∧
      TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg := by
  rcases hverdCase with ⟨hacc, geom⟩ | hout
  · exact ⟨ce, hrun, hce, fun h0 _ => hce_back h0, Or.inl hacc, geom⟩
  · obtain ⟨hw0, hseqz⟩ := outsideWindow_zeroWindow_of_actionOk (config := config) (key := key)
      env c.now.val bts arv false [] none (hact false [] none) hout hrst hsyn hack
    have hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment false :=
      Or.inr ⟨hout, rfl, hw0, hseqz⟩
    have hnoKept : ¬ TcpLayerArrive.KeptFin c := by
      have hw := hw0
      unfold TcpLayerTopDataGeneralRx.rxRcvWnd at hw
      change ¬ (c.recv.next.val ≤ c.recv_cold.early_fin.val ∧
        c.recv_cold.early_fin.val < c.recv.edge.val)
      omega
    exact ⟨false, run_ce_false env hseg hrst hsyn hack hverd
        (TcpLayerTopDataGeneralRx.rxInWin_of_outside hout) hgo hrun,
      (fun h0 => by cases h0), (fun _ hv => by rw [hout] at hv; cases hv), hverd, Or.inl hnoKept⟩

#print axioms run_of_verdict_case

end RunVerdict
end TcpLayerTopDataArriveQuietResidual
