import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckBoard
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Iff
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.RecordBounds
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Congestion
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Burst.ProcRxReactBurstOk
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.Row.Sack.Merge.SackLostOfEdge
import TcpLayer.Lemmas.Row.Sack.Native.IngestSackBlocksHist
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Seq.Constants

/-! # TcpLayerTopDataGeneralGoReactCong: the SACK entry step on the same-ACK slice -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc TcpLayerTopDataRfcReact TcpLayerTopDataRfcReactTrace
  TcpLayerTopDataRfcLossHost
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoReactCong

section SameAckBounds
open TcpProtoSpec.HostForm
open TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralClassify (OpenEnv)
open TcpLayerTopDataGeneralRxBridge (SegRel)
variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopCloseArriveUnaSpec in
open TcpLayerTopDataGeneralGoReact (ReactionStep lossSuffix) in
/-- The loss reaction of a same-ACK arrival whose SACK check enters fast
recovery (RFC 6675 section 5: `IsLost(SND.UNA + 1)` on the scoreboard; the
recovery state changes, `hentered`), with or without a `<FIN>` (the SACK check reads no
FIN; a `<FIN>` is no duplicate ACK, so `hquiet` is read only without one): the loss of the octet at SND.UNA, the
congestion record of the values the ACK check left, and `cwndReduced` when
`reduced`, keep the endpoint rules after the receive and its optional urgent
report. The congestion step is the loss detection's (RFC 5681 equation (4)),
read from `same_ack_record_bounds`. Any of the six open states (`OpenEnv.state`):
with data in flight our FIN, if sent, is not acknowledged (`state_sync`; in
FIN-WAIT-2 SND.UNA = SND.MAX, `hfw2`, which `TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max`
gives, so the SACK check cannot enter recovery there), so `cwndReduced` keeps
the rules in LAST-ACK too (RFC 9293 section 3.10.7.4 closes only once our FIN
is acknowledged). The SACK agreement and RFC 6675
`IsLost (SND.UNA)` after the receive come from the scoreboard the ACK check
leaves against the history of the log
(`ack_board`, `sack_lost_of_edge`), read
with the row's scoreboard clause `hsc`, its `agreed_sack_sync`, the decoded
options `hrep` and the SACK arguments the dispatch passes (`hsackArg`: the
decoded blocks, or none when SACK is off or the segment carries no block,
`arrive_open_with`). Named: `hsmssCap`; and `hrtoStrict` (a
post-RTO recovery point lies above SND.UNA), `hnewrenoNone` (no NewReno
recovery end only once SND.UNA is past `recover + 1`). CUBIC's cwnd is at most ssthresh
after the entry (`SameAckSackEntry`: `enter_sack_recovery` sets cwnd to ssthresh, and the
successive-loss cap and the ECN-Echo clamp only lower it). -/
theorem same_ack_sack_entry_step (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 : conn.Conn B E} {inc : Inc Msg}
    {rs0 : ReceiveState} {x : Rx} {m : RecvMore} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hiu : c.send.iss.val < c.send.una.val)
    (hfw2 : c.state = .FinWait2 → c.send.una = c.send.max)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hseg : SegRel seg x.seg)
    (hact : x.d.action = .process)
    (hack : x.seg.header.flags.ack = true) (hsyn : x.seg.header.flags.syn = false)
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hquiet : x.seg.header.flags.fin = false →
      ¬ (seg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        DuplicateFirstGuard c seg.window))
    (hentered : c2.congestion.recovery ≠ c.congestion.recovery)
    (htime : ∀ y ∈ entries inc.log, y.time ≤ x.t)
    (reduced : Bool) (optUrg : Option Nat)
    (hsc : TcpLayerTopRowSack.RowSackCong lwE c inc)
    {ds : fictionet_proto_tcp.segment.Summary} (hrep : TcpSegmentRfc.Rep ds x.seg.options)
    (hsackArg : (sack = ds.sack ∧ sack_len = ds.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ ds.sack_len = 0#u8)))
    (hsmssCap : c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf rb deviceMtu key) net inc.agreed (entries inc.log ++ [Entry.received x m]))
    (hrtoStrict : rtoRecoveryPoint inc.agreed (entries inc.log) ≠ none →
      c.send.una.val ≤ c.congestion.recover.val)
    (hnewrenoNone : newRenoRecoveryEnd inc.agreed (entries inc.log) = none →
      c.congestion.recover.val + 1 < c.send.una.val) :
    ReactionStep deviceMtu rb key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
      (lossSuffix c c2 x.t reduced) := by
  intro offer handed cookie htr hnp
  have hft : HasFourTuple c.state := by rcases env.state with h | h | h | h | h | h <;> rw [h] <;> trivial
  have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
    have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
    rw [hss.2.2.2.1]; exact decide_eq_true hiu
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hsynA]; rfl
  -- the loss reaction's congestion values
  obtain ⟨pc, hpc, hpcw, hpss, hpsm, hmss2, hcase⟩ :=
    same_ack_record_bounds lwB lwE env hm hiu hgo hseg hact hack hsyn
      (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) (fun _ hf => hquiet hf)
  obtain ⟨enone, ecover, eflight, hevidence, -, -, ess, ecw, ecap⟩ :=
    hcase.resolve_left (fun q => hentered q.1)
  -- the log after the receive and the optional report
  let rxLog := entries inc.log ++ [Entry.received x m]
  have hsplit : entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n))) = rxLog ++ (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n))) := by
    simp [rxLog]
  obtain ⟨hpProj, -, hpEp, hpRto, hpCong, hpAlg⟩ :=
    TcpLayerTopDataGeneralGo.urgent_report_loss_prefix inc.agreed rxLog x.t optUrg
  have hrxProj : proj rxLog = inc.proto ++ [.received x] :=
    TcpLayerTopDataRfcRx.proj_snoc_received _ _ _
  have hproj : proj (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n)))) = inc.proto ++ [.received x] := by
    rw [hsplit, hpProj, hrxProj]
  have hended : ended (inc.proto ++ [.received x]) = false := by
    rw [TcpLayerTopHandshakePreEstRxTrace.ended_snoc_rx, hm.not_ended]; simp [hact]
  have hawait : awaitingRstClose (inc.proto ++ [.received x]) = false := by
    rw [TcpLayerTopHandshakePreEstRxTrace.awaitingRstClose_snoc_rx, hact]; rfl
  have habort : pendingAbort inc.agreed (inc.proto ++ [.received x]) = false :=
    TcpLayerTopHandshakePreEstRxTrace.pendingAbort_snoc_rx _ _ _
  have htime' : ∀ y ∈ entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n))), y.time ≤ x.t := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact htime y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Nat.le_refl _
    cases optUrg with
    | none => cases hy
    | some n =>
      rw [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at hy
      rw [hy]; exact Nat.le_refl _
  -- the send state after the receive
  have hack_una : x.seg.header.ack = (sndState inc.agreed inc.proto).una := hak.trans env.snd_una.symm
  have hun := TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x (TcpLayerTopDataGeneralGo.not_lt32_of_eq hack_una)
  have hnew : acksNew inc.agreed inc.proto x = false := by
    unfold acksNew; rw [hun, TcpProtoSpec.SendStream.lt32_self]
  have hiss : (sndState inc.agreed inc.proto).iss.isSome = true := by
    have hlt : c.send.iss.val < c.send.max.val := Nat.lt_of_le_of_lt env.iss_le_una eflight
    rw [(hm.snd_sync hft hlt).1]; rfl
  have hs : (sndState inc.agreed (inc.proto ++ [.received x])).iss.isSome = true ∧
      (sndState inc.agreed (inc.proto ++ [.received x])).nxt = UInt32.ofNat c.send.max.val := by
    rw [TcpLayerTopDataUserHelpers.sndState_snoc]
    unfold sndStep
    simp only
    split
    · exact ⟨hiss, env.snd_nxt⟩
    · split <;> exact ⟨hiss, env.snd_nxt⟩
  have hdiff : (UInt32.ofNat c.send.max.val - UInt32.ofNat c.send.una.val).toNat =
      c.send.max.val - c.send.una.val :=
    TcpLayerTopDataProcPos.ofNat32_sub_toNat env.una_le_max (by have := env.flight_le; omega)
  have hunaAfter : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c.send.una.val := hun.trans env.snd_una
  have hol : outstanding (sndState inc.agreed (inc.proto ++ [.received x]))
      (UInt32.ofNat c.send.una.val) = true := by
    exact TcpLayerTopDataUserHelpers.outstanding_una_true _ _ _ hs.1 hunaAfter hs.2 eflight
      env.flight_le
  -- our FIN, if sent, is not acknowledged after the receive: no TIME-WAIT, and
  -- LAST-ACK still waits for it
  have hnotFw2 : c.state ≠ .FinWait2 := by
    intro h
    have hum := hfw2 h
    rw [hum] at eflight
    exact Nat.lt_irrefl _ eflight
  have hofaEq : ourFinAcked inc.agreed (inc.proto ++ [.received x]) =
      ourFinAcked inc.agreed inc.proto := by
    unfold ourFinAcked
    rw [TcpLayerTopCloseArriveOpenFinRfc.ourFinSeq_snoc_received_open, hunaAfter, env.snd_una]
  have hofa : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = false := by
    rw [hofaEq, (hm.state_sync hft).2.2.2]
    rcases env.state with h | h | h | h | h | h <;> rw [h] at hnotFw2 ⊢
    exact absurd rfl hnotFw2
  have hla : lastAck inc.agreed (inc.proto ++ [.received x]) = true →
      ourFinAcked inc.agreed (inc.proto ++ [.received x]) = false := fun _ => hofa
  have htw : timeWait inc.agreed (inc.proto ++ [.received x]) = false := by
    simp only [timeWait, hofa, Bool.and_false, Bool.false_and]
  -- the SACK history after the receive and `IsLost (SND.UNA)` on it
  have hspan : c.send.max.val - c.send.una.val < 2147483648 := by
    have := env.flight_le; omega
  obtain ⟨_, lifted, _, same⟩ := TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg
    (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak)
  rw [same.mp hak] at lifted
  have hatUna : max c.send.una.val c.send.una.val = c.send.una.val := Nat.max_self _
  obtain ⟨hinv2, hok2⟩ := ack_board (m := m) env hm hsc hrep hsackArg hgo lifted
    (.of_una_le hiu (Nat.le_refl _) env.una_le_max) hact hack (by rw [hatUna]; exact hunaAfter)
  rw [hatUna] at hinv2 hok2
  have hcongRx : congestionNow rxLog = some pc := by
    show congestionNow (entries inc.log ++ [Entry.received x m]) = some pc
    rw [TcpLayerTopDataProcSnd.congestionNow_snoc_rx, hpc]
  -- loss evidence is established below from `hevidence` (either SACK dup-ACK count or SACK IsLost)
  have hflightLog : flightSize inc.agreed (inc.proto ++ [.received x]) =
      c.send.max.val - c.send.una.val := by
    unfold flightSize
    simp only [hs.1, ite_true, hs.2, hunaAfter]
    exact hdiff
  -- outside a loss episode and a post-RTO recovery point
  obtain ⟨_, _, _, _, _, hrec, _, _, ⟨hrto, _⟩, _, _, hhistory⟩ := hm.cong_sync hft hestL
  have hno_episode : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
    cases h : (lossEpisode inc.agreed (entries inc.log)).1 with
    | none => rfl
    | some ep =>
      have := hrec.mpr (Or.inr (by rw [h]; rfl))
      rw [enone] at this; cases this
  have hsteady : lossEpisode inc.agreed rxLog = lossEpisode inc.agreed (entries inc.log) := by
    rw [TcpLayerTopDataProcSnd.lossEpisode_snoc_rx]
    change (match (lossEpisode inc.agreed (entries inc.log)).1 with
      | some _ => _
      | none => _) = _
    rw [hno_episode]
    cases hprev : (lossEpisode inc.agreed (entries inc.log)).2 with
    | none => rfl
    | some _ => simp only [show proj (entries inc.log) = inc.proto from rfl,
        hnew, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hno_rto : rtoRecoveryPoint inc.agreed (entries inc.log) = none := by
    by_contra h
    have h1 := hrtoStrict h
    exact Nat.not_lt_of_ge (Nat.le_trans h1 ecover)
      (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hiu) Nat.zero_lt_one)
  have hrtoLog : rtoRecoveryPoint inc.agreed (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n)))) =
      none := by
    rw [hsplit, hpRto, (TcpLayerTopDataProcRetransObs.retrans_obs_snoc_received _ _ _ _).2.2.2.2,
      hno_rto]
  have hepLog : lossEpisode inc.agreed (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n)))) =
      lossEpisode inc.agreed (entries inc.log) := by
    rw [hsplit, hpEp, hsteady]
  have hcongLog : congestionNow (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n)))) = some pc := by
    rw [hsplit, hpCong, TcpLayerTopDataProcSnd.congestionNow_snoc_rx, hpc]
  have hctxAlg : cubicOn (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n)))) =
      isCubic c.settings.algorithm := by
    rw [hsplit, hpAlg, (TcpLayerTopDataProcSnd.settings_observers_snoc_process_open inc.agreed
      tcpEndpointConfig (entries inc.log) x m hact hsyn hm.not_ended).2.1, hm.settings_sync.2.1]
    cases c.settings.algorithm <;> rfl
  -- SACK loss evidence after the report: either 3 SACK dup ACKs (RFC 6675 §§2, 5) or IsLost (RFC 6675 §4)
  have hlossEvidence :
      sackAgreed (inc.proto ++ [.received x]) = true ∧
      (((3 ≤ dupAcks inc.agreed (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n)))) ∨
          3 ≤ sackDupAcks inc.agreed (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n))))) ∧
        UInt32.ofNat c.send.una.val = (sndState inc.agreed (inc.proto ++ [.received x])).una) ∨
       sackIsLost inc.agreed (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n))))
         (UInt32.ofNat c.send.una.val) = true) := by
    rcases hevidence with ⟨hsackOn, hdups⟩ | ⟨edge, hedge, hlost⟩
    · have hsaPre := ((sack_read_added env hm hrep hsackArg).2.1 hsackOn).1
      have hsaLog : sackAgreed (inc.proto ++ [.received x]) = true :=
        TcpLayerTopRowSackMerge.sackAgreed_append hsaPre [.received x]
      have hneutral : sackDupAcks inc.agreed (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n)))) =
          sackDupAcks inc.agreed rxLog := by
        rw [hsplit]
        apply TcpLayerTopRowSackDup.sackDupAcks_append_neutral
        intro e he
        cases optUrg with
        | none => cases he
        | some n =>
          rw [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at he
          subst he
          exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h)⟩
      have h3dups : 3 ≤ sackDupAcks inc.agreed rxLog := by
        have hlePre := hsc.sack_dups_le hft
        rcases hdups with h3 | ⟨h3p1, mw', inspect', c1', hing⟩
        · have hmono := TcpLayerTopRowSackDup.sackDupAcks_le_snoc_received_of_not_acksNew
            inc.agreed (entries inc.log) x m hnew
          show 3 ≤ sackDupAcks inc.agreed (entries inc.log ++ [Entry.received x m])
          omega
        · have hisSackDup := sack_dup_of_learned env hm hsc hrep hsackArg hsackOn (by rfl) (by rfl) (by rfl) hing hiu (Nat.le_refl _)
            eflight hact hack hak hunaAfter
          have hinc := TcpLayerTopRowSackDup.sackDupAcks_snoc_received_inc
            inc.agreed (entries inc.log) x m hnew hno_episode hisSackDup
          show 3 ≤ sackDupAcks inc.agreed (entries inc.log ++ [Entry.received x m])
          rw [hinc]; omega
      exact ⟨hsaLog, Or.inl ⟨Or.inr (by rw [hneutral]; exact h3dups), hunaAfter.symm⟩⟩
    · obtain ⟨hsa, hsl⟩ := TcpLayerTopRowSackMerge.sack_lost_of_edge lwE c2.sacked hedge inc.agreed
        rxLog hlost (TcpLayerSackInv.runsInv_mono hinv2 (Nat.le_succ _) (Nat.le_refl _))
        (by rw [hrxProj]; exact hol) (by rw [hrxProj]; exact hs.2) hcongRx hpsm
        env.una_le_max hspan hok2.right hok2.above hok2.hist
      have hsackLog : sackIsLost inc.agreed (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n))))
          (UInt32.ofNat c.send.una.val) = true := by
        have hblocks : sackedBlocksSinceRto inc.agreed (rxLog ++ (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n)))) = sackedBlocksSinceRto inc.agreed rxLog := by
          cases optUrg with
          | none => simp [TcpLayerTopDataProcBurst.optEntry]
          | some n =>
            simp only [TcpLayerTopDataProcBurst.optEntry_some]
            rw [sackedBlocksSinceRto_snoc]; rfl
        rw [hsplit]
        unfold sackIsLost
        rw [hpProj, hpCong, hblocks]
        exact hsl
      have hsaLog : sackAgreed (inc.proto ++ [.received x]) = true := by
        rw [← hrxProj]; exact hsa
      exact ⟨hsaLog, Or.inr hsackLog⟩
  -- no fast retransmit eligibility: the duplicate test would have fired natively
  have hnotFast : entersFastRecovery inc.agreed (entries inc.log) x = false := by
    cases henter : entersFastRecovery inc.agreed (entries inc.log) x
    · rfl
    exfalso
    unfold entersFastRecovery at henter
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at henter
    obtain ⟨⟨⟨hdup, hcount⟩, -⟩, hnr⟩ := henter
    have hcovered := hnewrenoNone hnr
    -- a duplicate ACK carries no `<FIN>`
    have hnoFin : x.seg.header.flags.fin = false := by
      have source := hdup
      unfold isDuplicateAck at source
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at source
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, noFin⟩, _⟩, _⟩ := source
      exact noFin
    obtain ⟨ht, -, hfl, hhas, hlast⟩ :=
      (same_ack_dup_iff lwB lwE env hm hft hseg hiu hact hack hsyn hak).mp hdup
    obtain ⟨_, _, _, _, hcnt, _⟩ := hm.cong_sync hft hestL
    have hnative : c.congestion.duplicate_acks.val = 2 := by
      by_cases hlt : c.congestion.duplicate_acks.val < 3
      · rw [hcnt hlt]; exact hcount
      · have h3 := (hm.cong_sync hft hestL).2.2.2.1.mp (by omega)
        omega
    apply hquiet hnoFin
    refine ⟨ht, hfl, hhas, hlast, ?_, hnative, ?_⟩
    · rw [enone]; intro h; cases h
    · show c.congestion.recover.val < c.send.una.val - 1
      exact Nat.lt_sub_of_add_lt hcovered
  have hfr := (TcpLayerTopDataProcBurst.duplicate_loss_observations inc.agreed (entries inc.log)
    x m optUrg (by show acksNew inc.agreed inc.proto x = false; exact hnew)).1
  have hfr' : fastRetransmitLoss inc.agreed (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n))))
      x.t (UInt32.ofNat c.send.una.val) = false := by
    rw [← env.snd_una]
    exact hfr.trans hnotFast
  have hthreshold : c2.congestion.ssthresh.val ≤
      lossThresholdFor (cubicOn (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n)))))
        (flightSize inc.agreed (proj (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n))))))
        c2.congestion.mss.val := by
    rw [hctxAlg, hproj, hflightLog, hmss2]; exact ess
  -- the reaction
  have hsplitRs : lossSuffix c c2 x.t reduced =
      Entry.lossDetected x.t (UInt32.ofNat c.send.una.val) ::
        (TcpLayerTopDataProcBurst.optEntry (some (⟨c2.congestion.cwnd.val,
          c2.congestion.ssthresh.val, c2.congestion.mss.val⟩ : CongestionVars))
          (Entry.congestion x.t) ++ TcpLayerTopDataProcBurst.optCwnd reduced x.t) := rfl
  rw [hsplitRs]
  refine TcpLayerTopDataProcBurst.loss_detected_burst_ok (optCong := some _)
    (emitCwndRed := reduced) htr hnp htime'
    (by rw [hproj]; exact hended) (by rw [hproj]; exact hawait) (by rw [hproj]; exact habort)
    (by rw [hproj]; exact hla) (by rw [hproj]; exact htw)
    ⟨by rw [hproj]; exact hol, Or.inl ⟨by rw [hproj]; exact hlossEvidence.1, by
        rcases hlossEvidence.2 with ⟨h3, hu⟩ | hl
        · exact Or.inl ⟨h3, by rw [hproj]; exact hu⟩
        · exact Or.inr hl⟩,
      fun _ => hrtoLog⟩ ?_ (fun _ => ⟨_, rfl, hthreshold⟩) ?_
  · intro v hv
    cases hv
    refine ⟨⟨pc, hcongLog, ?_⟩, ?_⟩
    · simp only [hfr', Bool.false_eq_true, ↓reduceIte]
      refine ⟨hthreshold, ?_⟩
      have h := ecw
      exact Or.inr (by show c2.congestion.cwnd.val ≤ _; omega)
    · have hcapEq : smssCap (tcpLocalConfigOf rb deviceMtu key) net inc.agreed
          ((entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n)))) ++
            [Entry.lossDetected x.t (UInt32.ofNat c.send.una.val)]) =
          smssCap (tcpLocalConfigOf rb deviceMtu key) net inc.agreed rxLog := by
        rw [TcpLayerTopDataGeneralGo.smssCap_snoc_lossDetected, hsplit]
        cases optUrg with
        | none => simp [TcpLayerTopDataProcBurst.optEntry]
        | some n =>
          simp only [TcpLayerTopDataProcBurst.optEntry_some]
          exact TcpLayerTopDataGeneralGo.smssCap_snoc_report _ _ _ _ _ _
      have hcnLoss : congestionNow ((entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n)))) ++
            [Entry.lossDetected x.t (UInt32.ofNat c.send.una.val)]) =
          congestionNow (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n)))) := by
        unfold congestionNow; simp
      refine ⟨?_, fun pc' hpc' => Or.inl ?_⟩
      · show c2.congestion.mss.val ≤ _
        rw [hcapEq, hmss2]; exact hsmssCap
      · rw [hcnLoss, hcongLog] at hpc'
        obtain rfl := Option.some.inj hpc'
        show c2.congestion.mss.val ≤ pc.smss
        rw [hpsm, hmss2]
  · dsimp only
    intro hp
    rcases hp with ⟨hactive, -⟩ | ⟨_, prev, hprev_eq, hstart, _⟩
    · rw [hepLog, hno_episode] at hactive; cases hactive
    have hcap : PrevLossCap c = true := by
      rw [hepLog] at hprev_eq
      have hp := hhistory.1
      unfold rowPreviousLoss at hp
      rw [hprev_eq] at hp
      obtain ⟨hnonzero, hstartEq, _, _, hlt0, _, hspan, -⟩ := hp
      have hlt := hlt0 hno_episode
      have hle : c.send_cold.prev_loss_start.val ≤ c.send.una.val := by
        by_contra h
        have hfalse := TcpLayerTopDataProcPos.le32_ofNat_false (Nat.lt_of_not_ge h)
          (Nat.le_of_lt hspan)
        rw [hstartEq, hstart] at hfalse
        cases hfalse
      simp [PrevLossCap, hnonzero, hle, hlt]
    obtain ⟨cs, cw⟩ := ecap hcap
    refine ⟨_, pc, rfl, hcongLog, ?_, ?_, ?_, hthreshold⟩
    · show c2.congestion.cwnd.val < pc.cwnd ∨ pc.cwnd ≤ c2.congestion.mss.val
      rw [hmss2]
      cases halg : c.settings.algorithm <;> rw [halg] at cw <;> dsimp only at cw
      · by_cases hsmall : pc.cwnd ≤ c.congestion.mss.val
        · exact Or.inr hsmall
        · left; omega
      · by_cases hsmall : pc.cwnd ≤ c.congestion.mss.val
        · exact Or.inr hsmall
        · left
          simp only [show pc.cwnd > c.congestion.mss.val by omega, ↓reduceIte] at cw
          omega
    · show c2.congestion.ssthresh.val < pc.ssthresh ∨ pc.ssthresh ≤ 2 * c2.congestion.mss.val
      rw [hmss2]; omega
    · show c2.congestion.cwnd.val ≤ (if cubicOn _ then c2.congestion.ssthresh.val
        else max (pc.cwnd / 2) c2.congestion.mss.val)
      rw [hctxAlg, hmss2]
      cases halg : c.settings.algorithm
      · rw [halg] at cw; simpa [isCubic] using cw
      · simpa [isCubic] using ecw

#print axioms same_ack_sack_entry_step

end SameAckBounds

end TcpLayerTopDataGeneralGoReactCong
