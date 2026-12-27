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
import TcpLayer.Lemmas.AckStage.Gate.AdvanceUnaInnerGate
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.AckStage.Retx
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Far
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.DuePlus.SelectedTickPlusReceipt
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row.GoEarliestOutstanding
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvCongSyncOfAckViewCc
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvFastCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvPrevLossFull
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk.HandleEceHoldClock
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.AcceptAckOpenedCong
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.Fw1IssMaxLe
import TcpLayer.Lemmas.Handshake.SynRecv.Go.React
import TcpLayer.Lemmas.OpenGo.Facts
import TcpLayer.Lemmas.OpenGo.Reads.OpenTailFin
import TcpLayer.Lemmas.OpenGo.RowRecords.AckStageAfter
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Round.Arrive
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RetryDeferred
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Retx
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.SackEcn.HandleEceRfc
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.Base
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusClose
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralOpenBranch TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet)
open TcpLayerTopCloseArriveDuePlus
open TcpLayerTopRowRecoveryAck TcpLayerTopOpenGoFacts
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopOpenGoRowRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Go

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc inc' : Inc Msg} {rs0 : ReceiveState}
  {bts : Bytes} {arv : Arrival} {m : RecvMore}
  {sg : arrive.Seg} {bytes : Slice U8}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
  {ceHon : Bool} {q : List UInt32} {samp : Option UInt32}
  {rest : List (CallsEv Msg)} {urg : Option Nat}

variable
  (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
  (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
  (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
  (hDue : DueInv deviceMtu mem laws s cs l)
  (hslot : SlotSome mem s at_ c) (hst : IsCloseOrOpenState c.state)
  (hcs : cs (slotRecordId at_ c) = init ++ [inc])
  (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
  (hrec : RowRecords deviceMtu (runsLaw laws) c inc)
  (henv : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
  (hack : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
  (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
      ok (arrive.Reply.None, c'))
  (hout : ProcOut mem laws config key cookieKey deviceMtu s' cs l
    ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) at_ c c' init inc
    (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg)
  (x : Rx) (hx : x = openRx c c.now.val bts arv .process ceHon q samp)
  (es : List (Entry Msg)) (hlog : entries inc'.log = entries inc.log ++ .received x m :: es)
  (hes : ∀ e ∈ es, ReactEntry e)

include hrel hR hRows hNB hDue hslot hst hcs hm hrec henv hack hrun hout x hx es hlog hes

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- **An ACK of new data, by the old recovery state** (`adv_ack_fast_cases`,
`adv_ack_congestion_cases_cc` / `_ece`): `advance_una_inner` never enters any recovery
(`open_ack`, `CubicShape` and the ECN-Echo path write `.None`), a full ACK in fast
recovery leaves it (`FullAck`) and a partial one stays (`PartialAck`), and the SACK
entry after it writes `.Fast` with `recover` = SND.MAX - 1, past the old `recover`
(`SackEntryCong`: the old `recover` < the new SND.UNA < SND.MAX). So no timeout
recovery survives an ACK of new data, and fast recovery with `recover` kept is a
partial ACK inside an episode the row was already in. -/
theorem ack_adv_recovery (adv : c.send.una.val < c2.send.una.val) :
    c2.congestion.recovery ≠ .Timeout ∧
    (c2.congestion.recovery = .Fast → c2.congestion.recover = c.congestion.recover →
      c.congestion.recovery = .Fast ∧ c2.send.una.val ≤ c.congestion.recover.val) := by
  obtain ⟨ack, lifted, -, hle, -, -, -, una, -, -⟩ :=
    ack_stage henv hack
  have advA : c.send.una.val < ack.val := by
    by_contra h
    rw [una, ite_eq_right h] at adv
    exact Nat.lt_irrefl _ adv
  have una2 : c2.send.una = ack := by rw [una, ite_eq_left advA]
  have unaLimit : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have nsr : c.state ≠ .SynReceived := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> intro h <;> cases h
  have ntw : c.state ≠ .TimeWait := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> intro h <;> cases h
  -- a SACK entry after the advance sets `recover` = SND.MAX - 1, past the old `recover`
  have noEntry : ∀ (b : conn.Conn Bf Rn) (n : congestion.Congestion), b.send.una = ack →
      b.send.max = c.send.max → b.congestion.recover = c.congestion.recover →
      TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
        (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst) b b.sacked n →
      n.recover ≠ c.congestion.recover := by
    intro b n bu bm br e hn
    obtain ⟨_, rle, ult, _, _, _, nrec, _⟩ := e
    rw [br, bu] at rle
    rw [bu, bm] at ult
    rw [bm, hn] at nrec
    omega
  by_cases cf : c.congestion.recovery = .Fast
  · have acked : c.send.iss.val < c.send.una.val := by
      refine Nat.lt_of_le_of_ne henv.iss_le_una fun e => ?_
      have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq e.symm
      rcases (hRows.syn_una_iss_sync at_ c hslot hst.four).2 same with e | e | e | e
      · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
      · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
      · exact (hrec.2.1.fw1_syn_cong (Or.inl e) same).1.not_fast cf
      · exact closing_iss_not_fast hrec e same cf
    have saved := TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs hm hst.four
      (fast_established hRows hslot hst hm hrec henv cf) cf
    have hsum : ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
      have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
      have := henv.max_lim
      omega
    obtain ⟨_, before, after, part, full, -, bu, bm, -, -, tail, branch, -⟩ :=
      TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_fast_cases (runsLaw laws) henv.sacked
        unaLimit henv.cong nsr ntw acked hack lifted advA hle cf henv.cold hsum
    refine ⟨?_, fun fast recover => ⟨cf, ?_⟩⟩
    · rw [tail.1]
      rcases branch with ⟨_, _, same⟩ | ⟨-, -, entered⟩
      · rw [same]
        by_cases over : c.congestion.recover.val < ack.val
        · rw [(full over).1]; intro h; cases h
        · rw [(part (Nat.le_of_not_lt over)).1]; intro h; cases h
      · rw [entered.2.2.2.2.1]; intro h; cases h
    · rw [una2]
      refine Nat.le_of_not_lt fun over => ?_
      have fa := full over
      rcases branch with ⟨_, _, same⟩ | ⟨-, -, entered⟩
      · rw [tail.1, same, fa.1] at fast
        cases fast
      · exact noEntry before after.congestion bu bm fa.2.1 entered (by rw [← tail.1]; exact recover)
  · -- the row after the advance is out of recovery; the SACK entry, if taken, moves `recover`
    have quiet : ∀ (before after : conn.Conn Bf Rn), before.send.una = ack →
        before.send.max = c.send.max → before.congestion.recovery = .None →
        before.congestion.recover = c.congestion.recover →
        TcpLayerTopDataGeneralGoAdvCong.CcKeep after c2 →
        (after.congestion = before.congestion ∨ TcpLayerTopDataGeneralGoReactCong.SackEntryCong
          (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
          (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst) before before.sacked after.congestion) →
        c2.congestion.recovery ≠ .Timeout ∧
        (c2.congestion.recovery = .Fast → c2.congestion.recover = c.congestion.recover →
          c.congestion.recovery = .Fast ∧ c2.send.una.val ≤ c.congestion.recover.val) := by
      intro before after bu bm bnone brec tail branch
      rcases branch with same | entered
      · rw [tail.1, same, bnone]
        exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      · refine ⟨(by rw [tail.1, entered.2.2.2.2.1]; intro h; cases h), fun _ recover => ?_⟩
        exact (noEntry before after.congestion bu bm brec entered
          (by rw [← tail.1]; exact recover)).elim
    by_cases echo : c.agreed.ecn = .On ∧ (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = true
    · obtain ⟨ce, before, after, frame, -, -, bcong, -, bu, bm, -, -, tail, branch, -⟩ :=
        TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_congestion_cases_ece (runsLaw laws) henv.sacked
          unaLimit henv.cong nsr ntw henv.next_lim henv.send_shift hack lifted advA hle cf
          echo.1 echo.2
      exact quiet before after bu bm (by rw [bcong]) (by rw [bcong]; exact frame.recover_kept) tail
        (branch.imp (fun ⟨_, _, h⟩ => by rw [h]) fun ⟨_, _, e⟩ => e)
    · have noEcho : c.agreed.ecn = .Off ∨ (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = false := by
        cases enabled : c.agreed.ecn
        · exact Or.inl rfl
        · cases ece : (TcpProtoSpec.Flags.ofNat sg.flags.val).ece
          · exact Or.inr rfl
          · exact (echo ⟨enabled, ece⟩).elim
      obtain ⟨bytes, _, r, cg, before, after, step, bcong, -, -, bu, bm, -, -, tail, branch, -⟩ :=
        TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_congestion_cases_cc (runsLaw laws) henv.sacked
          unaLimit henv.cong.1 nsr ntw henv.next_lim henv.send_shift hack lifted advA hle cf
          noEcho henv.cold
      have cgNone : cg.recovery = .None ∧ cg.recover = c.congestion.recover := by
        rcases step with h | ⟨-, sh⟩
        · obtain ⟨e, -⟩ := TcpLayerTopDataGeneralGoAdvCong.open_ack_hyAcked_step h
          exact ⟨by rw [e], by rw [e]⟩
        · have hs := sh.of_hyAcked
          exact ⟨by rw [hs.1], by rw [hs.1]⟩
      exact quiet before after bu bm (by rw [bcong]; exact cgNone.1) (by rw [bcong]; exact cgNone.2)
        tail (branch.imp (fun h => h.1) fun ⟨_, _, e⟩ => e)

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- An ACK of new data that keeps `recover` (so no SACK entry) is in fast recovery afterwards
only on a partial ACK inside it (`ack_adv_recovery`). -/
theorem ack_fast_partial (adv : c.send.una.val < c2.send.una.val)
    (recover : c2.congestion.recover = c.congestion.recover)
    (fast : c2.congestion.recovery = .Fast) :
    c.congestion.recovery = .Fast ∧ c2.send.una.val ≤ c.congestion.recover.val :=
  (ack_adv_recovery hR hRows hslot hst hcs hm hrec henv hack adv).2 fast recover

omit hrel hR hNB hDue hcs hack hrun hout x hx es hlog hes in
/-- In fast recovery the recovery point is below SND.MAX: the row's loss episode
(`RowMatchesInc.cong_sync`) has `recover + 1 <= SND.MAX`. -/
theorem fast_recover_below_max (cf : c.congestion.recovery = .Fast) :
    c.congestion.recover.val + 1 ≤ c.send.max.val := by
  obtain ⟨-, -, -, -, -, fastIff, inRecovery, episodes, -⟩ :=
    hm.cong_sync hst.four (fast_established hRows hslot hst hm hrec henv cf)
  obtain ⟨ep, hep⟩ := Option.isSome_iff_exists.mp
    ((fastIff.mp cf).elim (fun r => inRecovery r) id)
  exact (episodes ep hep).2.2.2.1

omit hrel hR hNB hDue hcs hrun hout x hx es hlog hes in
/-- A non-advancing ACK at SND.UNA = ISS keeps the recovery state: the row is
FIN-WAIT-1 or CLOSING without text (`syn_una_iss_sync`, `closing_no_text`), SND.MAX <=
ISS + 2, and `accept_ack` alone runs (`fw1_iss_dup_cong`). -/
theorem iss_recovery_kept (notAdv : c2.send.una = c.send.una)
    (same : c.send.una = c.send.iss) :
    c2.congestion.recovery = c.congestion.recovery := by
  obtain ⟨ack, lifted, lo, -, -, -, -, una, -, -⟩ :=
    ack_stage henv hack
  have nadv : ack.val ≤ c.send.una.val := by
    refine Nat.le_of_not_lt fun adv => ?_
    rw [una, ite_eq_left adv] at notAdv
    rw [notAdv] at adv
    exact Nat.lt_irrefl _ adv
  -- at SND.UNA = ISS the row is FIN-WAIT-1 or CLOSING with no text queued
  have closeRow : c.state = .FinWait1 ∨ c.state = .Closing := by
    rcases (hRows.syn_una_iss_sync at_ c hslot hst.four).2 same with e | e | e | e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · exact Or.inl e
    · exact Or.inr e
  have max2 : c.send.max.val ≤ c.send.iss.val + 2 := by
    rcases closeRow with e | e
    · exact TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_max_le hRows hslot hm e same
    · exact TcpLayerTopHandshakeSynRecvGoCong.iss_max_le_of_no_text hRows hslot hst.four
        (hrec.2.1.closing_no_text e same) same
  have hsd : c.send_cold.sack_dups.val < 3 := by
    by_cases hlt : c.send.iss.val < c.send.max.val
    · have hnsyn : (sndState inc.agreed (proj (entries inc.log))).synAcked = false := by
        change (sndState inc.agreed inc.proto).synAcked = false
        rw [(hm.snd_sync hst.four hlt).2.2.2.1, same]; simp
      have hle := hrec.2.2.2.sack_dups_le hst.four
      rw [TcpLayerTopHandshakeSynRecvGoCong.sackDupAcks_zero_of_not_synAcked _ _ hnsyn] at hle
      omega
    · have h0 := hrec.2.2.2.sack_dups_idle hst.four (by rw [same]; omega)
      rw [h0]; decide
  -- `accept_ack` alone runs there and keeps the recovery state (`fw1_iss_dup_cong`)
  obtain ⟨-, kept, -, -⟩ := TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_dup_cong (runsLaw laws) hack
    closeRow same henv.sacked henv.cong henv.max_lim henv.una_le_max max2 lifted lo nadv hsd
  exact kept

omit hrel hR hNB hDue hcs hrun hout x hx es hlog hes in
/-- A SACK entry on a non-advancing ACK has the SYN acknowledged: at SND.UNA = ISS
the recovery state is kept (`iss_recovery_kept`). -/
theorem nonadv_sack_synAcked (notAdv : c2.send.una = c.send.una)
    (idle : c.congestion.recovery = .None) (fast : c2.congestion.recovery = .Fast) :
    c.send.iss.val < c.send.una.val := by
  refine Nat.lt_of_le_of_ne henv.iss_le_una fun e => ?_
  have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq e.symm
  rw [iss_recovery_kept hRows hslot hst hm hrec henv hack
     notAdv same, idle] at fast
  cases fast

omit hrel hR hNB hDue hcs hrun hout x hx es hlog hes in
/-- `RowReads.iss_guard`'s two facts across a non-advancing ACK at SND.UNA = ISS: the row is
FIN-WAIT-1 or CLOSING (`syn_una_iss_sync`) and `accept_ack` alone runs; `handle_ece` cuts only
past its guard, recording the data end as the marker, and sets no hold there since a window of
one SMSS has the guard (`fw1_iss_dup_cong`). -/
theorem ack_issGuardCore (notAdv : c2.send.una = c.send.una)
    (same : c.send.una = c.send.iss) :
    c2.ecn.timer_hold = false ∧
      (c2.congestion.cwnd.val ≤ c2.congestion.mss.val →
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c2.ecn.reduced_until.val) := by
  obtain ⟨ack, lifted, lo, -, -, -, -, una, -, -⟩ :=
    ack_stage henv hack
  have nadv : ack.val ≤ c.send.una.val := by
    refine Nat.le_of_not_lt fun adv => ?_
    rw [una, ite_eq_left adv] at notAdv
    rw [notAdv] at adv
    exact Nat.lt_irrefl _ adv
  have closeRow : c.state = .FinWait1 ∨ c.state = .Closing := by
    rcases (hRows.syn_una_iss_sync at_ c hslot hst.four).2 same with e | e | e | e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · exact Or.inl e
    · exact Or.inr e
  have max2 : c.send.max.val ≤ c.send.iss.val + 2 := by
    rcases closeRow with e | e
    · exact TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_max_le hRows hslot hm e same
    · exact TcpLayerTopHandshakeSynRecvGoCong.iss_max_le_of_no_text hRows hslot hst.four
        (hrec.2.1.closing_no_text e same) same
  have hsd : c.send_cold.sack_dups.val < 3 := by
    by_cases hlt : c.send.iss.val < c.send.max.val
    · have hnsyn : (sndState inc.agreed (proj (entries inc.log))).synAcked = false := by
        change (sndState inc.agreed inc.proto).synAcked = false
        rw [(hm.snd_sync hst.four hlt).2.2.2.1, same]; simp
      have hle := hrec.2.2.2.sack_dups_le hst.four
      rw [TcpLayerTopHandshakeSynRecvGoCong.sackDupAcks_zero_of_not_synAcked _ _ hnsyn] at hle
      omega
    · have h0 := hrec.2.2.2.sack_dups_idle hst.four (by rw [same]; omega)
      rw [h0]; decide
  obtain ⟨-, -, -, -, -, guard, -⟩ := TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_dup_cong
    (runsLaw laws) hack closeRow same henv.sacked henv.cong henv.max_lim henv.una_le_max max2
    lifted lo nadv hsd
  have old := hrec.2.1.iss_guard (by
    rcases closeRow with e | e
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))) same
  exact guard old.1 old.2.1

omit hRows hNB hDue hslot hrun x hx es hlog hes in
/-- At the last clock value, an active retry clock after the ACK stage keeps
the retransmission timer stopped. An ACK either picks the current clock or
keeps the clock of the outstanding segment or deferred handoff. -/
theorem ack_sinceFar
    (hfar : c.now = seq.FAR →
      (c.send.una.val < c.send.max.val ∨ c.retrans.first_handoff = .Deferred) →
      c.timers.retransmit = seq.FAR) :
    UnaSinceFar c2 := by
  intro _ hcase hsince
  obtain ⟨ack, lifted, -, -, -, -, -, una, smax, -⟩ :=
    ack_stage henv hack
  obtain ⟨handoff, -, -, -, -⟩ :=
    TcpLayerArrive.arrive_ack_with_go_sender_kept _ _ _ _ c c2 sg sack sack_len hack
  have active : c.send.una.val < c.send.max.val ∨ c.retrans.first_handoff = .Deferred := by
    rcases hcase with flight | deferred
    · left
      rw [una, smax] at flight
      split at flight <;> omega
    · right
      rw [← handoff]
      exact deferred
  have width : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := henv.flight_le
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have unaLimit : c.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have issLimit : c.send.iss.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.iss_le_una unaLimit
  obtain ⟨since, atFar⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_retransmit_at_far _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len ack lifted
      (TcpEffect.inside_of_go _ _ _ _ hack lifted) henv.state henv.cold
      henv.send_buf henv.flight.planning henv.sacked henv.iss_lo issLimit henv.iss_le_una henv.una_le_max
      (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift henv.cong
      henv.rtt_valid henv.rtt_bounded width hack
  have nowLe := TcpLayerTopTimersTickRow.u64_val_le_far c.now
  have far : c.now = seq.FAR := by
    apply UScalar.eq_of_val_eq
    rcases since.2 with retry | retry
    · have logClock : ordinaryRtoStallSince inc.agreed (entries inc.log)
          (UInt32.ofNat c.send.una.val) = some c.retrans.retry_since.val := by
        rcases Nat.lt_or_eq_of_le henv.una_le_max with flight | noFlight
        · exact (hrec.1.retry hst.four flight).1
        · exact (hrec.1.retryDeferred hst.four (UScalar.eq_of_val_eq noFlight)
            (active.resolve_left (fun lt => Nat.ne_of_lt lt noFlight))).2.1
      have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
        intro ev hev te hte
        have h1 := hrel.clock_inv.host_time_le ev hev te hte
        have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
          rw [hrel.clock_inv.clock_eq]
          exact TcpLayerTopDataKept.latest_le_clock l now
        have hc : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := hout.time
        rw [hc]
        exact h1.trans h2
      have htime := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hm.in_names inc
        (by rw [hcs]; simp)
      have sinceLe := TcpLayerTopTimersRtoRfc.ordinary_rto_time_le htime logClock
      rw [← retry, hsince] at sinceLe
      omega
    · rw [← retry, hsince]
  rcases atFar far with h | ⟨-, h⟩ | ⟨new, full, -⟩
  · exact h
  · rw [h]
    exact hfar far active
  · -- an ACK of everything leaves nothing in flight, and with data in flight no hand-off waited
    exfalso
    have flight : c.send.una.val < c.send.max.val := full ▸ new
    rcases hcase with left | deferred
    · rw [una, smax, ite_eq_left new, full] at left
      exact Nat.lt_irrefl _ left
    · rw [handoff, (hrec.1.deferred_origin hst.four).flight_no_handoff flight] at deferred
      cases deferred

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- **Native; RowReads clause `fast_una_le`.** In fast
recovery after the ACK stage SND.UNA is at or below `recover`: a row already in fast recovery
keeps `recover` and leaves it on a full ACK (`advance_una_inner_fast`, `FullAck`; partial ACKs
stay at or below `recover`), a non-advancing ACK keeps SND.UNA and `recover`
(`hrec.2.1.fast_una_le`), and an entry (third duplicate or SACK loss) sets `recover` =
SND.MAX - 1 >= SND.UNA. Witness: the native test
`fast_recovery_keeps_snd_una_at_or_below_recover`. -/
theorem ack_fastUnaLe (fast : c2.congestion.recovery = .Fast) :
    c2.send.una.val ≤ c2.congestion.recover.val := by
  obtain ⟨ack, -, -, -, r, stage, -, una, -, cong, -⟩ :=
    ack_stage henv hack
  by_cases adv : c.send.una.val < ack.val
  · have una2 : c2.send.una = ack := by rw [una, ite_eq_left adv]
    rcases TcpLayerTopCloseArriveAckSyncSpec.AckSackStage.advancing_recovery _ _ _ _ stage adv with
      kept | ⟨-, lt, -, bound⟩
    · have k2 : c2.congestion.recover = c.congestion.recover := by rw [cong]; exact kept
      rw [k2]
      exact (ack_fast_partial hR hRows hslot hst hcs hm hrec henv hack (by rw [una2]; exact adv) k2 fast).2
    · rw [una2, cong]
      omega
  · have una2 : c2.send.una = c.send.una := by rw [una, ite_eq_right adv]
    have positive : 0 < c.send.una.val := by
      have cycle := henv.iss_lo
      have ordered := henv.iss_le_una
      have limit : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
      omega
    rcases TcpLayerTopCloseArriveAckSyncSpec.AckSackStage.nonadvancing_recovery
        _ _ _ _ stage adv positive with
      ⟨dup, -, point⟩ | ⟨-, ⟨rk, rv⟩ | ⟨-, -, -, lt, -, point⟩⟩
    · have source := dup.1
      simp only [TcpLayerTopCloseArriveAckSyncSpec.duplicateAckTest, Bool.and_eq_true,
        decide_eq_true_eq] at source
      have flight : c.send.una.val < c.send.max.val := source.1.2
      rw [una2, cong]
      omega
    · have cf : c.congestion.recovery = .Fast := by rw [← rv, ← cong]; exact fast
      rw [una2, cong, rk]
      exact hrec.2.1.fast_una_le hst.four cf
    · rw [una2, cong]
      omega

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- `fast_una_le` of the final row: the tail keeps SND.UNA and the congestion state. -/
theorem go_fastUnaLe (k : TailKeep c2 c') : FastUnaLe c' := by
  intro _ fast
  have f2 : c2.congestion.recovery = .Fast := by rw [← k.cong]; exact fast
  rw [k.send, k.cong]
  exact ack_fastUnaLe hR hRows hslot hst hcs hm hrec henv hack f2

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- **Native; RowReads clause `fast_recover_lt_ru`.** With ECN on, in fast recovery after the
ACK stage `recover` is below `reduced_until`. An entry (third duplicate, `duplicate_ecn`; SACK
loss, `sackEntryEcn`) sets `recover` = SND.MAX - 1 and `reduced_until` = SND.MAX. A row
already in fast recovery keeps `recover` (`ack_fast_partial`; a non-entry duplicate keeps the
recovery state) and its ECN state: `handle_ece` does not cut, as SND.UNA <= `recover` <
`reduced_until` (`fast_una_le`, `fast_recover_lt_ru`) is its guard (`handle_ece_rfc`), and a
duplicate outside `DupFirstGuard` (which excludes fast recovery) keeps the ECN state. Witness:
the native test `rwg_fast_recover_lt_reduced_until`. -/
theorem ack_fastRecoverLtRu (on : c.agreed.ecn = .On) (fast : c2.congestion.recovery = .Fast) :
    c2.congestion.recover.val < c2.ecn.reduced_until.val := by
  obtain ⟨ack, -, -, -, r, stage, -, una, smax, cong, ecn2⟩ := ack_stage henv hack
  obtain ⟨prepared, acked, selected, facts⟩ := stage
  have frame := facts.ece_frame
  have pu := facts.prepared_una
  have pm := facts.prepared_max
  have advance := facts.advancing
  have dup := facts.nonadvancing
  have outcome := facts.sack_outcome
  have ackedUna := facts.acked_una
  have ackedMax := facts.acked_max
  have rcong := facts.row_congestion
  have sameEntry := facts.same_duplicate_entry
  cases facts.ece_input
  rename_i eceInput
  let pre := eceInput.input
  have preEcn := eceInput.ecn
  have preUna := eceInput.una
  have preRun := eceInput.run
  have advEcn := facts.advancing_ecn
  have dupRun := facts.duplicate_run
  have ackedAg := facts.acked_agreed
  have recn := facts.row_ecn
  have ru2 : c2.ecn.reduced_until = selected.ecn.reduced_until := by rw [ecn2, recn]
  have cg2 : c2.congestion = selected.congestion := cong.trans rcong
  -- In fast recovery the ECN-Echo step keeps `reduced_until`: its guard holds.
  have prepRu (cf : c.congestion.recovery = .Fast) :
      prepared.ecn.reduced_until = c.ecn.reduced_until := by
    have hle := hrec.2.1.fast_una_le hst.four cf
    have hlt := hrec.2.1.fast_recover_lt_ru hst.four on cf
    have guard : pre.incarnation.send.una.val < pre.incarnation.ecn.reduced_until.val := by
      show pre.send.una.val < pre.ecn.reduced_until.val
      rw [preUna, preEcn]; omega
    have keepForEcho (echo : Bool)
        (run : (if echo then arrive.Conn.handle_ece mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst pre else ok pre) = ok prepared) :
        prepared.ecn.reduced_until = c.ecn.reduced_until := by
      cases echo
      · change ok pre = ok prepared at run
        rw [← TcpLayerArrive.ok_inj run, preEcn]
      · change arrive.Conn.handle_ece _ _ _ _ pre = ok prepared at run
        have same := (TcpLayerSackEcn.handle_ece_rfc _ _ _ _ pre prepared run).1 (Or.inl guard)
        rw [same, preEcn]
    exact keepForEcho _ preRun
  -- A row in fast recovery before the ACK, with `recover` and the ECN state kept.
  have kept (cf : c.congestion.recovery = .Fast)
      (rk : c2.congestion.recover = c.congestion.recover)
      (ek : c2.ecn.reduced_until = prepared.ecn.reduced_until) :
      c2.congestion.recover.val < c2.ecn.reduced_until.val := by
    rw [rk, ek, prepRu cf]
    exact hrec.2.1.fast_recover_lt_ru hst.four on cf
  rcases outcome with same | entryFacts
  · rw [same.congestion] at cg2
    rw [same.ecn] at ru2
    by_cases adv : c.send.una.val < ack.val
    · have una2 : c2.send.una = ack := by simp only [una, adv, ↓reduceIte]
      have k2 : c2.congestion.recover = c.congestion.recover := by
        rw [cg2]; exact (advance adv).2.1
      have cf := (ack_fast_partial hR hRows hslot hst hcs hm hrec henv hack
        (by rw [una2]; exact adv) k2 fast).1
      exact kept cf k2 (by obtain ⟨_, ecn⟩ := advEcn adv; rw [ru2, ecn])
    · have hn := dupRun adv
      have prepFast (rr : acked.congestion.recovery = prepared.congestion.recovery) :
          c.congestion.recovery = .Fast := by
        rw [← frame.recovery_kept, ← rr, ← cg2]; exact fast
      by_cases dt : TcpLayerTopCloseArriveAckSyncSpec.duplicateAckTest prepared sg ack = true
      · obtain ⟨ns, drun, _⟩ := hn.1 dt
        have hmss : prepared.congestion.mss.val ≤ 65535 := by rw [frame.mss_kept]; exact henv.cong.1
        obtain ⟨-, -, -, -, dag, nog, yesg⟩ :=
          TcpLayerTopDataGeneralGoSameAckFields.duplicate_ecn hmss drun
        by_cases entry : TcpLayerTopCloseArriveAckSyncSpec.DuplicateAckEntry prepared sg ack
        · obtain ⟨hw, hwin, g⟩ := entry.2
          have pon : prepared.agreed.ecn = .On := by rw [← dag, ackedAg]; exact on
          have hru := ((yesg hw hwin g).1 pon).2
          obtain ⟨dupOut, -⟩ := dup adv
          have rec' := (dupOut.2.2.2.1 dt entry.2).2.2.2.2.2.1
          have src := dt
          simp only [TcpLayerTopCloseArriveAckSyncSpec.duplicateAckTest, Bool.and_eq_true,
            decide_eq_true_eq] at src
          have flight : prepared.send.una.val < prepared.send.max.val := src.1.2
          rw [ru2, hru, cg2]
          omega
        · obtain ⟨rk, rr⟩ := (dup adv).2 entry
          have cf := prepFast rr
          have ng : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard prepared.congestion
              prepared.send.una := fun g => g.1 (by rw [frame.recovery_kept]; exact cf)
          exact kept cf (by rw [cg2, rk]; exact frame.recover_kept) (by rw [ru2, nog (fun _ _ => ng)])
      · have e := hn.2 dt
        have cf := prepFast (by rw [e])
        exact kept cf (by rw [cg2, e]; exact frame.recover_kept) (by rw [ru2, e])
  · obtain ⟨pre, hkeptPre, hentPre⟩ := entryFacts.recovery
    have point := hentPre.boundary
    have secn := hentPre.ecn
    have hon : pre.agreed.ecn = .On := by rw [hkeptPre.agreed, ackedAg]; exact on
    rw [hon] at secn
    rw [ru2, secn, cg2]
    show selected.congestion.recover.val < pre.send.max.val
    omega

omit hrel hR hNB hDue hcs hrun hout x hx es hlog hes in
/-- `RowReads.iss_guard` of the final row. At SND.UNA = ISS after the step the ACK did not
advance (ISS <= SND.UNA, `ack_stage`), so the row was FIN-WAIT-1 or CLOSING at SND.UNA = ISS
and the ACK stage keeps the guard (`ack_issGuardCore`); the data end is kept (FIN `ack_fin`,
SND.MAX `ack_stage`) and the tail keeps the hold, the congestion state (`TailKeep`) and the
marker (`hred`, `tail_reduced`). -/
theorem go_issGuard (k : TailKeep c2 c') (gk : TcpLayerTopOpenGoReads.GoKeeps c c')
    (hred : c'.ecn.reduced_until = c2.ecn.reduced_until) : IssGuard c' := by
  intro _ hu
  obtain ⟨ack, -, -, -, -, -, -, una, smax, -⟩ := ack_stage henv hack
  have e1 : c'.send.una = c2.send.una := by rw [k.send]
  have hu2 : c2.send.una = c.send.iss := e1.symm.trans (hu.trans gk.iss)
  have hiu := henv.iss_le_una
  have notAdv : c2.send.una = c.send.una := by
    by_cases a : c.send.una.val < ack.val
    · exfalso
      simp only [a, ↓reduceIte] at una
      have h := congrArg UScalar.val (una.symm.trans hu2)
      omega
    · simp only [a, ↓reduceIte] at una
      exact una
  have same : c.send.una = c.send.iss := notAdv.symm.trans hu2
  obtain ⟨h0, g⟩ := ack_issGuardCore hRows hslot hst hm hrec henv hack notAdv same
  have hde : TcpLayerTier1.eceDataEnd c'.send = TcpLayerTier1.eceDataEnd c.send := by
    unfold TcpLayerTier1.eceDataEnd
    rw [k.send, ack_fin henv hack, smax]
  -- FIN-WAIT-1 or CLOSING before the SYN is acknowledged has sent its FIN past ISS
  -- (`fin_in_closing`, `syn_unacked_fin_sent`, `fin_past_iss`), so SND.MAX ≠ ISS
  have closeRow : c.state = .FinWait1 ∨ c.state = .Closing := by
    rcases (hRows.syn_una_iss_sync at_ c hslot hst.four).2 same with e | e | e | e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · exact Or.inl e
    · exact Or.inr e
  have hmax_ne : c.send.max.val ≠ c.send.iss.val := by
    have hnn := hm.fin_in_closing (by
      rcases closeRow with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inr (Or.inl e)))
    have hnq := hm.syn_unacked_fin_sent hst.four same closeRow
    cases hf : c.send.fin with
    | None => exact absurd hf hnn
    | Queued => exact absurd hf hnq
    | Sent at0 =>
      have := hrec.2.1.fin_past_iss hst.four at0 hf
      omega
  have hmaxc : c'.send.max = c.send.max := by rw [k.send]; exact smax
  refine ⟨by rw [k.hold]; exact h0, fun cw => ?_, fun hmx _ => ?_⟩
  · rw [hde, hred]
    exact g (by rw [← k.cong]; exact cw)
  · have h1 := congrArg UScalar.val hmx
    rw [hmaxc, gk.iss] at h1
    exact absurd h1 hmax_ne

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- A new recovery episode at the ACK site leaves the first retransmission owed. -/
theorem ack_round_entry_first (fast : c2.congestion.recovery = .Fast)
    (past : c.congestion.recover.val < c2.send.una.val) : c2.incarnation.resend = .First := by
  obtain ⟨ack, _, _, r, stage, after, una2⟩ := ack_stage_after henv hack
  have go := TcpLayerTopAckStageGate.after_ack_go_gate _ _ _ _ r c2 after
  apply go.resend.trans
  apply TcpLayerTopRoundArrive.ack_stage_entry_first stage (go.congestion ▸ fast)
  · rwa [← una2]
  · intro advancing kept
    have acked : c2.send.una = ack := by simp only [una2, advancing, ↓reduceIte]
    have moved : c.send.una.val < c2.send.una.val := by rw [acked]; exact advancing
    have bound := (ack_fast_partial hR hRows hslot hst hcs hm hrec henv hack moved
      (by rw [go.congestion]; exact kept) fast).2
    rwa [acked] at bound
  · exact hrec.2.1.fast_una_le hst.four

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- An advancing ACK that stays in the current episode carries the round through the ACK site. -/
theorem ack_round_advancing (moves : c.send.una.val < c2.send.una.val)
    (kept : c2.congestion.recover = c.congestion.recover) (fast : c2.congestion.recovery = .Fast)
    (sackBound : sack_len.val ≤ 4) :
    c2.send_cold.ep_seg_budget = c.send_cold.ep_seg_budget ∧
    TcpLayerTopAckStageGate.RoundTiming c c2 ∧
    (c2.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∨
      (c2.send_cold.ep_seg_sent = 0#u64 ∧
        (TcpLayerTopRoundArrive.BlockCovers c sack sack_len ∨
          (c.send_cold.ep_round_until.val < seq.FAR.val ∧
            c.send_cold.ep_round_until.val ≤ c.now.val) ∨
          c.send_cold.ep_last_seq.val < c2.send.una.val))) ∧
    (c.congestion.repair = .Partial →
      c2.send_cold.ep_partial = .Seen ∧ c2.incarnation.resend ≠ .Lost) := by
  obtain ⟨ack, _, _, r, stage, after, una2⟩ := ack_stage_after henv hack
  have go := TcpLayerTopAckStageGate.after_ack_go_gate _ _ _ _ r c2 after
  obtain ⟨oldFast, within⟩ := ack_fast_partial hR hRows hslot hst hcs hm hrec henv hack moves kept fast
  have advancing : c.send.una.val < ack.val := by
    by_contra nonadvancing
    simp only [una2, nonadvancing, ↓reduceIte] at moves
    exact (Nat.lt_irrefl _ moves)
  have acked : c2.send.una = ack := by simp only [una2, advancing, ↓reduceIte]
  have lower : 4294967296 ≤ c.send.una.val := by
    have cycle : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    rw [← cycle]
    exact Nat.le_trans henv.iss_lo henv.iss_le_una
  have upper : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have span : c.send.max.val - c.send.una.val < 2147483648 := by have := henv.flight_le; omega
  obtain ⟨budget, timing, count, partialPhase⟩ := TcpLayerTopRoundArrive.advancing_ack_round_reason stage
    advancing (by rw [← acked]; exact within) oldFast (go.congestion ▸ fast) sackBound lower upper
    henv.una_le_max span (fast_recover_below_max hRows hslot hst hm hrec henv oldFast)
  refine ⟨by rw [go.send_cold]; exact budget, ⟨by rw [go.send_cold]; exact timing.last,
    by rw [go.send_cold]; exact timing.until_⟩, ?_, ?_⟩
  · rw [go.send_cold, acked]; exact count
  · rw [go.send_cold, go.resend]; exact partialPhase

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- The native ACK site supplies the recovery-round fields for continuing and new episodes. -/
theorem ack_round_stage (sackBound : sack_len.val ≤ 4) :
    TcpLayerTopRoundArrive.StageRound c c2 sack sack_len := by
  refine ⟨?_, ack_round_entry_first hR hRows hslot hst hcs hm hrec henv hack⟩
  intro oldFast fast recover
  by_cases moved : c.send.una.val < c2.send.una.val
  · obtain ⟨budget, timing, count, phase⟩ :=
      ack_round_advancing hR hRows hslot hst hcs hm hrec henv hack moved recover fast sackBound
    refine ⟨budget, fun _ => ⟨timing.until_, timing.last, count⟩, fun repair _ => ⟨fun _ => phase repair, ?_⟩⟩
    intro same
    rw [same] at moved
    exact (Nat.lt_irrefl _ moved).elim
  · obtain ⟨ack, _, _, r, stage, after, una2⟩ := ack_stage_after henv hack
    have go := TcpLayerTopAckStageGate.after_ack_go_gate _ _ _ _ r c2 after
    have notAdvancing : ¬ c.send.una.val < ack.val := by
      intro advancing
      have acked : c2.send.una = ack := by simp only [una2, advancing, ↓reduceIte]
      exact moved (by rw [acked]; exact advancing)
    have lower : 4294967296 ≤ c.send.una.val := by
      have cycle : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
      rw [← cycle]
      exact Nat.le_trans henv.iss_lo henv.iss_le_una
    have upper : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
    have span : c.send.max.val - c.send.una.val < 2147483648 := by have := henv.flight_le; omega
    have notSynSent : c.state ≠ .SynSent := by
      rcases henv.state with state | state | state | state | state | state <;>
        rw [state] <;> intro impossible <;> cases impossible
    have noSack (repair : c.congestion.repair = .Partial) : c.agreed.sack ≠ .On := by
      intro on
      have mode := (hrec.1.fast_gate hst.four).2.1 notSynSent on
      rw [repair] at mode
      cases mode
    have atMax : r.send.next = r.send.max := by
      have before := congrArg UScalar.val ((hrec.1.fast_gate hst.four).2.2.2 oldFast).1
      have next := ack_next henv hack
      have max : c2.send.max = c.send.max := (TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws)
        henv hack).2.2.2.2.2.2.2.1
      have := henv.una_le_max
      simp only [una2, notAdvancing, ↓reduceIte] at next
      rw [← go.send]
      exact UScalar.eq_of_val_eq (by rw [max]; omega)
    obtain ⟨budget, timing, count, phase⟩ := TcpLayerTopRoundArrive.same_ack_round_reason stage oldFast
      notAdvancing atMax henv.cong.1 sackBound lower upper henv.una_le_max span noSack
    refine ⟨by rw [go.send_cold]; exact budget, fun _ => ⟨by rw [go.send_cold]; exact timing.until_,
      by rw [go.send_cold]; exact timing.last, ?_⟩, fun repair noLost => ⟨fun adv => (moved adv).elim, ?_⟩⟩
    · rw [go.send_cold]
      rcases count with same | ⟨zero, covered | ⟨_, expired⟩⟩
      · exact Or.inl same
      · exact Or.inr ⟨zero, Or.inl covered⟩
      · exact Or.inr ⟨zero, Or.inr (Or.inl expired)⟩
    · intro _
      obtain ⟨countKept, mark, resendKept⟩ := phase repair
      rw [go.send_cold, go.resend, resendKept]
      exact ⟨countKept, mark, Iff.rfl, noLost⟩

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec hrun hout x hx es hlog hes in
theorem ack_nonadvancing_initial_window (same : c2.send.una = c.send.una)
    (notFast : c2.congestion.recovery ≠ .Fast) :
    TcpLayerTopAckStageGate.iwBit c2 = TcpLayerTopAckStageGate.iwBit c ∧
      c2.send_cold.iw_sent = c.send_cold.iw_sent := by
  obtain ⟨ack, _, _, r, stage, after, una⟩ := ack_stage_after henv hack
  have go := TcpLayerTopAckStageGate.after_ack_go_gate _ _ _ _ r c2 after
  have step : ¬ c.send.una.val < ack.val := by
    intro advancing
    rw [una, ite_eq_left advancing] at same
    rw [same] at advancing
    exact (Nat.lt_irrefl _ advancing).elim
  obtain ⟨bit, sent⟩ := stage.nonadvancing_initial_window _ _ _ _
    henv.cong.1 step (by rw [← go.congestion]; exact notFast)
  exact ⟨by change c2.cold_mask.val &&& conn.COLD_IW.val = _; rw [go.mask]; exact bit,
    by rw [go.send_cold]; exact sent⟩

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec hrun hout x hx es hlog hes in
theorem ack_nonadvancing_credit (same : c2.send.una = c.send.una)
    (notFast : c2.congestion.recovery ≠ .Fast) (active : c2.send_cold.limited_credit ≠ 0#u8) :
    ∃ ack, seq.lift_seq c.send.una sg.ack = ok ack ∧
      ((¬ TcpLayerTopCloseArriveAckSyncSpec.CountedDuplicate c sg ack ∧
          c2.send_cold.limited_credit = c.send_cold.limited_credit) ∨
        (TcpLayerTopCloseArriveAckSyncSpec.CountedDuplicate c sg ack ∧
          c2.congestion.duplicate_acks.val < 3 ∧
          (c.agreed.sack = .Off ∨ TcpLayerTopCloseArriveAckSyncSpec.SackLearned
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            c sack sack_len))) := by
  obtain ⟨ack, lifted, _, r, stage, after, una⟩ := ack_stage_after henv hack
  have go := TcpLayerTopAckStageGate.after_ack_go_gate _ _ _ _ r c2 after
  have step : ¬ c.send.una.val < ack.val := by
    intro advancing
    rw [una, ite_eq_left advancing] at same
    rw [same] at advancing
    exact (Nat.lt_irrefl _ advancing).elim
  refine ⟨ack, lifted, ?_⟩
  rw [go.send_cold, go.congestion]
  exact stage.nonadvancing_credit _ _ _ _ henv.cong.1 step
    (by rw [← go.congestion]; exact notFast) (by rw [← go.send_cold]; exact active)

omit hrel hNB hDue hrun hout es hlog hes in
/-- `RowRecovery.lost_owed` of `c2`: a `Lost` resend stays owed only in fast recovery across the
ACK stage (`AckSackStage.retx`); before it SND.UNA < SND.MAX, as after it. -/
theorem ack_lostFast (segment : SegRel sg arv.segment)
    (ackFlag : arv.segment.header.flags.ack = true) :
    TcpLayerTopRowRecovery.LostFast c2 := by
  obtain ⟨ack, lifted, hi, r, stage, after, una2⟩ := ack_stage_after henv hack
  have go := TcpLayerTopAckStageGate.after_ack_go_gate _ _ _ _ r c2 after
  have unaPos : 0 < c.send.una.val := by
    have := henv.iss_lo; have := henv.iss_le_una
    have : 0 < seq.CYCLE.val := by rewrite [seq.CYCLE_eq]; decide
    omega
  obtain ⟨-, lostImp⟩ := TcpLayerTopAckStageRetx.AckSackStage.retx _ _ _ _ stage henv.cong.1 unaPos
  obtain ⟨-, unaLe⟩ := ack_karn hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  obtain ⟨_, _, _, _, smax⟩ :=
    ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  intro _ lt l
  have lt0 : c.send.una.val < c.send.max.val := by
    have : c2.send.max.val = c.send.max.val := congrArg UScalar.val smax
    omega
  have old : TcpLayerTopAckStageRetx.LostP c := hrec.1.lost_owed hst.four lt0
  have l' : r.incarnation.resend = .Lost := by rw [← go.resend]; exact l
  rw [go.congestion]
  exact lostImp old l'

omit hrel hNB hDue hrec hrun in
/-- The arrival adds no initial-window sends. With no new data acknowledged since
establishment, its ACK advances only when it first establishes the connection. -/
theorem ack_initial_history (segment : SegRel sg arv.segment)
    (notSyn : arv.segment.header.flags.syn = false) (ackFlag : arv.segment.header.flags.ack = true) :
    (established inc'.agreed inc'.proto = true → firstDataAcked inc'.agreed inc'.proto = false →
      (established inc.agreed inc.proto = true ↔ c2.send.una = c.send.una)) ∧
    TcpLayerTopRowIwCount.iwSends inc'.agreed (entries inc'.log) =
      TcpLayerTopRowIwCount.iwSends inc.agreed (entries inc.log) ∧ synLost inc'.proto = synLost inc.proto := by
  have reactions : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have agreed := go_agreed henv hout
  have logAfter : entries inc'.log = (entries inc.log ++ [Entry.received x m]) ++ es := by
    rw [hlog]; simp
  have noSyn : x.seg.header.flags.syn = false := by rw [hx]; exact notSyn
  have isAck : x.seg.header.flags.ack = true := by rw [hx]; exact ackFlag
  have processed : x.d.action = .process := by rw [hx]; rfl
  have sends : TcpLayerTopRowIwCount.iwSends inc'.agreed (entries inc'.log) =
      TcpLayerTopRowIwCount.iwSends inc.agreed (entries inc.log) := by
    rw [agreed, hlog, TcpLayerTopRowIwCount.iwSends_append_not_sent _ _ _
      (burst_entries_no_sent hes)]
  have lost : synLost inc'.proto = synLost inc.proto := by
    change synLost (proj (entries inc'.log)) = synLost inc.proto
    rw [logAfter, TcpLayerTopRowRecovery.append_of_snoc TcpLayerTopRowRecovery.Silent
      (fun tr => synLost (proj tr)) TcpLayerTopRowRecovery.synLost_snoc_silent]
    · rw [TcpLayerTopRowRecovery.proj_snoc_received]
      exact TcpLayerTopHandshakeSynRecvGoReact.synLost_snoc_nonsyn inc.proto x noSyn
    · intro e he
      rcases reactions e he with silent | ⟨_, _, rfl⟩
      · exact silent.silent
      · exact Or.inl rfl
  refine ⟨?_, sends, lost⟩
  intro live data
  have sent := (ack_snd_before hR hRows hslot hst hcs hm henv).2.2.2.2.2
  have estEq := ack_established hR hRows hslot hst hcs hm henv hout x hx es hlog hes notSyn ackFlag
  obtain ⟨ack, lifted, _, _, _, _, _, una, _, _⟩ := ack_stage henv hack
  obtain ⟨_, _, _, _, _, _, ack', lifted', _, _, _, acksEq, _⟩ :=
    TcpLayerTopDataGeneralGoAckSndRow.go_ack_sender_log (x := x) (bufLaw laws) (runsLaw laws)
      henv hm sent (by rw [hx]; exact segment) processed isAck hack
  rw [TcpLayerArrive.ok_inj (lifted'.symm.trans lifted)] at acksEq
  change acksNew inc.agreed inc.proto x = _ at acksEq
  by_cases adv : c.send.una.val < ack.val
  · rw [una, ite_eq_left adv]
    refine ⟨fun old => ?_, fun same => ?_⟩
    · change firstDataAcked inc'.agreed (proj (entries inc'.log)) = false at data
      rw [agreed, logAfter] at data
      have head := TcpLayerTopRowRecovery.firstDataAcked_append_false _ es _ data
      rw [TcpLayerTopRowRecovery.proj_snoc_received] at head
      change firstDataAcked inc.agreed (inc.proto ++ [.received x]) = false at head
      have newAck : acksNew inc.agreed inc.proto x = true := by rw [acksEq]; exact decide_eq_true adv
      rw [TcpLayerTopRowIwCount.firstDataAcked_snoc_ack _ _ _ old newAck] at head
      cases head
    · rw [same] at adv
      exact (Nat.lt_irrefl _ adv).elim
  · have noNew : acksNew inc.agreed inc.proto x = false := by rw [acksEq]; exact decide_eq_false adv
    rw [estEq, noNew, Bool.or_false] at live
    rw [una, ite_eq_right adv]
    exact ⟨fun _ => rfl, fun _ => live⟩

end Go
end TcpLayerTopOpenGoRowRecords
