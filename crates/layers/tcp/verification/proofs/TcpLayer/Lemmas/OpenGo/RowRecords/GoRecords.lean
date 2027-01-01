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
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.AckStage.First
import TcpLayer.Lemmas.AckStage.Gate.AdvanceUnaInnerGate
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.DuePlus.States
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Call.Lists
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
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Congestion
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.OpenGo.Facts
import TcpLayer.Lemmas.OpenGo.Reads.OpenTailFin
import TcpLayer.Lemmas.OpenGo.Reads.ReadsFinAckOwedClose
import TcpLayer.Lemmas.OpenGo.RowRecords.AckHandoff
import TcpLayer.Lemmas.OpenGo.RowRecords.AckIwCountNonadvancing
import TcpLayer.Lemmas.OpenGo.RowRecords.AckRoundStage
import TcpLayer.Lemmas.OpenGo.RowRecords.AckStageAfter
import TcpLayer.Lemmas.OpenGo.RowRecords.DeferredRtoOriginProbeTime
import TcpLayer.Lemmas.OpenGo.RowRecords.GoCwndFloor
import TcpLayer.Lemmas.OpenGo.RowRecords.GoRtoArmed
import TcpLayer.Lemmas.OpenGo.RowRecords.Tail
import TcpLayer.Lemmas.OpenGo.Tail
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Ack.AdvEnterSyncs
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Retx
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.First
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.Base
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Timers.Tick.Close.Row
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

open TcpLayerTopTimersTickCloseRow

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopOpenGoRowRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Go

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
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
  (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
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

omit hrel hR hNB hDue hcs hout x hx es hlog hes in
/-- A FIN taken by the text stage owes its ACK (`open_tail_fin`,
`reads_finAckOwed_open`); a CLOSE-WAIT / CLOSING / LAST-ACK row keeps the old
row's (`reads_finAckOwed_close`), by `tail_out`. -/
theorem go_finAckOwed {net : TcpProtoSpec.Network}
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) : FinAckOwed c' := by
  have gv := TcpLayerTopOpenGoTail.goVerdict_of (config.receive_bytes (slotRecordId at_ c)) key henv hflags.1
    hflags.2.1 hflags.2.2 hverd hact
  rcases tail_out hRows hslot hst.four hm hrec henv hack hrun hseg hflags hverd hact hbytes with ⟨hcl, hrfin⟩ | ⟨-, hrfin, out⟩
  · exact TcpLayerTopOpenGoReads.reads_finAckOwed_close (bufLaw laws) (runsLaw laws) henv hm hcl
      hrfin hseg hflags.1 hflags.2.1 hflags.2.2 gv hack hrun hrec.2.1.fin_ack_owed
  · exact TcpLayerTopOpenGoReads.reads_finAckOwed_open
      (TcpLayerTopOpenGoReads.open_tail_fin (bufLaw laws) (runsLaw laws) henv hack hrfin out)

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- **The ACK stage keeps cwnd and ssthresh within the largest window** (`RowReads.cwnd_le_largest`),
over every branch of `arrive_ack_with`. An ACK of new data: in fast recovery a full ACK sets cwnd to
ssthresh, which it does not raise (`FullAck`), and a partial one keeps ssthresh and grows cwnd at most
to the largest window, or to SMSS without SACK (`PartialAck`); outside it the ECN-Echo path only
lowers (`EceAckFrame`), and `open_ack` and CUBIC's new ACK cap their growth
(`open_ack_le_largest`, `cubic_new_ack_bounds`). A duplicate: the third one enters fast
recovery with ssthresh at most `lossThresholdFor` of the flight and cwnd at most three SMSS above
it (`AckDuplicateOutcome`); the others keep ssthresh and inflate cwnd only up to the largest window
(`DupQuiet`). The SACK loss entry after either sets ssthresh to at most `lossThresholdFor` of the
flight and cwnd to at most ssthresh (`SackEntryCong`). The flight is at most SND.MAX − SND.UNA ≤
1073741826 (`OpenEnv.flight_le`) and SMSS at most 65535 (`CongestionWf`), so every loss value stays
below 1073725440 (`lossThresholdFor_le`). -/
theorem ack_cwndLe
    (old : c.congestion.cwnd.val ≤ 1073725440 ∧ c.congestion.ssthresh.val ≤ 1073725440) :
    c2.congestion.cwnd.val ≤ 1073725440 ∧ c2.congestion.ssthresh.val ≤ 1073725440 := by
  have mss : c.congestion.mss.val ≤ 65535 := henv.cong.1
  have flight := henv.flight_le
  -- the SACK loss entry, after either kind of ACK
  have entryLe : ∀ (b : conn.Conn Bf Rn) (sk : assemble.Runs Rn) (n : congestion.Congestion),
      b.send.max.val - b.send.una.val ≤ c.send.max.val - c.send.una.val →
      b.congestion.mss = c.congestion.mss →
      TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
        (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst) b sk n →
      n.cwnd.val ≤ 1073725440 ∧ n.ssthresh.val ≤ 1073725440 := by
    intro b sk n fl bm e
    obtain ⟨-, -, -, -, -, -, -, ss, cw, -⟩ := e
    have bound := Nat.le_trans ss (lossThresholdFor_le _ _ _ (by omega) (by rw [bm]; exact mss))
    exact ⟨by omega, by omega⟩
  obtain ⟨ack, lifted, -, hle, r, stage, -, una, -, cong, -⟩ :=
    ack_stage henv hack
  have unaLimit : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have nsr : c.state ≠ .SynReceived := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> intro h <;> cases h
  have ntw : c.state ≠ .TimeWait := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> intro h <;> cases h
  by_cases advA : c.send.una.val < ack.val
  · by_cases cf : c.congestion.recovery = .Fast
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
      have bmss : before.congestion.mss = c.congestion.mss := by
        by_cases over : c.congestion.recover.val < ack.val
        · exact (full over).2.2.1
        · exact (part (Nat.le_of_not_lt over)).2.2.1
      have ble : before.congestion.cwnd.val ≤ 1073725440 ∧
          before.congestion.ssthresh.val ≤ 1073725440 := by
        by_cases over : c.congestion.recover.val < ack.val
        · obtain ⟨-, -, -, -, -, cw, ss, -⟩ := full over
          have cw' := congrArg UScalar.val cw
          exact ⟨by omega, by omega⟩
        · obtain ⟨-, -, -, -, -, ss, -, -, -, -, cw⟩ := part (Nat.le_of_not_lt over)
          exact ⟨by omega, by omega⟩
      rw [tail.1]
      rcases branch with ⟨_, _, same⟩ | ⟨_, _, entered⟩
      · rw [same]; exact ble
      · exact entryLe before _ after.congestion (by rw [bu, bm]; omega) bmss entered
    · by_cases echo : c.agreed.ecn = .On ∧ (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = true
      · obtain ⟨ce, before, after, frame, -, -, bcong, -, bu, bm, -, -, tail, branch, -⟩ :=
          TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_congestion_cases_ece (runsLaw laws) henv.iss_le_una henv.sacked
            unaLimit henv.cong nsr ntw henv.next_lim henv.send_shift hack lifted advA hle cf
            echo.1 echo.2
        have fm := frame.mss_kept
        have fcw : ce.cwnd.val ≤ c.congestion.cwnd.val := frame.cwnd_le
        have fss := Nat.le_trans frame.ssthresh_le (TcpEffect.ackCongestion_ssthresh_le old.2)
        have bmss : before.congestion.mss = c.congestion.mss := by rw [bcong]; exact fm
        have ble : before.congestion.cwnd.val ≤ 1073725440 ∧
            before.congestion.ssthresh.val ≤ 1073725440 := by
          rw [bcong]
          exact ⟨by show ce.cwnd.val ≤ _; omega, by show ce.ssthresh.val ≤ _; omega⟩
        rw [tail.1]
        rcases branch with ⟨_, _, same⟩ | ⟨_, _, entered⟩
        · rw [same]; exact ble
        · exact entryLe before _ after.congestion (by rw [bu, bm]; omega) bmss entered
      · have noEcho : c.agreed.ecn = .Off ∨ (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = false := by
          cases enabled : c.agreed.ecn
          · exact Or.inl rfl
          · cases ece : (TcpProtoSpec.Flags.ofNat sg.flags.val).ece
            · exact Or.inr rfl
            · exact (echo ⟨enabled, ece⟩).elim
        obtain ⟨bytes, pass, r, cg, before, after, step, bcong, -, -, bu, bm, -, -, tail, branch, -, cubic, -⟩ :=
          TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_congestion_cases_cc (runsLaw laws) henv.iss_le_una henv.sacked
            unaLimit henv.cong.1 nsr ntw henv.next_lim henv.send_shift hack lifted advA hle cf
            noEcho henv.cold
        have hcwHy : (TcpEffect.hyAcked (TcpEffect.ackCongestion c ack) ack c.send.max pass r).cwnd = c.congestion.cwnd :=
          TcpLayerTopDataGeneralGoAdvCong.hyAcked_cwnd _ ack c.send.max pass r
        have hmsHy : (TcpEffect.hyAcked (TcpEffect.ackCongestion c ack) ack c.send.max pass r).mss = c.congestion.mss :=
          TcpLayerTopDataGeneralGoAdvCong.hyAcked_mss _ ack c.send.max pass r
        have hrecHy : (TcpEffect.hyAcked (TcpEffect.ackCongestion c ack) ack c.send.max pass r).recovery = c.congestion.recovery :=
          TcpLayerTopDataGeneralGoAdvCong.hyAcked_recovery _ ack c.send.max pass r
        have hssHy := TcpLayerTopDataGeneralGoAdvCong.hyAcked_ssthresh_le (TcpEffect.ackCongestion c ack) ack c.send.max pass r
        have cgLe : cg.cwnd.val ≤ 1073725440 ∧ cg.ssthresh.val ≤ (TcpEffect.ackCongestion c ack).ssthresh.val ∧
            cg.mss = c.congestion.mss := by
          rcases step with h | ⟨alg, sh⟩
          · obtain ⟨c1, h1, m1, -, -, s1, -, -⟩ :=
              TcpLayerTopCloseArriveCcSpec.open_ack_total_spec
                (TcpEffect.hyAcked (TcpEffect.ackCongestion c ack) ack c.send.max pass r) bytes c.send.una c.send.max
            rw [h] at h1
            obtain rfl := TcpLayerArrive.ok_inj h1
            exact ⟨open_ack_le_largest h (by rw [hcwHy]; exact old.1), by rw [s1]; exact hssHy, m1.trans hmsHy⟩
          · obtain ⟨-, _, _, _, _, run⟩ := cubic alg
            have hs := sh.of_hyAcked
            exact ⟨(cubic_new_ack_bounds run (by rw [hrecHy]; exact cf) (by rw [hcwHy]; exact old.1)).2,
              hs.2.1, hs.mss⟩
        have bmss : before.congestion.mss = c.congestion.mss := by rw [bcong]; exact cgLe.2.2
        have ble : before.congestion.cwnd.val ≤ 1073725440 ∧
            before.congestion.ssthresh.val ≤ 1073725440 := by
          rw [bcong]
          exact ⟨cgLe.1, cgLe.2.1.trans (TcpEffect.ackCongestion_ssthresh_le old.2)⟩
        rw [tail.1]
        rcases branch with ⟨same, -⟩ | ⟨-, -, entered⟩
        · rw [same]; exact ble
        · exact entryLe before _ after.congestion (by rw [bu, bm]; omega) bmss entered
  · have nadv : ack.val ≤ c.send.una.val := Nat.le_of_not_lt advA
    by_cases entry : TcpLayerTopCloseArriveAckSyncSpec.DuplicateAckEntry c sg ack
    · -- the third duplicate: fast recovery entered, so the SACK check keeps the row
      obtain ⟨prepared, acked, selected, facts⟩ := stage
      have frame := facts.ece_frame
      have pu := facts.prepared_una
      have pm := facts.prepared_max
      have dup := facts.nonadvancing
      have outcome := facts.sack_outcome
      have rcong := facts.row_congestion
      have same := facts.same_duplicate_entry
      obtain ⟨dupOut, -⟩ := dup advA
      obtain ⟨source, guard⟩ := same.mpr entry
      obtain ⟨-, -, -, fresh, -⟩ := dupOut
      obtain ⟨-, -, -, -, fast, -, -, ss, cw, -⟩ := fresh source guard
      have sel : selected.congestion = acked.congestion := by
        rcases outcome with s | entryFacts
        · exact s.congestion
        · obtain ⟨pre, hpre, hrec'⟩ := entryFacts.recovery
          have idle := hrec'.idle
          rw [hpre.congestion, fast] at idle; cases idle
      have pmss : prepared.congestion.mss.val ≤ 65535 := by rw [frame.mss_kept]; exact mss
      have bound := Nat.le_trans ss (lossThresholdFor_le _ _ _ (by rw [pu, pm]; omega) pmss)
      rw [cong, rcong, sel]
      exact ⟨by omega, by omega⟩
    · obtain ⟨cg, c3, frame, -, dupq, nodup, branch, -⟩ :=
        TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
          (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
          (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) henv.sacked unaLimit
          henv.cong henv.cold (Nat.le_trans henv.iss_lo henv.iss_le_una)
          (Nat.le_of_lt henv.max_lim) henv.state hack lifted nadv
      have c3Le : c3.cwnd.val ≤ 1073725440 ∧ c3.ssthresh.val ≤ 1073725440 ∧
          c3.mss = c.congestion.mss := by
        have fr := frame
        obtain ⟨fm, -, -, -, fcw, fss, -⟩ := fr
        by_cases D : ack = c.send.una ∧ c.send.iss.val < c.send.una.val ∧
            (sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
              c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
              c.last_rx_ack_window = sg.window)
        · obtain ⟨heq, -, -, -, cap⟩ := dupq D.1 D.2.1 D.2.2 (fun g => entry
            (dupEntry_of_guard frame D.1 D.2.1 D.2.2.1 D.2.2.2.1 D.2.2.2.2.1 D.2.2.2.2.2.1
              D.2.2.2.2.2.2 g))
          have hs := congrArg (fun z : congestion.Congestion => z.ssthresh.val) heq
          have hm := congrArg congestion.Congestion.mss heq
          dsimp only at hs hm
          exact ⟨by omega, by omega, hm.trans fm⟩
        · obtain ⟨heq, cw⟩ := nodup (fun ha ac tests => D ⟨ha, ac, tests⟩)
          have hs := congrArg (fun z : congestion.Congestion => z.ssthresh.val) heq
          have hm := congrArg congestion.Congestion.mss heq
          dsimp only at hs hm
          exact ⟨by omega, by omega, hm.trans fm⟩
      rcases branch with ⟨same, -⟩ | ⟨r3, -, pre, entered, -⟩
      · rw [same]; exact ⟨c3Le.1, c3Le.2.1⟩
      · exact entryLe r3 _ c2.congestion (Nat.le_of_eq (by rw [pre.1, pre.2.1]))
          (by rw [pre.2.2.2.1]; exact c3Le.2.2) entered

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- `cwnd_le_largest` of the final row: the tail keeps the congestion state (`TailKeep`). -/
theorem go_cwndLe (k : TailKeep c2 c') : CwndLeLargest c' := by
  intro _
  rw [k.cong]
  exact ack_cwndLe hR hRows hslot hst hcs hm hrec henv hack (hrec.2.1.cwnd_le_largest hst.four)

omit hrel hNB hDue hrun in
/-- **`RowReads` of the final row** against the new log, field by field. -/
theorem go_rowReads
    (st' : HasFourTuple c'.state ∧ c'.state ≠ .SynSent ∧ c'.state ≠ .SynReceived)
    (k : TailKeep c2 c') (segment : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true)
    (gk : TcpLayerTopOpenGoReads.GoKeeps c c') (hrc : RowRecovery c' inc')
    (hrfs : RecvFinState c') (hfa : FinAckOwed c') (hra : RtoArmed c') (hcnt : ClosingNoText c')
    (hsa : SynAckAckOwed c' inc') (hfc : Fw1SynCong c' inc')
    (hred : c'.ecn.reduced_until = c2.ecn.reduced_until)
    (hres : c'.incarnation.resend = c2.incarnation.resend) (hfsa : FirstSynAckOwed c' inc')
    (hcte : ClosingTwEarly c') :
    RowReads deviceMtu c' inc' := by
  have hsts : c'.state ∈
      [.Established, .FinWait1, .FinWait2, .CloseWait, .Closing, .LastAck, .TimeWait] := by
    obtain ⟨four, nss, nsr⟩ := st'
    revert four nss nsr
    cases c'.state <;> simp [HasFourTuple]
  refine TcpLayerTopRowReads.RowReads.of_states
    [.Established, .FinWait1, .FinWait2, .CloseWait, .Closing, .LastAck, .TimeWait] hsts ?_
  states_rest
  case timer_resend_cursor => exact go_resendCursor hR hRows hslot hst hcs hm hrec henv hack k hres
  case ka_off_probes => exact go_kaOffProbes hRows hslot hst hrec gk
  case tw_probes_zero => exact go_twProbesZero hRows hslot hst hrec gk
  case ecn_off_quiet => exact go_ecnOffQuiet hst hrec gk
  case ecn_may_mark => exact go_ecnMayMark hst hrec henv hack x hx es hlog hes k hsyn
  case fast_una_le => exact go_fastUnaLe hR hRows hslot hst hcs hm hrec henv hack k
  case cwnd_le_largest => exact go_cwndLe hR hRows hslot hst hcs hm hrec henv hack k
  case cwnd_floor => exact go_cwndFloor hR hRows hslot hst hcs hm hrec henv hack k gk
  case fast_recover_lt_ru => exact go_fastRecoverLtRu hR hRows hslot hst hcs hm hrec henv hack k hred
  case tw_no_handoff => exact go_twNoHandoff hrc
  case challenge_sync => exact go_challengeSync hst hrec henv hout x es hlog gk
  case probe_sync =>
    exact go_probeSync hR hcs hm hrec henv hack hout x hx es hlog hes k gk segment hsyn ackFlag
  case fin_ack_owed => exact hfa
  case syn_unseen => exact go_synUnseen hst hrec henv gk
  case synack_head => exact go_synackHead hst hrec henv hout x es hlog hes
  case shift_off => exact go_shiftOff hst hrec henv hack k
  case closing_no_text => exact hcnt
  case synack_ack => exact hsa
  case rto_armed => exact hra
  case fw1_syn_cong => exact hfc
  case recv_fin_state => exact hrfs
  case mss_pos =>
    intro _
    rw [k.cong, TcpLayerTopOpenGoReads.ack_mss (bufLaw laws) (runsLaw laws) henv hack]
    exact hrec.2.1.mss_pos hst.four
  case fin_past_iss => exact go_finPastIss hst hrec henv hack k gk
  case iss_guard => exact go_issGuard henv hack k gk
  case first_syn_ack => exact hfsa
  case closing_tw_early => exact hcte

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec henv hack hrun hout x hx es hlog hes in
private theorem entry_evidence {a : Agreed} {tr burst : List (Entry Msg)}
    {rx : Rx} {more : RecvMore}
    (reactions : ∀ e ∈ burst, ReactEntry e)
    (closed : (lossEpisode a (tr ++ [.received rx more])).1 = none)
    (lost : ∃ t y, Entry.lossDetected t y ∈ burst)
    (namesUna : ∀ t y, Entry.lossDetected t y ∈ burst →
      y = (sndState a (proj (tr ++ .received rx more :: burst))).una)
    (valid : LossDetectedOk a (tr ++ .received rx more :: burst)) :
    3 ≤ dupAcks a (tr ++ .received rx more :: burst) ∨
      3 ≤ sackDupAcks a (tr ++ .received rx more :: burst) ∨
      EntryLost a (tr ++ .received rx more :: burst) := by
  obtain ⟨before, t, y, after, rfl, clean⟩ := split_first_loss burst lost
  let base := tr ++ [.received rx more]
  let preLoss := base ++ before
  let complete := tr ++ .received rx more :: (before ++ .lossDetected t y :: after)
  have traceEq : complete = preLoss ++ .lossDetected t y :: after := by
    simp [complete, preLoss, base, List.append_assoc]
  have allReactions : ∀ e ∈ before ++ .lossDetected t y :: after, Reaction e :=
    fun e member => reaction_of_react (reactions e member)
  have beforeReactions : ∀ e ∈ before, Reaction e :=
    fun e member => allReactions e (List.mem_append_left _ member)
  have beforeQuiet : ∀ e ∈ before, Quiet e := by
    intro e member
    rcases beforeReactions e member with quiet | ⟨s, z, eq⟩
    · exact quiet
    · exact False.elim (clean e member s z eq)
  have prefixClosed : (lossEpisode a preLoss).1 = none := by
    rw [show preLoss = base ++ before from rfl,
      append_quiet_of_snoc (lossEpisode a) (lossEpisode_snoc_quiet a) base before beforeQuiet]
    exact closed
  have atLoss : complete[preLoss.length]? = some (.lossDetected t y) := by
    rw [traceEq, List.getElem?_append_right (Nat.le_refl _)]
    simp
  have takePrefix : complete.take preLoss.length = preLoss := by simp [traceEq]
  have sndSame : sndState a (proj preLoss) = sndState a (proj complete) := by
    rw [traceEq]
    exact (sndState_append_reaction a preLoss _ (fun e member =>
      allReactions e (List.mem_append_right _ member))).symm
  have lossOk := valid _ (TcpLayerTopCloseCall.mem_prefixes_of_getElem? atLoss)
  rw [takePrefix] at lossOk
  change _ ∧ ((_ ∧ ((_ ∧ _) ∨ _)) ∨ (_ ∧ fastRetransmitLoss a preLoss t y = true) ∨
    ((lossEpisode a preLoss).1.isSome = true ∧ _)) ∧ _ at lossOk
  have dupSame : dupAcks a complete = dupAcks a preLoss := by
    rw [traceEq, append_reaction_of_snoc (dupAcks a) (dupAcks_snoc_reaction a)]
    intro e member
    exact allReactions e (List.mem_append_right _ member)
  have sackDupSame : sackDupAcks a complete = sackDupAcks a preLoss := by
    rw [traceEq, TcpLayerTopRowSackDup.sackDupAcks_append_neutral]
    intro e member
    rcases reactions e (List.mem_append_right _ member) with
      ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
      exact ⟨fun _ _ => nofun, fun _ => nofun⟩
  change 3 ≤ dupAcks a complete ∨ 3 ≤ sackDupAcks a complete ∨ EntryLost a complete
  rcases lossOk.2.1 with ⟨_, hdup | hlost⟩ | ⟨_, hfast⟩ | ⟨hopen, -⟩
  · rcases hdup.1 with hd | hsd
    · left; rw [dupSame]; exact hd
    · right; left; rw [sackDupSame]; exact hsd
  · right; right
    refine ⟨preLoss.length, t, y, (List.getElem?_eq_some_iff.mp atLoss).1, atLoss, ?_, ?_, ?_, ?_⟩
    · simp [takePrefix, prefixClosed]
    · intro j hj hbound
      have split : complete = (preLoss ++ [.lossDetected t y]) ++ after := by
        simpa [List.append_assoc] using traceEq
      have opened := lossEpisode_isSome_of_lossDetected a preLoss [.lossDetected t y]
        (by intro e he; rw [List.mem_singleton] at he; subst e; exact Or.inr ⟨t, y, rfl⟩)
        ⟨t, y, by simp⟩
      rw [split] at hbound ⊢
      let start := preLoss ++ [Entry.lossDetected t y]
      by_cases atStart : j = start.length
      · subst j
        change (lossEpisode a ((start ++ after).take start.length)).1.isSome = true
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        exact opened
      · have pastStart : start.length < j := by
          simp only [start, List.length_append, List.length_singleton] at atStart ⊢
          omega
        exact TcpLayerTopRowSackFirst.open_append_reaction
          (fun e he => allReactions e (List.mem_append_right _ (List.mem_cons_of_mem _ he)))
          opened j pastStart hbound
    · rw [takePrefix, ← namesUna t y (by simp)]
      exact hlost
    · rw [takePrefix, sndSame]
  · left
    have beforeIsReaction : ∀ e ∈ before, e.isReaction = true := by
      intro e he
      rcases reactions e (List.mem_append_left _ he) with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
        ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨s, z, eq⟩ <;> first | rfl |
          exact False.elim (clean e he s z eq)
    have prefixRx : preLoss = tr ++ .received rx more :: before := by simp [preLoss, base]
    unfold fastRetransmitLoss at hfast
    rw [prefixRx, TcpLayerTopDataProcTail.lastTrigger_append_head_react _ _ _ rfl beforeIsReaction] at hfast
    dsimp only at hfast
    rw [TcpLayerTopDataProcTail.take_append_head_react] at hfast
    simp only [Bool.and_eq_true] at hfast
    have entered := hfast.1.1
    unfold entersFastRecovery at entered
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at entered
    rw [dupSame, show preLoss = base ++ before from rfl,
      append_reaction_of_snoc (dupAcks a) (dupAcks_snoc_reaction a) base before beforeReactions,
      show base = tr ++ [.received rx more] from rfl, TcpLayerTopDataProcSnd.dupAcks_snoc_rx]
    have old : acksNew a (proj tr) rx = false := by
      exact TcpProtoSpec.acksNew_false_of_duplicate entered.1.1.1
    rw [old, entered.1.1.1, entered.1.1.2]
    decide
  · simp [prefixClosed] at hopen

omit hrel hNB hDue hrun in
/-- `RowSackCong.first_owed` of `c2` against `inc'` (`AckSackStage.first`). A first resend owed
after the ACK stage: the stage entered fast recovery (HighRxt = SND.UNA; the episode was closed
before, so nothing is resent in it; three duplicate ACKs, or the loss detection that opens the
episode); or a partial ACK in fast recovery (the receipt is the ACK the partial-ACK case names,
and the reactions send nothing); or the resend was owed before and the ACK kept the recovery
state (the old rule, read through the receipt and its reactions); or the window closed after an expiry,
which took SND.NXT back to SND.UNA. -/
theorem ack_firstOwed (k : TailKeep c2 c')
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) :
    TcpLayerTopRowSack.FirstOwed (runsLaw laws) c2 inc' := by
  have react : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have hagreed := go_agreed henv hout
  have nosent : ∀ e ∈ Entry.received x m :: es, ∀ s n, e ≠ .sent s n := by
    intro e he z n h
    rcases List.mem_cons.mp he with rfl | he
    · cases h
    · rcases react e he with q | ⟨t, y, rfl⟩
      · exact q.not_sent z n h
      · cases h
  obtain ⟨ack, lifted, hi, r, stage, after, una2⟩ := ack_stage_after henv hack
  have go := TcpLayerTopAckStageGate.after_ack_go_gate _ _ _ _ r c2 after
  have unaPos : 0 < c.send.una.val := by
    have := henv.iss_lo; have := henv.iss_le_una
    have : 0 < seq.CYCLE.val := by rewrite [seq.CYCLE_eq]; decide
    omega
  obtain ⟨unaLog, -, -, -, smax⟩ :=
    ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  have next := ack_next henv hack
  obtain ⟨_, unaBefore, _, _, _, sent⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  have four := hst.four
  obtain ⟨l', nm', hm'⟩ := go_matched hout
  have four' := go_four hout
  have isAck : x.seg.header.flags.ack = true := by rw [hx]; exact ackFlag
  have noSyn : x.seg.header.flags.syn = false := by rw [hx]; exact notSyn
  have processed : x.d.action = .process := by rw [hx]; rfl
  have hlog' : entries inc'.log = (entries inc.log ++ [Entry.received x m]) ++ es := by
    rw [hlog]; simp
  have hmaxv : c2.send.max.val = c.send.max.val := congrArg UScalar.val smax
  have estEq : established inc'.agreed inc'.proto =
      (established inc.agreed inc.proto || acksNew inc.agreed inc.proto x) := by
    show established inc'.agreed (proj (entries inc'.log)) = _
    rw [hagreed, hlog, show entries inc.log ++ Entry.received x m :: es =
        (entries inc.log ++ [Entry.received x m]) ++ es by simp,
      established_append_reaction _ _ _ react, TcpLayerTopDataRfc.proj_append]
    exact TcpLayerTopDataGeneralGoAckSndRow.established_after_processed_ack henv hm hst.four
      sent noSyn isAck processed
  -- SND.UNA of the log after the receipt and after the reactions
  have unaAfter : (sndState inc.agreed (proj (entries inc.log ++ Entry.received x m :: es))).una =
      UInt32.ofNat c2.send.una.val := by
    rw [show entries inc.log ++ Entry.received x m :: es =
        (entries inc.log ++ [Entry.received x m]) ++ es by simp,
      sndState_append_reaction _ _ _ react, TcpLayerTopRowRecovery.proj_snoc_received]
    exact unaLog
  -- in fast recovery after the step the episode is open (`cong_sync` of the final row)
  have openAfter : c2.congestion.recovery = .Fast → established inc'.agreed inc'.proto = true →
      (lossEpisode inc'.agreed (entries inc'.log)).1.isSome = true := fun f e => by
    obtain ⟨_, _, _, _, _, fastIff, inRec, _⟩ := hm'.cong_sync four' e
    exact (fastIff.mp (by rw [k.cong]; exact f)).elim inRec id
  -- a row in fast recovery has its SYN acknowledged
  have fastAcked : c.congestion.recovery = .Fast → c.send.iss.val < c.send.una.val := fun fast => by
    by_contra acked
    have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by
      have := henv.iss_le_una
      omega)
    rcases (hRows.syn_una_iss_sync at_ c hslot hst.four).2 same with e | e | e | e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · exact (hrec.2.1.fw1_syn_cong (Or.inl e) same).1.not_fast fast
    · exact closing_iss_not_fast hrec e same fast
  have estOf : c.send.iss.val < c.send.una.val → established inc.agreed inc.proto = true :=
    fun acked => by
      have hs := (hm.snd_sync hst.four (Nat.lt_of_lt_of_le acked henv.una_le_max)).2.2.2.1
      unfold established
      rw [henv.peer_syn, hs, decide_eq_true acked]
      rfl
  have hcases := ack_cases hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes
    k.cong segment notSyn ackFlag
  have c2rxt : c2.send_cold.rxt = r.send_cold.rxt := by rw [go.send_cold]
  have una2v : c2.send.una.val = (if c.send.una.val < ack.val then ack.val else c.send.una.val) := by
    rw [una2]; split <;> rfl
  intro four2 hf hmax
  have rfirst : r.incarnation.resend = .First := by rw [← go.resend]; exact hf
  have validLoss : LossDetectedOk inc.agreed (entries inc.log ++ .received x m :: es) := by
    rw [← hagreed, ← hlog]
    exact go_loss_ok hout
  have lossNamesUna : ∀ t y, Entry.lossDetected t y ∈ es →
      y = (sndState inc.agreed (proj (entries inc.log ++ .received x m :: es))).una := by
    intro t y hy
    rw [unaAfter, ← k.send]
    exact hout.loss_una es (by simpa only [hx] using hlog) t y hy
  rcases TcpLayerTopAckStageFirst.AckSackStage.first _ _ _ _ stage henv.cong.1 unaPos rfirst with
    ⟨rFast, rRxt, advRec, nadvNotFast⟩ | ⟨rRxt, rRecover, sub⟩ | ⟨back, flight⟩
  · -- the stage entered fast recovery
    have c2Fast : c2.congestion.recovery = .Fast := by rw [go.congestion]; exact rFast
    have rxtUna : c2.send_cold.rxt.val ≤ c2.send.una.val := by
      rw [c2rxt, rRxt, una2]
    have entered : (lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none →
        (∃ t y, Entry.lossDetected t y ∈ es) → established inc'.agreed inc'.proto = true →
        (c2.congestion.recovery = .Fast ∧
          (lossEpisode inc'.agreed (entries inc'.log)).1.isSome = true ∧
          c2.send_cold.rxt.val ≤ c2.send.una.val ∧
          ((episodeRetransmitted inc'.agreed (entries inc'.log)
                (UInt32.ofNat c2.send.una.val) = false ∧
              (3 ≤ dupAcks inc'.agreed (entries inc'.log) ∨
                3 ≤ sackDupAcks inc'.agreed (entries inc'.log) ∨
                TcpLayerTopRowSack.EntryLost inc'.agreed (entries inc'.log))) ∨
            TcpLayerTopRowSack.PartialSince inc'.agreed (entries inc'.log))) :=
      fun noneRx lossIn est' => by
        obtain ⟨t, y, hy⟩ := lossIn
        refine ⟨c2Fast, openAfter c2Fast est', rxtUna, Or.inl ⟨?_, ?_⟩⟩
        · rw [hagreed, hlog']
          exact TcpLayerTopRowRecovery.episodeRetransmitted_false_of_closed noneRx
            (List.ne_nil_of_mem hy) (fun e he => nosent e (List.mem_cons_of_mem _ he))
        · rw [hagreed, hlog]
          exact entry_evidence hes noneRx ⟨t, y, hy⟩ lossNamesUna validLoss
    rcases hcases with ⟨newAck, adv, -, recover, -, -, loss⟩ |
      ⟨oldAck, noEntry, sameUna, recover, recovery, -⟩ |
      ⟨newAck, adv, -, -, -, -, noneRx, lossIn, -⟩ | ⟨oldAck, entry, sameUna, -⟩
    · exfalso
      have advA : c.send.una.val < ack.val := by
        by_contra h
        rw [una2v] at adv
        simp only [h, ↓reduceIte] at adv
        omega
      have lt := advRec advA
      have newAck' : acksNew inc.agreed inc.proto x = true := newAck
      have est' : established inc'.agreed inc'.proto = true := by
        rw [estEq, newAck', Bool.or_true]
      rcases loss with nf | ⟨-, -, le⟩
      · exact nf est' c2Fast
      · rw [una2v] at le
        simp only [advA, ↓reduceIte] at le
        omega
    · exfalso
      have nadv : ¬ c.send.una.val < ack.val := by
        intro h
        have e1 : c2.send.una.val = ack.val := by rw [una2v]; simp only [h, ↓reduceIte]
        have e2 := congrArg UScalar.val sameUna
        omega
      exact nadvNotFast nadv (by rw [← recovery]; exact c2Fast)
    · have newAck' : acksNew inc.agreed inc.proto x = true := newAck
      exact Or.inl (entered noneRx lossIn (by rw [estEq, newAck', Bool.or_true]))
    · have acked : c.send.iss.val < c.send.una.val := sameUna ▸ ack_past_iss henv hack
      have est' : established inc'.agreed inc'.proto = true := by
        rw [estEq, estOf acked, Bool.true_or]
      rcases entry with enters | ⟨noneRx, lossIn, -⟩
      · -- the third duplicate ACK
        unfold entersFastRecovery at enters
        simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at enters
        refine Or.inl ⟨c2Fast, openAfter c2Fast est', rxtUna, Or.inl ⟨?_, Or.inl ?_⟩⟩
        · rw [hagreed, hlog]
          exact TcpLayerTopRowRecovery.episodeRetransmitted_false_of_closed enters.1.2 (by simp)
            nosent
        · rw [hagreed, hlog', TcpLayerTopRowRecovery.append_reaction_of_snoc (dupAcks inc.agreed)
            (fun tr e re => TcpLayerTopRowRecovery.dupAcks_snoc_reaction _ tr e re) _ _ react,
            TcpLayerTopDataProcSnd.dupAcks_snoc_rx, oldAck, enters.1.1.1, enters.1.1.2]
          simp
      · exact Or.inl (entered noneRx lossIn est')
  · -- `HighRxt` and `recover` kept
    have c2recover : c2.congestion.recover = c.congestion.recover := by rw [go.congestion]; exact rRecover
    have c2rxtK : c2.send_cold.rxt = c.send_cold.rxt := c2rxt.trans rRxt
    rcases sub with ⟨nadv, cFirst, rRecov⟩ | ⟨advA, sub⟩
    · -- no advance: the resend owed before, the recovery state kept
      have sameUna : c2.send.una = c.send.una := by rw [una2]; simp only [nadv, ↓reduceIte]
      have c2rec : c2.congestion.recovery = c.congestion.recovery := by rw [go.congestion]; exact rRecov
      have oldAck : acksNew inc.agreed (proj (entries inc.log)) x = false := by
        rcases hcases with ⟨_, adv, _⟩ | ⟨o, _⟩ | ⟨_, adv, _⟩ | ⟨o, _⟩
        · exact absurd adv (by rw [sameUna]; exact Nat.lt_irrefl _)
        · exact o
        · exact absurd adv (by rw [sameUna]; exact Nat.lt_irrefl _)
        · exact o
      have hmax0 : c.send.una.val < c.send.max.val := by rw [← hmaxv, ← sameUna]; exact hmax
      have hsnd : (sndState inc.agreed (proj (entries inc.log ++ Entry.received x m :: es))).una =
          (sndState inc.agreed (proj (entries inc.log))).una := by
        rw [unaAfter, sameUna, unaBefore]
      rcases hrec.2.2.2.first_owed four cFirst hmax0 with ⟨cf, hep, hrxt, hev⟩ | ⟨cnf, hnxt⟩
      · have hepRx : (lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1.isSome = true := by
          rw [TcpLayerTopRowRecovery.lossEpisode_fst_snoc_received_old _ _ _ _ oldAck]; exact hep
        have openNew := TcpLayerTopRowSackFirst.open_append_rx_reaction (a := inc.agreed)
          (tr := entries inc.log) (x := x) (m := m) react hepRx
        refine Or.inl ⟨by rw [c2rec]; exact cf, ?_, by rw [c2rxtK, sameUna]; exact hrxt, ?_⟩
        · rw [hagreed, hlog]
          have h := openNew (entries inc.log ++ Entry.received x m :: es).length (by simp)
            (Nat.le_refl _)
          rwa [List.take_length] at h
        · rw [hagreed, hlog, sameUna]
          rcases hev with ⟨hfresh, hd | hsd | he⟩ | hp
          · refine Or.inl ⟨?_, Or.inl ?_⟩
            · cases h : episodeRetransmitted inc.agreed
                  (entries inc.log ++ Entry.received x m :: es) (UInt32.ofNat c.send.una.val) with
              | false => rfl
              | true =>
                have h0 := (TcpLayerTopRowRecovery.episodeRetransmitted_append_nosent nosent h).1
                rw [hfresh] at h0
                cases h0
            · rw [show entries inc.log ++ Entry.received x m :: es =
                  (entries inc.log ++ [Entry.received x m]) ++ es by simp,
                TcpLayerTopRowRecovery.append_reaction_of_snoc (dupAcks inc.agreed)
                  (fun tr e re => TcpLayerTopRowRecovery.dupAcks_snoc_reaction _ tr e re) _ _ react,
                TcpLayerTopDataProcSnd.dupAcks_snoc_rx, oldAck]
              simp only [Bool.false_eq_true, ↓reduceIte]
              split <;> omega
          · refine Or.inl ⟨?_, Or.inr (Or.inl ?_)⟩
            · cases h : episodeRetransmitted inc.agreed
                  (entries inc.log ++ Entry.received x m :: es) (UInt32.ofNat c.send.una.val) with
              | false => rfl
              | true =>
                have h0 := (TcpLayerTopRowRecovery.episodeRetransmitted_append_nosent nosent h).1
                rw [hfresh] at h0
                cases h0
            · rw [show entries inc.log ++ Entry.received x m :: es =
                  (entries inc.log ++ [Entry.received x m]) ++ es by simp,
                TcpLayerTopRowSackDup.sackDupAcks_append_neutral inc.agreed _ es
                  (fun e he => by
                    rcases hes e he with
                      ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
                      exact ⟨fun _ _ => nofun, fun _ => nofun⟩)]
              exact Nat.le_trans hsd
                (TcpLayerTopRowSackDup.sackDupAcks_le_snoc_received_of_not_acksNew
                  inc.agreed (entries inc.log) x m oldAck)
          · refine Or.inl ⟨?_, Or.inr (Or.inr (TcpLayerTopRowSackFirst.entryLost_append hsnd openNew he))⟩
            cases h : episodeRetransmitted inc.agreed
                (entries inc.log ++ Entry.received x m :: es) (UInt32.ofNat c.send.una.val) with
            | false => rfl
            | true =>
              have h0 := (TcpLayerTopRowRecovery.episodeRetransmitted_append_nosent nosent h).1
              rw [hfresh] at h0
              cases h0
          · refine Or.inr (TcpLayerTopRowSackFirst.partialSince_append hsnd
              (fun i s n hi hg => ?_) hp)
            rw [List.getElem?_append_right hi] at hg
            exact absurd rfl (nosent _ (List.mem_of_getElem? hg) s n)
      · refine Or.inr ⟨by rw [c2rec]; exact cnf, ?_⟩
        rcases next.quiet fun _ => hnxt with h | h
        · rw [sameUna]; exact Nat.le_trans h hnxt
        · exact h.2
    · -- an ACK of new data
      have una2eq : c2.send.una = ack := by rw [una2]; simp only [advA, ↓reduceIte]
      have advU : c.send.una.val < c2.send.una.val := by rw [una2eq]; exact advA
      have recoverv : c2.congestion.recover.val = c.congestion.recover.val := by rw [c2recover]
      have case1 : acksNew inc.agreed (proj (entries inc.log)) x = true ∧
          ((established inc'.agreed inc'.proto = true → c2.congestion.recovery ≠ .Fast) ∨
            (established inc.agreed inc.proto = true ∧
              (lossEpisode inc.agreed (entries inc.log)).1.isSome = true ∧
              c2.send.una.val ≤ c.congestion.recover.val)) := by
        rcases hcases with ⟨newAck, -, -, -, -, -, loss⟩ | ⟨-, -, sameUna, -⟩ |
          ⟨-, -, -, recEnd, -, -, -, -, recLt⟩ | ⟨-, -, sameUna, -⟩
        · exact ⟨newAck, loss⟩
        · exfalso
          have e2 := congrArg UScalar.val sameUna
          omega
        · exfalso
          omega
        · exfalso
          have e2 := congrArg UScalar.val sameUna
          omega
      obtain ⟨newAck, loss⟩ := case1
      have newAck' : acksNew inc.agreed inc.proto x = true := newAck
      have est' : established inc'.agreed inc'.proto = true := by
        rw [estEq, newAck', Bool.or_true]
      have hmax0 : c.send.una.val < c.send.max.val := by omega
      rcases sub with ⟨rF, ev⟩ | ⟨cnf, cFirst⟩
      · -- a partial ACK in fast recovery
        have c2Fast : c2.congestion.recovery = .Fast := by rw [go.congestion]; exact rF
        obtain ⟨est, hepOld, -⟩ := loss.resolve_left (fun nf => nf est' c2Fast)
        obtain ⟨cf, -⟩ := ack_fast_partial hR hRows hslot hst hcs hm hrec henv hack advU
          c2recover c2Fast
        have rxtUna : c2.send_cold.rxt.val ≤ c2.send.una.val := by
          rcases ev with cFirst | le
          · rcases hrec.2.2.2.first_owed four cFirst hmax0 with
              ⟨_, _, hrxt, _⟩ | ⟨cnf, _⟩
            · rw [c2rxtK]; omega
            · exact absurd cf cnf
          · rw [c2rxt, una2eq]; exact le
        refine Or.inl ⟨c2Fast, openAfter c2Fast est', rxtUna, Or.inr ?_⟩
        rw [hagreed, hlog]
        refine ⟨(entries inc.log).length, x, m, by simp, by simp,
          by rw [List.take_left' rfl]; exact hepOld, by rw [List.take_left' rfl]; exact newAck, ?_,
          fun i s n hji _ hg => ?_⟩
        · rw [unaAfter, show (entries inc.log ++ Entry.received x m :: es).take
              ((entries inc.log).length + 1) = entries inc.log ++ [Entry.received x m] by
            rw [show entries inc.log ++ Entry.received x m :: es =
              (entries inc.log ++ [Entry.received x m]) ++ es by simp]
            exact List.take_left' (by simp), TcpLayerTopRowRecovery.proj_snoc_received]
          exact unaLog
        · rw [List.getElem?_append_right (Nat.le_of_lt hji)] at hg
          exact fun y => absurd rfl (nosent _ (List.mem_of_getElem? hg) s n)
      · -- the resend owed before, outside fast recovery
        have c2nf : c2.congestion.recovery ≠ .Fast := fun f =>
          cnf (ack_fast_partial hR hRows hslot hst hcs hm hrec henv hack advU c2recover f).1
        refine Or.inr ⟨c2nf, ?_⟩
        rcases hrec.2.2.2.first_owed four cFirst hmax0 with ⟨cf, _⟩ | ⟨_, hnxt⟩
        · exact absurd cf cnf
        · rcases next.quiet fun _ => hnxt with h | h
          · omega
          · exact h.2
  · -- the window closed after an expiry
    have atUna : c2.send.next = c2.send.una := by rw [go.send]; exact back
    refine Or.inr ⟨fun fast => ?_, Nat.le_of_eq (congrArg UScalar.val atUna)⟩
    have atMax := (((ack_fastGate hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes segment
      ackFlag).1 four2).2.2.2 fast).1
    exact Nat.ne_of_lt hmax (congrArg UScalar.val (atUna.symm.trans atMax))

omit hrel hR hRows hNB hDue hslot hcs hrec hrun in
/-- The receive retains a live orphan deadline or arms it at the FIN acknowledgment. -/
private theorem go_orphan_deadline
    (tailFrame : c'.state = .FinWait2 → c2.state = .FinWait2 ∧ c'.orphaned = c2.orphaned ∧
      c'.settings = c2.settings ∧ c'.timers.time_wait = c2.timers.time_wait ∧
      c'.tw_at_far = c2.tw_at_far) (rttTail : c'.rtt = c2.rtt) :
    OrphanDeadlineStep c c' inc inc' := by
  intro prior released waiting
  obtain ⟨afterState, ownerTail, settingsTail, timerTail, markerTail⟩ := tailFrame waiting
  have four := go_four hout
  have wf := hout.ok.slot_wf.connected four
  have matched := wf.matched.1
  have waitingLog := (TcpLayerTopDataGeneralGoTakesText.finWait2_record matched waiting).1
  have agreed := go_agreed henv hout
  have record := go_inc_ok hout
  have settled := TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max_of_wf record hout.ok.slot_wf
    hout.ok.toRowClauses matched waiting
  have noFlight := settled.1
  have issBefore : c'.send.iss.val < c'.send.max.val := by
    have issLe := wf.iss_le_una
    rw [noFlight] at issLe
    have different : c'.send.una ≠ c'.send.iss := by
      intro same
      have casesState := (hout.ok.syn_una_iss_sync four).2 same
      rw [waiting] at casesState
      rcases casesState with h | h | h | h <;> cases h
    have values : c'.send.una.val ≠ c'.send.iss.val := fun eq => different (UScalar.eq_of_val_eq eq)
    rw [noFlight] at values
    omega
  have sync := (matched.snd_sync four issBefore).2
  have emptyFlight : (sndState inc'.agreed inc'.proto).una = (sndState inc'.agreed inc'.proto).nxt := by
    rw [sync.1, sync.2.1, noFlight]
  have loss := go_loss_ok hout
  have reactions : ∀ e ∈ es, e.isReaction = true := by
    intro e member
    rcases hes e member with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨tLoss, y, rfl⟩
    all_goals try rfl
    obtain ⟨before, after, split⟩ := List.append_of_mem member
    let beforeLoss := entries inc.log ++ .received x m :: before
    have whole : entries inc'.log = beforeLoss ++ .lossDetected tLoss y :: after := by
      rw [hlog, split]
      simp [beforeLoss, List.append_assoc]
    have atLoss : (entries inc'.log)[beforeLoss.length]? = some (.lossDetected tLoss y) := by
      rw [whole, List.getElem?_append_right (Nat.le_refl _)]
      simp
    have valid := (loss _ (TcpLayerTopCloseCall.mem_prefixes_of_getElem? atLoss)).1
    rw [whole, List.take_append_of_le_length (Nat.le_refl _), List.take_length] at valid
    have same : sndState inc'.agreed inc'.proto = sndState inc'.agreed (proj beforeLoss) := by
      change sndState inc'.agreed (proj (entries inc'.log)) = _
      rw [whole]
      exact sndState_append_reaction _ _ _ fun event inTail =>
        reaction_of_react (hes event (by rw [split]; exact List.mem_append_right _ inTail))
    rw [← same, TcpLayerTopHandshakeSynSentEstLog.outstanding_of_una_eq_nxt emptyFlight] at valid
    cases valid
  obtain ⟨_, _, _, input, stage, run, _⟩ := ack_stage_after henv hack
  obtain ⟨_, _, _, stage⟩ := stage
  rcases TcpLayerTopCloseArriveAckSyncSpec.after_ack_finWait2_frame _ _ _ _ input run afterState with
    kept | ⟨entered, ownerAck, settingsAck, timerAck, markerAck⟩
  · have oldState : c.state = .FinWait2 := by
      rw [← stage.row_state, ← kept]
      exact afterState
    have oldOwner : c.orphaned = true := by
      rw [ownerTail, kept, stage.row_owner] at released
      exact released
    exact TcpLayerTopTimersTickCloseRow.OrphanDeadlineMatches.append_reaction
      (prior oldOwner oldState) hlog agreed rfl reactions waitingLog matched.not_ended
      (timerTail.trans (by rw [kept]; exact stage.row_closing_timer))
      (markerTail.trans (by rw [kept]; exact stage.row_at_far))
  · have oldState : c.state = .FinWait1 := stage.row_state.symm.trans entered
    have notWaiting : finWait2 inc'.agreed (proj (entries inc.log)) = false := by
      have unacked := (hm.state_sync hst.four).2.2.2
      rw [oldState] at unacked
      rw [agreed]
      change finWait2 inc.agreed inc.proto = false
      simp [finWait2, unacked]
    have releasedInput := (ownerTail.trans ownerAck) ▸ released
    have releaseLog := matched.orphan_release four
      (by obtain ⟨_, sent, _⟩ := settled.2.2; rw [sent]; exact conn.Fin.noConfusion) released
    rw [hlog] at releaseLog
    have recorded := releaseLog.before_received reactions
      (congrArg (·.fin_timeout_ms) (settingsTail.trans settingsAck))
    obtain ⟨_, -, -, trace⟩ := record
    exact TcpLayerTopTimersTickCloseRow.OrphanDeadlineMatches.after_fin_ack run waiting rttTail
      (timerTail.trans timerAck) (markerTail.trans markerAck) matched hlog reactions notWaiting
      releasedInput recorded trace.2.1 (by rw [hx]; exact congrArg UScalar.val stage.row_now.symm) wf.rto_max

omit hNB hDue in
/-- **The row records of the processed open row** against the new log. -/
theorem go_records {net : TcpProtoSpec.Network}
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hfar : c.now = seq.FAR →
      (c.send.una.val < c.send.max.val ∨ c.retrans.first_handoff = .Deferred) →
      c.timers.retransmit = seq.FAR)
    {ds : fictionet_proto_tcp.segment.Summary}
    (hrepD : TcpSegmentRfc.Rep ds arv.segment.options)
    (hsackD : (sack = ds.sack ∧ sack_len = ds.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ ds.sack_len = 0#u8))) :
    RowRecords deviceMtu (runsLaw laws) c' inc' ∧ OrphanDeadlineStep c c' inc inc' := by
  obtain ⟨k, hsacked, four2, rec, f', ss', sr', htmr, closingTimer⟩ := tail hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes
  have st' : HasFourTuple c'.state ∧ c'.state ≠ .SynSent ∧ c'.state ≠ .SynReceived := ⟨f', ss', sr'⟩
  have hred := tail_reduced hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes
  have hrc : RowRecovery c' inc' := rec inc' (ack_recovery hrel hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes
      k hred hseg hflags.2.1 hflags.2.2
      (ack_spec_round hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes
        hrec.1.spec_round k.cong hrepD hsackD hseg hflags.2.1 hflags.2.2) hfar hrepD hsackD)
  have gk := go_keeps hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes k
  have hrfs := go_recvFinState hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes
  have hfa := go_finAckOwed hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes
  have hra := go_rtoArmed hrec henv hack hout k four2 htmr gk
  have hcnt := go_closingNoText hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes k
  have hsa := go_synackAck hRows hslot hst hm hrec henv hack hrun hout x es hlog hes hseg hflags hverd hact hbytes k
  have hfc : Fw1SynCong c' inc' := TcpLayerTopRowReads.fw1SynCong_of_past (go_past_iss henv hack k gk)
  have hres := tail_resend hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes
  have hfsa := go_firstSynAck hRows hslot hst hm hrec henv hack hrun x es hlog hes hseg hflags
    hverd hact hbytes st' k
  have hcte := go_closingTwEarly hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact
    hbytes
  refine ⟨⟨hrc, go_rowReads hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes st' k hseg
    hflags.2.1 hflags.2.2 gk hrc hrfs hfa hra hcnt hsa hfc hred hres hfsa hcte, ?_, ?_⟩,
      go_orphan_deadline hst hm henv hack hout x hx es hlog hes closingTimer k.rtt⟩
  · obtain ⟨pm, cm, ag⟩ := go_path_keep henv hack k
    exact hrec.2.2.1.of_append
      (fun _ _ => ⟨hst.four, fun e => by
        rcases hst with ho | e2 | e2
        · rw [e] at ho; exact ho
        · rw [e] at e2; cases e2
        · rw [e] at e2; cases e2⟩)
      (by rw [hout.ends]) pm cm ag hlog (burst_no_path (x := x) (m := m) hes)
      (tw := fun _ => hst.four)
      (sm := by
        obtain ⟨-, -, -, hag, -⟩ :=
          TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
        rw [k.agreed.trans hag])
      (ss := fun h => absurd h st'.2.1)
  · have hs2 := ack_sack hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes
      hrepD hsackD hseg hflags.2.2
      (ack_firstOwed hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes k hseg
        hflags.2.1 hflags.2.2)
    exact hs2.of_same_hist (waits := fun rests => by_contra fun live => (htmr live).2 rests) (fun _ => four2) hsacked (fun _ _ => rfl)
      (by rw [k.send]) (Nat.le_of_eq (by rw [k.send]))
      (hs2.first_owed.frame (es := []) (fun _ => four2)
        (fun hf => by
          change c'.incarnation.resend = .First at hf
          change c2.incarnation.resend = .First
          rw [← hres]; exact hf)
        (by rw [k.cong]) (by rw [k.send]) (fun hm => by rw [k.send] at hm; exact hm)
        (fun _ => by rw [k.send]) (by rw [k.cold]) hsacked (by rw [k.cong]) rfl
        (List.append_nil _).symm (fun _ hm => nomatch hm) (by rw [List.append_nil]))
      (fun _ => by rw [k.cold]; exact hs2.sack_dups_le four2)
      (Nat.le_of_eq (by rw [k.cold]))
      fun old => old.of_same (fun waits => (waits.elim st'.2.1 st'.2.2).elim) k.send (congrArg (·.rxt) k.cold) hsacked

end Go
end TcpLayerTopOpenGoRowRecords
