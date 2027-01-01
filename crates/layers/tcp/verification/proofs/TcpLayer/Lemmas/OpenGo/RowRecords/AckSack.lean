import TcpLayer.Lemmas.Sack.SendCursorAck
import TcpLayer.Effect.Arrive.AcceptAckTail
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
import TcpLayer.Effect.Arrive.AckOfSyn
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.HoldSack
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvEceNoEceCutCongestion
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Rest.CloseGoReceivedSender
import TcpLayer.Lemmas.Close.Arrive.DuePlus.States
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row.GoEarliestOutstanding
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Congestion
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Observers
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.OpenGo.Facts
import TcpLayer.Lemmas.OpenGo.Reads.OpenTailFin
import TcpLayer.Lemmas.OpenGo.RowRecords.AckRoundStage
import TcpLayer.Lemmas.OpenGo.RowRecords.AckStageAfter
import TcpLayer.Lemmas.OpenGo.Tail
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.Row.Sack.Native.IngestSackBlocksHist
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Inv.RunsAddAtInv
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.OpenGo.RowRecords.AckSackDups
import TcpLayer.Effect.Arrive.IngestSackBlocks
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckBoard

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

/-- `le32` between two numbers in the forward half of one base. -/
private theorem le32_of_points {base a b : Nat} (low : base ≤ a) (le : a ≤ b)
    (near : b - base < 2147483648) : le32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  have offA := TcpLayerTopRowSackMerge.seqOff_ofNat low (by omega)
  have offB := TcpLayerTopRowSackMerge.seqOff_ofNat (Nat.le_trans low le) (by omega)
  rw [TcpLayerTopRowSackMerge.le32_seqOff_iff base _ _ (by omega) (by omega), offA, offB]
  omega

/-- The row after an advance and the step that starts the ECN-Echo hold: no SACK duplicate counted,
SND.UNA at the ACK, SND.MAX kept. -/
private theorem advanced_with_hold {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row advanced held : conn.Conn B E} {ack : U64} {stamps : Option (U32 × U32)} {ece : Bool}
    {before : conn.EcnState}
    (run : arrive.Conn.advance_una_inner iR iM eR eM row ack stamps ece = ok advanced)
    (stepped : TcpEffect.startEceHold before ece advanced = held)
    (cold : ece = true ∨ (coldRx row = true → (row.cold_mask.val &&& conn.COLD_RX.val) ≠ 0)) :
    held.send_cold.sack_dups = 0#u8 ∧ held.send.una = ack ∧ held.send.max = row.send.max := by
  have dups := TcpLayerTopDataGeneralGoAdvCongCc.advance_una_inner_sack_dups_zero run cold
  have una := (TcpLayerArrive.advance_una_inner_frame _ _ _ _ _ _ _ _ _ run).2.2
  have max := (TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_keeps _ _ _ _ _ _ _ _ _
    run).2.2.2.2.2.2
  rw [← stepped]
  exact ⟨dups, una, max⟩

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

omit hrel hNB hDue hrun in
/-- The scoreboard after the ACK stage against the history after the arrival
meets the history clause at the new SND.UNA (`ack_board`).
The reactions keep what the peer reported (`sackReport_append`). -/
theorem ack_sack {ds : fictionet_proto_tcp.segment.Summary}
    (hrep : TcpSegmentRfc.Rep ds arv.segment.options)
    (hsackArg : (sack = ds.sack ∧ sack_len = ds.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ ds.sack_len = 0#u8)))
    (segment : SegRel sg arv.segment) (ackFlag : arv.segment.header.flags.ack = true)
    (first : TcpLayerTopRowSack.FirstOwed (runsLaw laws) c2 inc') :
    RowSackCong (runsLaw laws) c2 inc' := by
  have hsc := hrec.2.2.2
  have hft := hst.four
  have hagreed := go_agreed henv hout
  obtain ⟨ack, lifted, -, hi, -, -, -, una, smax, -⟩ :=
    ack_stage henv hack
  have unaLimit : c.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  -- SND.UNA before (`U`) and after (`U'`), SND.MAX (`M`)
  have hspan : c.send.max.val - c.send.una.val < 2147483648 := by
    have := henv.flight_le; omega
  -- the history after the arrival and its reactions
  obtain ⟨huna', -, -, -, -⟩ :=
    ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  have hact : x.d.action = .process := by rw [hx]; rfl
  have hackX : x.seg.header.flags.ack = true := by rw [hx]; exact ackFlag
  have hlog' : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [hlog]; simp
  have noTimer : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t := by
    intro e he t heq
    rcases hes e he with ⟨t', r, rfl⟩ | ⟨t', n, rfl⟩ | ⟨t', cc, rfl⟩ | ⟨t', rfl⟩ | ⟨t', y, rfl⟩ <;>
      cases heq
  have noRx : ∀ e ∈ es, ∀ y m', e = .received y m' → y.d.action ≠ .process := by
    intro e he y m' heq
    rcases hes e he with ⟨t', r, rfl⟩ | ⟨t', n, rfl⟩ | ⟨t', cc, rfl⟩ | ⟨t', rfl⟩ | ⟨t', y', rfl⟩ <;>
      cases heq
  have hstart : (max c.send.una.val ack.val) = c2.send.una.val := by rw [una]; split <;> omega
  have hrepX : TcpSegmentRfc.Rep ds x.seg.options := by rw [hx]; exact hrep
  obtain ⟨hinv2, hok2⟩ := TcpLayerTopDataGeneralGoReactCong.ack_board (m := m) henv hm hsc hrepX hsackArg hack lifted
    (TcpEffect.inside_of_go _ _ _ _ hack lifted) hact hackX (by rw [hstart]; exact huna')
  obtain ⟨blocks, runs⟩ := Prod.mk.inj (show sackReport ((runsLaw laws).view c2.sacked.rows).length inc'.agreed (entries inc'.log) =
      sackReport _ inc.agreed (entries inc.log ++ [.received x m]) by
    rw [hagreed, hlog', sackReport_append _ _ _ _ noTimer noRx])
  rw [hstart, ← smax] at hinv2
  rw [hstart, ← smax, ← blocks, ← runs] at hok2
  have hnsr : c.incarnation.state ≠ .SynReceived := by
    change c.state ≠ .SynReceived
    rcases henv.state with h | h | h | h | h | h <;> rw [h] <;> nofun
  have hntw : c.state ≠ .TimeWait := by
    rcases henv.state with h | h | h | h | h | h <;> rw [h] <;> nofun
  have haccept_row : ∃ c0 : conn.Conn Bf Rn,
      c0.state = c.state ∧ c0.sacked = c.sacked ∧ c0.agreed = c.agreed ∧
      c0.congestion = TcpEffect.ackCongestion c ack ∧ c0.cc = c.cc ∧
      c0.send.iss = c.send.iss ∧ c0.send.una = c.send.una ∧ c0.send.max = c.send.max ∧ c0.send.next = c.send.next ∧
      c0.send_cold = c.send_cold ∧ ColdMaskSound c0 ∧
      arrive.Conn.accept_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c0 sg sack sack_len ack = ok (.Go, c2) := by
    obtain ⟨hnormal, hinit⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg sack sack_len ack lifted (TcpEffect.inside_of_go _ _ _ _ hack lifted) hnsr
    by_cases hsyn0 : c.incarnation.send.una = c.incarnation.send.iss ∧ c.incarnation.send.una.val < ack.val
    · obtain ⟨pos, hpos, -⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq
          (by have := henv.next_lim; have := seq.LIMIT_val; omega))
      obtain ⟨wnd, hwnd, -⟩ := TcpEffect.offered_by_val
        _ _ _ _ c sg henv.send_shift
      obtain ⟨cm, -, -, hcms0, hacc0⟩ := hinit hsyn0 wnd pos hpos hwnd
      rw [hacc0] at hack
      exact ⟨{ c with incarnation.cold_mask := cm, incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := TcpEffect.ackOfSynSend c.incarnation.send wnd pos ack },
        rfl, rfl, rfl, (TcpEffect.ackCongestion_of_syn hsyn0).symm, rfl, rfl, rfl, rfl, rfl, rfl, hcms0, hack⟩
    · rw [hnormal hsyn0] at hack
      exact ⟨c, rfl, rfl, rfl, (TcpEffect.ackCongestion_of_not_syn hsyn0).symm, rfl, rfl, rfl, rfl, rfl, rfl, henv.cold, hack⟩
  obtain ⟨c0, hc0st, hc0sk, hc0ag, hc0cg, hc0cc, hc0iss, hc0una, hc0max, hc0next, hc0cold, hc0cms, hacc⟩ := haccept_row
  have hdups_both : (c2.send_cold.sack_dups.val ≤ sackDupAcks inc'.agreed (entries inc'.log)) ∧
      (c2.send.max.val ≤ c2.send.una.val → c2.send_cold.sack_dups = 0#u8) := by
    have hsd_log : sackDupAcks inc'.agreed (entries inc'.log) =
        sackDupAcks inc.agreed (entries inc.log ++ [.received x m]) := by
      rw [hagreed, hlog']
      refine TcpLayerTopRowSackDup.sackDupAcks_append_neutral inc.agreed
        (entries inc.log ++ [.received x m]) es fun e he => ⟨fun y m' heq => ?_, fun t heq => ?_⟩
      · rcases hes e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases heq
      · rcases hes e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases heq
    rw [hsd_log]
    cases (TcpEffect.accept_ack_effect _ _ _ _ c0 sg sack sack_len ack (.Go, c2)).mp hacc with
    | time_wait _ is_tw => exact False.elim (hntw (hc0st.symm.trans is_tw))
    | @active offered newSack eceBlock self1 self2 self3 self4 self5 self6 self7 _ _ _
        sack_step ece_step ack_step recovery_step window_step zwp_step idle_step after_ok =>
      have hself1 : self1.congestion = TcpEffect.ackCongestion c ack ∧ self1.send.una = c.send.una ∧
          self1.send.max = c.send.max ∧ self1.send.iss = c.send.iss ∧ self1.cc = c.cc ∧
          self1.send_cold.sack_dups = c.send_cold.sack_dups ∧
          (coldRx self1 = true → (self1.cold_mask.val &&& conn.COLD_RX.val) ≠ 0) ∧
          (newSack = true →
            c.agreed.sack = conn.Sack.On ∧
            TcpEffect.acceptAckInspectNew c0 ack = true ∧
            ∃ (row d : conn.Conn Bf Rn) (inspect : Bool),
              row.sacked = c.sacked ∧ row.send.una = c.send.una ∧ row.send.max = c.send.max ∧
                arrive.Conn.ingest_sack_blocks mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst row sack sack_len inspect ack = ok (true, d)) := by
        cases sack_step with
        | ingest _ sack_on ingest_ok =>
          have hinv0 : TcpLayerSackInv.RunsInv (runsLaw laws)
              (TcpEffect.acceptAckStart c0 offered).sacked
              ((TcpEffect.acceptAckStart c0 offered).send.una.val + 1)
              (TcpEffect.acceptAckStart c0 offered).send.max.val := by
            change TcpLayerSackInv.RunsInv (runsLaw laws) c0.sacked (c0.send.una.val + 1) c0.send.max.val
            rw [hc0sk, hc0una, hc0max]; exact henv.sacked
          obtain ⟨_, _, _, _, _, hrun, -, -, -, sound, -⟩ :=
            TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec _ _ _ _ (runsLaw laws)
              (TcpEffect.acceptAckStart c0 offered) sack sack_len _ ack hinv0
              (by change c0.send.una.val < seq.LIMIT.val; rw [hc0una]; exact unaLimit)
          rw [hrun] at ingest_ok
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj ingest_ok)
          refine ⟨by change c0.congestion = _; exact hc0cg,
            by change c0.send.una = _; exact hc0una,
            by change c0.send.max = _; exact hc0max,
            by change c0.send.iss = _; exact hc0iss,
            by change c0.cc = _; exact hc0cc,
            by change c0.send_cold.sack_dups = _; exact congrArg conn.SendCold.sack_dups hc0cold,
            sound.2, fun hns => ?_⟩
          have hc_on : c.agreed.sack = conn.Sack.On := hc0ag.symm ▸ sack_on
          have hrun' := hrun
          rw [hns] at hrun'
          have hinsp := TcpEffect.ingest_sack_blocks_learned_inspect hrun'
          exact ⟨hc_on, hinsp, TcpEffect.acceptAckStart c0 offered, _, _, hc0sk, hc0una, hc0max, hrun'⟩
        | skip _ =>
          exact ⟨by change c0.congestion = _; exact hc0cg,
            by change c0.send.una = _; exact hc0una,
            by change c0.send.max = _; exact hc0max,
            by change c0.send.iss = _; exact hc0iss,
            by change c0.cc = _; exact hc0cc,
            by change c0.send_cold.sack_dups = _; exact congrArg conn.SendCold.sack_dups hc0cold,
            hc0cms.2, fun h => Bool.noConfusion h⟩
      obtain ⟨s1Cong, s1Una, s1Max, s1Iss, s1Cc, s1Dups, s1Rx, s1New⟩ := hself1
      have hself2 : self2.congestion.recovery = c.congestion.recovery ∧
          self2.send.una = c.send.una ∧ self2.send.max = c.send.max ∧
          self2.send.iss = c.send.iss ∧ self2.send_cold.sack_dups = c.send_cold.sack_dups ∧
          (eceBlock = true ∨ (coldRx self2 = true → (self2.cold_mask.val &&& conn.COLD_RX.val) ≠ 0)) := by
        cases ece_step with
        | plain _ => exact ⟨by rw [s1Cong], s1Una, s1Max, s1Iss, s1Dups, Or.inr s1Rx⟩
        | ece _ _ ece_ok =>
          obtain ⟨frame2, _, cold2, send2, -⟩ :=
            TcpLayerTopDataGeneralGoAdvCongCc.handle_ece_cc ece_ok
              (by show CongestionWf self1.congestion self1.cc.cubic; rw [s1Cong, s1Cc]; exact henv.cong)
          exact ⟨frame2.recovery_kept.trans (by rw [s1Cong]),
            (congrArg conn.Sending.una send2).trans s1Una,
            (congrArg conn.Sending.max send2).trans s1Max,
            (congrArg conn.Sending.iss send2).trans s1Iss,
            (congrArg conn.SendCold.sack_dups cold2).trans s1Dups, Or.inl rfl⟩
      obtain ⟨p2rec, p2una, p2max, p2iss, p2dups, p2cond⟩ := hself2
      have htail_dups : c2.send_cold.sack_dups = self4.send_cold.sack_dups := by
        have tail := TcpEffect.TailStep.of_steps window_step zwp_step idle_step
        rw [(TcpLayerTopCloseArriveAckSyncSpec.after_ack_congestion_frame _ _ _ _ self7 after_ok).2.2.1,
          show self7.send_cold = self4.send_cold from congrArg (·.send_cold) tail.1]
      rw [htail_dups]
      -- helper: when `newSack = true`, `c.send.iss < c.send.una`, `c2.send.una < c.send.max`,
      -- the arrival is an RFC 6675 SACK duplicate ACK (`isSackDupAck = true`)
      have hisSackDup : newSack = true → c.send.iss.val < c.send.una.val →
          c2.send.una.val < c.send.max.val →
          isSackDupAck inc.agreed (entries inc.log) x = true := by
        intro hns hiu hltM
        obtain ⟨hc_on, hinsp, row, d, inspect, sameSacked, sameUna, sameMax, learned⟩ := s1New hns
        have hinsp' := hinsp
        unfold TcpEffect.acceptAckInspectNew at hinsp'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hinsp'
        have huna_le_ack : c.send.una.val ≤ ack.val := by
          have := hinsp'.1.1; change c0.send.una.val ≤ ack.val at this; rwa [hc0una] at this
        have hack_le_max : ack.val ≤ c.send.max.val := by
          have := hinsp'.1.2; change ack.val ≤ c0.send.max.val at this; rwa [hc0max] at this
        have hU'_eq : c2.send.una.val = ack.val := by
          rw [una]; split_ifs <;> omega
        have hsegAck : x.seg.header.ack = UInt32.ofNat ack.val := by
          have h1 : x.seg.header.ack = UInt32.ofNat sg.ack.val := by rw [hx]; exact segment.ack
          obtain ⟨pos', hpos', hval⟩ := TcpLayerAcceptable.ok_of_spec
            (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack
              (by have := unaLimit; have := seq.LIMIT_val; omega))
          rw [TcpLayerArrive.ok_inj (hpos'.symm.trans lifted)] at hval
          have hmod : ack.val % 4294967296 = sg.ack.val := by
            rw [hval]
            exact TcpLayerTopDataProcPos.lifted_mod_eq _ _ (seq.CYCLE_val ▸ henv.iss_lo.trans henv.iss_le_una) sg.ack.hBounds
          rw [h1]
          apply UInt32.ext
          change sg.ack.val % 4294967296 = ack.val % 4294967296
          have hsg : sg.ack.val < 4294967296 := sg.ack.hBounds
          omega
        exact TcpLayerTopDataGeneralGoReactCong.sack_dup_of_learned henv hm hsc hrepX hsackArg hc_on sameSacked sameUna
          sameMax learned hiu huna_le_ack (hU'_eq ▸ hltM) hact hackX hsegAck (hU'_eq ▸ huna')
      -- helper for non-advancing: `acksNew = false`
      have hnotAcksNew : ack.val ≤ c.send.una.val → acksNew inc.agreed (proj (entries inc.log)) x = false := by
        intro hnadv
        have hu2 : c2.send.una = c.send.una := by rw [una]; simp [Nat.not_lt.mpr hnadv]
        unfold acksNew
        rw [huna', hu2]
        change lt32 (sndState inc.agreed inc.proto).una (UInt32.ofNat c.send.una.val) = false
        rw [henv.snd_una, Bool.eq_false_iff]
        intro hlt
        have := (TcpProtoSpec.SendStream.lt32_iff _ _).mp hlt
        simp at this
      -- helper for advancing: `acksNew = true`
      have hacksNewTrue : c.send.una.val < ack.val → acksNew inc.agreed (proj (entries inc.log)) x = true := by
        intro hadv
        have hu2 : c2.send.una = ack := by rw [una]; simp [hadv]
        unfold acksNew
        rw [huna', hu2]
        change lt32 (sndState inc.agreed inc.proto).una (UInt32.ofNat ack.val) = true
        rw [henv.snd_una, TcpLayerTopRowSackMerge.lt32_base_iff,
          TcpLayerTopRowSackMerge.seqOff_ofNat (Nat.le_of_lt hadv) (by omega)]
        omega
      -- Now split on `ack_step`!
      cases ack_step with
      | @advance advanced gt_una _ adv_ok =>
        generalize stepped :
          TcpEffect.startEceHold self1.incarnation.ecn eceBlock advanced = self3 at recovery_step
        have hadv : c.send.una.val < ack.val := by
          have := gt_una
          change self2.send.una.val < ack.val at this; rwa [p2una] at this
        have hu2 : c2.send.una = ack := by rw [una]; simp [hadv]
        obtain ⟨hsd3, huna3, max3⟩ := advanced_with_hold adv_ok stepped p2cond
        have hmax3 : self3.send.max = c.send.max := max3.trans p2max
        have hzero_case : self4.send_cold.sack_dups = 0#u8 →
            self4.send_cold.sack_dups.val ≤ sackDupAcks inc.agreed (entries inc.log ++ [.received x m]) ∧
            (c2.send.max.val ≤ c2.send.una.val → self4.send_cold.sack_dups = 0#u8) := fun hz =>
          ⟨by rw [hz]; exact Nat.zero_le _, fun _ => hz⟩
        cases recovery_step with
        | keep _ => exact hzero_case hsd3
        | enter _ _ _ _ enter_ok =>
          match TcpEffect.enter_sack_recovery_to_run _ _ _ _ enter_ok with
          | .inRecovery _ | .noFlight _ _ _ _ => exact hzero_case hsd3
          | .entered _ _ _ _ _ _ _ _ _ _ _ _ _ budgetOk finalOk =>
            exact hzero_case (enter_sack_entered_dups_zero budgetOk finalOk)
          | .beforeRecover _ dupStep _ _ | .noLostEdge _ dupStep _ _ _ _ _ _ =>
            cases dupStep with
            | keep _ => exact hzero_case hsd3
            | @bump_cap _ _ _ _ _ _ href =>
              obtain ⟨_, hm0⟩ := TcpLayerTier1.refresh_cold_mask_eq _ _ _ _ _
              have h4eq := TcpLayerArrive.ok_inj (href.symm.trans hm0)
              exact hzero_case (by rw [h4eq]; exact hsd3)
            | @bump_inc nextDups _ _ _ hinFl hns _ hadd href =>
              have hltM : ack.val < c.send.max.val := by
                change self3.send.una.val < self3.send.max.val at hinFl
                rwa [huna3, hmax3] at hinFl
              -- our SYN is acknowledged: with SND.MAX <= ISS + 2 no block fits above the ACK
              have hiu : c.send.iss.val < c.send.una.val := by
                refine Nat.lt_of_le_of_ne henv.iss_le_una fun heq_iu => ?_
                have hsame : c.send.una = c.send.iss := UScalar.eq_of_val_eq heq_iu.symm
                have hcloseRow : c.state = .FinWait1 ∨ c.state = .Closing := by
                  rcases (hRows.syn_una_iss_sync at_ c hslot hft).2 hsame with e | e | e | e
                  · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
                  · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
                  · exact Or.inl e
                  · exact Or.inr e
                have hmax2 : c.send.max.val ≤ c.send.iss.val + 2 := by
                  rcases hcloseRow with e | e
                  · exact TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_max_le hRows hslot hm e hsame
                  · exact TcpLayerTopHandshakeSynRecvGoCong.iss_max_le_of_no_text hRows hslot hft
                      (hrec.2.1.closing_no_text e hsame) hsame
                obtain ⟨hc_on, _, _, _, _, sameSacked, sameUna, sameMax, learned⟩ := s1New hns
                obtain ⟨blk, -, valid, _, _, _, _, _, above⟩ := TcpLayerTopDataGeneralGoReactCong.learned_block henv hm hsc
                  hrepX hsackArg hc_on sameSacked sameUna sameMax learned hltM.le
                have offsets := TcpLayerTopRowSackNative.specValid_off valid henv.una_le_max hspan
                omega
              have hest : established inc.agreed inc.proto = true := by
                have hsynack := (hm.snd_sync hft (Nat.lt_of_lt_of_le hiu henv.una_le_max)).2.2.2.1
                unfold established; rw [henv.peer_syn, hsynack]; simp [hiu]
              have hsd_x : isSackDupAck inc.agreed (entries inc.log) x = true :=
                hisSackDup hns hiu (by rw [hu2]; exact hltM)
              have hclear : match (lossEpisode inc.agreed (entries inc.log)).1 with
                  | some ep => le32 ep.recover (sndState inc.agreed (proj (entries inc.log ++ [.received x m]))).una = true
                  | none => True := by
                cases hep : (lossEpisode inc.agreed (entries inc.log)).1 with
                | none => trivial
                | some ep =>
                  obtain ⟨_, _, _, _, _, hfastIff, _, heps, -⟩ := hm.cong_sync hft hest
                  have hcf : c.congestion.recovery = .Fast := hfastIff.mpr (Or.inr (by rw [hep]; rfl))
                  obtain ⟨heprec, _, hule, hrmax, -⟩ := heps ep hep
                  obtain ⟨_, hinsp, -⟩ := s1New hns
                  unfold TcpEffect.acceptAckInspectNew at hinsp
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hinsp
                  have hrecLt : c.congestion.recover.val < ack.val := by
                    have h2 := hinsp.2
                    have hc0f : c0.incarnation.congestion.recovery = .Fast := by
                      change c0.congestion.recovery = .Fast; rw [hc0cg]; exact hcf
                    simp only [hc0f, Bool.not_true, Bool.false_or, decide_eq_true_eq, gt_iff_lt] at h2
                    change c0.congestion.recover.val < ack.val at h2
                    rwa [hc0cg] at h2
                  dsimp only
                  have hpr : proj (entries inc.log ++ [.received x m]) = proj (entries inc.log) ++ [.received x] :=
                    TcpLayerTopDataRfcRx.proj_snoc_received _ _ _
                  rw [hpr, huna', hu2, heprec]
                  exact le32_of_points hule hrecLt (by omega)
              have hspec1 := TcpLayerTopRowSackDup.sackDupAcks_snoc_received_adv_one inc.agreed
                (entries inc.log) x m (hacksNewTrue hadv) hclear hsd_x
              obtain ⟨_, hm0⟩ := TcpLayerTier1.refresh_cold_mask_eq _ _ _ _ _
              rw [TcpLayerArrive.ok_inj (href.symm.trans hm0)]
              have hv : nextDups.val = self3.send_cold.sack_dups.val + (1#u8 : U8).val := by
                have e := UScalar.add_equiv self3.send_cold.sack_dups 1#u8
                rw [hadd] at e; simp only [Result.match.ok] at e; exact e.2.1
              have h0 : self3.send_cold.sack_dups.val = 0 := congrArg UScalar.val hsd3
              have h1v : (1#u8 : U8).val = 1 := rfl
              refine ⟨by change nextDups.val ≤ _; rw [hspec1]; omega,
                fun hidle => False.elim (by rw [hu2, smax] at hidle; omega)⟩
      | duplicate at_una _ _ _ dup_ok =>
        have hnadv : ack.val ≤ c.send.una.val := by
          have h2 : ack.val = c.send.una.val := (congrArg UScalar.val at_una).trans (congrArg UScalar.val p2una)
          omega
        have hu2 : c2.send.una = c.send.una := by rw [una]; simp [Nat.not_lt.mpr hnadv]
        obtain ⟨hd1, hd2, hsf⟩ := duplicate_sack_dups dup_ok
        have hsd3_or : self3.send_cold.sack_dups = 0#u8 ∨ self3.send_cold.sack_dups = c.send_cold.sack_dups :=
          hd1.imp id (fun h => h.trans p2dups)
        have hrec3_none : self3.congestion.recovery = .None → c.congestion.recovery = .None :=
          fun h0 => p2rec.symm.trans (hd2 h0)
        have huna3 : self3.send.una = c.send.una := (congrArg conn.Sending.una hsf).trans p2una
        have hmax3 : self3.send.max = c.send.max := (congrArg conn.Sending.max hsf).trans p2max
        have hiss3 : self3.send.iss = c.send.iss := (congrArg conn.Sending.iss hsf).trans p2iss
        have hkeep_case : ∀ {y : conn.Conn Bf Rn},
            (y.send_cold.sack_dups = 0#u8 ∨ y.send_cold.sack_dups = c.send_cold.sack_dups) →
            y.send_cold.sack_dups.val ≤ sackDupAcks inc.agreed (entries inc.log ++ [.received x m]) ∧
            (c2.send.max.val ≤ c2.send.una.val → y.send_cold.sack_dups = 0#u8) := by
          intro y hor
          rcases hor with hz | hsame
          · exact ⟨by rw [hz]; exact Nat.zero_le _, fun _ => hz⟩
          · refine ⟨?_, fun hidle => ?_⟩
            · rw [hsame]
              exact Nat.le_trans (hsc.sack_dups_le hft)
                (TcpLayerTopRowSackDup.sackDupAcks_le_snoc_received_of_not_acksNew
                  inc.agreed (entries inc.log) x m (hnotAcksNew hnadv))
            · rw [hsame]
              exact hsc.sack_dups_idle hft (by rw [hu2, smax] at hidle; exact hidle)
        cases recovery_step with
        | keep _ => exact hkeep_case hsd3_or
        | enter _ _ _ _ enter_ok =>
          match TcpEffect.enter_sack_recovery_to_run _ _ _ _ enter_ok with
          | .inRecovery _ | .noFlight _ _ _ _ => exact hkeep_case hsd3_or
          | .entered _ _ _ _ _ _ _ _ _ _ _ _ _ budgetOk finalOk =>
            exact hkeep_case (Or.inl (enter_sack_entered_dups_zero budgetOk finalOk))
          | .beforeRecover _ dupStep _ _ | .noLostEdge _ dupStep _ _ _ _ _ _ =>
            cases dupStep with
            | keep _ => exact hkeep_case hsd3_or
            | @bump_cap _ _ _ _ _ _ href =>
              obtain ⟨_, hm0⟩ := TcpLayerTier1.refresh_cold_mask_eq _ _ _ _ _
              have h4eq := TcpLayerArrive.ok_inj (href.symm.trans hm0)
              rw [h4eq]
              exact hkeep_case hsd3_or
            | @bump_inc nextDups _ hrecNone hsync hinFl hns _ hadd href =>
              have hiu : c.send.iss.val < c.send.una.val := by
                change self3.send.iss.val < self3.send.una.val at hsync
                rwa [hiss3, huna3] at hsync
              have hltM : c.send.una.val < c.send.max.val := by
                change self3.send.una.val < self3.send.max.val at hinFl
                rwa [huna3, hmax3] at hinFl
              have hcNone : c.congestion.recovery = .None := hrec3_none hrecNone
              have hest : established inc.agreed inc.proto = true := by
                have hsynack := (hm.snd_sync hft (Nat.lt_of_lt_of_le hiu henv.una_le_max)).2.2.2.1
                unfold established; rw [henv.peer_syn, hsynack]; simp [hiu]
              have hepNone : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
                cases hep : (lossEpisode inc.agreed (entries inc.log)).1 with
                | none => rfl
                | some ep =>
                  obtain ⟨_, _, _, _, _, hfastIff, -⟩ := hm.cong_sync hft hest
                  have hcf := hfastIff.mpr (Or.inr (by rw [hep]; rfl))
                  rw [hcNone] at hcf; cases hcf
              have hsd_x : isSackDupAck inc.agreed (entries inc.log) x = true :=
                hisSackDup hns hiu (by rw [hu2]; exact hltM)
              have hspecInc := TcpLayerTopRowSackDup.sackDupAcks_snoc_received_inc inc.agreed
                (entries inc.log) x m (hnotAcksNew hnadv) hepNone hsd_x
              obtain ⟨_, hm0⟩ := TcpLayerTier1.refresh_cold_mask_eq _ _ _ _ _
              rw [TcpLayerArrive.ok_inj (href.symm.trans hm0)]
              have hv : nextDups.val = self3.send_cold.sack_dups.val + (1#u8 : U8).val := by
                have e := UScalar.add_equiv self3.send_cold.sack_dups 1#u8
                rw [hadd] at e; simp only [Result.match.ok] at e; exact e.2.1
              have h1v : (1#u8 : U8).val = 1 := rfl
              have hsd3_le : self3.send_cold.sack_dups.val ≤ sackDupAcks inc.agreed (entries inc.log) := by
                rcases hsd3_or with hz | hsame
                · rw [hz]; exact Nat.zero_le _
                · rw [hsame]; exact hsc.sack_dups_le hft
              refine ⟨by change nextDups.val ≤ _; rw [hspecInc]; omega,
                fun hidle => False.elim (by rw [hu2, smax] at hidle; omega)⟩
      | keep not_adv =>
        have hnadv : ack.val ≤ c.send.una.val := by
          rcases not_adv with hle0 | hgt0
          · change ack.val ≤ self2.send.una.val at hle0; rwa [p2una] at hle0
          · change self2.send.max.val < ack.val at hgt0; rw [p2max] at hgt0; omega
        have hu2 : c2.send.una = c.send.una := by rw [una]; simp [Nat.not_lt.mpr hnadv]
        have hsd2_or : self2.send_cold.sack_dups = 0#u8 ∨ self2.send_cold.sack_dups = c.send_cold.sack_dups :=
          Or.inr p2dups
        have hkeep_case : ∀ {y : conn.Conn Bf Rn},
            (y.send_cold.sack_dups = 0#u8 ∨ y.send_cold.sack_dups = c.send_cold.sack_dups) →
            y.send_cold.sack_dups.val ≤ sackDupAcks inc.agreed (entries inc.log ++ [.received x m]) ∧
            (c2.send.max.val ≤ c2.send.una.val → y.send_cold.sack_dups = 0#u8) := by
          intro y hor
          rcases hor with hz | hsame
          · exact ⟨by rw [hz]; exact Nat.zero_le _, fun _ => hz⟩
          · refine ⟨?_, fun hidle => ?_⟩
            · rw [hsame]
              exact Nat.le_trans (hsc.sack_dups_le hft)
                (TcpLayerTopRowSackDup.sackDupAcks_le_snoc_received_of_not_acksNew
                  inc.agreed (entries inc.log) x m (hnotAcksNew hnadv))
            · rw [hsame]
              exact hsc.sack_dups_idle hft (by rw [hu2, smax] at hidle; exact hidle)
        cases recovery_step with
        | keep _ => exact hkeep_case hsd2_or
        | enter _ _ _ _ enter_ok =>
          match TcpEffect.enter_sack_recovery_to_run _ _ _ _ enter_ok with
          | .inRecovery _ | .noFlight _ _ _ _ => exact hkeep_case hsd2_or
          | .entered _ _ _ _ _ _ _ _ _ _ _ _ _ budgetOk finalOk =>
            exact hkeep_case (Or.inl (enter_sack_entered_dups_zero budgetOk finalOk))
          | .beforeRecover _ dupStep _ _ | .noLostEdge _ dupStep _ _ _ _ _ _ =>
            cases dupStep with
            | keep _ => exact hkeep_case hsd2_or
            | @bump_cap _ _ _ _ _ _ href =>
              obtain ⟨_, hm0⟩ := TcpLayerTier1.refresh_cold_mask_eq _ _ _ _ _
              have h4eq := TcpLayerArrive.ok_inj (href.symm.trans hm0)
              rw [h4eq]
              exact hkeep_case hsd2_or
            | @bump_inc nextDups _ hrecNone hsync hinFl hns _ hadd href =>
              have hiu : c.send.iss.val < c.send.una.val := by
                change self2.send.iss.val < self2.send.una.val at hsync
                rwa [p2iss, p2una] at hsync
              have hltM : c.send.una.val < c.send.max.val := by
                change self2.send.una.val < self2.send.max.val at hinFl
                rwa [p2una, p2max] at hinFl
              have hcNone : c.congestion.recovery = .None := p2rec.symm.trans hrecNone
              have hest : established inc.agreed inc.proto = true := by
                have hsynack := (hm.snd_sync hft (Nat.lt_of_lt_of_le hiu henv.una_le_max)).2.2.2.1
                unfold established; rw [henv.peer_syn, hsynack]; simp [hiu]
              have hepNone : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
                cases hep : (lossEpisode inc.agreed (entries inc.log)).1 with
                | none => rfl
                | some ep =>
                  obtain ⟨_, _, _, _, _, hfastIff, -⟩ := hm.cong_sync hft hest
                  have hcf := hfastIff.mpr (Or.inr (by rw [hep]; rfl))
                  rw [hcNone] at hcf; cases hcf
              have hsd_x : isSackDupAck inc.agreed (entries inc.log) x = true :=
                hisSackDup hns hiu (by rw [hu2]; exact hltM)
              have hspecInc := TcpLayerTopRowSackDup.sackDupAcks_snoc_received_inc inc.agreed
                (entries inc.log) x m (hnotAcksNew hnadv) hepNone hsd_x
              obtain ⟨_, hm0⟩ := TcpLayerTier1.refresh_cold_mask_eq _ _ _ _ _
              rw [TcpLayerArrive.ok_inj (href.symm.trans hm0)]
              have hv : nextDups.val = self2.send_cold.sack_dups.val + (1#u8 : U8).val := by
                have e := UScalar.add_equiv self2.send_cold.sack_dups 1#u8
                rw [hadd] at e; simp only [Result.match.ok] at e; exact e.2.1
              have h1v : (1#u8 : U8).val = 1 := rfl
              have hsd2_le : self2.send_cold.sack_dups.val ≤ sackDupAcks inc.agreed (entries inc.log) := by
                rw [p2dups]; exact hsc.sack_dups_le hft
              refine ⟨by change nextDups.val ≤ _; rw [hspecInc]; omega,
                fun hidle => False.elim (by rw [hu2, smax] at hidle; omega)⟩
  have cursor : TcpLayerSackInv.SendCursor (runsLaw laws) c2 := by
    have opened : ¬ TcpLayerSackInv.Unanswered c2 := by
      obtain ⟨-, -, -, -, -, -, -, -, state⟩ := TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
      unfold TcpLayerSackInv.Unanswered
      rcases state with e | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
      · rcases henv.state with h | h | h | h | h | h <;> rw [h] <;> nofun
      all_goals nofun
    refine ((hsc.cursor hft).of_positions (.of_state hc0st) hc0iss hc0next hc0max (congrArg (·.rxt) hc0cold)
      hc0sk).after_ack ?_ ?_ hacc hinv2 opened
    · unfold TcpLayerSackInv.SackBoardInv
      change TcpLayerSackInv.RunsInv (runsLaw laws) c0.sacked (c0.send.una.val + 1) c0.send.max.val
      rw [hc0sk, hc0una, hc0max]; exact henv.sacked
    · change c0.send.una.val ≤ c0.send.next.val
      rw [hc0una, hc0next]; exact ((hRows.slot_wf at_ c hslot).connected hft).una_le_next
  refine ⟨fun _ => ?_, fun _ _ => hok2.counted, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, first,
    fun _ => cursor, fun _ => hdups_both.1, fun _ => hdups_both.2⟩
  · exact hok2.covered (by rw [smax]; omega) fun run member => (hinv2.within run member).1
  · exact hok2.right
  · exact hok2.above
  · exact hok2.hist
  · exact hok2.crossed

end Go
end TcpLayerTopOpenGoRowRecords
