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
import TcpLayer.Lemmas.Close.Arrive.DuePlus.SelectedTickPlusReceipt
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

omit hrel hNB hDue in
/-- The scoreboard after the ACK stage against the history after the arrival
(`arrive_ack_with_hold_sack`). The ingest against the old SND.UNA records the
spec-valid blocks of the segment's SACK option exactly when SACK is agreed and a
block is read (`ingest_sack_blocks_hist`, the decoded blocks `hrep` / `hsackArg`,
`agreed_sack_sync`); the spec history gains the same blocks and keeps those ending
past the new SND.UNA (`sackedBlocks_snoc_ack`); the prune at the new SND.UNA keeps
every run starting above it and drops the rest, raising the dropped marker to the
end of one ending past it (`runs_prune_below_board`), or the board is empty (hot
path); so the clause carries
(`right_after_prune`, `above_after_prune`, `hist_after_prune`, `lt32_right_iff`).
The reactions keep the history (`sackedBlocks_append`). -/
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
  have width : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := henv.flight_le
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have unaLimit : c.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have issLimit : c.send.iss.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.iss_le_una unaLimit
  obtain ⟨-, -, -, -, -, -, row, sk1, rowSacked, rowUna, rowMax, read, nadvEq, advEq⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_hold_sack _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len ack lifted
      (TcpEffect.inside_of_go _ _ _ _ hack lifted) henv.state henv.cold
      henv.send_buf henv.flight.planning henv.sacked henv.iss_lo issLimit henv.iss_le_una henv.una_le_max
      (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift henv.cong
      henv.rtt_valid henv.rtt_bounded width hack
  -- SND.UNA before (`U`) and after (`U'`), SND.MAX (`M`)
  have hspan : c.send.max.val - c.send.una.val < 2147483648 := by
    have := henv.flight_le; omega
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hU : 4294967296 ≤ c.send.una.val := by
    have := henv.iss_lo; have := henv.iss_le_una; omega
  have hUU : c.send.una.val ≤ c2.send.una.val := by
    rw [una]; split <;> omega
  have hU'M : c2.send.una.val ≤ c.send.max.val := by
    have := henv.una_le_max
    rw [una]; split <;> omega
  -- the history after the arrival and its reactions
  obtain ⟨huna', -, -, -, -⟩ :=
    ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  obtain ⟨hissSome, -, -, -, -, -⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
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
  obtain ⟨added, hadded⟩ : ∃ l : List SackBlock, l = (if sackAgreed inc.proto then
      x.seg.sackValues.flatten.filter
        (TcpLayerTopRowSackNative.specValid c.send.una.val c.send.max.val) else []) := ⟨_, rfl⟩
  have hhist : sackedBlocksSinceRto inc'.agreed (entries inc'.log) =
      (sackedBlocksSinceRto inc.agreed (entries inc.log) ++ added).filter
        (fun b => lt32 (UInt32.ofNat c2.send.una.val) b.right) := by
    rw [hagreed, hlog', sackedBlocks_append _ _ _ noTimer noRx, hadded]
    exact TcpLayerTopRowSackNative.sackedBlocks_snoc_ack inc.agreed (entries inc.log) x m hact
      hackX henv.snd_una henv.snd_nxt huna'
  -- the blocks the ACK check reads are the segment's, and SACK is agreed exactly when on
  have hnss : c.state ≠ .SynSent := by
    rcases henv.state with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hntw : c.state ≠ .TimeWait := by
    rcases henv.state with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  obtain ⟨hpeerOn, hourOn⟩ := hm.agreed_sack_sync hft hnss hntw
  have hsynsNe : ourSyns inc.proto ≠ [] := by
    intro hnil
    have hnone := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnil
    have hsome : (sndState inc.agreed inc.proto).iss.isSome = true := hissSome
    rw [hnone] at hsome; cases hsome
  have hagreedOn : c.agreed.sack = conn.Sack.On → sackAgreed inc.proto = true := by
    intro on
    unfold sackAgreed
    simp only [Bool.and_eq_true]
    exact ⟨hourOn on hsynsNe, hpeerOn.mp on⟩
  have hagreedOff : c.agreed.sack ≠ conn.Sack.On → sackAgreed inc.proto = false := by
    intro off
    cases h : sackAgreed inc.proto
    · rfl
    · unfold sackAgreed at h
      simp only [Bool.and_eq_true] at h
      exact absurd (hpeerOn.mpr h.2) off
  have hvalues : x.seg.sackValues = x.seg.options.filterMap TcpSegmentRfc.sackOf := by
    unfold TcpProtoSpec.Segment.sackValues
    refine congrArg (List.filterMap · x.seg.options) (funext fun o => ?_)
    cases o <;> rfl
  have hz8 : (0#u8).val = 0 := rfl
  have hrepX : TcpSegmentRfc.Rep ds x.seg.options := by rw [hx]; exact hrep
  have hread : c.agreed.sack = conn.Sack.On →
      (sack.val.take sack_len.val).map TcpSegmentRfc.blk = x.seg.sackValues.flatten := by
    intro on
    rw [hvalues, ← hrepX.sack]
    rcases hsackArg with ⟨rfl, rfl⟩ | ⟨h0, hoff | hd0⟩
    · rfl
    · rw [hoff] at on; cases on
    · rw [h0, hd0, hz8]; rfl
  have hlen : sack_len.val ≤ 4 := by
    rcases hsackArg with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact hrepX.len
    · rw [hz8]; omega
  have addedEq : c.agreed.sack = conn.Sack.On →
      ((sack.val.take sack_len.val).map TcpSegmentRfc.blk).filter
        (TcpLayerTopRowSackNative.specValid c.send.una.val c.send.max.val) = added := by
    intro on
    rw [hadded]
    simp only [hagreedOn on, ↓reduceIte]
    rw [hread on]
  -- the clause on the old row, against the old history
  have hok : TcpLayerTopRowSackNative.HistOk c.send.una.val c.send.max.val c.sacked.dropped.val
      (TcpLayerSackInv.boardOf ((runsLaw laws).view c.sacked.rows) c.sacked.len)
      (sackedBlocksSinceRto inc.agreed (entries inc.log)) :=
    ⟨hsc.sack_right hft, hsc.sack_above hft, hsc.sack_hist hft, hsc.sack_crossed hft⟩
  -- the ingest: the scoreboard `sk1` against the old history and the added blocks
  have stage1 : TcpLayerSackInv.RunsInv (runsLaw laws) sk1 (c.send.una.val + 1) c.send.max.val ∧
      TcpLayerTopRowSackNative.HistOk c.send.una.val c.send.max.val sk1.dropped.val
        (TcpLayerSackInv.boardOf ((runsLaw laws).view sk1.rows) sk1.len)
        (sackedBlocksSinceRto inc.agreed (entries inc.log) ++ added) ∧
      (∀ p, TcpLayerTopDataRunsMem.inBoard
          (TcpLayerSackInv.boardOf ((runsLaw laws).view sk1.rows) sk1.len) p →
        TcpLayerTopDataRunsMem.inBoard
          (TcpLayerSackInv.boardOf ((runsLaw laws).view c.sacked.rows) c.sacked.len) p ∨
          ∃ blk ∈ added,
            c.send.una.val + TcpLayerTopRowSackMerge.seqOff c.send.una.val blk.left ≤ p ∧
              p < c.send.una.val + TcpLayerTopRowSackMerge.seqOff c.send.una.val blk.right) := by
    rcases read with ⟨rd, rfl⟩ | ⟨rd, inspect, learned, c1, hing, rfl⟩
    · -- no block read: SACK off (not agreed) or no block in the segment
      have nil : added = [] := by
        by_cases on : c.agreed.sack = conn.Sack.On
        · have hz : sack_len.val = 0 := by
            rw [on] at rd
            simp only [Bool.and_true, decide_eq_false_iff_not] at rd
            have h' : ¬ (0 < sack_len.val) := rd
            omega
          have hflat : x.seg.sackValues.flatten = [] := by
            rw [← hread on, hz]; rfl
          rw [hadded, hflat]
          split <;> rfl
        · rw [hadded, hagreedOff on]
          rfl
      rw [nil, List.append_nil]
      exact ⟨henv.sacked, hok, fun p hp => Or.inl hp⟩
    · have on : c.agreed.sack = conn.Sack.On := by
        cases hs : c.agreed.sack <;> first | rfl | (rw [hs] at rd; simp at rd)
      have hinvRow : TcpLayerSackInv.RunsInv (runsLaw laws) row.sacked (row.send.una.val + 1)
          row.send.max.val := by
        rw [rowSacked, rowUna, rowMax]; exact henv.sacked
      have hokRow : TcpLayerTopRowSackNative.HistOk row.send.una.val row.send.max.val
          row.sacked.dropped.val
          (TcpLayerSackInv.boardOf ((runsLaw laws).view row.sacked.rows) row.sacked.len)
          (sackedBlocksSinceRto inc.agreed (entries inc.log)) := by
        rw [rowSacked, rowUna, rowMax]; exact hok
      obtain ⟨-, hinv1, hok1, hcov1, -⟩ :=
        TcpLayerTopRowSackNative.ingest_sack_blocks_hist _ _ (runsLaw laws) row c1 sack sack_len
          inspect ack hing hlen hinvRow (by rw [rowUna]; exact hU) (by rw [rowUna]; exact unaLimit)
          (by rw [rowUna, rowMax]; exact henv.una_le_max) (by rw [rowUna, rowMax]; exact hspan)
          hokRow
      rw [rowUna, rowMax] at hinv1 hok1 hcov1
      rw [rowSacked] at hcov1
      rw [addedEq on] at hok1 hcov1
      exact ⟨hinv1, hok1, hcov1⟩
  obtain ⟨hinv1, hok1, hcov1⟩ := stage1
  -- the scoreboard after the ACK stage against `sk1`: pruned at the new SND.UNA, empty,
  -- or `sk1` itself
  have stage2 : sk1.dropped.val ≤ c2.sacked.dropped.val ∧
      (∀ p, TcpLayerTopDataRunsMem.inBoard
          (TcpLayerSackInv.boardOf ((runsLaw laws).view c2.sacked.rows) c2.sacked.len) p →
        TcpLayerTopDataRunsMem.inBoard
          (TcpLayerSackInv.boardOf ((runsLaw laws).view sk1.rows) sk1.len) p) ∧
      (∀ q ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view sk1.rows) sk1.len,
        q ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view c2.sacked.rows) c2.sacked.len ∨
          q.2 ≤ c2.send.una.val ∨ q.2 ≤ c2.sacked.dropped.val) ∧
      (∀ q ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view c2.sacked.rows) c2.sacked.len,
        c2.send.una.val < q.1 →
          q ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view sk1.rows) sk1.len) ∧
      (∀ q ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view c2.sacked.rows) c2.sacked.len,
        c2.send.una.val < q.1) := by
    by_cases adv : c.send.una.val < ack.val
    · have u2 : c2.send.una = ack := by rw [una]; simp [adv]
      rcases advEq adv with hpr | ⟨hsame, hlen0⟩
      · obtain ⟨hD, hsub, hkeep, hge⟩ :=
          TcpLayerTopRowSackNative.runs_prune_below_board (runsLaw laws) hinv1 hpr
        have hinv2 := (TcpLayerSackInv.runs_prune_below_inv_above (runsLaw laws) sk1 c2.sacked ack _ _
          hinv1 hpr).1
        rw [u2]
        exact ⟨hD, hsub, hge, hkeep,
          fun q hq => Nat.le_trans (Nat.le_max_right _ _) (hinv2.within q hq).1⟩
      · have hb1 : TcpLayerSackInv.boardOf ((runsLaw laws).view sk1.rows) sk1.len = [] := by
          simp [TcpLayerSackInv.boardOf, hlen0]
        rw [hsame, hb1]
        exact ⟨Nat.le_refl _, fun p hp => hp, fun q hq => (by cases hq), fun q hq => (by cases hq),
          fun q hq => (by cases hq)⟩
    · have u2 : c2.send.una = c.send.una := by rw [una]; simp [adv]
      rw [nadvEq adv, u2]
      exact ⟨Nat.le_refl _, fun p hp => hp, fun q hq => Or.inl hq, fun q hq _ => hq,
        fun q hq => (hinv1.within q hq).1⟩
  obtain ⟨hD2, hsub2, hfate2, hkeep2, hwithin2⟩ := stage2
  -- the history after the step: the old history and the added blocks ending past `U'`
  have hmem : ∀ blk, blk ∈ sackedBlocksSinceRto inc'.agreed (entries inc'.log) ↔
      blk ∈ sackedBlocksSinceRto inc.agreed (entries inc.log) ++ added ∧
        c2.send.una.val < c.send.una.val +
          TcpLayerTopRowSackMerge.seqOff c.send.una.val blk.right := by
    intro blk
    rw [hhist, List.mem_filter]
    constructor
    · rintro ⟨hb, hl⟩
      exact ⟨hb, (TcpLayerTopRowSackNative.lt32_right_iff hUU hU'M hspan blk.right
        (hok1.right blk hb)).mp hl⟩
    · rintro ⟨hb, hl⟩
      exact ⟨hb, (TcpLayerTopRowSackNative.lt32_right_iff hUU hU'M hspan blk.right
        (hok1.right blk hb)).mpr hl⟩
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
    have hnsr : c.incarnation.state ≠ .SynReceived := by
      change c.state ≠ .SynReceived
      rcases henv.state with h | h | h | h | h | h <;> rw [h] <;> nofun
    have haccept_row : ∃ c0 : conn.Conn Bf Rn,
        c0.state = c.state ∧ c0.sacked = c.sacked ∧ c0.agreed = c.agreed ∧
        c0.congestion = c.congestion ∧ c0.cc = c.cc ∧
        c0.send.iss = c.send.iss ∧ c0.send.una = c.send.una ∧ c0.send.max = c.send.max ∧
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
        obtain ⟨wnd, hwnd, -⟩ := TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec
          sg.window c.agreed.send_shift henv.send_shift
        obtain ⟨cm, -, -, hcms0, hacc0⟩ := hinit hsyn0 wnd pos hpos hwnd
        rw [hacc0] at hack
        exact ⟨{ c with incarnation.cold_mask := cm, incarnation.send := { c.incarnation.send with window := wnd, wl1 := pos, wl2 := ack, max_window := if wnd > c.incarnation.send.max_window then wnd else c.incarnation.send.max_window } },
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcms0, hack⟩
      · rw [hnormal hsyn0] at hack
        exact ⟨c, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, henv.cold, hack⟩
    obtain ⟨c0, hc0st, hc0sk, hc0ag, hc0cg, hc0cc, hc0iss, hc0una, hc0max, hc0cold, hc0cms, hacc⟩ := haccept_row
    cases (TcpEffect.accept_ack_effect _ _ _ _ c0 sg sack sack_len ack (.Go, c2)).mp hacc with
    | time_wait _ is_tw => exact False.elim (hntw (hc0st.symm.trans is_tw))
    | @active offered newSack eceBlock self1 self2 self3 self4 self5 self6 self7 _ _ _
        sack_step ece_step ack_step recovery_step window_step zwp_step idle_step after_ok =>
      have hself1 : self1.congestion = c.congestion ∧ self1.send.una = c.send.una ∧
          self1.send.max = c.send.max ∧ self1.send.iss = c.send.iss ∧ self1.cc = c.cc ∧
          self1.send_cold.sack_dups = c.send_cold.sack_dups ∧
          (coldRx self1 = true → (self1.cold_mask.val &&& conn.COLD_RX.val) ≠ 0) ∧
          (newSack = true →
            c.agreed.sack = conn.Sack.On ∧
            TcpEffect.acceptAckInspectNew c0 ack = true ∧
            ∃ blk ∈ added, ∃ p, c.sacked.dropped.val ≤ p ∧
              c.send.una.val + TcpLayerTopRowSackMerge.seqOff c.send.una.val blk.left ≤ p ∧
              p < c.send.una.val + TcpLayerTopRowSackMerge.seqOff c.send.una.val blk.right ∧
              ¬ TcpLayerTopDataRunsMem.inBoard
                (TcpLayerSackInv.boardOf ((runsLaw laws).view c.sacked.rows) c.sacked.len) p ∧
              ack.val < c.send.una.val + TcpLayerTopRowSackMerge.seqOff c.send.una.val blk.left) := by
        cases sack_step with
        | ingest _ sack_on ingest_ok =>
          have hinv0 : TcpLayerSackInv.RunsInv (runsLaw laws)
              (TcpEffect.acceptAckStart c0 offered).sacked
              ((TcpEffect.acceptAckStart c0 offered).send.una.val + 1)
              (TcpEffect.acceptAckStart c0 offered).send.max.val := by
            change TcpLayerSackInv.RunsInv (runsLaw laws) c0.sacked (c0.send.una.val + 1) c0.send.max.val
            rw [hc0sk, hc0una, hc0max]; exact henv.sacked
          obtain ⟨_, _, _, _, hrun, _, _, _, sound⟩ :=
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
          have hinsp := ingest_sack_blocks_learned_inspect hrun'
          have hok0 : TcpLayerTopRowSackNative.HistOk (TcpEffect.acceptAckStart c0 offered).send.una.val
              (TcpEffect.acceptAckStart c0 offered).send.max.val
              (TcpEffect.acceptAckStart c0 offered).sacked.dropped.val
              (TcpLayerSackInv.boardOf ((runsLaw laws).view (TcpEffect.acceptAckStart c0 offered).sacked.rows)
                (TcpEffect.acceptAckStart c0 offered).sacked.len)
              (sackedBlocksSinceRto inc.agreed (entries inc.log)) := by
            change TcpLayerTopRowSackNative.HistOk c0.send.una.val c0.send.max.val c0.sacked.dropped.val
              (TcpLayerSackInv.boardOf ((runsLaw laws).view c0.sacked.rows) c0.sacked.len) _
            rw [hc0una, hc0max, hc0sk]; exact hok
          obtain ⟨-, -, -, -, hfound⟩ :=
            TcpLayerTopRowSackNative.ingest_sack_blocks_hist _ _ (runsLaw laws)
              (TcpEffect.acceptAckStart c0 offered) _ sack sack_len _ ack hrun' hlen hinv0
              (by change 4294967296 ≤ c0.send.una.val; rw [hc0una]; exact hU)
              (by change c0.send.una.val < seq.LIMIT.val; rw [hc0una]; exact unaLimit)
              (by change c0.send.una.val ≤ c0.send.max.val; rw [hc0una, hc0max]; exact henv.una_le_max)
              (by change c0.send.max.val - c0.send.una.val < 2147483648; rw [hc0una, hc0max]; exact hspan)
              hok0
          obtain ⟨blk, hblk, p, hp1, hp2, hp3, hp4, hp5⟩ := hfound rfl
          change blk ∈ ((sack.val.take sack_len.val).map TcpSegmentRfc.blk).filter
            (TcpLayerTopRowSackNative.specValid c0.send.una.val c0.send.max.val) at hblk
          rw [hc0una, hc0max, addedEq hc_on] at hblk
          change c0.sacked.dropped.val ≤ p at hp1
          change c0.send.una.val + TcpLayerTopRowSackMerge.seqOff c0.send.una.val blk.left ≤ p at hp2
          change p < c0.send.una.val + TcpLayerTopRowSackMerge.seqOff c0.send.una.val blk.right at hp3
          change ¬ TcpLayerTopDataRunsMem.inBoard
            (TcpLayerSackInv.boardOf ((runsLaw laws).view c0.sacked.rows) c0.sacked.len) p at hp4
          change ack.val < c0.send.una.val + TcpLayerTopRowSackMerge.seqOff c0.send.una.val blk.left at hp5
          rw [hc0sk] at hp1 hp4; rw [hc0una] at hp2 hp3 hp5
          exact ⟨hc_on, hinsp, blk, hblk, p, hp1, hp2, hp3, hp4, hp5⟩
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
        have e5 : self5.send_cold = self4.send_cold := by
          cases window_step with
          | take _ _ _ take_ok => exact (TcpLayerTopDataGeneralGoReactCong.take_window_cong take_ok).2.2
          | keep _ => rfl
        have e6 : self6.send_cold = self5.send_cold := by
          cases zwp_step with
          | acked _ zwp_ok => exact (TcpLayerTopDataGeneralGoReactCong.zwp_acked_cong zwp_ok).2.2
          | keep _ => rfl
        have e7 : self7.send_cold = self6.send_cold := by
          cases idle_step with
          | on _ arm_ok =>
            obtain ⟨_, _, hrun, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec _ _ _ _ self6
            rw [hrun] at arm_ok; rw [← TcpLayerArrive.ok_inj arm_ok]
          | off _ => rfl
        have hfin := (TcpLayerTopCloseArriveAckSyncSpec.after_ack_congestion_frame _ _ _ _ self7 after_ok).2.2.1
        rw [hfin, e7, e6, e5]
      rw [htail_dups]
      -- helper: when `newSack = true`, `c.send.iss < c.send.una`, `c2.send.una < c.send.max`,
      -- the arrival is an RFC 6675 SACK duplicate ACK (`isSackDupAck = true`)
      have hisSackDup : newSack = true → c.send.iss.val < c.send.una.val →
          c2.send.una.val < c.send.max.val →
          isSackDupAck inc.agreed (entries inc.log) x = true := by
        intro hns hiu hltM
        obtain ⟨hc_on, hinsp, blk, hblk, p, hpDrop, hpL, hpR, hpNotBoard, hpAckLt⟩ := s1New hns
        have hinsp' := hinsp
        unfold TcpEffect.acceptAckInspectNew at hinsp'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hinsp'
        have huna_le_ack : c.send.una.val ≤ ack.val := by
          have := hinsp'.1.1; change c0.send.una.val ≤ ack.val at this; rwa [hc0una] at this
        have hack_le_max : ack.val ≤ c.send.max.val := by
          have := hinsp'.1.2; change ack.val ≤ c0.send.max.val at this; rwa [hc0max] at this
        have hU'_eq : c2.send.una.val = ack.val := by
          rw [una]; split_ifs <;> omega
        have hss := hm.snd_sync hft (by omega)
        have hsynAcked : (sndState inc.agreed (proj (entries inc.log))).synAcked = true := by
          change (sndState inc.agreed inc.proto).synAcked = true
          rw [hss.2.2.2.1]; simp [hiu]
        have hissSome' : (sndState inc.agreed (proj (entries inc.log))).iss.isSome = true := hissSome
        have hstUna : (sndState inc.agreed (proj (entries inc.log))).una = UInt32.ofNat c.send.una.val :=
          henv.snd_una
        have hstNxt : (sndState inc.agreed (proj (entries inc.log))).nxt = UInt32.ofNat c.send.max.val :=
          henv.snd_nxt
        have hsegAck : x.seg.header.ack = UInt32.ofNat ack.val := by
          have h1 : x.seg.header.ack = UInt32.ofNat sg.ack.val := by rw [hx]; exact segment.ack
          obtain ⟨pos', hpos', hval⟩ := TcpLayerAcceptable.ok_of_spec
            (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack
              (by have := unaLimit; have := seq.LIMIT_val; omega))
          rw [TcpLayerArrive.ok_inj (hpos'.symm.trans lifted)] at hval
          have hmod : ack.val % 4294967296 = sg.ack.val := by
            rw [hval]
            have hsg : sg.ack.val < 4294967296 := sg.ack.hBounds
            unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
            split_ifs <;> omega
          rw [h1]
          apply UInt32.ext
          change sg.ack.val % 4294967296 = ack.val % 4294967296
          have hsg : sg.ack.val < 4294967296 := sg.ack.hBounds
          omega
        have hblkMem : blk ∈ x.seg.sackValues.flatten := by
          rw [hadded] at hblk
          simp only [hagreedOn hc_on, ↓reduceIte, List.mem_filter] at hblk
          exact hblk.1
        have hblkSpec : TcpLayerTopRowSackNative.specValid c.send.una.val c.send.max.val blk = true := by
          rw [hadded] at hblk
          simp only [hagreedOn hc_on, ↓reduceIte, List.mem_filter] at hblk
          exact hblk.2
        have hblkBounds := hok1.right blk (List.mem_append_right _ hblk)
        have hblkRM : c.send.una.val + TcpLayerTopRowSackMerge.seqOff c.send.una.val blk.right ≤ c.send.max.val := by
          have := hblkBounds.2; omega
        have hblkLR : TcpLayerTopRowSackMerge.seqOff c.send.una.val blk.left <
            TcpLayerTopRowSackMerge.seqOff c.send.una.val blk.right := by
          unfold TcpLayerTopRowSackNative.specValid at hblkSpec
          simp only [Bool.and_eq_true] at hblkSpec
          have hltL := (TcpLayerTopRowSackMerge.lt32_base_iff (U := c.send.una.val) (v := blk.left)).mp hblkSpec.1.1.1
          have hltLR := (TcpLayerTopRowSackMerge.lt32_seqOff_iff c.send.una.val blk.left blk.right
            hltL.2 (by omega)).mp hblkSpec.1.1.2
          exact hltLR
        have huncov : ∀ e ∈ sackedBlocksSinceRto inc.agreed (entries inc.log),
            ¬ (le32 e.left (UInt32.ofNat p) = true ∧ lt32 (UInt32.ofNat p) e.right = true) := by
          intro e he ⟨hle_ep, hlt_pe⟩
          have hrE := hok.right e he
          have hp_lt_r : p < c.send.una.val + TcpLayerTopRowSackMerge.seqOff c.send.una.val e.right :=
            TcpLayerTopRowSackNative.lt_off_of_lt32 (U := c.send.una.val) (M := c.send.max.val)
              e.right (by omega) (by omega) hspan hrE.2 hlt_pe
          by_cases hzero : TcpLayerTopRowSackMerge.seqOff c.send.una.val e.left = 0
          · have hcr := hok.crossed e he (by omega)
            omega
          · by_cases hlt_lr : TcpLayerTopRowSackMerge.seqOff c.send.una.val e.left <
                TcpLayerTopRowSackMerge.seqOff c.send.una.val e.right
            · have hle_lp : c.send.una.val + TcpLayerTopRowSackMerge.seqOff c.send.una.val e.left ≤ p := by
                have heL_lt : TcpLayerTopRowSackMerge.seqOff c.send.una.val e.left < 2147483648 := by omega
                have hiff := TcpLayerTopRowSackMerge.le32_seqOff_iff c.send.una.val e.left (UInt32.ofNat p)
                  heL_lt (by rw [TcpLayerTopRowSackMerge.seqOff_ofNat (by omega) (by omega)]; omega)
                rw [hiff, TcpLayerTopRowSackMerge.seqOff_ofNat (by omega) (by omega)] at hle_ep
                omega
              rcases hok.hist e he (by omega) hlt_lr with hcovE | hdropE
              · exact hpNotBoard (hcovE p hle_lp hp_lt_r)
              · omega
            · have hcr := hok.crossed e he (by omega)
              omega
        have hhasUnsacked : hasUnsackedOctet (UInt32.ofNat ack.val) (UInt32.ofNat c.send.max.val)
            (sackedBlocksSinceRto inc.agreed (entries inc.log)) blk = true :=
          TcpLayerTopRowSackDup.hasUnsackedOctet_of_uncovered huna_le_ack hack_le_max hspan
            hpAckLt (by omega) hblkRM hpL hpR huncov
        unfold isSackDupAck
        dsimp only
        have hprojEq : proj (entries inc.log) = inc.proto := rfl
        have hafterUna : (sndState inc.agreed (inc.proto ++ [.received x])).una =
            UInt32.ofNat ack.val := by
          change (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una = _
          rw [← hU'_eq]; exact huna'
        rw [hprojEq] at hstUna hstNxt hissSome' hsynAcked ⊢
        rw [hact, hackX, hagreedOn hc_on, hissSome', hsynAcked, hstUna, hstNxt, hsegAck,
          hafterUna]
        have hle1 : le32 (UInt32.ofNat c.send.una.val) (UInt32.ofNat ack.val) = true := by
          rw [TcpLayerTopRowSackMerge.le32_seqOff_iff c.send.una.val (UInt32.ofNat c.send.una.val)
            (UInt32.ofNat ack.val)
            (by rw [TcpLayerTopRowSackMerge.seqOff_ofNat le_rfl (by omega)]; omega)
            (by rw [TcpLayerTopRowSackMerge.seqOff_ofNat huna_le_ack (by omega)]; omega)]
          rw [TcpLayerTopRowSackMerge.seqOff_ofNat le_rfl (by omega),
            TcpLayerTopRowSackMerge.seqOff_ofNat huna_le_ack (by omega)]
          omega
        have hle2 : le32 (UInt32.ofNat ack.val) (UInt32.ofNat c.send.max.val) = true := by
          rw [TcpLayerTopRowSackMerge.le32_seqOff_iff c.send.una.val (UInt32.ofNat ack.val)
            (UInt32.ofNat c.send.max.val)
            (by rw [TcpLayerTopRowSackMerge.seqOff_ofNat huna_le_ack (by omega)]; omega)
            (by rw [TcpLayerTopRowSackMerge.seqOff_ofNat henv.una_le_max (by omega)]; omega)]
          rw [TcpLayerTopRowSackMerge.seqOff_ofNat huna_le_ack (by omega),
            TcpLayerTopRowSackMerge.seqOff_ofNat henv.una_le_max (by omega)]
          omega
        have hlt3 : lt32 (UInt32.ofNat ack.val) (UInt32.ofNat c.send.max.val) = true := by
          rw [TcpLayerTopRowSackMerge.lt32_base_iff,
            TcpLayerTopRowSackMerge.seqOff_ofNat hack_le_max (by omega)]
          omega
        have hany : x.seg.sackValues.flatten.any
            (hasUnsackedOctet (UInt32.ofNat ack.val) (UInt32.ofNat c.send.max.val)
              (sackedBlocksSinceRto inc.agreed (entries inc.log))) = true :=
          List.any_eq_true.mpr ⟨blk, hblkMem, hhasUnsacked⟩
        simp [hle1, hle2, hlt3, hany]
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
      | advance _ _ adv_ok =>
        have hadv : c.send.una.val < ack.val := by
          have := ‹self2.incarnation.send.una < ack›
          change self2.send.una.val < ack.val at this; rwa [p2una] at this
        have hu2 : c2.send.una = ack := by rw [una]; simp [hadv]
        have hsd3 : self3.send_cold.sack_dups = 0#u8 :=
          TcpLayerTopDataGeneralGoAdvCongCc.advance_una_inner_sack_dups_zero adv_ok p2cond
        have huna3 : self3.send.una = ack :=
          (TcpLayerArrive.advance_una_inner_frame _ _ _ _ _ _ _ _ _ adv_ok).2.2
        have hmax3 : self3.send.max = c.send.max :=
          (TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_keeps _ _ _ _ _ _ _ _ _ adv_ok).2.2.2.2.2.2.trans p2max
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
              -- `c.send.iss < c.send.una` must hold: if `c.send.una = c.send.iss` then `max <= iss + 2 <= ack + 1`,
              -- contradicting `ack < una + seqOff una blk.left < una + seqOff una blk.right <= max`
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
                obtain ⟨_, _, blk, hblk, p, _, hpL, hpR, _, hpAckLt⟩ := s1New hns
                have hblkSpec : TcpLayerTopRowSackNative.specValid c.send.una.val c.send.max.val blk = true := by
                  rw [hadded] at hblk
                  split at hblk
                  · exact (List.mem_filter.mp hblk).2
                  · cases hblk
                have hblkBounds := hok1.right blk (List.mem_append_right _ hblk)
                have h_una_val : c.send.una.val = c.send.iss.val := congrArg UScalar.val hsame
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
                  rw [TcpLayerTopRowSackMerge.le32_seqOff_iff c.send.una.val
                    (UInt32.ofNat (c.congestion.recover.val + 1)) (UInt32.ofNat ack.val)
                    (by rw [TcpLayerTopRowSackMerge.seqOff_ofNat hule (by omega)]; omega)
                    (by rw [TcpLayerTopRowSackMerge.seqOff_ofNat (Nat.le_of_lt hadv) (by omega)]; omega)]
                  rw [TcpLayerTopRowSackMerge.seqOff_ofNat hule (by omega),
                    TcpLayerTopRowSackMerge.seqOff_ofNat (Nat.le_of_lt hadv) (by omega)]
                  omega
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
      | duplicate at_una _ _ _ _ dup_ok =>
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
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, first,
    fun _ => hdups_both.1, fun _ => hdups_both.2⟩
  · -- every octet of the board: on `sk1`, so on the old board or in an added block
    intro q hq p l1 l2
    have hw := hwithin2 q hq
    obtain ⟨q1, hq1, k1, k2⟩ := hsub2 p ⟨q, hq, l1, l2⟩
    have hw1 := hinv1.within q1 hq1
    rcases hcov1 p ⟨q1, hq1, k1, k2⟩ with ⟨r0, hr0, m1, m2⟩ | ⟨blk, hb, b1, b2⟩
    · obtain ⟨blk, hb, e1, e2⟩ := hsc.sack_board hft r0 hr0 p m1 m2
      have hbH := List.mem_append_left added hb
      have hr := hok1.right blk hbH
      have hlt := TcpLayerTopRowSackNative.lt_off_of_lt32 (U := c.send.una.val)
        (M := c.send.max.val) blk.right (by omega) (by omega) hspan hr.2 e2
      exact ⟨blk, (hmem blk).mpr ⟨hbH, by omega⟩, e1, e2⟩
    · have hbH := List.mem_append_right (sackedBlocksSinceRto inc.agreed (entries inc.log)) hb
      have hr := hok1.right blk hbH
      exact ⟨blk, (hmem blk).mpr ⟨hbH, by omega⟩,
        TcpLayerTopRowSackNative.covered_of_off blk b1 b2 hspan hr.2⟩
  · intro blk hb
    rw [smax]
    exact TcpLayerTopRowSack.right_after_prune hUU hU'M (fun b hb' => (hmem b).mp hb')
      hok1.right blk hb
  · intro q hq hlt p l1 l2
    exact TcpLayerTopRowSack.above_after_prune hUU hkeep2 (fun b hb hl => (hmem b).mpr ⟨hb, hl⟩)
      hok1.above q hq hlt p l1 l2
  · intro blk hb h0 h1
    exact TcpLayerTopRowSack.hist_after_prune hUU hU'M hspan hinv1.apart hD2 hfate2
      (fun b hb' => (hmem b).mp hb') hok1.right hok1.hist blk hb h0 h1
  · exact TcpLayerTopRowSack.crossedSackCovered_after_prune hUU hinv1.apart hD2 hwithin2
      hfate2 (fun block h => (hmem block).mp h) hok1.crossed hok1.hist


end Go
end TcpLayerTopOpenGoRowRecords
