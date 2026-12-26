import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.PhaseSelect.Plus
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs.End
import TcpLayer.Lemmas.Handshake.SynSent.Agreed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.ConnRstRow
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Arrive.CrossingHostReads
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Row.DeferredOrigin.Rx.OfTimeWait
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.Frame.Frame
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.Frame
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Row.Recovery.R1.Rx
import TcpLayer.Lemmas.Row.Recovery.R1.Sent
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Recovery.TimeoutsOfPartialEpisode
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveOblRecordsOfRowsSame
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Sub0
import TcpLayer.Effect.Conn.SynTimestampOffer
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken (toAddr dg_addresses_ok dg_datagram_ok
  accepted_syn_transport_unicast below_transport_eq decode_ok_hdr_facts decode_received_ok_hdr_facts
  seg_of_spec SameRows find_for_congr_ok NetMatches find_for_conn_ends
  be32_hdr_ports_flags take_with_ce_phase3_to_general_received take_with_ce_no_match_eq)
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusArrive TcpLayerTopRowsInvPlusSteps
open TcpLayerTopDataPhaseSelectPlus
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopHandshakeSynSentCrossingArrive TcpLayerTopHandshakeSynSentCrossingStep
open TcpLayerTopHandshakeSynSentDropStep
open TcpLayerTopHandshakeSynSentDropRow TcpLayerTopHandshakeSynSentConnRstRow
open TcpLayerTopHandshakeConnRstStep
open TcpLayerTopHandshakeSynRecvRstObs (QuietRst quietRst_replyRst quietRst_rstTx rstHeld rstHeld_ok)
open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx rstTx)
open TcpLayerTopHandshakeSynRecvArmRstItem (tx_tos_rst_spec)
open TcpLayerTopDataGeneralRx (rxRcvNxt rxRcvWnd)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)
open TcpLayerTopTimersTickRelOut (TickFrame)
open TcpLayerAcceptable (lift_seq_spec ok_of_spec lifted)
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopDataGeneralDefs (TcpObsEq)
open TcpLayerArrive (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveSynSent

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-! # Carried `SYN-SENT` steps (`TcpLayerTopRowsInvPlusArriveSynSentSteps`)

The `RecordsStep` wrappers and the quiet arms of a `SYN-SENT` arrival over
`TcpTopInvPlus`, below `TcpLayerTopHandshakeSynSentPlusJoin` so that its unsent
arms and `TcpLayerTopRowsInvPlusArriveSynSent` share them:

1. **Core carried helpers and `SYN-SENT` reset-reply `RowRecords`:**
   `tcpTopInvPlus_of_rowsEquiv`, `TakenArriveOblPlus`,
   `arrive_selected_of_general_step_unicast_taken_plus`, `pathRoom_of_rowsInvPlus`,
   `rowRecords_synSent_connRst` / `recordsInv_synSent_connRst`.
2. **`RecordsStep` wrappers for every `SYN-SENT` step:**
   `synSent_drop_step_records` (`.dropSilent`, sent or unsent),
   `synSent_reset_step_records` (`.reset` -> `.Closed`),
   `connRst_step_records_rstTx` (`.replyRst`),
   `synSent_crossing_step_records` (`SYN-SENT` -> `SYN-RECEIVED`), and
   `arrive_process_step_records_of_out` (`ProcOut` -> `RecordsStep`).
3. **Quiet arms:** `arrive_synSent_quiet_taken_plus` / `arrive_synSent_quiet_plus`
   (`.dropSilent` and `.replyRst` on a sent or unsent row, `.reset` on a sent row),
   and `takenArriveObl_of_plus`.
-/

/-! ## Section 1: Carried helpers and `RowRecords` across `SYN-SENT` reset replies -/

theorem netSwap_eq_untaken (n : TcpProtoSpec.Network) :
    TcpLayerTopCloseArriveUntaken.netSwap n = TcpLayerTopHandshakeArriveBase.netSwap n := by
  cases n <;> rfl

/-- Every `SYN-SENT` row under `TcpTopInvPlus` has `12 < row.send_cold.path_mss.val`
from `RowPathCong.path_floor12`, discharging `PathRoomOk` automatically. -/
theorem pathRoom_of_rowsInvPlus {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {slot : Usize} {row : conn.Conn Bf Rn}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (records : RecordsInv deviceMtu laws s cs)
    (hslot : SlotSome mem s slot row) (hst : row.state = .SynSent) :
    12 < row.send_cold.path_mss.val := by
  have four : HasFourTuple row.state := by rw [hst]; trivial
  obtain ⟨inc, hlast, -, -⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows hslot four
  have hpath : RowPathCong deviceMtu row inc := ((records.records slot row hslot).last inc hlast).2.2.1
  exact hpath.path_floor12 four

/-! ### `RowRecords` across a `SYN-SENT` reset reply (`[.received x m, .sent tx more]`) -/

private theorem newRenoRecoveryEnd_snoc_sent (a : Agreed) (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore) (hq : QuietRst tx) :
    newRenoRecoveryEnd a (tr ++ [.sent tx more]) = newRenoRecoveryEnd a tr := by
  unfold newRenoRecoveryEnd
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  simp [Segment.isSyn, hq.syn]

private theorem deferredRtoOrigin_snoc_quiet (a : Agreed) (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore) :
    deferredRtoOrigin a (tr ++ [.sent tx more]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem retransmissionTimeouts_snoc_sent (a : Agreed) (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore) (hq : QuietRst tx) (y : UInt32)
    (hpos0 : earliestRtoPosition a tr = some y) :
    retransmissionTimeouts a (tr ++ [.sent tx more]) y = retransmissionTimeouts a tr y := by
  rw [retransmissionTimeouts_snoc_other a tr y (.sent tx more) (fun _ h => by cases h)
    (fun _ _ h => by cases h)]
  have hpos : earliestRtoPosition a (tr ++ [.sent tx more]) = some y := by
    unfold earliestRtoPosition earliestOutstanding
    rw [TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent,
      TcpLayerTopHandshakeSynRecvRstObs.sndState_snoc_quiet a (proj tr) tx hq,
      deferredRtoOrigin_snoc_quiet a tr tx more]
    exact hpos0
  simp [hpos]

private theorem karnUnsampled_snoc_quiet {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {tx : Tx} {more : SendMore} (old : KarnUnsampled row inc)
    (hq : QuietRst tx) (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.sent tx more])
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) :
    KarnUnsampled row inc' :=
  TcpLayerTopRowRecovery.karnUnsampled_snoc_empty (flag := flag) old id rfl rfl rfl rfl hag hlog
    (TcpLayerTopHandshakeSynRecvRstObs.segLen_quiet tx hq)

private theorem lastTextSendAt_snoc_quiet (tr : List (Entry Msg)) (tx : Tx) (more : SendMore)
    (hq : QuietRst tx) :
    lastTextSendAt (tr ++ [.sent tx more]) = lastTextSendAt tr := by
  unfold lastTextSendAt
  rw [TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent,
    TcpLayerTopTimersSendRfc.txs_snoc_sent, List.filter_append]
  simp [hq.data]

private theorem effProbeAny_snoc_connRst (a : Agreed) (p : List Event) (x : Rx) (tx : Tx)
    (hq : QuietRst tx) :
    effProbeAny a ((p ++ [.received x]) ++ [.sent tx]) = effProbeAny a p := by
  unfold effProbeAny
  rw [TcpProtoSpec.Progress.withPrefix_append, TcpProtoSpec.Progress.withPrefix_append,
    List.any_append, List.any_append]
  have hpq : isEffProbe a (p ++ [.received x]) tx.seg = false := by
    simp [isEffProbe, hq.data]
  simp [hpq]

/-- `RowRecovery` preserved across a `SYN-SENT` reset reply (`[.received x m, .sent tx more]`,
`x.d.action = .replyRst`, `QuietRst tx`). -/
theorem rowRecovery_synSent_connRst {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore} (eff : U64) (ow : Bool)
    (old : RowRecovery row inc)
    (_hss : row.state = .SynSent)
    (hpeer : peerSyn inc.proto = none)
    (hact : x.d.action = .replyRst)
    (hq : QuietRst tx)
    (howed : owedReplies inc.agreed ((inc.proto ++ [.received x]) ++ [.sent tx]) =
      owedReplies inc.agreed inc.proto)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = (entries inc.log ++ [.received x m]) ++ [.sent tx more])
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) :
    RowRecovery { row with now := eff, owes := ow } inc' := by
  have hne : x.d.action ≠ .process := by rw [hact]; decide
  have hproto1 : proj (entries inc.log ++ [.received x m]) = proj (entries inc.log) ++ [.received x] :=
    TcpLayerTopRowRecovery.proj_snoc_received (entries inc.log) x m
  have hproto : inc'.proto = (inc.proto ++ [.received x]) ++ [.sent tx] := by
    change proj (entries inc'.log) = (proj (entries inc.log) ++ [.received x]) ++ [.sent tx]
    rw [hlog, TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent, hproto1]
  have hsnd1 : sndState inc.agreed (proj (entries inc.log) ++ [.received x]) =
      sndState inc.agreed (proj (entries inc.log)) :=
    TcpLayerTopHandshakeSynSentDropSpec.sndState_snoc_np hne inc.agreed (proj (entries inc.log))
  have hsnd2 : sndState inc.agreed ((proj (entries inc.log) ++ [.received x]) ++ [.sent tx]) =
      sndState inc.agreed (proj (entries inc.log)) := by
    rw [TcpLayerTopHandshakeSynRecvRstObs.sndState_snoc_quiet inc.agreed _ tx hq, hsnd1]
  have hno_ack : acksNew inc.agreed (proj (entries inc.log)) x = false := by
    unfold acksNew
    rw [hsnd1, TcpLayerTopHandshakePreEstRxTrace.lt32_self_false]
  have hno_dup : isDuplicateAck inc.agreed (proj (entries inc.log)) x = false := by
    unfold isDuplicateAck
    simp [TcpLayerTopHandshakeSynSentDropSpec.beq_process_false hne]
  have heo1 : earliestOutstanding inc.agreed (proj (entries inc.log) ++ [.received x]) =
      earliestOutstanding inc.agreed (proj (entries inc.log)) := by
    unfold earliestOutstanding; rw [hsnd1]
  have heo2 : earliestOutstanding inc.agreed ((proj (entries inc.log) ++ [.received x]) ++ [.sent tx]) =
      earliestOutstanding inc.agreed (proj (entries inc.log)) := by
    unfold earliestOutstanding; rw [hsnd2]
  have hdef1 : deferredRtoOrigin inc.agreed (entries inc.log ++ [.received x m]) =
      deferredRtoOrigin inc.agreed (entries inc.log) := by
    unfold deferredRtoOrigin
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [TcpLayerTopRowRecovery.proj_snoc_received, heo1]
    simp [TcpLayerTopHandshakeSynSentDropSpec.beq_process_false hne]
  have hdef2 : deferredRtoOrigin inc.agreed ((entries inc.log ++ [.received x m]) ++ [.sent tx more]) =
      deferredRtoOrigin inc.agreed (entries inc.log) := by
    rw [deferredRtoOrigin_snoc_quiet inc.agreed _ tx more, hdef1]
  have hpos1 : earliestRtoPosition inc.agreed (entries inc.log ++ [.received x m]) =
      earliestRtoPosition inc.agreed (entries inc.log) := by
    simp only [earliestRtoPosition, TcpLayerTopRowRecovery.proj_snoc_received, heo1, hdef1]
  have hpos2 : earliestRtoPosition inc.agreed ((entries inc.log ++ [.received x m]) ++ [.sent tx more]) =
      earliestRtoPosition inc.agreed (entries inc.log) := by
    simp only [earliestRtoPosition, TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent,
      TcpLayerTopRowRecovery.proj_snoc_received, heo2, hdef2]
  have hord2 : ∀ y, earliestRtoPosition inc.agreed (entries inc.log) = some y →
      ordinaryRtoStallSince inc.agreed ((entries inc.log ++ [.received x m]) ++ [.sent tx more]) y =
        ordinaryRtoStallSince inc.agreed (entries inc.log) y := by
    intro y hpos
    unfold ordinaryRtoStallSince
    dsimp only
    rw [hdef2]
    cases hd : ((deferredRtoOrigin inc.agreed (entries inc.log)).filter (fun o => o.seq == y)).map (·.time) with
    | some s => rfl
    | none =>
      cases hout : earliestOutstanding inc.agreed (proj (entries inc.log)) with
      | some z =>
        have hzy : z = y := by
          simp only [earliestRtoPosition, hout, Option.some_or] at hpos
          exact Option.some.inj hpos
        subst hzy
        have hoz := TcpLayerTopHandshakeTickTrace.outstanding_of_earliestOutstanding hout
        have hst1 : stalledSince inc.agreed ((entries inc.log ++ [.received x m]) ++ [.sent tx more]) z =
            stalledSince inc.agreed (entries inc.log ++ [.received x m]) z := by
          unfold stalledSince
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          simp [TcpLayerTopHandshakeSynRecvRstObs.streamSend_quiet inc.agreed tx hq]
        have hst0 := stalledSince_snoc_np hne inc.agreed (entries inc.log) m z hoz
        exact hst1.trans hst0
      | none =>
        simp only [earliestRtoPosition, hout, Option.none_or] at hpos
        obtain ⟨o, ho, hseq⟩ := Option.map_eq_some_iff.mp hpos
        simp [ho, Option.filter, hseq] at hd
  have hcnt2 : ∀ y, earliestRtoPosition inc.agreed (entries inc.log) = some y →
      retransmissionTimeouts inc.agreed ((entries inc.log ++ [.received x m]) ++ [.sent tx more]) y =
        retransmissionTimeouts inc.agreed (entries inc.log) y := by
    intro y hpos
    rw [retransmissionTimeouts_snoc_sent inc.agreed _ tx more hq y (hpos1.trans hpos),
      retransmissionTimeouts_snoc_received, hpos1, hpos]
    simp [TcpLayerTopHandshakeSynSentDropSpec.beq_process_false hne]
  have hnotEst : established inc'.agreed inc'.proto = false := by
    rw [hag, hproto,
      TcpLayerTopHandshakeSynRecvRstObs.established_snoc_quiet inc.agreed _ tx hq,
      TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne]
    unfold established; simp [hpeer]
  have hord1 : ∀ y, earliestRtoPosition inc.agreed (entries inc.log) = some y →
      ordinaryRtoStallSince inc.agreed (entries inc.log ++ [.received x m]) y =
        ordinaryRtoStallSince inc.agreed (entries inc.log) y := by
    intro y hpos
    unfold ordinaryRtoStallSince
    dsimp only
    rw [hdef1]
    cases hd : ((deferredRtoOrigin inc.agreed (entries inc.log)).filter (fun o => o.seq == y)).map (·.time) with
    | some _ => rfl
    | none =>
      cases hout : earliestOutstanding inc.agreed (proj (entries inc.log)) with
      | some z =>
        have hzy : z = y := by
          simp only [earliestRtoPosition, hout, Option.some_or] at hpos
          exact Option.some.inj hpos
        subst hzy
        exact stalledSince_snoc_np hne inc.agreed (entries inc.log) m z
          (TcpLayerTopHandshakeTickTrace.outstanding_of_earliestOutstanding hout)
      | none =>
        simp only [earliestRtoPosition, hout, Option.none_or] at hpos
        obtain ⟨o, ho, hseq⟩ := Option.map_eq_some_iff.mp hpos
        simp [ho, Option.filter, hseq] at hd
  let incMid : Inc Msg := { inc with own := inc.own ++ [.entry (.received x m)] }
  have hlogMid : entries incMid.log = entries inc.log ++ [.received x m] := by
    change entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]
  have hkMid : KarnUnsampled { row with now := eff, owes := ow } incMid :=
    TcpLayerTopRowRecovery.karnUnsampled_snoc old.karn_unsampled id rfl rfl rfl rfl rfl hlogMid
      (fun _ _ h => by cases h)
  have hlogFromMid : entries inc'.log = entries incMid.log ++ [.sent tx more] := by
    rw [hlog, hlogMid]
  refine TcpLayerTopRowRecovery.rowRecovery_frame old
    [.state, .sendIss, .sendNext, .sendWindow, .recover, .limitedSent, .retryClock, .handoff, .stamps, .karn, .rtt, .lastSend, .timerRetransmit, .timerHold, .probeSince, .largestFlight, .resentEnd, .repair, .sackAgreed, .limitedCredit, .epBudget, .epSent, .epPartial, .limitedBit] (by rr_parts_by [])
    [.una_since_far, .rxt_high, .lost_owed] (TcpLayerTopRowRecovery.RFld.logKept_rst hag _ (by rw [hlog, List.append_assoc]) (fun e he s n hs => by simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> cases hs; exact hq.rst)) ?_
  rr_fields
  case r1 =>
    have r1Mid : TcpLayerTopRowRecovery.R1Row { row with now := eff, owes := ow } incMid :=
      old.r1.append_calm id rfl rfl rfl rfl rfl rfl rfl rfl rfl id rfl hlogMid
        (TcpLayerTopRowRecovery.Calm.single
          (by rw [TcpLayerTopRowRecovery.proj_snoc_received]; exact hsnd1)
          (fun x' m' h hp => by cases h; exact hne hp.2) hdef1
          (fun y hy => ⟨by rw [hpos1]; exact hy, hord1 y hy⟩))
        (by simp) (by simp)
        (fun pa => by
          change probesAnswered inc.agreed (proj (entries incMid.log)) = false at pa
          rw [hlogMid, TcpLayerTopRowRecovery.proj_snoc_received,
            TcpLayerTopDataArriveRfcCore.probesAnswered_snoc_nonProcess _ _ _ hne] at pa
          exact pa)
        (fun s => by
          change (peerSyn (proj (entries incMid.log))).isSome = true
          rw [hlogMid, TcpLayerTopRowRecovery.proj_snoc_received,
            TcpLayerTopDataArriveRfcCore.peerSyn_snoc_nonProcess _ _ hne]
          exact s)
        (by
          change ourSyns (proj (entries incMid.log)) = _
          rw [hlogMid, TcpLayerTopRowRecovery.proj_snoc_received,
            TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx]
          rfl)
    exact r1Mid.snoc_sent_keep id rfl rfl rfl rfl rfl rfl rfl rfl rfl id hag
      (by rw [hlog, hlogMid])
      (fun hs => by
        rw [TcpLayerTopHandshakeSynRecvRstObs.streamSend_quiet inc.agreed tx hq] at hs
        cases hs)
      (TcpLayerTopRowRecovery.Calm.single
        (by rw [hlogMid, TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent,
          TcpLayerTopHandshakeSynRecvRstObs.sndState_snoc_quiet inc.agreed _ tx hq])
        (fun x' m' h => by cases h)
        (by rw [hlogMid]; exact hdef2.trans hdef1.symm)
        (fun y hy => by
          rw [hlogMid] at hy ⊢
          rw [hpos1] at hy
          exact ⟨hpos2.trans hy, (hord2 y hy).trans (hord1 y hy).symm⟩))
      (fun pa => by
        rw [hag, hproto, TcpLayerTopHandshakeSynRecvRstObs.probesAnswered_snoc_quiet _ _ tx hq] at pa
        change probesAnswered inc.agreed (proj (entries incMid.log)) = false
        rw [hlogMid, TcpLayerTopRowRecovery.proj_snoc_received]
        exact pa)
      (fun s => by
        change (peerSyn (proj (entries incMid.log))).isSome = true at s
        rw [hlogMid, TcpLayerTopRowRecovery.proj_snoc_received] at s
        rw [hproto, TcpLayerTopTimersSendRfc.peerSyn_snoc_sent]
        exact s)
      (by
        rw [hproto, TcpLayerTopHandshakeSynRecvRstObs.ourSyns_snoc_quiet _ tx hq]
        change _ = ourSyns (proj (entries incMid.log))
        rw [hlogMid, TcpLayerTopRowRecovery.proj_snoc_received]
        rfl)
  case newreno_sync =>
    exact fun hf hsyn => by
        rw [hag, hlog, newRenoRecoveryEnd_snoc_sent _ _ _ _ hq,
          TcpLayerTopRowRecovery.newRenoRecoveryEnd_snoc_received, hno_ack, hno_dup]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and]
        exact old.newreno_sync hf hsyn
  case limited_sync =>
    exact fun _ hest => by rw [hnotEst] at hest; cases hest
  case retrans_origin_sync =>
    exact fun hf hflt => by
        obtain ⟨hp, hs, hc⟩ := old.retrans_origin_sync hf hflt
        rw [hag, hlog, hpos2, hord2 _ hp, hcnt2 _ hp]
        exact ⟨hp, hs, hc⟩
  case rto_sync =>
    exact fun hf hsyn rp hrp => by
        have hrtoq := (TcpLayerTopHandshakeSynRecvRstObsEnd.cong_observers_snoc_quiet inc.agreed
            (entries inc.log ++ [.received x m]) tx more hq).2.2.2.2.1
        rw [hag, hlog, hrtoq,
          TcpLayerTopRowRecovery.rtoRecoveryPoint_snoc_received, hno_ack] at hrp
        cases hr0 : rtoRecoveryPoint inc.agreed (entries inc.log) with
        | none => rw [hr0] at hrp; cases hrp
        | some r0 =>
          rw [hr0] at hrp
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrp
          exact old.rto_sync hf hsyn rp (hr0.trans hrp)
  case handoff_sync =>
    exact fun hf hidle => by
        obtain ⟨hd, hn⟩ := old.handoff_sync hf hidle
        refine ⟨fun held => ?_, fun hnone => by rw [hag, hlog, hdef2]; exact hn hnone⟩
        obtain ⟨o, ho, hseq, htime, hpos, hcnt⟩ := hd held
        rw [hag, hlog, hdef2, hpos2, hcnt2 _ hpos]
        exact ⟨o, ho, hseq, htime, hpos, hcnt⟩
  case syn_resent_timeout =>
    exact TcpLayerTopRowRecovery.synResentTimeout_of_same old id rfl
        (by
          rw [hproto, TcpLayerTopHandshakeSynRecvRstObs.ourSyns_snoc_quiet _ tx hq,
            TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx])
  case karn_unsampled =>
    exact karnUnsampled_snoc_quiet hkMid hq hag hlogFromMid
      (flag := (TcpLayerCookie.any_isRebuilt_snoc_entry _ _).trans flag)
  case rto_est_sync =>
    exact TcpLayerTopRowRecovery.rtoEst_of_same old.rto_est_sync id rfl
        (by
          have hrtoq := (TcpLayerTopHandshakeSynRecvRstObsEnd.retrans_rto_snoc_quiet inc.agreed
              (entries inc.log ++ [.received x m]) tx more hq tcpEndpointConfig.rto).2.2.2.2.1
          have hnotEst1 : established inc.agreed (proj (entries inc.log ++ [.received x m])) = false := by
            rw [TcpLayerTopRowRecovery.proj_snoc_received,
              TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne]
            unfold established
            rw [show proj (entries inc.log) = inc.proto from rfl, hpeer]
            rfl
          rw [hag, hlog, hrtoq]
          unfold rtoAfter
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          unfold rtoStep; dsimp only
          rw [hnotEst1]
          simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte])
  case last_send_sync =>
    exact TcpLayerTopRowRecovery.lastSendLe_of_same old.last_send_sync id rfl
        (by
          rw [hlog, lastTextSendAt_snoc_quiet _ tx more hq]
          unfold TcpLayerTopRowRecovery.lastTextSendAt
          rw [hproto1, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx])
  case deferred_origin =>
    exact fun f =>
        have od := old.deferred_origin f
        od.of_origin rfl rfl rfl rfl rfl rfl
          (by
            rw [hag, hlog]
            intro pre hpre o ho
            rcases TcpLayerTopRowRecovery.prefix_snoc_cases hpre with hp | rfl
            · exact TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_snoc_received inc.agreed _ x m
                od.syn_prefix_sync pre hp o ho
            · rw [hdef2] at ho
              rw [show proj ((entries inc.log ++ [.received x m]) ++ [.sent tx more]) =
                  (proj (entries inc.log) ++ [.received x]) ++ [.sent tx] by
                rw [TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent, hproto1], hsnd2]
              exact od.syn_prefix_sync _ (List.prefix_refl _) o ho)
          (by rw [hag, hlog, hdef2])
  case timer_start =>
    exact (old.timer_start.log_append hag (by rw [hlog, List.append_assoc]; rfl) (by simp [Entry.isReaction])
      (.arrival (TcpLayerTopDataArriveRfcCore.acksNew_false_of_ne_process _ _ _ hne) (by simp))).of_same id rfl rfl rfl rfl rfl rfl
  case hold_start =>
    exact (old.hold_start.arrival hag (by rw [hlog, List.append_assoc]; rfl) (fun echo => hne echo.1)
      (by simp) (by simp [Entry.ecnHoldExpiry?])).of_same id rfl rfl rfl rfl ⟨rfl, rfl⟩ rfl
  case una_since_far =>
    exact old.una_since_far
  case flight_cover =>
    exact TcpLayerTopRowRecovery.flightCover_of_same old.flight_cover id rfl rfl hag
        ⟨_, by rw [hlog, List.append_assoc]⟩
  case resent_sync =>
    exact old.resent_sync.received_same id rfl rfl rfl rfl Iff.rfl hag hlog
        (fun _ => TcpLayerTopRowRecovery.timerResentPosition_snoc_sent_rst _ _ _ _ _ hq)
        (TcpLayerTopRowRecovery.sndState_snoc_sent_rst _ _ _ _ hq) (fun _ => by rw [hsnd1]) hno_ack
  case dup_idle =>
    exact TcpLayerTopRowRecovery.DupIdle.of_same old.dup_idle id rfl rfl (Or.inl (by
        rw [hag, hlog, TcpLayerTopRowRecovery.dupAcks_snoc_nonrx _ _ _ (fun _ _ h => by cases h)
          (fun _ h => by cases h), TcpProtoSpec.dupAcks_snoc_received, hno_ack, hno_dup]
        simp))
  case fast_gate =>
    exact old.fast_gate.of_same id Iff.rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun _ _ he => by rw [hnotEst] at he; cases he)
  case spec_round =>
    intro _ he _ _
    rw [hnotEst] at he
    cases he
  case recover_cover =>
    exact TcpLayerTopRowRecovery.RecoverCover.of_same old.recover_cover id rfl rfl rfl hag _
        (by rw [hlog, List.append_assoc]) (by simp)
  case go_back =>
    exact TcpLayerTopRowRecovery.GoBackCover.of_same old.go_back id rfl hag _
        (by rw [hlog, List.append_assoc]) (by simp)
  case go_back_pending =>
    exact TcpLayerTopRowRecovery.GoBackPending.of_step_rst old.go_back_pending
        (fun hf _ => ⟨hf, Nat.le_refl _, Nat.le_refl _, rfl, Nat.le_refl _⟩) hag _
        (by rw [hlog, List.append_assoc])
        (fun e he s n hs => by
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff,
            or_false] at he
          rcases he with rfl | rfl
          · cases hs
          · cases hs; exact hq.rst)
        (fun hs => by
          rw [hproto, TcpLayerTopHandshakeSynRecvRstObs.ourSyns_snoc_quiet _ tx hq,
            TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx]
          exact hs)
        (.of_owed fun owed => by rw [hag, hproto, howed]; exact owed)
  case iw_count =>
    exact TcpLayerTopRowIwCount.IwCount.of_not_est (by
      rw [hag, hproto, TcpLayerTopHandshakeSynRecvRstObs.established_snoc_quiet _ _ tx hq,
        TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne]
      unfold established
      rw [hpeer]
      rfl)
  case lt_credit =>
    exact TcpLayerTopRowIwCount.LtCredit.of_not_est (by
      rw [hag, hproto, TcpLayerTopHandshakeSynRecvRstObs.established_snoc_quiet _ _ tx hq,
        TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne]
      unfold established
      rw [hpeer]
      rfl)

/-- `RowReads` preserved across a `SYN-SENT` reset reply (`[.received x m, .sent tx more]`,
`x.d.action = .replyRst`, `QuietRst tx`). -/
theorem rowReads_synSent_connRst {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore} (eff : U64) (ow : Bool)
    (old : RowReads deviceMtu row inc)
    (hss : row.state = .SynSent)
    (hle : row.now.val ≤ eff.val)
    (hq : QuietRst tx)
    (howed : owedReplies inc.agreed ((inc.proto ++ [.received x]) ++ [.sent tx]) =
      owedReplies inc.agreed inc.proto)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = (entries inc.log ++ [.received x m]) ++ [.sent tx more]) :
    RowReads deviceMtu { row with now := eff, owes := ow } inc' := by
  have hlog' : entries inc'.log = entries inc.log ++ [.received x m, .sent tx more] := by
    rw [hlog, List.append_assoc]; rfl
  have hproto : inc'.proto = (inc.proto ++ [.received x]) ++ [.sent tx] := by
    change proj (entries inc'.log) = (proj (entries inc.log) ++ [.received x]) ++ [.sent tx]
    rw [hlog, TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent,
      TcpLayerTopRowRecovery.proj_snoc_received]
  have htxs : txs inc'.proto = txs inc.proto ++ [tx] := by
    rw [hproto, TcpLayerTopTimersSendRfc.txs_snoc_sent,
      TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx]
  refine TcpLayerTopRowReads.RowReads.frame old []
    (by parts_same)
    []
    (by xparts_same)
    [.challenge]
    (fun o ho => by
      obtain rfl := List.mem_singleton.mp ho
      exact TcpLayerTopRowReads.RObs.challenge_of_append hag _ hlog')
    [.SynSent]
    (TcpLayerTopRowReads.state_mem_single hss) ?_
  reads_rest
  case first_syn_ack =>
    -- a SYN-SENT row does not owe the first <SYN,ACK>
    intro _
    refine ⟨fun sus => absurd sus (by
      change ¬ TcpLayerTopRowReads.SynUnackedState row.state
      rw [hss]; rintro (e | e | e) <;> cases e), fun ho => ?_⟩
    exact absurd hss ((old.first_syn_ack (by rw [hss]; trivial)).2 ho).1
  case syn_sent =>
    have oldF := old.syn_sent
    intro st
    exact TcpLayerTopRowReads.synSent_of_same (row' := { row with now := eff, owes := ow }) oldF id id rfl rfl rfl rfl rfl rfl rfl
        (fun ho => by rw [hag, hproto, howed]; exact ho) rfl rfl hle rfl rfl rfl
        (fun hb t => by
          rw [hproto, TcpLayerTopHandshakeSynRecvRstObs.bytesSent_snoc_quiet _ tx hq t,
            TcpLayerTopHandshakePreEstRxTrace.bytesSent_snoc_rx]
          exact hb t)
        rfl rfl
        (fun hos => by
          intro ours hfind
          rw [htxs, List.find?_append] at hfind
          cases hf0 : (txs inc.proto).find? (·.seg.isInitialSyn) with
          | none =>
            rw [hf0] at hfind
            have hni : tx.seg.isInitialSyn = false := by simp [Segment.isInitialSyn, hq.syn]
            simp [hni] at hfind
          | some o0 =>
            rw [hf0, Option.some_or] at hfind
            obtain rfl := Option.some.inj hfind
            obtain ⟨hseq, hmax⟩ := hos o0 hf0
            refine ⟨hseq, ?_⟩
            rw [htxs, List.filter_append, List.foldl_append]
            have hns : tx.seg.isSyn = false := by simp [Segment.isSyn, hq.syn]
            simp [hns, hmax])
        rfl rfl id id id (fun _ => id) st
  case probe_sync =>
    have hold := old.probe_sync
    exact TcpLayerTopRowReads.probeSync_of_same hold rfl rfl rfl
        (by rw [hag, hproto]; exact effProbeAny_snoc_connRst inc.agreed inc.proto x tx hq)
  case synack_head =>
    intro four ntw
    have oldH := old.synack_head four ntw
    have member (hmem : Reply.synAck ∈ owedReplies inc'.agreed inc'.proto) :
        Reply.synAck ∈ owedReplies inc.agreed inc.proto := by
      rwa [hag, hproto, howed] at hmem
    refine ⟨fun hmem => ?_, fun prior hmem => ?_⟩
    · have hfin0 := oldH.before_fin (member hmem)
      unfold ourFinSeq at hfin0 ⊢
      rw [Option.map_eq_none_iff] at hfin0 ⊢
      rw [htxs, List.find?_append, hfin0, Option.none_or]
      simp [hq.fin]
    · have before : (ourSyns inc.proto).any (·.isSynAck) = false := by
        rw [hproto] at prior
        exact TcpLayerTopRowSynUnacked.noSynAck_before_append
          (TcpLayerTopRowSynUnacked.noSynAck_before_append prior)
      rw [hag, hproto, howed]
      exact oldH.first_order before (member hmem)
  case seat_reads =>
    have o := old.seat_reads
    exact TcpLayerTopRowReads.seatReads_of_append o rfl rfl rfl rfl rfl rfl id rfl hag _ hlog' (fun _ _ _ => (TcpLayerTopRowReads.noRed_cons True.intro (TcpLayerTopRowReads.noRed_cons (by simp [TcpLayerTopRowReads.NoRedEntry, Segment.isSynAck, hq.syn]) TcpLayerTopRowReads.noRed_nil)))

/-- `RowRecords` preserved across a `SYN-SENT` reset reply (`[.received x m, .sent tx more]`). -/
theorem rowRecords_synSent_connRst {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore} (eff : U64) (ow : Bool)
    (h : RowRecords deviceMtu (runsLaw laws) row inc)
    (hss : row.state = .SynSent)
    (hpeer : peerSyn inc.proto = none)
    (hle : row.now.val ≤ eff.val)
    (hact : x.d.action = .replyRst)
    (hq : QuietRst tx)
    (howed : owedReplies inc.agreed ((inc.proto ++ [.received x]) ++ [.sent tx]) =
      owedReplies inc.agreed inc.proto)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = (entries inc.log ++ [.received x m]) ++ [.sent tx more])
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) :
    RowRecords deviceMtu (runsLaw laws) { row with now := eff, owes := ow } inc' := by
  have hlog' : entries inc'.log = entries inc.log ++ [.received x m, .sent tx more] := by
    rw [hlog, List.append_assoc]; rfl
  exact ⟨rowRecovery_synSent_connRst (flag := flag) eff ow h.1 hss hpeer hact hq howed hag hlog,
    rowReads_synSent_connRst eff ow h.2.1 hss hle hq howed hag hlog,
    h.2.2.1.of_append (RowPathCong.same_state rfl) rfl rfl rfl rfl hlog'
      (fun e he _ _ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> exact ⟨nofun, nofun⟩),
    h.2.2.2.of_same_hist id rfl (fun _ => by
      rw [hag, hlog, sackedBlocksSinceRto_snoc, sackedBlocksSinceRto_snoc]
      simp [sackHistStep, hact]) rfl (Nat.le_refl _) rfl
      (fun four hf hmax => (h.2.2.2.first_owed four hf hmax).elim
        (fun fast => absurd fast.1 (h.2.1.syn_sent hss).not_fast) Or.inr)
      (fun four => by
        rw [hag, hlog,
          TcpLayerTopRowSackDup.sackDupAcks_snoc_nonrx _ _ _ (by intro _ _ h0; cases h0) (by intro _ h0; cases h0),
          TcpLayerTopRowSackDup.sackDupAcks_snoc_received_not_process _ _ _ _ (by intro h0; rw [h0] at hact; cases hact)]
        exact h.2.2.2.sack_dups_le four)
      (Nat.le_refl _)⟩

/-- `RecordsInv` preserved across a `SYN-SENT` reset reply (`[.received x m, .sent tx more]`). -/
theorem recordsInv_synSent_connRst {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg} {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore}
    (eff : U64) (ow : Bool)
    (hold : RecordsInv deviceMtu laws s cs)
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (hss : row.state = .SynSent)
    (hpeer : peerSyn inc.proto = none)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ =
      ok (some { row with now := eff, owes := ow }))
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hcs'_nm : cs' (slotRecordId at_ row) = init ++ [inc'])
    (hcs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hle : row.now.val ≤ eff.val)
    (hact : x.d.action = .replyRst)
    (hq : QuietRst tx)
    (howed : owedReplies inc.agreed ((inc.proto ++ [.received x]) ++ [.sent tx]) =
      owedReplies inc.agreed inc.proto)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = (entries inc.log ++ [.received x m]) ++ [.sent tx more])
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) :
    RecordsInv deviceMtu laws s' cs' := by
  refine recordsInv_step_named hold hrows count other (fun n different _ => hcs'_other n different)
    (fun n different => .inl (hcs'_other n different)) hslot at_row (fun old => ?_)
    (fun _ => .of_four (by show HasFourTuple row.state; rw [hss]; trivial))
  have hid : slotRecordId at_ ({ row with now := eff, owes := ow } : conn.Conn Bf Rn) =
      slotRecordId at_ row := rfl
  rw [hid, hcs'_nm]; rw [hcs_nm] at old
  exact old.of_snoc (row' := { row with now := eff, owes := ow }) (inc' := inc')
    (expiry := fun _ => .of_not_silent (TcpLayerSynExpiry.not_silent_of_appended_receive
      (hlog.trans (List.append_assoc _ _ _))))
    (fun hr => rowRecords_synSent_connRst (flag := flag) eff ow hr hss hpeer hle hact hq howed hag hlog)
    (fun _ _ waiting => conn.State.noConfusion (hss.symm.trans waiting))
    (fun r => r.of_inert_snd (es := [.received x m, .sent tx more]) rfl rfl rfl rfl rfl id hag
      (by rw [hlog, List.append_assoc]; simp)
      (by
        rw [hlog, hag, TcpLayerTopRowRecovery.sndState_snoc_sent_rst _ _ _ _ hq,
          TcpLayerTopDataRfc.proj_append]
        exact TcpLayerTopDataArriveRfcCore.sndState_snoc_nonProcess _ _ _ (by rw [hact]; decide))
      (fun e member z m' same => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · cases same
        · cases same
          exact Or.inr hq.rst)
      (fun e member t n same => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> cases same))

/-! ## Section 2: `RecordsStep` wrappers for `SYN-SENT` steps -/

theorem start_not_reopened_not_resumed_of_synSent
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hst : row.state = .SynSent)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc) :
    inc.start.isResumed = false ∧ inc.start ≠ .reopened := by
  have hps := peerSyn_none_of_synSent hst hmatch0
  have hrec := hR.1 _ hmatch0.in_names
  have hmem : inc ∈ cs (slotRecordId at_ row) := by rw [hcs_nm]; simp
  obtain ⟨_, _, _, htr0⟩ := hrec.2.2.2.2.2.2.2.2 inc hmem
  have hnp : TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc.proto :=
    TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none
      htr0.events_ok hps
  rw [hcs_nm] at hrec
  rcases start_fresh_or_listen_of_noProc hrec hnp with hf | hl
  · simp [hf, Start.isResumed]
  · simp [hl, Start.isResumed]

/-- The send MSS `send_mss_for` computes, when positive, fits the learned path with the
option octets of the SYN it answers (`seq.min64` against `path_mss`, then `seq.sub0`). -/
theorem send_mss_for_le_path_sub {c : conn.Conn Bf Rn} {mss : Option U16} {stamps : Bool}
    {v : U64}
    (h : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c mss stamps = ok v)
    (hpos : v ≠ 0#u64) :
    v.val + (if stamps && TcpLayerUser.connSynTimestampOffer c then 12 else 0) ≤
      c.send_cold.path_mss.val := by
  unfold arrive.Conn.send_mss_for at h
  obtain ⟨⟨n, v6⟩, _, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨peer, _, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨offered, hoff, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨options, hopt, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨own, _, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨i1, _, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨i2, hi2, h⟩ := TcpLayerArrive.bind_ok_inv h
  have hoff_eq : offered = TcpLayerUser.connSynTimestampOffer c := by
    rewrite [conn.Conn.syn_timestamp_offer_eq] at hoff
    dsimp only at hoff
    unfold TcpLayerUser.connSynTimestampOffer
    cases hco : c.incarnation.send_cold.active_ts_offer <;> rw [hco] at hoff <;> exact (ok_inj hoff).symm
  have hopt_val : options.val = if stamps && TcpLayerUser.connSynTimestampOffer c then 12 else 0 := by
    rw [hoff_eq] at hopt
    cases hst : stamps <;> cases hco : TcpLayerUser.connSynTimestampOffer c <;>
      simp [hst, hco, arrive.TIMESTAMPS_LEN_eq] at hopt ⊢ <;> rw [← hopt] <;> rfl
  have hi2_le : i2.val ≤ c.send_cold.path_mss.val := by
    simp only [TcpEffect.min64_eq, TcpEffect.lesser] at hi2
    split at hi2
    · have hlt : i1.val < c.send_cold.path_mss.val := ‹_›
      rw [← ok_inj hi2]; omega
    · rw [← ok_inj hi2]
  simp only [TcpEffect.sub0_eq] at h
  have hv : v = core.num.U64.saturating_sub i2 options := (ok_inj h).symm
  have hv_pos : 0 < v.val := by
    rcases Nat.eq_zero_or_pos v.val with hz | hp
    · exact False.elim (hpos (UScalar.eq_of_val_eq hz))
    · exact hp
  have hv_val : v.val = i2.val - options.val := by
    rw [hv]
    simp only [core.num.U64.saturating_sub, UScalar.saturating_sub]
    have hi2b := i2.hBounds
    simp only [UScalar.val, BitVec.toNat_ofNat, UScalarTy.numBits] at *
    omega
  omega

/-! ## Section 3: Quiet `SYN-SENT` arms over `ArriveOblPlus` and `TakenArriveOblPlus` -/

private theorem lt32_iff_loc (a b : UInt32) :
    TcpProtoSpec.lt32 a b = true ↔
      0 < (b.toNat + 4294967296 - a.toNat) % 4294967296 ∧
      (b.toNat + 4294967296 - a.toNat) % 4294967296 < 2147483648 := by
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold TcpProtoSpec.Before.lt32
  have ha := a.toNat_lt; have hb := b.toNat_lt
  have hsub : (b - a).toNat = (b.toNat + 4294967296 - a.toNat) % 4294967296 := by
    rw [UInt32.toNat_sub]; omega
  rw [hsub]; simp only [Bool.and_eq_true, decide_eq_true_eq]

private theorem le32_iff_loc (a b : UInt32) :
    TcpProtoSpec.le32 a b = true ↔
      (b.toNat + 4294967296 - a.toNat) % 4294967296 < 2147483648 := by
  unfold TcpProtoSpec.le32
  rw [Bool.or_eq_true, lt32_iff_loc]
  have ha := a.toNat_lt; have hb := b.toNat_lt
  have heq : (a == b) = true ↔ a.toNat = b.toNat := by simp only [beq_iff_eq, UInt32.toNat_inj]
  rw [heq]; omega

theorem bad_ack_iff_loc (iss ak : Nat) (hge : 4294967296 ≤ iss) (hak : ak < 4294967296) :
    (lifted iss ak ≤ iss ∨ iss + 1 < lifted iss ak) ↔
      (TcpProtoSpec.le32 (UInt32.ofNat ak) (UInt32.ofNat iss) = true ∨
       TcpProtoSpec.lt32 (UInt32.ofNat (iss + 1)) (UInt32.ofNat ak) = true) := by
  rw [le32_iff_loc, lt32_iff_loc]
  have h1 : (UInt32.ofNat ak).toNat = ak := UInt32.toNat_ofNat_of_lt' (by simpa using hak)
  have h2 : (UInt32.ofNat iss).toNat = iss % 4294967296 := by simp
  have h3 : (UInt32.ofNat (iss + 1)).toNat = (iss + 1) % 4294967296 := by simp
  rw [h1, h2, h3]; unfold lifted TcpLayerAcceptable.dist; split <;> omega

/-! ## Section 4: Open-tick lifts of a `SYN-SENT` arrival over the carried relation -/

theorem finish_after_tick_plus {s final : Tcp M Bf Rn Rw Ow}
    {l events suffix : List (CallsEv Msg)} {h : List LayerEv} (now clock : U64) (b : Bl)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (priorAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events clock.val clock.val)
    (arrived : (tcpTakes mem).arrive s now b = ok (.Done, final))
    (related : TcpTopInvPlus mem laws config key cookieKey deviceMtu final (l ++ events ++ suffix) (h ++ [.below b]))
    (atTime : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val suffix)
    (onTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) (l ++ events) suffix clock.val clock.val) :
    ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now b :=
  arriveOblPlus_of_takenArriveOblPlus
    ⟨final, events ++ suffix, arrived, by simpa only [← List.append_assoc] using related,
      by
        rw [← clockBefore]
        intro ev hev t0 ht0
        rcases List.mem_append.mp hev with h1 | h2
        · exact priorAt ev h1 t0 ht0
        · exact atTime ev h2 t0 ht0,
      by
        rw [← clockBefore]
        intro hrec; simpa only [List.append_assoc] using onTime (priorOnTime hrec)⟩

theorem tcpTopInvPlus_of_offered {s : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {h : List LayerEv} {b : Bl}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s l (h ++ [.offered b]) := by
  refine { H with kept := { H.kept with below := ?_, above := ?_, up := ?_, down := ?_ } }
  · simpa [tookBelow_append, tookBelow] using H.kept.below
  · simpa [tookAbove_append, tookAbove] using H.kept.above
  · simpa only [ups_append, show ups ([.offered b] : List LayerEv) = [] from rfl,
      List.append_nil] using H.kept.up
  · simpa only [downs_append, show downs ([.offered b] : List LayerEv) = [] from rfl,
      List.append_nil] using H.kept.down

end

#print axioms pathRoom_of_rowsInvPlus
#print axioms rowRecovery_synSent_connRst
#print axioms rowReads_synSent_connRst
#print axioms rowRecords_synSent_connRst
#print axioms recordsInv_synSent_connRst
#print axioms send_mss_for_le_path_sub
end TcpLayerTopRowsInvPlusArriveSynSent
