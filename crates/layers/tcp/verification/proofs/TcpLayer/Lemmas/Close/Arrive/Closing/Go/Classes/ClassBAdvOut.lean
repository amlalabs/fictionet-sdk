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
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.ClassAEcn
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.ClassFCong
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.NonadvFinKept
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Fields.GenMonoProc
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Replies.CloseGoAliveSync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Rest.CloseGoReceivedSender
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Syn
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timers
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTimingFields
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTsSync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseWaitGoRetransmitArmed
import TcpLayer.Lemmas.Close.Arrive.Fin.AckRfc
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BurstLists
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.ReceiveState
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.RttInputs.OpenRttInputs
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Slice.SameAckEcnSyncLoss
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Spec
import TcpLayer.Lemmas.Data.General.Go.SameAck.React.ReactFrame
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.ProcAdvRestAwaits
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingGoClasses

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Classes

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
  {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
  {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
  {ack : U64} {tv : U32}

set_option hygiene false in
local notation "CTX" => Ctx mem laws config key cookieKey deviceMtu s s' cs l h now at_ c c2 c' init inc rs net bts arv
  m sg bytes netR decoded sack sack_len ce ack tv

set_option hygiene false in
local notation "OUT" => Out mem laws (config.places (slotRecordId at_ c)) key cookieKey deviceMtu s' l at_ c c' inc net bts arv m sg ack tv

set_option hygiene false in
local notation "X" => xOf (runsLaw laws) c bts arv sg ack tv

set_option hygiene false in
local notation "NM" => slotRecordId at_ c

/-- The retransmission timer of the processed CLOSE-WAIT row with data outstanding
(`TcpLayerTopCloseArriveClosingGoTiming.closeWait_go_retransmit_armed`). -/
theorem close_go_retransmit_armed_cw (H : CTX) (hcw : c.state = .CloseWait) :
    RetxArmed c' s'.clock := by
  intro hlt
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rw [hcw]; trivial
  have o_rhi := ((H.rows.slot_wf at_ c H.slot).connected hft).rto_max
  have hs_le : s.clock.val ≤ s'.clock.val := by
    rw [H.clk, H.rel.clock_inv.clock_eq]
    exact TcpLayerTopDataKept.latest_le_clock l now
  exact TcpLayerTopCloseArriveClosingGoTiming.closeWait_go_retransmit_armed (bufLaw laws)
    (runsLaw laws) H.env H.match0 hcw (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go
    H.run
    (H.due.unacked_retransmit_armed at_ c inc
      ⟨H.slot, (by rw [hcw]; intro h0; cases h0), (by rw [H.cs_nm]; simp), H.match0⟩)
    (H.rel.clock_inv.row_ecn_hold_clock at_ c H.slot) o_rhi hs_le
    (by rw [H.now_eq, H.clk]) hlt

/-- **The retransmission timer of the processed CLOSING or LAST-ACK row with data
outstanding** (`unacked_retransmit_armed`, RFC 6298 section 5.1): the old row's clause
(`DueInv.unacked_retransmit_armed`) through
`TcpLayerTopCloseArriveClosingGoTiming.closing_go_retransmit_armed`, our FIN at
SND.MAX - 1 (`close_fin_flight`). -/
theorem close_go_retransmit_armed_closing (H : CTX)
    (hcl : c.state = .Closing ∨ c.state = .LastAck) : RetxArmed c' s'.clock := by
  intro hlt
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases hcl with h0 | h0 <;> rw [h0] <;> trivial
  have o_rhi := ((H.rows.slot_wf at_ c H.slot).connected hft).rto_max
  have hs_le : s.clock.val ≤ s'.clock.val := by
    rw [H.clk, H.rel.clock_inv.clock_eq]
    exact TcpLayerTopDataKept.latest_le_clock l now
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val :=
    TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm H.match0
      (hcl.elim Or.inl (fun h0 => Or.inr (Or.inl h0)))
  exact TcpLayerTopCloseArriveClosingGoTiming.closing_go_retransmit_armed (bufLaw laws)
    (runsLaw laws) H.env hcl (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
    hfin_flight
    (H.due.unacked_retransmit_armed at_ c inc
      ⟨H.slot, (by rcases hcl with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1),
        (by rw [H.cs_nm]; simp), H.match0⟩)
    (H.rel.clock_inv.row_ecn_hold_clock at_ c H.slot) o_rhi hs_le
    (by rw [H.now_eq, H.clk]) hlt

/-- The retransmission timer of the processed row with data outstanding: on CLOSE-WAIT
`close_go_retransmit_armed_cw`, on CLOSING / LAST-ACK `close_go_retransmit_armed_closing`. -/
theorem close_go_retransmit_armed (H : CTX) : RetxArmed c' s'.clock := by
  rcases H.st with hcw | hcl
  · exact close_go_retransmit_armed_cw H hcw
  · exact close_go_retransmit_armed_closing H hcl

/-- **The assembly of `Out` for a class whose reactions after the receive's own are `rr`**
(ISS < SND.UNA; `rr = []` for classes A, E and F, the loss reaction at a third duplicate ACK,
`hthird`, which classes A, E and F discharge by `close_go_third_fast`): `ProcRowOk` of the
processed row by `TcpLayerTopCloseArriveClosingGoSyn.close_go_procRowOk_reads`, its RTT,
retransmission and timestamp fields by `TcpLayerTopCloseArriveClosingGoTiming.close_go_timing_fields`
(no third duplicate: it would put `c2` in fast recovery, `close_go_third_fast`), `no_pending_obl`
by `TcpLayerTopCloseArriveClosingGoReplies.close_go_no_pending_obl`, the ECN hold by
`close_go_ecn_hold_clock`, from the class's `AdvReactionOk`, `cong_sync` and `ecn_sync`. -/
theorem out_of_parts (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hretx : RetxArmed c' s'.clock)
    (optCong : Option CongestionVars) (emit : Bool) (rr : List (Entry Msg))
    (hrs : ∀ e ∈ rr, Reaction e ∧ e.time = c.now.val)
    (hrs_rtt : ∀ e ∈ rr, e.isRtt = false)
    (hloss : ∀ t y, Entry.lossDetected t y ∈ rr → y = UInt32.ofNat c'.send.una.val)
    (hsingle : c'.cc.cubic.epoch_active = true →
      ((burstEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none optCong emit ++ rr).filter
      Entry.isCongestion).length ≤ 1)
    (hstep : ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received X m ::
        burstEs c.now.val (rttOf (runsLaw laws) c sg.stamps ack tv) none optCong emit) rr)
    (hthird : ∀ ack0 : U64, seq.lift_seq c.send.una sg.ack = ok ack0 →
      ¬ c.send.una.val < ack0.val →
      (ack0 = c.send.una ∧ sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window) →
      ∃ (optUrg : Option Nat) (reduced : Bool),
        es2Of (X).t optCong emit rr = TcpLayerTopDataProcBurst.optEntry optUrg
          (fun n => Entry.report c.now.val (.urgent n)) ++
          TcpLayerTopDataGeneralGoReact.lossSuffix c c2 c.now.val reduced)
    (hreact : AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed
      (entries inc.log) X m (rttOf (runsLaw laws) c sg.stamps ack tv) none optCong emit (inc.own.any Ev.isRebuilt))
    (hcong : Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr))
    (hecn : Fld.rto_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr) →
      Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr))
    (hscRx : TcpLayerTopStreamClosed.RxClosed inc.agreed (entries inc.log)
      (Entry.received X m :: (burstEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none optCong emit ++ rr)) 0 (Entry.received X m))
    (hscEs : ∀ j e, (burstEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none optCong emit ++ rr)[j]? = some e →
      TcpLayerTopStreamClosed.QuietEntry e ∨
        TcpLayerTopStreamClosed.CongClosed inc.agreed (entries inc.log)
          (Entry.received X m :: (burstEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none optCong emit ++ rr)) (j + 1) e) :
    OUT (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr := by
  have hRows := H.rows
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [H.cs_nm]; simp
  have hmem : inc ∈ cs (slotRecordId at_ c) := List.mem_of_getLast? hlast
  have hrec := H.recs.records.1
  have hreads := H.recs.records.2.1
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hst6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> simp [h0]
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnss : c.state ≠ .SynSent := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hrfin := ctx_recv_fin H
  have hverd := ctx_verd H
  -- the old row's facts
  have hle_rcv := ((hRows.slot_wf at_ c H.slot).connected hft).next_le_edge
  have o_rhi := ((hRows.slot_wf at_ c H.slot).connected hft).rto_max
  have o_rlo := ((hRows.slot_wf at_ c H.slot).connected hft).rto_min
  have hiss_max := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows H.reads H.slot hst6
    hlast H.match0
  obtain ⟨_, -, -, htr⟩ := (H.reads.1 (slotRecordId at_ c) H.match0.in_names).2.2.2.2.2.2.2.2 inc
    hmem
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot H.reads hst6 hlast H.match0 hiu
    H.env.una_le_max
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val := by
    rcases H.st with h0 | h0 | h0
    · exact fun at' hs => absurd hs (ctx_cw_fin H h0 at')
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads hRows H.slot H.cs_nm H.match0
        (Or.inl h0)
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads hRows H.slot H.cs_nm H.match0
        (Or.inr (Or.inl h0))
  -- no out-of-order position is queued after the peer's FIN
  obtain ⟨rs1, hrs1, -, hrfd, -⟩ := H.match0.rcv_sync hft hnss
  rw [H.env.rcv] at hrs1
  obtain rfl := Option.some.inj hrs1
  have hq0 : rs.queued = [] :=
    TcpLayerTopCloseArriveTwSpec.receiveState_queued_empty_of_finDone
      htr.events_ok H.env.rcv (hrfd.trans hrfin)
  -- the clocks and the ECN hold
  have hs_le : s.clock.val ≤ s'.clock.val := by
    rw [H.clk, H.rel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
  have hnow' : c.now.val ≤ s'.clock.val := by rw [H.now_eq, H.clk]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, t_rlo, t_rhi, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTimers.close_go_timer_clauses hRows H.nb H.slot H.cs_nm H.match0
      H.env hst3 hrfin hseg H.rst H.syn H.ackf hverd H.go H.run
      (H.rel.clock_inv.row_ecn_hold_clock at_ c H.slot)
  have hecn_hold_clock : EcnHoldClock c' s'.clock :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_ecn_hold_clock (bufLaw laws) (runsLaw laws) H.env
      hst3 hrfin hseg H.rst H.syn H.ackf hverd H.go H.run
      (H.rel.clock_inv.row_ecn_hold_clock at_ c H.slot) o_rhi t_rhi o_rlo t_rlo hs_le hnow'
  -- the reaction's entries and the call log after `l`
  have hes0 : ∀ e ∈ burstEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none optCong emit ++ rr, ReactEntry e :=
    TcpLayerTopCloseArrivePeerFinResidual.burstEs_react hrs
  have hes2 : ∀ e ∈ es2Of (X).t optCong emit rr, ReactEntry e := by
    rw [es2Of_eq]; exact TcpLayerTopCloseArrivePeerFinResidual.burstEs_react hrs
  have hes1 : ∀ e ∈ TcpLayerTopDataProcBurst.optEntry (rttOf (runsLaw laws) c sg.stamps ack tv) (Entry.rtt (X).t) ++
      es2Of (X).t optCong emit rr, ReactEntry e := by
    rw [← burstEs_split]; exact hes0
  have hrest_log : toHostLog (advRest NM (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none optCong emit rr) =
      (burstEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none optCong emit ++ rr).map
        fun e => HostEv.conn NM (TcpLayerTopDataGeneralGoReads.reactTag e) :=
    TcpLayerTopDataGeneralGoAdvReact.toHostLog_advRest NM (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none
      optCong emit rr
  have hr_names : ∀ n ∈ names (toHostLog (procEv NM inc.pair X m ::
      advRest NM (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none optCong emit rr)), n = NM := by
    intro n hn
    simp only [toHostLog, procEv, names, List.mem_cons] at hn
    rcases hn with hn | hn
    · exact hn
    · rw [hrest_log] at hn
      exact TcpLayerTopDataGeneralGoAdvRow.names_react _ _ _ hn
  -- the host reads the record's new log with no endpoint obligation pending
  have hrq : ReceiveQueueOk inc.agreed inc.proto X := by
    unfold ReceiveQueueOk
    split
    · rfl
    · intro y hy; cases hy
  have hsamp := TcpLayerTopDataGeneralGoRttInputs.open_ts_sample (config := config)
    (key := key) hRows H.slot H.match0 H.env hseg H.rst H.syn H.ackf H.net_eq H.dst H.src H.go
    H.lift H.tsval
  have hrecvx : RecvOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto X :=
    TcpLayerTopDataGeneralGoTextRecv.recvOk_go (config.receive_bytes (slotRecordId at_ c)) key net H.env c.now.val bts arv
      H.recv rfl H.disc H.v2 H.rst H.syn H.ackf (arv.ce && rxInWin c arv.segment)
      (fun h0 => by simp only [Bool.and_eq_true] at h0; exact h0.1)
      (fun h0 hacc _ => by simp [h0, rxInWin_of_accept hacc])
      (fun h0 => (H.match0.ecn_sync hft).2.2.1 h0 H.env.peer_syn) [] (sampOf (runsLaw laws) c sg.stamps ack tv)
      (H.act _ _ _) hrq (hsamp bts (arv.ce && rxInWin c arv.segment && ecnOn c) [])
  have hnpo := TcpLayerTopCloseArriveClosingGoReplies.close_go_no_pending_obl (m := m) H.rel H.reads
    hRows H.slot hst3 hrfin H.cs_nm H.match0 H.env H.now_eq H.net_eq H.loc H.dst H.src
    (fun h => by simp [H.ret] at h) H.syn
    H.ingress (arv.ce && rxInWin c arv.segment && ecnOn c) [] (sampOf (runsLaw laws) c sg.stamps ack tv) hrecvx
    hreads.shift_off (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit hreact rr hrs hstep
    (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr) NM c'
  -- the timing fields
  have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := H.rel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
        rw [H.rel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [H.now_eq]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads H.reads htimeH H.match0.in_names inc
      hmem
  have w_rtt_native : ∀ ack0 : U64, seq.lift_seq c.send.una sg.ack = ok ack0 →
      c.send.una.val < ack0.val → ∀ tv0 : U32, conn.Conn.tx_tsval
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c =
          ok tv0 →
      rttOf (runsLaw laws) c sg.stamps ack tv =
        (TcpLayerTopCloseArriveAckSpec.ackRttSample mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg.stamps
          c.incarnation.send.una ack0 tv0).map
          fun sample => sample.acknowledged_at.val - sample.sent_at.val := by
    intro ack0 hl0 hadv0
    rw [H.lift] at hl0
    obtain rfl := TcpLayerArrive.ok_inj hl0
    exact TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of hadv0 H.tsval
  have w_rtt_stay : ∀ ack0 : U64, seq.lift_seq c.send.una sg.ack = ok ack0 →
      ¬ c.send.una.val < ack0.val → rttOf (runsLaw laws) c sg.stamps ack tv = none := by
    intro ack0 hl0 hadv0
    rw [H.lift] at hl0
    obtain rfl := TcpLayerArrive.ok_inj hl0
    unfold TcpLayerTopDataGeneralGoRttInputs.rttOf
    simp [hadv0]
  have hcfg := (TcpLayerTopTimersTickCloseRow.tick_premises
    (TcpLayerTopTimersTickSlot.slotInv_of_invs H.rel.clock_inv H.rel.host_queue hRows H.nb H.due
      H.slot) hft).2.2.2.2.1
  have hsnd := TcpLayerTopCloseArriveClosingGoFields.close_go_snd_sync (bufLaw laws) (runsLaw laws)
    (l' := logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr) (nm' := NM) (m := m)
    (x := X) H.env H.match0 hst3 hrfin (Or.inl hiu) hshift hseg H.rst H.syn H.ackf hverd rfl rfl
    H.go H.run hes1
  have hthird : ∀ ack0 : U64, seq.lift_seq c.send.una sg.ack = ok ack0 →
      ¬ c.send.una.val < ack0.val →
      (ack0 = c.send.una ∧ sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window) →
      ∃ (optUrg : Option Nat) (reduced : Bool),
        es2Of (X).t optCong emit rr = TcpLayerTopDataProcBurst.optEntry optUrg
          (fun n => Entry.report c.now.val (.urgent n)) ++
          TcpLayerTopDataGeneralGoReact.lossSuffix c c2 c.now.val reduced :=
    hthird
  obtain ⟨t_ts, t_rto, t_ls, t_rt, t_rs, t_karn, t_est⟩ :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_timing_fields (bufLaw laws) (runsLaw laws)
      (l' := logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr) (nm' := NM) (m := m)
      (x := X) (t := (X).t) (es2 := es2Of (X).t optCong emit rr) H.env H.match0 hst3 hrfin hle_rcv
      hseg H.rst H.syn H.ackf hverd rfl H.go H.run hiss_max htr.1 hes2
      (es2Of_nortt (X).t optCong emit hrs_rtt)
      hfin_flight htime w_rtt_native w_rtt_stay (close_go_karn_covered H hiu) hcfg
      (hrec.rto_est_sync hft) hsnd (fun a0 h1 h2 _ h3 => hthird a0 h1 h2 h3)
  rw [← burstEs_split] at t_ts t_rto t_ls t_rt t_rs t_karn t_est
  unfold Out
  refine ⟨hrs, hstep, hreact, ?_, (fun _ => t_est), hloss⟩
  exact TcpLayerTopCloseArriveClosingGoSyn.close_go_procRowOk_reads (x := X)
    (hawaits := TcpLayerTopCloseArriveClosingGoClasses.awaitsAt_proc_advRest _ _ _ _ _ _ _ _ _ _ _
      (fun e he => (hrs e he).1)) H.reads hRows H.nb
    H.due H.slot
    H.cs_nm H.match0 H.env hst3 hrfin hseg H.rst H.syn H.ackf hverd rfl rfl rfl rfl rfl hq0.symm H.go
    H.run hes0 (H.rel.clock_inv.row_ecn_hold_clock at_ c H.slot) hs_le hr_names
    (fun hcw hlt => TcpLayerTopCloseArriveClosingGoTiming.closeWait_go_rto_armed (bufLaw laws)
      (runsLaw laws) H.env H.match0 hcw hrfin hseg H.rst H.syn H.ackf hverd H.go H.run
      (TcpLayerTopCloseArriveClosingGoRest.close_go_old_rto H.reads hRows H.due H.slot H.cs_nm
        H.match0 H.env hst3)
      (H.rel.clock_inv.row_ecn_hold_clock at_ c H.slot) o_rhi hs_le hnow' hlt)
    hretx hreads hnpo ⟨t_ts, hcong, hecn t_rto, t_rs, t_rto, t_rt, t_ls, t_karn⟩ hecn_hold_clock
    (Or.inl hiu) hsingle
    (TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight H.reads H.cs_nm H.match0 hft (by
      unfold established
      rw [H.env.peer_syn, (H.match0.snd_sync hft (hiu.trans_le H.env.una_le_max)).2.2.2.1,
        decide_eq_true hiu]
      rfl)) hscRx hscEs

theorem classA_out (H : CTX) (hA : ClassA c c2 sg ack) (hretx : RetxArmed c' s'.clock) :
    ∃ optCong emit rr, OUT (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr :=
  ⟨_, _, _, out_of_parts H hA.1 hretx _ _ [] (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ _ h => nomatch h)
    (fun _ => TcpLayerTopCloseArrivePeerFinResidual.burst_single (Or.inr rfl))
    (TcpLayerTopDataGeneralGoReact.reactionStep_nil (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed
      inc.start.isReopened _) (no_third H hA.1 hA.2.2.1 _ _) (classA_reaction H hA) (classA_cong H hA)
    (classA_ecn H hA) (sc_rx_noCut H hA.1 hA.2.2.2.1 _)
    (adv_es_closed H _ false (Or.inr (Or.inl
      (adv_noCut_le H hA.1 hA.2.2.2.2 hA.2.1 hA.2.2.1 hA.2.2.2.1))))⟩

/-- `ecn_sync` of the processed row after an ACK of nothing new (SEG.ACK ≤ SND.UNA), no
ECN-Echo cut and the ACK check's row outside fast recovery: no reaction after the receive.
The row facts are `TcpLayerTopCloseArriveClosingGoTiming.close_go_same_ack_ecn_row` (no cut,
and no first duplicate: it would put the ACK check's row in fast recovery,
`close_go_third_fast`), the log side
`TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_open` with no reaction. -/
theorem nonadv_ecn (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hle : ack.val ≤ c.send.una.val) (hnf2 : c2.congestion.recovery ≠ .Fast)
    (hnc : ¬ eceCut c sg) :
    Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false []) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false []) := by
  have hnadv : ¬ c.send.una.val < ack.val := Nat.not_lt.mpr hle
  have hr : rttOf (runsLaw laws) c sg.stamps ack tv = none := by
    unfold TcpLayerTopDataGeneralGoRttInputs.rttOf; simp [hnadv]
  rw [hr]
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hntw : c.state ≠ .TimeWait := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' := by
    exact ctx_cw_fin H
  have hrfin := ctx_recv_fin H
  have hreads := H.recs.records.2.1
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val := by
    rcases H.st with h0 | h0 | h0
    · exact fun at' hs => absurd hs (ctx_cw_fin H h0 at')
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inl h0)
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inr (Or.inl h0))
  have hestL := TcpLayerTopCloseArriveClosingGoTiming.established_of_synAcked H.env H.match0 hft hiu
  -- the row: the ECN state (`close_go_same_ack_ecn_row`)
  obtain ⟨rst, ragr, runa, rmax, rece, -, rkeep, -, -, rhold, -, -, -, -, holdLater, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_same_ack_ecn_row (bufLaw laws) (runsLaw laws)
      H.env hst3 hrfin hcwfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run H.lift hle hfin_flight
  have hfinS : c'.send.fin = c.send.fin := nonadv_fin_kept H hle
  -- the reduction marker's row facts (clause 11): ISS kept, the state kept (not SYN-SENT)
  have hissK : c'.send.iss = c.send.iss :=
    (TcpLayerTopCloseArriveClosingGoFields.close_go_send_any (bufLaw laws) (runsLaw laws) H.env
      hst3 hrfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run).2.2.2.1
  have hsynS : c'.state ≠ .SynSent := by
    rw [rst]; rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  -- the spec: SND.UNA kept
  have hss0 := H.match0.snd_sync hft (Nat.lt_of_lt_of_le hiu H.env.una_le_max)
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
  have hnew_f : acksNew inc.agreed inc.proto X = false := by
    rw [TcpLayerTopCloseArrivePeerFinInputs.peerFin_go_acks_new (mem := mem) (laws := laws) H.env
      hiss_some hseg H.ackf H.go H.lift]
    exact decide_eq_false hnadv
  have hun : (sndState inc.agreed (inc.proto ++ [.received X])).una =
      (sndState inc.agreed inc.proto).una := by
    have hlt_f : lt32 (sndState inc.agreed inc.proto).una
        (sndState inc.agreed (inc.proto ++ [.received X])).una = false := hnew_f
    have h1 := (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto X rfl H.ackf
      hiss_some).1
    rw [h1] at hlt_f ⊢
    cases hc : (lt32 (sndState inc.agreed inc.proto).una (X).seg.header.ack &&
        le32 (X).seg.header.ack (sndState inc.agreed inc.proto).nxt) with
    | false => rfl
    | true =>
      simp only [hc, ↓reduceIte] at hlt_f
      have hlt_t := (Bool.and_eq_true_iff.mp hc).1
      rw [hlt_t] at hlt_f; cases hlt_f
  -- the ECN-Echo owed: the CE mark the native run takes is the arrival's when ECN is on
  have hb : TcpLayerTopDataGeneralGo.ecnB c.agreed.ecn = ecnOn c := by
    unfold TcpLayerTopDataGeneralGo.ecnB ecnOn; rfl
  have hceq : (rxInWin c arv.segment && ce && ecnOn c) =
      (arv.ce && rxInWin c arv.segment && ecnOn c) := by
    cases hE : c.agreed.ecn with
    | Off => simp [ecnOn, hE]
    | On =>
      have hce : ce = arv.ce :=
        Bool.eq_iff_iff.mpr ⟨fun h0 => H.ce_arv h0, fun h0 => H.ce_back h0 hE⟩
      rw [hce]
      cases arv.ce <;> cases rxInWin c arv.segment <;> rfl
  have hfl : arv.segment.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
  -- no first duplicate: it would put the ACK check's row in fast recovery
  have hnofirst : ¬ (ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
      TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg) := by
    rintro ⟨ha, hfin0, text, flight, guard, -⟩
    exact hnf2 (close_go_third_fast H hiu H.lift ⟨ha, text, hfin0, flight, guard⟩)
  obtain ⟨kcwr, kru⟩ := rkeep hnc hnofirst (nonadv_recovery_kept H hiu hle hnf2)
  refine TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_open (rs := []) (x := X) H.match0
    hft hntw (fun h => by rw [hestL] at h; cases h)
    (fun _ => TcpLayerTopCloseArriveClosingGoTiming.established_snoc_rx inc.agreed inc.proto X
      H.syn hestL)
    rfl H.syn hun rfl (fun _ h => nomatch h) ragr runa rmax hfinS
    (Nat.lt_of_lt_of_le hiu H.env.una_le_max) ?_
    (hreads.ecn_off_quiet hft) (Or.inl ⟨rfl, kcwr, kru⟩) rhold
    (.of_later holdLater) ?_ hissK hsynS
    (fun rs0 t h => by simp at h) ?_ (fun _ _ _ h => nomatch h)
    (fun _ _ => ⟨(fun _ _ h => nomatch h), (fun i _ _ _ h => by simp at h)⟩)
  · rw [rece, hb, hceq, ← hfl]
    try rfl
  · intro _ hece hon hng _
    have hece' : arv.segment.header.flags.ece = true := hece
    have hblk : TcpLayerTopDataGeneralGoSameAckFields.eceBlock c sg = true := by
      unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock ecnOn
      rw [hon, TcpLayerTopDataGeneralGoSameAckFields.ece_bit, ← hfl]
      simp [hece']
    exact absurd ⟨hblk, hng⟩ hnc
  · intro _ hece hon hne'
    by_contra hng
    have hece' : arv.segment.header.flags.ece = true := hece
    have hblk : TcpLayerTopDataGeneralGoSameAckFields.eceBlock c sg = true := by
      unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock ecnOn
      rw [hon, TcpLayerTopDataGeneralGoSameAckFields.ece_bit, ← hfl]
      simp [hece']
    exact hnc ⟨hblk, fun g => g.elim hne' hng⟩

/-- `ecn_sync` of the processed row, class E. -/
theorem classE_ecn (H : CTX) (hE : ClassE c c2 sg ack) :
    Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false []) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false []) :=
  nonadv_ecn H hE.1 (Nat.le_of_eq hE.2.2.2.2) hE.2.2.1 hE.2.2.2.1

theorem classE_out (H : CTX) (hE : ClassE c c2 sg ack) (hretx : RetxArmed c' s'.clock) :
    ∃ optCong emit rr, OUT (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr :=
  ⟨_, _, _, out_of_parts H hE.1 hretx _ _ [] (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ _ h => nomatch h)
    (fun _ => TcpLayerTopCloseArrivePeerFinResidual.burst_single (Or.inr rfl))
    (TcpLayerTopDataGeneralGoReact.reactionStep_nil (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed
      inc.start.isReopened _) (no_third H hE.1 hE.2.2.1 _ _) (classE_reaction H hE) (classE_cong H hE)
    (fun _ => classE_ecn H hE) (sc_rx_noCut H hE.1 hE.2.2.2.1 _) (quiet_es_closed _ _)⟩

/-- `ecn_sync` of the processed row, class F. -/
theorem classF_ecn (H : CTX) (hF : ClassF c c2 sg ack) :
    Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false []) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false []) :=
  nonadv_ecn H hF.1 (Nat.le_of_lt hF.2.2.2.2) hF.2.2.1 hF.2.2.2.1

theorem classF_out (H : CTX) (hF : ClassF c c2 sg ack) (hretx : RetxArmed c' s'.clock) :
    ∃ optCong emit rr, OUT (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr :=
  ⟨_, _, _, out_of_parts H hF.1 hretx _ _ [] (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ _ h => nomatch h)
    (fun _ => TcpLayerTopCloseArrivePeerFinResidual.burst_single (Or.inr rfl))
    (TcpLayerTopDataGeneralGoReact.reactionStep_nil (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed
      inc.start.isReopened _) (no_third H hF.1 hF.2.2.1 _ _) (classF_reaction H hF) (classF_cong H hF)
    (fun _ => classF_ecn H hF) (sc_rx_noCut H hF.1 hF.2.2.2.1 _) (quiet_es_closed _ _)⟩

/-- Class B, an advancing ACK that takes no SACK entry and no ECN-Echo cut: `out_of_parts` with no
reaction after the receive's own (an advancing ACK is no third duplicate). -/
theorem classB_adv_out (H : CTX) (hiu : c.send.iss.val < c.send.una.val) (hretx : RetxArmed c' s'.clock)
    (hf : c.congestion.recovery = .Fast) (hadv : c.send.una.val < ack.val)
    (hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) (hncut : ¬ eceCut c sg) :
    ∃ optCong emit rr, OUT (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr :=
  ⟨_, _, _, out_of_parts H hiu hretx _ _ [] (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ _ h => nomatch h)
    (fun _ => TcpLayerTopCloseArrivePeerFinResidual.burst_single (Or.inr rfl))
    (TcpLayerTopDataGeneralGoReact.reactionStep_nil (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed
      inc.start.isReopened _)
    (fun ack0 hl0 hn _ => by
      rw [H.lift] at hl0
      obtain rfl := TcpLayerArrive.ok_inj hl0
      exact absurd hadv hn)
    (classB_adv_reaction H hiu hf hadv hno_ent) (classB_adv_cong H hiu hf hadv hno_ent)
    (adv_ecn H hiu hadv hno_ent hncut) (sc_rx_noCut H hiu hncut _)
    (adv_es_closed H _ false (Or.inr (Or.inr (adv_deflation H hiu hf hadv))))⟩

open TcpLayerTopDataGeneralGoReact (lossSuffix) in
/-- **`ecn_sync` of the processed row after a loss reaction on an ACK of nothing new**
(SEG.ACK = SND.UNA; the third duplicate ACK or a SACK entry): the record's new log ends with
`lossSuffix`, whose `cwndReduced` is recorded exactly when ECN is on. The ACK check's ECN marker is
given (`kon`: with ECN on, CWR owed and `reduced_until` at SND.MAX; `koff`: with it off, both
kept); the other row facts are `close_go_same_ack_ecn_row` (a cut at one segment holds the timer,
which only moves later under a hold); the log side is `same_ack_ecn_sync_open`, the congestion
signal the loss detection (`congestionSignal`). As `same_ack_ecn_sync_loss` on ESTABLISHED. -/
theorem classE3_loss_ecn (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hak0 : ack = c.send.una)
    (kon : c.agreed.ecn = .On → c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max)
    (koff : c.agreed.ecn = .Off →
      c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until) :
    Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false
        (lossSuffix c c2 c.now.val (ecnOn c))) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false
        (lossSuffix c c2 c.now.val (ecnOn c))) := by
  have hak := ack_wire_una H hak0
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hle : ack.val ≤ c.send.una.val := Nat.le_of_eq (congrArg UScalar.val hak0)
  have hnadv : ¬ c.send.una.val < ack.val := Nat.not_lt.mpr hle
  have hr : rttOf (runsLaw laws) c sg.stamps ack tv = none := by
    unfold TcpLayerTopDataGeneralGoRttInputs.rttOf; simp [hnadv]
  rw [hr]
  show Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) _ NM c'
    (procInc inc (Entry.received X m :: lossSuffix c c2 c.now.val (ecnOn c)))
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hntw : c.state ≠ .TimeWait := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' := by
    exact ctx_cw_fin H
  have hrfin := ctx_recv_fin H
  have hreads := H.recs.records.2.1
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val := by
    rcases H.st with h0 | h0 | h0
    · exact fun at' hs => absurd hs (ctx_cw_fin H h0 at')
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inl h0)
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inr (Or.inl h0))
  have hestL := TcpLayerTopCloseArriveClosingGoTiming.established_of_synAcked H.env H.match0 hft hiu
  -- the row: the ECN state (`close_go_same_ack_ecn_row`)
  obtain ⟨rst, ragr, runa, rmax, rece, -, -, -, -, rhold, -, rcut1, -, -, holdLater, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_same_ack_ecn_row (bufLaw laws) (runsLaw laws)
      H.env hst3 hrfin hcwfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run H.lift hle hfin_flight
  have hfinS : c'.send.fin = c.send.fin := nonadv_fin_kept H hle
  -- the reduction marker's row facts (clause 11): ISS kept, the state kept (not SYN-SENT), the
  -- data end past ISS (our FIN, if sent, lies at or above SND.UNA, which passes ISS)
  have hissK : c'.send.iss = c.send.iss :=
    (TcpLayerTopCloseArriveClosingGoFields.close_go_send_any (bufLaw laws) (runsLaw laws) H.env
      hst3 hrfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run).2.2.2.1
  have hsynS : c'.state ≠ .SynSent := by
    rw [rst]; rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hdeI : c.send.iss.val + 1 ≤ (TcpLayerTier1.eceDataEnd c.send).val := by
    cases hf : c.send.fin with
    | Sent at' =>
      rw [TcpLayerTier1.eceDataEnd_val_of_sent hf]
      have := hfin_flight at' hf
      omega
    | None | Queued =>
      rw [TcpLayerTier1.eceDataEnd_of_not_sent (fun x hx => by rw [hf] at hx; cases hx)]
      have := H.env.una_le_max
      omega
  -- with ECN on the loss reaction records `cwndReduced`
  have hprojOn : c.agreed.ecn = .On →
      proj (lossSuffix c c2 c.now.val (ecnOn c) : List (Entry Msg)) ≠ [] := by
    intro hon hp
    have hon2 : ecnOn c = true := by unfold ecnOn; simp [hon]
    rw [hon2, show proj (lossSuffix c c2 c.now.val true : List (Entry Msg)) =
      [.cwndReduced c.now.val] from rfl] at hp
    cases hp
  -- the spec: SND.UNA kept
  have hun : (sndState inc.agreed (inc.proto ++ [.received X])).una =
      (sndState inc.agreed inc.proto).una :=
    TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto X
      (TcpLayerTopDataGeneralGo.not_lt32_of_eq
        (show (X).seg.header.ack = (sndState inc.agreed inc.proto).una from
          hak.trans H.env.snd_una.symm))
  -- the ECN-Echo owed: the CE mark the native run takes is the arrival's when ECN is on
  have hb : TcpLayerTopDataGeneralGo.ecnB c.agreed.ecn = ecnOn c := by
    unfold TcpLayerTopDataGeneralGo.ecnB ecnOn; rfl
  have hceq : (rxInWin c arv.segment && ce && ecnOn c) =
      (arv.ce && rxInWin c arv.segment && ecnOn c) := by
    cases hE : c.agreed.ecn with
    | Off => simp [ecnOn, hE]
    | On =>
      have hce : ce = arv.ce :=
        Bool.eq_iff_iff.mpr ⟨fun h0 => H.ce_arv h0, fun h0 => H.ce_back h0 hE⟩
      rw [hce]
      cases arv.ce <;> cases rxInWin c arv.segment <;> rfl
  have hfl' : arv.segment.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
  refine TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_open
    (rs := lossSuffix c c2 c.now.val (ecnOn c)) (x := X) H.match0
    hft hntw (fun h => by rw [hestL] at h; cases h)
    (fun _ => TcpLayerTopCloseArriveClosingGoTiming.established_snoc_rx inc.agreed inc.proto X
      H.syn hestL)
    rfl H.syn hun rfl
    (TcpLayerTopDataGeneralGoSameAckReact.urgent_quiet_entries c.now.val none
      (lossSuffix c c2 c.now.val (ecnOn c))
      (TcpLayerTopDataGeneralGoSameAckReact.lossSuffix_quiet c c2 c.now.val (ecnOn c)))
    ragr runa rmax hfinS (Nat.lt_of_lt_of_le hiu H.env.una_le_max) ?_
    (hreads.ecn_off_quiet hft) ?_ rhold (.of_later holdLater) ?_ hissK hsynS ?_
    (fun hp _ hon _ => absurd hp (hprojOn hon)) (fun e => absurd e (by omega)) (fun hp hon => absurd hp (hprojOn hon))
  · rw [rece, hb, hceq, ← hfl']
    try rfl
  · cases hon : ecnOn c
    · left
      have hoff' : c.agreed.ecn = .Off := by
        unfold ecnOn at hon; cases h : c.agreed.ecn <;> simp_all
      obtain ⟨k1, k2⟩ := koff hoff'
      exact ⟨rfl, k1, k2⟩
    · right
      have hon' : c.agreed.ecn = .On := by
        unfold ecnOn at hon; cases h : c.agreed.ecn <;> simp_all
      obtain ⟨k1, k2⟩ := kon hon'
      refine ⟨[Entry.lossDetected c.now.val (UInt32.ofNat c.send.una.val),
        Entry.congestion c.now.val
          ⟨c2.congestion.cwnd.val, c2.congestion.ssthresh.val, c2.congestion.mss.val⟩],
        c.now.val, rfl, k1, Nat.le_of_eq (congrArg UScalar.val k2), ?_⟩
      unfold congestionSignal
      rw [show entries inc.log ++ Entry.received X m ::
          [Entry.lossDetected c.now.val (UInt32.ofNat c.send.una.val),
            Entry.congestion c.now.val
              ⟨c2.congestion.cwnd.val, c2.congestion.ssthresh.val, c2.congestion.mss.val⟩] =
          (entries inc.log ++ [Entry.received X m]) ++
            Entry.lossDetected c.now.val (UInt32.ofNat c.send.una.val) ::
              [Entry.congestion c.now.val
                ⟨c2.congestion.cwnd.val, c2.congestion.ssthresh.val, c2.congestion.mss.val⟩] by simp,
        TcpLayerTopDataProcTail.lastTrigger_append_head_react _ _ _ rfl
          (fun e he => by rw [List.mem_singleton] at he; rw [he]; rfl)]
  · intro _ hece hon hng hcw
    have hece' : arv.segment.header.flags.ece = true := hece
    have hblk : TcpLayerTopDataGeneralGoSameAckFields.eceBlock c sg = true := by
      unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock ecnOn
      rw [hon, TcpLayerTopDataGeneralGoSameAckFields.ece_bit, ← hfl']
      simp [hece']
    obtain ⟨held, timer, holdEnd, -⟩ := rcut1 ⟨hblk, hng⟩ hcw
    exact ⟨held, TcpLayerTopDataGeneralGoSameAckFields.rto_after_now_le timer,
      TcpLayerTopDataGeneralGoSameAckFields.rto_after_now_le holdEnd⟩
  · -- a recorded `cwndReduced` is the fast retransmit's with ECN on: `reduced_until` at SND.MAX
    intro rs0 t h
    refine ⟨hdeI, ?_⟩
    cases hon : ecnOn c
    · rw [hon] at h
      have h0 := congrArg List.getLast? h
      simp [lossSuffix, TcpLayerTopDataProcBurst.optEntry, TcpLayerTopDataProcBurst.optCwnd] at h0
    · have hon' : c.agreed.ecn = .On := by
        unfold ecnOn at hon; cases h : c.agreed.ecn <;> simp_all
      rw [(kon hon').2]
      exact TcpLayerTier1.eceDataEnd_le_max c.send

#print axioms classE3_loss_ecn

open TcpLayerTopDataGeneralGoReact (lossSuffix) in
/-- **`ecn_sync` of the processed row after the third duplicate ACK** (CLOSING or LAST-ACK):
`classE3_loss_ecn` with the fast retransmit's marker (`close_go_same_ack_ecn_row`). -/
theorem classE3_third_ecn (H : CTX) (hE3 : ClassE3 c c2 sg ack) (hT : Third c sg ack) :
    Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false
        (lossSuffix c c2 c.now.val (ecnOn c))) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false
        (lossSuffix c c2 c.now.val (ecnOn c))) := by
  obtain ⟨hiu, -, -, -⟩ := hE3
  obtain ⟨hak0, ht, hfinB, hfl, hgd⟩ := hT
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hle : ack.val ≤ c.send.una.val := Nat.le_of_eq (congrArg UScalar.val hak0)
  have hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' := ctx_cw_fin H
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val := by
    rcases H.st with h0 | h0 | h0
    · exact fun at' hs => absurd hs (ctx_cw_fin H h0 at')
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inl h0)
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inr (Or.inl h0))
  obtain ⟨-, -, -, -, -, -, -, ron, roff, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_same_ack_ecn_row (bufLaw laws) (runsLaw laws)
      H.env H.st (ctx_recv_fin H) hcwfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run H.lift hle
      hfin_flight
  have hfirst : ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
      TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg :=
    ⟨hak0, hfinB, ht, hfl, hgd, hiu, hfinB⟩
  exact classE3_loss_ecn H hiu hak0 (ron hfirst) (roff hfirst)

#print axioms classE3_third_ecn

open TcpLayerTopDataGeneralGoReact (lossSuffix) in
/-- **`ecn_sync` of the processed row after a SACK entry on an ACK of nothing new** (no third
duplicate ACK): `classE3_loss_ecn` with the entry's marker (`close_go_same_ack_ecn_row`: with ECN
on, CWR owed and `reduced_until` at SND.MAX, RFC 3168 section 6.1.2; with it off, both kept). -/
theorem classE3_sack_ecn (H : CTX) (hE3 : ClassE3 c c2 sg ack) (hT : ¬ Third c sg ack) :
    Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false
        (lossSuffix c c2 c.now.val (ecnOn c))) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false
        (lossSuffix c c2 c.now.val (ecnOn c))) := by
  have hak0 := classE3_ack_una H hE3
  obtain ⟨hiu, hnf, hf2, -⟩ := hE3
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hle : ack.val ≤ c.send.una.val := Nat.le_of_eq (congrArg UScalar.val hak0)
  have hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' := ctx_cw_fin H
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val := by
    rcases H.st with h0 | h0 | h0
    · exact fun at' hs => absurd hs (ctx_cw_fin H h0 at')
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inl h0)
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inr (Or.inl h0))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rentry⟩ :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_same_ack_ecn_row (bufLaw laws) (runsLaw laws)
      H.env H.st (ctx_recv_fin H) hcwfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run H.lift hle
      hfin_flight
  have hnf' : ¬ (ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
      TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg) :=
    fun ⟨ha, hf, ht, hfl, hg, _⟩ => hT ⟨ha, ht, hf, hfl, hg⟩
  obtain ⟨kon, koff⟩ := rentry (fun h => hnf (h.symm.trans hf2)) hnf'
  exact classE3_loss_ecn H hiu hak0 kon koff

#print axioms classE3_sack_ecn

end Classes
end TcpLayerTopCloseArriveClosingGoClasses
