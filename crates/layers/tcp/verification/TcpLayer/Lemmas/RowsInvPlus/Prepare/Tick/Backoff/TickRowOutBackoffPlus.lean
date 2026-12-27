import TcpLayer.Lemmas.Row.Recovery.Base.TimerTimeout
import TcpLayer.Lemmas.Timers.Tick.TimerMade
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Close.NoWireCloseEntries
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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.CongFloor
import TcpLayer.Lemmas.Data.Cong.EpisodeSpanOfSavedFlight
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Iw.Rto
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
import TcpLayer.Lemmas.Row.Recovery.FastGate.Frames.OfSameOrNo
import TcpLayer.Lemmas.Row.Recovery.R1.Tick
import TcpLayer.Lemmas.Row.Recovery.Rto
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Syn.Rto
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Facts
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond.TimeoutStepOk
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransSyncBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.SlotInvBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.TickRowOutBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickRtoShape
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.PathRetry.Cancel
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery (RowRecovery KarnUnsampled RtoEst LastSendLe)
open TcpLayerTopRowReads (RowReads SynSentFresh CrossingTaken CrossingAwaited
  OurSynIss PeerSynIrs UnsentWnd UnsentCrossing AwaitedSyns ReopenedSettled FinAckOwed
  AwaitedFresh SynRecvMaxLe)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersChosen (deferRow canArmDeferredFirst firstDeferredEvent)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section RowTickOfferAndPreparePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! # TcpLayerTopRowsInvPlusPrepare: the row tick that backs off the retransmission -/

private theorem saved_flight_from_log_local {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm r inc)
    {offer : Nat → List (Option Bool)} {handed : Bool}
    (valid : inc.Ok cfgOf secret 0 tcpEndpointConfig offer handed)
    (four : HasFourTuple r.state) (opened : established inc.agreed inc.proto = true)
    (fast : r.congestion.recovery = .Fast) : r.send_cold.loss_flight.val ≤ 1073741821 := by
  obtain ⟨_, _, _, _, _, fastEq, recovery, episodeSync, _⟩ := hrm.cong_sync four opened
  have active : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
    rcases fastEq.mp fast with recovering | episode
    · exact recovery recovering
    · exact episode
  obtain ⟨ep, recorded⟩ := Option.isSome_iff_exists.mp active
  have saved := (episodeSync ep recorded).2.1
  obtain ⟨before, _, _, occurrence, readFlight⟩ :=
    TcpLayerTopTimersTickRtoRmiLog.lossEpisode_flight_source inc.agreed (entries inc.log) recorded
  obtain ⟨_, log⟩ := TcpProtoSpec.SendStream.prefixes_split occurrence
  obtain ⟨net, _, _, endpoint⟩ := valid
  have wire := endpoint.2.2.2.2.1
  have beforeEvents : ∀ pe ∈ withPrefix (proj before), EventOk net (cfgOf secret) inc.agreed pe := by
    intro pe member
    apply wire.2.2.2.2.2.2.2.2.2.2
    rw [log, TcpProtoSpec.SendStream.proj_append]
    exact TcpProtoSpec.SendStream.withPrefix_append_mem member
  rw [← saved, readFlight]
  unfold flightSize
  dsimp only
  split
  · rename_i selected
    have width := TcpLayerTopDataUserHelpers.sndFlight_le_window_max_of_eventOk beforeEvents selected
    have control : (if (ourFinSeq (proj before)).isSome then (1 : Nat) else 0) ≤ 1 := by
      split <;> decide
    exact width.trans (by omega)
  · omega

private theorem tick_rto_extra_preserved
    {r rowI r2 row : conn.Conn Bf Rn} {now at' pt' wt' : U64} {a' : Bool}
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ r with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI now)
    (hrto_run : output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst rowI now = ok r2)
    (hrow_eq : row = { r2 with
      incarnation.ack_owed := a',
      incarnation.timers := { r2.timers with ack := at', persist := pt', wake := wt' } })
    (hlt : r.send.una.val < r.send.max.val)
    (hdiff : r.send.max.val - r.send.una.val ≤ 1073741826)
    (hmss : r.congestion.mss.val ≤ 65535)
    (hcfg : r.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                             minimum := 1000#u64, maximum := some 60000#u64 })
    (hvalid : (RttProofs.config r.rtt_config).Valid)
    (hbounded : (RttProofs.tcp r.rtt).Bounded)
    (hrto_lo : 1000 ≤ r.rtt.rto.val)
    (hrto_hi : r.rtt.rto.val ≤ 60000)
    (noR2 : ¬ TcpLayerTopTimersTickRtoShape.RtoR2Hit r now) :
    row.incarnation.last_send = r.incarnation.last_send ∧
    row.send_cold.path_mss = r.send_cold.path_mss ∧
    row.send_cold.crossing = r.send_cold.crossing ∧
    row.retrans.probe_seen = r.retrans.probe_seen ∧
    row.retrans.first_handoff = r.retrans.first_handoff ∧
    row.send_cold.largest_flight_segment = r.send_cold.largest_flight_segment ∧
    row.retrans.probe_at = r.retrans.probe_at ∧
    row.send_cold.first_syn_ack = r.send_cold.first_syn_ack := by
  have hI_extra : rowI.send = r.send ∧ rowI.congestion = r.congestion ∧
      rowI.rtt_config = r.rtt_config ∧ rowI.rtt = r.rtt ∧
      rowI.incarnation.last_send = r.incarnation.last_send ∧
      rowI.send_cold = r.send_cold ∧ rowI.retrans = r.retrans := by
    rcases hk with rfl | ⟨r_mid, _, rfl, rearmed⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;>
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have noR2AfterIdle : ¬ TcpLayerTopTimersTickRtoShape.RtoR2Hit rowI now := fun reached =>
    noR2 ((TcpLayerTopTimersTickRtoShape.rtoR2Hit_idleKept hk).mp reached)
  obtain ⟨rtoOut, hrtoSpec, _, hboBranch⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    rowI now
    (by rw [hI_extra.1]; exact Nat.le_of_lt hlt)
    (by rw [hI_extra.1]; exact hdiff)
    (by rw [hI_extra.2.1]; exact hmss)
    (by rw [hI_extra.2.2.1]; exact hcfg)
    (by rw [hI_extra.2.2.1]; exact hvalid)
    (by rw [hI_extra.2.2.2.1]; exact hbounded)
    (by rw [hI_extra.2.2.2.1]; exact hrto_lo)
    (by rw [hI_extra.2.2.2.1]; exact hrto_hi)
  have hr2_rto : r2 = rtoOut := ok_inj (hrto_run.symm.trans hrtoSpec)
  have hmax_ne_una : rowI.send.max ≠ rowI.send.una := by
    rw [hI_extra.1]
    exact fun heq => (Nat.ne_of_lt hlt) (congrArg UScalar.val heq.symm)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrto_shape, _⟩ :=
    ((hboBranch noR2AfterIdle).resolve_left (fun w => hmax_ne_una w.1)).2
  let r1Cond : Prop :=
    (if (!decide (rowI.send.una = rowI.send.iss) && (rowI.send.window == 0#u64)) then
        rowI.retrans.probe_since else rowI.retrans.retry_since).val < seq.FAR.val ∧
      conn.R1_RETRANSMISSIONS.val ≤ (TcpLayerTopTimersTickRto.rtoExpiryCount rowI).val ∧
      ¬ (rowI.send.una ≠ rowI.send.iss ∧ rowI.send.window = 0#u64 ∧
          rowI.incarnation.probe_answered = conn.Answered.Yes)
  have hrto_fields :
      rtoOut.incarnation.last_send = rowI.incarnation.last_send ∧
      rtoOut.send_cold.path_mss = rowI.send_cold.path_mss ∧
      rtoOut.send_cold.crossing = rowI.send_cold.crossing ∧
      rtoOut.retrans.probe_seen = rowI.retrans.probe_seen ∧
      rtoOut.retrans.first_handoff = rowI.retrans.first_handoff ∧
      rtoOut.send_cold.largest_flight_segment = rowI.send_cold.largest_flight_segment ∧
      rtoOut.retrans.probe_at = rowI.retrans.probe_at ∧
      rtoOut.send_cold.first_syn_ack = rowI.send_cold.first_syn_ack := by
    have hho_simp : ∀ r : conn.Conn Bf Rn,
        TcpLayerTopTimersTickRto.halfOpenArmed r = TcpEffect.armed r ∨
        TcpLayerTopTimersTickRto.halfOpenArmed r = r := fun r => by
      unfold TcpLayerTopTimersTickRto.halfOpenArmed; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    rw [hrto_shape]
    by_cases hr1 : r1Cond
    · have ht : r1Cond = True := eq_true hr1
      dsimp only [r1Cond] at ht
      simp only [ht, ↓reduceIte]
      rcases hho_simp _ with hho | hho <;> rw [hho] <;>
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hf : r1Cond = False := eq_false hr1
      dsimp only [r1Cond] at hf
      simp only [hf, ↓reduceIte]
      rcases hho_simp _ with hho | hho <;> rw [hho] <;>
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨by rw [hrow_eq, hr2_rto]; exact hrto_fields.1.trans hI_extra.2.2.2.2.1,
    by rw [hrow_eq, hr2_rto]; exact hrto_fields.2.1.trans (congrArg (·.path_mss) hI_extra.2.2.2.2.2.1),
    by rw [hrow_eq, hr2_rto]; exact hrto_fields.2.2.1.trans (congrArg (·.crossing) hI_extra.2.2.2.2.2.1),
    by rw [hrow_eq, hr2_rto]; exact hrto_fields.2.2.2.1.trans (congrArg (·.probe_seen) hI_extra.2.2.2.2.2.2),
    by rw [hrow_eq, hr2_rto]; exact hrto_fields.2.2.2.2.1.trans (congrArg (·.first_handoff) hI_extra.2.2.2.2.2.2),
    (by rw [hrow_eq, hr2_rto]; exact hrto_fields.2.2.2.2.2.1.trans (congrArg (·.largest_flight_segment) hI_extra.2.2.2.2.2.1)),
    (by rw [hrow_eq, hr2_rto]; exact hrto_fields.2.2.2.2.2.2.1.trans (congrArg (·.probe_at) hI_extra.2.2.2.2.2.2)),
    (by
      rw [hrow_eq, hr2_rto]
      exact hrto_fields.2.2.2.2.2.2.2.trans (congrArg (·.first_syn_ack) hI_extra.2.2.2.2.2.1))⟩

/-- `RowsInvPlus` upgrade of `TickBackoffOut`. -/
def TickBackoffOutPlus (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) (s s' : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (h : List LayerEv)
    (i : Usize) (r row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  let es := TcpLayerTopTimersTickRtoCond.rtoEntries inc r row.congestion s.clock
  let suffix := es.map (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId i r) inc.pair)
  let after := TcpLayerTopFrame.Inc.appendOwn inc (es.map Ev.entry)
  TcpLayerTopTimersTickRtoOk.TimerResentRange row after ∧
  TcpLayerTopTimersTickRtoOk.TimerResendCursor row ∧
  (RttSpec.Precision.ContainsEstimate (RttProofs.tcp r.rtt).estimate
    (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto after.agreed (entries after.log)).estimate) ∧
  SlotSome mem s' i row ∧
  TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ suffix) h ∧
  (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At s.clock.val suffix ∧
  (∀ e ∈ suffix, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
  TcpLayerTopTimersTickRelOut.TickFrame mem s s' i ∧
  Machines.Calls.OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l suffix s.clock.val s.clock.val ∧
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ suffix)) cs' (tcpCookieTags cookieKey) ∧
      RowsInvPlus mem laws config key cookieKey deviceMtu s' cs' (l ++ suffix) ∧
      NotBeforeInv deviceMtu mem laws s' cs' (l ++ suffix) ∧
      DueInv deviceMtu mem laws s' cs' (l ++ suffix) ∧
      ∀ n, n ≠ slotRecordId i r → cs' n = cs n

/-- `RowsInvPlus` upgrade of `TcpLayerTopTimersTickRtoOk.tick_row_out_backoff`:
preserves `RowRecords` and `RowsInvPlus` across an ordinary RTO backoff (`TickRtoBackoff`). -/
theorem tick_row_out_backoff_plus {s s' : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {init : List (Inc Msg)} {i : Usize} {r row : conn.Conn Bf Rn} {inc : Inc Msg}
    {back : Option (conn.Conn Bf Rn) → Rw} {closed : Bool}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (dueBefore : DueInv deviceMtu mem laws s cs l)
    (present : SlotSome mem s i r)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some r, back))
    (last : cs (slotRecordId i r) = init ++ [inc])
    (branch : TcpLayerTopTimersTickRtoShape.TickRtoBackoff r s.clock)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r s.clock = ok row)
    (tick : Tcp.tick_row_for_take mem s i s.clock = ok (closed, s'))
    (range : TcpLayerTopTimersTickRtoOk.TimerResentRange r inc)
    (retry : TcpLayerTopTimersTickRtoOk.BackoffRetry (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc r s.clock) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key cookieKey deviceMtu s l h i r s.clock closed s' ∧
    TickBackoffOutPlus laws config key cookieKey deviceMtu s s' cs l h i r row inc := by
  let nm := slotRecordId i r
  let es := TcpLayerTopTimersTickRtoCond.rtoEntries inc r row.congestion s.clock
  let evs := es.map (TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair)
  let tags := es.map (TcpLayerTopTimersTickReads.tickTag inc.pair)
  let after := TcpLayerTopFrame.Inc.appendOwn inc (es.map Ev.entry)
  let records := TcpLayerTopTimersTickReads.csAppend cs nm init inc (es.map Ev.entry)
  let installed : Tcp M Bf Rn Rw Ow :=
    TcpLayerTickRowForTake.raiseFlags row { s with rows := back (some row) }
  have slot := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue
    rows.1 notBefore dueBefore present
  obtain ⟨backoffValues, backoffRun⟩ :=
    TcpLayerTopTimersTickRtoShape.tick_rto_shape
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      slot rfl branch run
  have four := backoffRun.four_tuple
  have hk := backoffRun.idle.kept
  have hrto_run := backoffRun.retransmit_run
  have hrow_eq := backoffRun.result_row
  have karn := backoffRun.effects.karn_off
  have hdeadline := backoffRun.effects.retry_deadline
  have unaSince := backoffRun.effects.stall_origins
  have ackOr := backoffRun.effects.ack_deadline
  have keptAck := backoffRun.effects.ack_owed_preserved
  have hnext_rto := backoffRun.effects.next_send
  have ecn := backoffRun.effects.ecn
  have congestion := backoffRun.effects.congestion
  have loss := backoffRun.effects.loss_window
  have fields := backoffRun.effects.host
  have owes := backoffRun.effects.owes
  have handled := backoffRun.effects.ack_handled
  have kept := backoffRun.effects.preserved
  have state : row.state = r.state := kept .state (by decide)
  have live := TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four
  have latest : (cs nm).getLast? = some inc := by rw [last]; simp
  have matched := TcpLayerTopTimersTickNow.rmi_last_of_slot (inc := inc) slot live latest
  have wf := slot.slot_wf.connected
  obtain ⟨_, issUna, unaNext, nextMax, _, flight, _, _, _, _, _, _, _, _, _, _, cfgValid,
    rttBounded, rtoLo, rtoHi, _, _, _, _, _, cwWf, _⟩ := wf four
  have resent := TcpLayerTopTimersTickRtoOk.resent_by_timer_of_range matched four issUna
    branch.outstanding (span_of_room flight) range
  have afterRange : TcpLayerTopTimersTickRtoOk.TimerResentRange row after :=
    TcpLayerTopTimersTickRtoOk.timer_resent_range_backoff range
      (kept .sendUna (by decide)) (kept .sendMax (by decide)) loss.1 s.clock.val
      (TcpLayerTopTimersTickRtoCond.rtoCong inc r row.congestion)
      (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto)
      (TcpLayerTopTimersTickRtoCond.rtoR1Hit r s.clock)
      (TcpLayerTopTimersTickRtoCond.rtoR1Report r s.clock)
  have named : nm ∈ names (toHostLog l) := matched.in_names
  have member : inc ∈ cs nm := by rw [last]; simp
  have valid : inc.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l) cs nm inc) (hostHandedOff (toHostLog l) cs nm inc) :=
    (reads.1 nm named).2.2.2.2.2.2.2.2 inc member
  have samples : RttSamplesOk inc.agreed (entries inc.log) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sampleRule, _⟩ := valid
    exact sampleRule
  have oldTimes := rel.clock_inv.host_time_le
  have timed := TcpLayerTopTimersTickShared.ev_time_le_of_recReads (reads.1 nm named)
    (fun ev found ta eq => oldTimes _ (TcpLayerTopRecoverable.mem_subLog found) ta eq)
    inc member
  have episodeSpan : established inc.agreed inc.proto = true → r.congestion.recovery = .Fast →
      r.send.max.val + max r.send_cold.loss_flight.val 1 - (r.congestion.recover.val + 1) < 2147483648 := by
    intro opened fast
    exact TcpLayerTopDataCong.episode_span_of_saved_flight matched four opened (span_of_room flight)
      (saved_flight_from_log_local matched valid four opened fast) fast
  have historyAfter : established inc.agreed inc.proto = true →
      rowAvoidanceHistory row after := by
    intro opened
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, prior⟩ := matched.cong_sync four opened
    exact TcpLayerTopTimersTickRtoRmiLog.rowAvoidanceHistory_backoff r row inc s.clock.val
      (TcpLayerTopTimersTickRtoCond.rtoCong inc r row.congestion)
      (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto)
      (TcpLayerTopTimersTickRtoCond.rtoR1Hit r s.clock)
      (TcpLayerTopTimersTickRtoCond.rtoR1Report r s.clock)
      prior.2.1 (kept .sendUna (by decide)) (kept .sendMax (by decide)) congestion.2.2.2.2.1
  obtain ⟨validAfter, _, matchAfter, containsAfter⟩ :=
    TcpLayerTopTimersTickRtoOk.row_matches_backoff slot matched branch run samples valid timed
      resent retry episodeSpan historyAfter (TcpLayerTopNoWireClose.no_wire_close_of_hostReads reads rel.only_logged matched.in_names member)
  have hostRead : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ evs)) records (tcpCookieTags cookieKey) :=
    TcpLayerTopTimersTickRtoOk.host_reads_backoff reads named last oldTimes matched.not_ended
      rows.1.handOffs_complete validAfter
  have due : (r.timers.wake.val ≤ s.clock.val ∧ r.timers.wake.val < seq.FAR.val) ∨
      (s.clock = seq.FAR ∧ r.incarnation.tw_at_far = true) := Or.inl branch.wake_due
  have actual : TcpLayerTickRowForTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r s.clock row := by
    simp only [TcpLayerTickRowForTake.TickRun, due, ↓reduceIte]
    rw [TcpLayerTopTimersTickHost.output_tick_bumped]
    exact run
  have liveResult : TcpLayerTickRowForTake.stateClosed r.state = false := by
    cases answer : TcpLayerTickRowForTake.stateClosed r.state
    · rfl
    · exact (live ((TcpLayerTopTimersTickRelOut.stateClosed_iff _).mp answer)).elim
  have selectedTick : Tcp.tick_row_for_take mem s i s.clock = ok (false, installed) := by
    rw [TcpLayerTickRowForTake.tick_row_for_take_spec mem s i s.clock r row back read actual,
      show row.incarnation.state = _ from state]
    simp only [Bool.false_eq_true, ↓reduceIte, liveResult, installed]
  obtain ⟨_, _, _, reportFlags, adviceFlags, step⟩ :=
    TcpLayerTopTimersTickRtoOk.slot_step_backoff slot present read last branch run selectedTick
  have update := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row) read
  have goodSlot := TcpLayerTopTimersTickRtoOk.slot_inv_backoff slot branch
    (fun _ far => branch.retransmit_due.2.ne (congrArg UScalar.val (((rows.2.records i r present).last inc latest).1.una_since_far four (.inl branch.outstanding) far)))
    run reportFlags adviceFlags step matchAfter
  have logEq : after.proto = TcpLayerTopTimersTickRtoRmiQuiet.cwOpt
      (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) s.clock.val inc.proto := by
    change proj (entries (TcpLayerTopFrame.Inc.appendOwn inc
      ((TcpLayerTopTimersTickRtoCond.rtoEntries inc r row.congestion s.clock).map Ev.entry)).log) = _
    rw [TcpLayerTopFrame.appendOwn_entries,
      TcpLayerTopTimersTickRtoRmiLog.entries_map_entry,
      TcpLayerTopTimersTickRtoCond.rtoEntries,
      TcpLayerTopTimersTickRtoRmiQuiet.proj_backoff]
    rfl
  obtain ⟨_, _, _, pending, _⟩ := rel.host_queue.pending_reports_match
  obtain ⟨pendingAfter, reportsAfter⟩ := TcpLayerTopTimersTickRtoOk.backoff_reports fields
    (pending i r present)
  have facts : ∀ e ∈ es,
      let x := TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair e
      let tag := TcpLayerTopTimersTickReads.tickTag inc.pair e
      x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧ x.time = some s.clock.val ∧
      tag.ev.isOpen = false ∧ tag.ev.time = some s.clock.val ∧ ∀ owed, owedStep owed x = some owed := by
    intro e found
    change e ∈ TcpLayerTopTimersTickRtoCond.rtoEntries inc r row.congestion s.clock at found
    rcases TcpLayerTopTimersTickRtoRmiLog.mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have quiet : ∀ x ∈ evs,
      x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧ x.time = some s.clock.val ∧
      ∀ owed, owedStep owed x = some owed := by
    intro x found
    obtain ⟨entry, member, rfl⟩ := (List.mem_map (f := TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair)).1 found
    obtain ⟨a, b, c, d, time, _, _, owed⟩ := facts entry member
    exact ⟨a, b, c, d, time, owed⟩
  have tagQuiet : ∀ x ∈ tags, x.ev.isOpen = false ∧ x.ev.time = some s.clock.val := by
    intro x found
    obtain ⟨entry, member, rfl⟩ :=
      (List.mem_map (f := TcpLayerTopTimersTickReads.tickTag inc.pair)).1 found
    obtain ⟨_, _, _, _, _, openCall, time, _⟩ := facts entry member
    exact ⟨openCall, time⟩
  have framed : TcpTopRel mem laws config key cookieKey deviceMtu installed (l ++ evs) h ∧
      ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ evs)) cs' (tcpCookieTags cookieKey) ∧
        RowsInv mem laws config key cookieKey deviceMtu installed cs' (l ++ evs) ∧
        NotBeforeInv deviceMtu mem laws installed cs' (l ++ evs) ∧
        DueInv deviceMtu mem laws installed cs' (l ++ evs) ∧
        (∀ n, n ≠ slotRecordId i r → cs' n = cs n) ∧ cs' = records := by
    refine TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log (xs := tags)
      (timer := TcpLayerTopTimersTickRtoRmiLog.backoff_timer four)
      (quiet := fun e he => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; exact TcpLayerTopTimersTickCloseLog.closeEv_sizeQuiet _ _ _)
      (receiveQuiet := fun e he => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; exact TcpLayerTopTimersTickCloseLog.closeEv_receiveQuiet _ _ _)
      (recordsFit := fun cs' => cs' = records)
      (stillReopen := fun _ => fields.reopen_eq)
      (ordinary := TcpLayerTopTimersTickCloseLog.closeEvs_no_handoff TcpLayerTopTimersTickRtoRmiLog.backoff_no_handoff)
      (way := TcpLayerTopTimersTickCloseLog.closeEvs_oneWay TcpLayerTopTimersTickRtoRmiLog.backoff_oneWay)
      (hdtw := fun _ _ _ _ le => ⟨fun _ => le.trans_lt (backoffRun.effects.later rel.clock_inv.clock_lt_far),
        .of_ne (by
        rw [state]; intro htw
        exact (Nat.ne_of_lt branch.retransmit_due.2)
          (congrArg UScalar.val (matched.tw_retransmit_clear htw)))⟩)
      rel present update
      TcpLayerTopTimersTickHost.raiseFlags_ro TcpLayerTopTimersTickHost.raiseFlags_ao
      fields.generation_eq (kept .ends (by decide)) (kept .bound (by decide)) (Or.inl fields.reset_eq)
      live (Or.inl state) (fun _ bit => ⟨live, fields.deferred_of bit⟩)
      (TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs nm inc.pair es)
      (TcpLayerTopTimersTickCloseLog.closeEvs_only_logged (by
        intro e found
        rcases TcpLayerTopTimersTickRtoRmiLog.mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> rfl))
      (fun x found => (tagQuiet x found).1) (fun x found => (tagQuiet x found).2)
      (TcpLayerTopTimersTickFrameLog.SlotLogObservation.silent rel.kept (fun x found => by obtain ⟨a, b, c, d, _⟩ := quiet x found; exact ⟨a, b, c, d⟩))
      (fun x found => (quiet x found).2.2.2.2.1)
      (fun _ owed x found => (quiet x found).2.2.2.2.2 owed)
      reportsAfter pendingAfter reads rows.1 notBefore dueBefore ?_
    · intro _
      refine ⟨records, after, hostRead, step.cs'_other, ?_, ?_, ?_, ?_, goodSlot,
        (fun impossible _ => (live (state.symm.trans impossible)).elim), (fun _ => matchAfter), rfl⟩
      · exact ⟨_, _, step.cs_nm, step.cs'_nm, step.start_eq, step.pair_eq,
          step.carried_eq, step.agreed_eq⟩
      · exact rows.1.reopen_no_syn_data nm named inc member
      · intro listening
        have ended := TcpLayerTopTimersTickEcnShape.ended_of_nextStart_listen after.toConn listening
        change TcpProtoSpec.ended after.proto = true at ended
        rw [logEq, TcpLayerTopTimersTickRtoRmiQuiet.ended_cw, matched.not_ended] at ended
        cases ended
      · rw [logEq, TcpLayerTopTimersTickRtoRmiQuiet.crossingSyns_cw,
          TcpLayerTopTimersTickRtoRmiQuiet.ourSyns_cw]
        exact rows.1.all_syns_ws nm named inc member
  have installedEq : s' = installed :=
    congrArg Prod.snd (ok_inj (tick.symm.trans selectedTick))
  have atClock : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At s.clock.val evs :=
    TcpLayerTopTimersTickShared.at_of_time_list _ (fun x found => (quiet x found).2.2.2.2.1)
  have own : ∀ e ∈ evs, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e :=
    fun x found => ⟨(quiet x found).1, (quiet x found).2.1⟩
  have rowOut := TcpLayerTopTimersTickRelOut.tick_row_out_of_due present read due actual
    (Or.inl state) ⟨evs, framed.1, atClock, own⟩ tick
  obtain ⟨chosen, postReads, postRows, postNotBefore, postDue, otherRecords, same⟩ := framed.2
  subst chosen
  have timedOut : Machines.Calls.OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l evs s.clock.val s.clock.val :=
    (TcpLayerTopTimersTickRtoRmiLog.onTime_backoff_of_step rel reads rows.1 framed.1
      postReads postRows step update.clock live state logEq atClock own
      (fun _ found _ _ sameEv => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.1 found
        cases x <;> simp [TcpLayerTopTimersTickCloseLog.closeEv] at sameEv)).2.2
  obtain ⟨hrow_ls, hrow_pmss, hrow_cross, hrow_pseen, hrow_fh, hrow_lfs, hrow_pat, hrow_fsa⟩ :=
    tick_rto_extra_preserved hk hrto_run hrow_eq branch.outstanding (span_of_room flight) cwWf.1
      slot.rtt_min_floor.2 cfgValid rttBounded rtoLo rtoHi branch.r2_not_hit
  have hout_eo : earliestOutstanding inc.agreed inc.proto = some (UInt32.ofNat r.send.una.val) := by
    rw [TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched four issUna
      (unaNext.trans nextMax) (span_of_room flight), ite_eq_left branch.outstanding]
  -- Prove `RowRecords (runsLaw laws) row after` and `RecordsInv laws installed records`.
  have hRecInstalled : RecordsInv deviceMtu laws installed records := by
    refine TcpLayerTopRowsInvPlus.recordsInv_after step rows.2 ?_
      ?_ (ends := fun _ => .of_four (by rw [state]; exact four))
      (expiry := fun before => TcpLayerTopTimersTickRtoRmiLog.syn_expiry_backoff before live
        (fun listening => by simp [listening, HasFourTuple] at four)
        (by rw [TcpLayerTopFrame.appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry]; rfl)
        rfl (fun far => by
          have due := branch.retransmit_due.2
          rw [far] at due
          exact (lt_irrefl _ due).elim) branch.retransmit_due.1 (by
          have outstanding : (earliestOutstanding inc.agreed (proj (entries inc.log))).isSome = true := by
            change (earliestOutstanding inc.agreed inc.proto).isSome = true
            rw [hout_eo]; rfl
          simp only [after, TcpLayerTopFrame.appendOwn_agreed, TcpLayerTopFrame.appendOwn_entries,
            TcpLayerTopTimersTickRtoRmiLog.entries_map_entry, es, TcpLayerTopTimersTickRtoCond.rtoEntries,
            TcpLayerTopTimersTickRtoRmiLog.rtoAfter_backoff,
            TcpLayerTopTimersTickRto.rtoAfter_snoc_timerExpired _ _ _ _ outstanding,
            backoffRun.effects.rto_doubled, Nat.cast_min, Nat.cast_mul, Nat.cast_ofNat]
          change min (60000 : Rat) (2 * _) ≤ min (60000 : Rat) (2 * _)
          exact min_le_min (le_refl _) (mul_le_mul_of_nonneg_left (matched.rto_sync four).1 (by decide)))
        hdeadline)
      (retry := fun old => TcpLayerPathRetry.RowRetry.cancelled (es := es) old
        backoffRun.effects.flight (kept .sendUna (by decide)) (kept .sendMax (by decide))
        (kept .sendFin (by decide)) (fun four' => state ▸ four') rfl
        (by rw [TcpLayerTopFrame.appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry])
        (fun _ pos low high => by
          have kept0 := (old four inc (by simp)).history.outstanding pos
            (by rwa [kept .sendUna (by decide)] at low) (by rwa [kept .sendMax (by decide)] at high)
          change TcpProtoSpec.outstanding (sndState after.agreed after.proto) _ = true
          rw [logEq, TcpLayerTopTimersTickRtoRmiQuiet.sndState_cw]
          exact kept0)
        (fun e found z m same => by
          change e ∈ TcpLayerTopTimersTickRtoCond.rtoEntries inc r row.congestion s.clock at found
          rcases TcpLayerTopTimersTickRtoRmiLog.mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
            cases same)
        (fun e found t' n same => by
          change e ∈ TcpLayerTopTimersTickRtoCond.rtoEntries inc r row.congestion s.clock at found
          rcases TcpLayerTopTimersTickRtoRmiLog.mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
            cases same))
    swap
    · intro _ _ waiting
      have same := (TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max
        reads rows.1 present last matched (state ▸ waiting)).1
      exact False.elim (lt_irrefl _ (same ▸ branch.outstanding))
    obtain ⟨hrec0, hrd0, hpath0, _⟩ := (rows.2.records i r present).last inc latest
    have hisIss : r.send.iss = row.send.iss := (kept .sendIss (by decide)).symm
    have hisUna : row.send.una = r.send.una := kept .sendUna (by decide)
    have hisMax : row.send.max = r.send.max := kept .sendMax (by decide)
    have hnxt_eq : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat r.send.max.val :=
      (matched.snd_sync four (Nat.lt_of_le_of_lt issUna branch.outstanding)).2.2.1
    have hpos_max : 0 < r.send.max.val := Nat.lt_of_le_of_lt (Nat.zero_le _) branch.outstanding
    have hrecov_p1 : row.congestion.recover.val + 1 = r.send.max.val := by
      have hr1 := congestion.2.2.1
      omega
    -- Decompose `es = .timerExpired s.clock.val :: tail` where `∀ e ∈ tail, RowRecovery.Quiet e`.
    let tail : List (Entry Msg) :=
      (match TcpLayerTopTimersTickRtoCond.rtoCong inc r row.congestion with
       | some c => [Entry.congestion s.clock.val c] | none => []) ++
      (if !TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto then
         [Entry.wire (.cwndReduced s.clock.val)] else []) ++
      (if TcpLayerTopTimersTickRtoCond.rtoR1Hit r s.clock then
         [Entry.negativeAdvice s.clock.val] else []) ++
      (if TcpLayerTopTimersTickRtoCond.rtoR1Report r s.clock then
         [Entry.report s.clock.val .excessiveRetransmission] else [])
    have hes_eq : es = Entry.timerExpired s.clock.val :: tail := by
      dsimp only [es, TcpLayerTopTimersTickRtoCond.rtoEntries, tail]
      cases TcpLayerTopTimersTickRtoCond.rtoCong inc r row.congestion <;>
        cases (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) <;>
        cases TcpLayerTopTimersTickRtoCond.rtoR1Hit r s.clock <;>
        cases TcpLayerTopTimersTickRtoCond.rtoR1Report r s.clock <;> rfl
    have htail_quiet : ∀ e ∈ tail, TcpLayerTopRowRecovery.Quiet e := by
      intro e he
      simp only [tail, List.mem_append] at he
      rcases he with ((h1 | h2) | h3) | h4
      · cases hrc : TcpLayerTopTimersTickRtoCond.rtoCong inc r row.congestion <;> simp [hrc] at h1
        subst h1; exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
      · split at h2 <;> simp at h2
        subst h2; exact ⟨Or.inr ⟨s.clock.val, rfl⟩, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
      · split at h3 <;> simp at h3
        subst h3; exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
      · split at h4 <;> simp at h4
        subst h4; exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
    have hafter_ag : after.agreed = inc.agreed := rfl
    have hafter_log : entries after.log = entries inc.log ++ es := by
      change entries (TcpLayerTopFrame.Inc.appendOwn inc (es.map Ev.entry)).log = _
      rw [TcpLayerTopFrame.appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry]
    have hafter_ent : entries after.log = entries inc.log ++ Entry.timerExpired s.clock.val :: tail := by
      rw [hafter_log, hes_eq]
    have hafter_ent_assoc : entries after.log =
        (entries inc.log ++ [Entry.timerExpired s.clock.val]) ++ tail := by
      rw [hafter_ent]; simp
    have noCredit := fields.limited_zero (hrec0.fast_gate four).2.2.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- 1. `RowRecovery row after`
      exact hrec0.of_rto
          (iwCount := fun old =>
            TcpLayerTopRowIwRto.iwCount_of_rto old matched
              (by obtain ⟨_, _, _, trace⟩ := valid; exact trace.1)
              slot.send_max_le_buf branch.outstanding (span_of_room flight) congestion
              (fun _ => four) state hisIss.symm hisUna hisMax
              (kept .sendFin (by decide)) (congrArg (·.len) (kept .sendBuffer (by decide)))
              fields.iw_eq (Nat.le_of_eq (congrArg UScalar.val fields.iw_sent_eq).symm)
              hafter_ag hafter_ent htail_quiet)
          (ltCredit := fun _ => TcpLayerTopRowIwCount.LtCredit.of_zero noCredit) fields (fun _ => four) hout_eo hnxt_eq hisIss.symm hisUna hisMax
          (span_of_room flight) hrecov_p1 unaSince.2 (by rw [fields.counted_expiry]; exact retry.1)
          hafter_ag hafter_ent htail_quiet branch.outstanding
          (by rw [hnext_rto, hisUna]; split_ifs with hui <;> simp [hui])
          (fun hss => by
            have hss0 : r.state = .SynSent := state ▸ hss
            have hmax_le := ((rows.1.pre_sync_clean i r present).2.2 hss0).2.2.1
            have huna_iss : r.send.una = r.send.iss :=
              UScalar.eq_of_val_eq (by have := branch.outstanding; omega)
            have hzwp_f : (!(decide (r.send.una = r.send.iss)) && (r.send.window == 0#u64)) = false := by
              simp [huna_iss]
            simpa only [hzwp_f, Bool.false_eq_true, ↓reduceIte] using congestion.2.2.2.1)
          (fun est _ => containsAfter (est four))
          (fun ls _ t0 ht0 => by
            unfold TcpLayerTopRowRecovery.lastTextSendAt at ht0
            change ((txs after.proto).filter _).getLast?.map _ = some t0 at ht0
            rw [logEq, TcpLayerTopTimersTickRtoRmiQuiet.txs_cw] at ht0
            rw [hrow_ls]
            exact ls four t0 ht0)
          (fun o =>
            have hfh : row.retrans.first_handoff = .None :=
              hrow_fh.trans (o.flight_no_handoff branch.outstanding)
            { unheld_deferred := fun _ _ _ hidle _ _ => by
                rw [hisUna, hisMax] at hidle
                exact absurd (congrArg UScalar.val hidle) (Nat.ne_of_lt branch.outstanding)
              flight_no_handoff := fun _ => hfh
              non_live_no_handoff := fun _ => hfh
              fin_acked_no_handoff := fun _ => hfh
              syn_prefix_sync := by
                rw [hafter_ag, hafter_ent_assoc]
                exact TcpLayerTopRowRecovery.syn_prefix_sync_append_quiet _ _ tail htail_quiet
                  (TcpLayerTopRowRecovery.syn_prefix_sync_snoc_timer _ _ _ o.syn_prefix_sync)
              idle_probe_sync := fun _ _ held => by rw [hfh] at held; cases held
              idle_probe_far := TcpLayerTopRowRecovery.IdleProbeFar.of_flight
                (by rw [hisUna, hisMax]; exact branch.outstanding) })
          (fun u => u.of_armed four (Or.inl branch.outstanding)
            (fun h0 => by have hlt := branch.retransmit_due.2; rw [h0] at hlt; exact Nat.lt_irrefl _ hlt)
            unaSince.2)
          (fun _ => .of_timeout hafter_ag hafter_log (by
            unfold earliestRtoPosition
            rw [show earliestOutstanding inc.agreed (proj (entries inc.log)) = _ from hout_eo]
            rfl) (matched.rto_sync four).2.2 backoffRun.effects.rto_doubled hdeadline
            (fun deferred => nomatch ((hrec0.deferred_origin four).flight_no_handoff branch.outstanding).symm.trans
              (hrow_fh.symm.trans deferred)))
          (fun old => old.of_timeout hafter_ag hafter_log
            (fun f => ⟨four, fun t => f.2 (state.trans t)⟩) hdeadline ecn.2.1)
          (fun fc => TcpLayerTopRowRecovery.flightCover_of fc (fun _ => four)
            hisIss.symm (Nat.le_of_eq (by rw [hisUna])) (Nat.le_of_eq (by rw [hisMax]))
            (fun p hp => by rw [show row.send.fin = r.send.fin from kept .sendFin (by decide)]; exact hp)
            (Nat.le_of_eq (by rw [hrow_lfs])) hafter_ag ⟨_, hafter_ent⟩)
          (fun rs => TcpLayerTopTimersTickRecordInputs.resentSync_backoff matched
            rs (fun _ => four) four issUna branch.outstanding hout_eo hisIss.symm hisUna hisMax
            loss.1 congestion.2.2.2.1 hafter_ag hafter_ent htail_quiet)
          (fun g => TcpLayerTopRowRecovery.FastGate.of_timeout g (fun _ => four)
            (by rw [state])
            (by rw [show row.agreed = r.agreed from kept .agreed (by decide)])
            (kept .repair (by decide))
            (by rw [hisMax]; exact hrecov_p1)
            (fun _ => TcpLayerTopRowRecovery.LimitedOk.of_zero noCredit)
            (TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast congestion))
          (TcpLayerTopRowRecovery.R1Row.tick_rto slot matched hrec0 branch run retry)
    · -- 2. `RowReads row after`
      have hmax_ne_iss_row : row.send.max ≠ row.send.iss := by
        rw [hisMax, ← hisIss]
        exact fun heq => (Nat.ne_of_lt (Nat.lt_of_le_of_lt issUna branch.outstanding))
          (congrArg UScalar.val heq.symm)
      refine TcpLayerTopRowReads.RowReads.frame hrd0 (TcpLayerTopTimersTickRtoShape.backoffChangedParts)
        kept
        ([.isn, .activeTsOffer, .ecnHold, .reducedUntil, .persist, .resend, .timerResent, .limitedCredit])
        (by xparts_by [hrow_fh, fields.challenge_eq, hrow_pseen, ecn.1, hrow_pat, hrow_fsa])
        (.challenge :: TcpLayerTopRowReads.RObs.protoGroups)
        (fun o ho => by
          -- the backoff appends at most one `cwndReduced`: a quiet, non-closing event
          cases o
          case challenge => exact TcpLayerTopRowReads.RObs.challenge_of_append hafter_ag _ hafter_ent
          case reduction => exact absurd ho (by decide)
          all_goals
            have hp := logEq
            cases cw : (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto)
            · rw [cw] at hp
              exact TcpLayerTopRowReads.RObs.kept_of_proto hafter_ag hp _ (by decide)
            · rw [cw] at hp
              exact TcpLayerTopRowReads.RObs.kept_of_quietEv hafter_ag hp
                (TcpLayerTopTimersTickRtoRmiQuiet.quiet_cwndReduced _) (fun _ _ h => by cases h) _
                (by decide))
        TcpLayerTopRowReads.allStates
        (TcpLayerTopRowReads.mem_allStates _) ?_
      reads_rest
      case timer_resend_cursor =>
        exact fun _ t => TcpLayerTopTimersTickRtoOk.timer_resend_cursor_backoff slot branch run t
      case iss_guard =>
        cases hp : TcpLayerTopTimersTickRtoShape.rtoProbe r with
        | false =>
          exact TcpLayerTopRowReads.issGuard_of_max ecn.2.1
            (Nat.le_of_eq (by simp [ecn.2.2.2, hp, hisMax]))
            (by rw [hisUna, hisMax]; exact branch.outstanding)
        | true =>
          intro _ hu
          have hisIss : row.send.iss = r.send.iss := kept .sendIss (by decide)
          rw [hisUna, hisIss] at hu
          simp [TcpLayerTopTimersTickRtoShape.rtoProbe, hu] at hp
      case syn_sent =>
        have hold_ss := hrd0.syn_sent
        intro hss
        exact TcpLayerTopRowsInvPlusSynRto.synSentFresh_after_rto
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            slot branch run hold_ss hss
      case fin_ack_owed =>
        have hold_fa := hrd0.fin_ack_owed
        exact handled.elim
            (fun hsameT => TcpLayerTopRowReads.finAckOwed_of_same hold_fa state
              (kept .recvFin (by decide)) hsameT keptAck)
            TcpLayerTopRowReads.finAckOwed_of_owed
      case synack_ack =>
        exact TcpLayerTopRowReads.synAckAck_of_timer hrd0.synack_ack hrd0.syn_timers_quiet state
          (by rw [hafter_ag, logEq]; exact TcpLayerTopTimersTickRtoRmiQuiet.owedReplies_cw _ _ _ _)
          (kept .sendMax (by decide)) (kept .sendIss (by decide)) keptAck (kept .sendUna (by decide))
          hrow_fsa backoffRun.effects.ack_owed_origin
      case seat_reads =>
        exact TcpLayerTopRowReads.seatReads_of_sent hmax_ne_iss_row
      case isn_due_passive =>
        exact TcpLayerTopRowReads.isnDuePassive_of_sent hmax_ne_iss_row
      case syn_recv_unheld =>
        exact TcpLayerTopRowReads.synRecvUnheld_of_clear ecn.2.1
      case syn_timers_quiet =>
        -- the expiry stops or keeps the delayed ACK, keeps the probes, and arms persist only
        -- once the SYN is acknowledged
        intro st
        have sr : r.state = .SynSent ∨ r.state = .SynReceived := state ▸ st
        obtain ⟨a0, p0, q0⟩ := hrd0.syn_timers_quiet sr
        refine ⟨ackOr.elim id (fun e => e.trans a0), ?_,
          (kept .probesUnanswered (by decide)).trans q0⟩
        rcases fields.persist_eq with far | ⟨_, ne⟩ | same
        · exact far
        · exact absurd ((rows.1.syn_una_iss_sync i r present four).1 sr) ne
        · exact same.trans p0
      case syn_recv_fresh =>
        have hold := hrd0.syn_recv_fresh
        -- RFC 6298 section 5.5: the backoff keeps SMSS, leaves timeout recovery or none,
        -- and keeps the previous loss end outside fast recovery
        intro hsr
        have h0 := hold (state.symm.trans hsr)
        exact ⟨by rw [congestion.1, kept .agreed (by decide)]; exact h0.mss_eq,
          TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast congestion,
          by rw [(loss.2.2 h0.not_fast).2]; exact h0.prev_loss_zero,
          Nat.le_trans (TcpLayerTopTimersTickRtoShape.CongestionBackoff.cwnd_le_mss congestion
            ((rows.1.syn_una_iss_sync i r present four).1 (Or.inr (state.symm.trans hsr))))
            (TcpLayerTopRowReads.le_initialWindow _),
          by rw [kept .recvColdFin (by decide)]; exact h0.early_far,
          fun _ => UScalar.eq_of_val_eq (by
            -- the timeout sets `recover` to SND.MAX - 1, and SND.MAX = ISS + 1 here
            have r1 := congestion.2.2.1
            have m := hrd0.synrecv_max (state.symm.trans hsr)
            have o := Nat.lt_of_le_of_lt issUna branch.outstanding
            rw [show row.send.iss = r.send.iss from kept .sendIss (by decide)]
            omega)⟩
      case rto_armed =>
        exact TcpLayerTopRowReads.rtoArmed_of_deadline_val
            (by rw [fields.clock_eq]; exact hdeadline)
      case syn_recv_lost =>
        have hold := hrd0.syn_recv_lost
        exact TcpLayerTopRowReads.synRecvLost_of_le hold state (kept .sendIss (by decide))
            (kept .sendMax (by decide)) (by rw [logEq, TcpLayerTopTimersTickRtoRmiQuiet.ourSyns_cw])
            (fun hsr =>
            TcpLayerTopTimersTickRtoShape.CongestionBackoff.cwnd_le_mss congestion
              ((rows.1.syn_una_iss_sync i r present four).1 (Or.inr (state.symm.trans hsr))))
      case fw1_syn_cong =>
        have hold := hrd0.fw1_syn_cong
        -- RFC 5681 section 3.1 / RFC 6298 section 5.5: the RTO of our SYN,ACK at
        -- SND.UNA = ISS sets one SMSS, outside fast recovery
        intro hfw hu
        have e1 : row.send.una = r.send.una := kept .sendUna (by decide)
        have e2 : row.send.iss = r.send.iss := kept .sendIss (by decide)
        have hu0 : r.send.una = r.send.iss := by rw [← e1, ← e2]; exact hu
        obtain ⟨h0, -⟩ := hold (by rw [← state]; exact hfw) hu0
        have hle := TcpLayerTopTimersTickRtoShape.CongestionBackoff.cwnd_le_mss congestion hu0
        exact ⟨⟨by rw [congestion.1, kept .agreed (by decide)]; exact h0.mss_eq,
          TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast congestion,
          by rw [(loss.2.2 h0.not_fast).2]; exact h0.prev_loss_zero,
          Nat.le_trans hle (TcpLayerTopRowReads.le_initialWindow _)⟩, fun _ => hle⟩
      case fast_recover_lt_ru =>
        exact TcpLayerTopRowReads.fastRecoverLtRu_of_not_fast (TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast congestion)
      case fast_una_le =>
        exact TcpLayerTopRowReads.fastUnaLe_of_not_fast (TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast congestion)
      case cwnd_le_largest =>
        have o := hrd0.cwnd_le_largest
        exact fun _ => TcpLayerTopTimersTickRtoShape.CongestionBackoff.le_largest congestion
          (o four).1 (o four).2 cwWf.1 (span_of_room flight)
      case cwnd_floor =>
        -- the RTO keeps ssthresh and cwnd at least SMSS (`backoff_floor`), SND.UNA and the probe
        intro _
        obtain ⟨ss0, cw0, ord0⟩ := hrd0.cwnd_floor four
        obtain ⟨s1, c1⟩ := TcpLayerTopCongFloor.backoff_floor congestion ss0 cw0
          (TcpLayerTopCongFloor.fast_una_lt_max hrec0 hrd0 four
            (Nat.lt_of_le_of_lt issUna branch.outstanding))
        exact ⟨s1, fun _ => c1, by
          rw [hrow_pat, show row.send.una = r.send.una from kept .sendUna (by decide),
            show row.send.iss = r.send.iss from kept .sendIss (by decide)]
          exact ord0⟩
      case syn_sent_timeout =>
        -- RFC 5681 section 3.1 / RFC 6298 section 5.5: the RTO at SND.UNA = ISS sets one SMSS
        intro _ _ hu
        have e1 : row.send.una = r.send.una := kept .sendUna (by decide)
        have e2 : row.send.iss = r.send.iss := kept .sendIss (by decide)
        exact TcpLayerTopTimersTickRtoShape.CongestionBackoff.cwnd_le_mss congestion
          (by rw [← e1, ← e2]; exact hu)
      case mss_pos =>
        -- the RTO keeps SMSS (`CongestionBackoff`)
        exact fun _ => by rw [congestion.1]; exact hrd0.mss_pos four
    · -- 3. `RowPathCong row after`
      exact hpath0.of_same (ss := fun h => by rwa [state] at h) (fun _ t => ⟨four, by rw [state] at t; exact t⟩)
        (by rw [kept .ends (by decide)]) hrow_pmss (by rw [congestion.1])
        (by rw [kept .agreed (by decide)])
        (fun cfg => by
          rw [logEq]
          cases (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) with
          | false => rfl
          | true =>
            exact TcpLayerTopRowPath.pathLimit_append_quiet _ inc.proto [.cwndReduced s.clock.val]
              (fun e he _ _ => by simp at he; subst he; exact ⟨nofun, nofun⟩))
        (sm := by rw [kept .agreed (by decide)])
    · -- 4. `RowSackCong (runsLaw laws) row after`
      exact TcpLayerTopRowSack.RowSackCong.of_empty (by rw [fields.sacked_eq]; rfl)
        (fun _ => by
          rw [show after.agreed = inc.agreed from rfl, hafter_ent_assoc,
            TcpLayerTopRowSack.sackedBlocks_append _ _ tail
              (fun e he t => (htail_quiet e he).2.1 t)
              (fun e he x m heq => by
                have hq := (htail_quiet e he).1
                subst heq
                simp [Entry.event?] at hq),
            TcpLayerTopRowSack.sackedBlocks_timeout])
        (by
          rcases fields.resend_none with hno | ⟨-, hnone⟩
          · exact TcpLayerTopRowSack.FirstOwed.of_not_first (by rw [hno]; intro h; cases h)
          · refine TcpLayerTopRowSack.FirstOwed.of_go_back (by rw [hnone]; intro h; cases h) (Nat.le_of_eq ?_)
            rw [hnext_rto, kept .sendUna (by decide)]
            by_cases hui : r.send.una = r.send.iss <;> simp [hui])
        (fun _ => fields.sack_dups_zero)
        (fun _ _ => by
          rw [show after.agreed = inc.agreed from rfl, hafter_ent_assoc,
            TcpLayerTopRowSackDup.sackDupAcks_append_neutral _ _ tail fun e he =>
              ⟨fun x m same => by have quiet := (htail_quiet e he).1; subst same; simp [Entry.event?] at quiet,
                (htail_quiet e he).2.1⟩,
            TcpLayerTopRowSackDup.sackDupAcks_snoc_timerExpired])
  refine ⟨rowOut, afterRange, TcpLayerTopTimersTickRtoOk.timer_resend_cursor_backoff slot branch run,
    containsAfter, ?_, ?_, atClock, timerMade_of_closeEvs own, ?_, timedOut, ?_⟩
  · rw [installedEq]; exact TcpLayerTopFrameHost.slot_at step
  · simpa only [installedEq] using framed.1
  · rw [installedEq]; exact TcpLayerTopTimersTickRelOut.tickFrame_of_slotUpdate update rfl rfl
  · rw [installedEq]
    exact ⟨records, postReads, ⟨postRows, hRecInstalled⟩, postNotBefore, postDue, otherRecords⟩

end RowTickOfferAndPreparePlus

#print axioms tick_row_out_backoff_plus

end TcpLayerTopRowsInvPlusPrepare
