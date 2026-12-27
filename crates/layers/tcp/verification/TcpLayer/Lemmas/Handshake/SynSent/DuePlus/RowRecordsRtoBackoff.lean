import RfcFormTcpReading
import RttProofs
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Row.Recovery.Base.TimerTimeout
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.CongFloor
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynSent.Due.ArriveSynSentDue
import TcpLayer.Lemmas.Handshake.SynSent.Due.SynSentSentControlOnly
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus.RowsInvPlusOfRowsEquiv
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.FastGate.Frames.OfSameOrNo
import TcpLayer.Lemmas.Row.Recovery.R1.Tick
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Rto
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Timers.TickRowOutReturnListenWithTimingPlus
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Tick.Calm
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond.TimeoutStepOk
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickRtoShape
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake

/-! # `RowRecords` across a `SYN-SENT` RTO backoff

`rowRecords_synSent_rto_backoff`: a non-closing RTO backoff on a `SYN-SENT` row keeps
`RowRecords` and `LastRecords`, with the extra preserved fields from `IdleKept` and
`retransmit_timeout_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerTopHandshakeSynSentDue
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopTimersTickRelOut (TickFrame)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads SynSentFresh OurSynIss)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusTimers
open TcpLayerTopFrame
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickRtoOk
open TcpLayerAcceptable (lift_seq_spec ok_of_spec)
open TcpLayerArrive (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentDuePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

protected theorem runPre_of_slotInv
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize} {row : conn.Conn Bf Rn}
    (hinv : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l clk ro ao slot row)
    (hft : HasFourTuple row.state) :
    TcpLayerTopTimersTickReturnRun.RunPre row := by
  have hfr := hinv.slot_wf.connected
  obtain ⟨_, a2, a3, a4, _, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, _, _, _, _,
    _, a26, _⟩ := hfr hft
  obtain ⟨e1, _, e3, e4, -⟩ := hinv.idle_deadlines_exact
  exact
    { iss := fun _ => a2
      una := Nat.le_trans a3 a4
      diff := (span_of_room a6)
      mss := a26.1
      cfg := hinv.rtt_min_floor.2
      valid := a17
      bounded := a18
      rto_lo := a19
      rto_hi := a20
      idle_exact := ⟨e1, fun hoff => ⟨(e3 hoff).1, (e3 hoff).2.1⟩, e4⟩ }

private theorem quiet_of_restKind {t : Nat} {e : Entry Msg}
    (h : RestKind t e) : TcpLayerTopRowRecovery.Quiet e := by
  rcases h with ⟨c, rfl⟩ | rfl | rfl | rfl
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inr ⟨t, rfl⟩, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩

/-- Extract the additional preserved fields (`send_cold.path_mss`, `retrans.probe_seen`,
`incarnation.last_send`, `retrans.first_handoff`, `retrans.probe_at` and
`send_cold.first_syn_ack`) across a non-closing RTO backoff from `IdleKept` and
`retransmit_timeout_spec`. -/
private theorem rto_backoff_extra_fields
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize}
    {row rowI r2 row1 : conn.Conn Bf Rn} {a' : Bool} {at' pt' wt' : U64}
    (hinv : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l clk ro ao slot row)
    (hbr : TickRtoBackoff row clk)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := clk } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI clk)
    (hstep : output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst rowI clk = ok r2)
    (hrow1 : row1 = { r2 with
      incarnation.ack_owed := a',
      incarnation.timers := { r2.timers with ack := at', persist := pt', wake := wt' } }) :
    row1.send_cold.path_mss = row.send_cold.path_mss ∧
      row1.retrans.probe_seen = row.retrans.probe_seen ∧
      row1.incarnation.last_send = row.incarnation.last_send ∧
      row1.retrans.first_handoff = row.retrans.first_handoff ∧
      row1.retrans.probe_at = row.retrans.probe_at ∧
      row1.send_cold.first_syn_ack = row.send_cold.first_syn_ack := by
  have hwk := hbr.wake_due
  have noIdle := hbr.idle_kept
  have hrt := hbr.retransmit_due
  have hlt := hbr.outstanding
  have noR2 := hbr.r2_not_hit
  have hcl := hinv.slot_wf.closed
  have hli := hinv.slot_wf.listener
  have hfr := hinv.slot_wf.connected
  have hft : HasFourTuple row.state := by
    have hwf : row.timers.wake ≠ seq.FAR := fun he => by
      have hlt_far := hwk.2
      rw [he] at hlt_far
      exact Nat.lt_irrefl _ hlt_far
    cases hs : row.state with
    | Closed => exact absurd (hcl hs).2.1 hwf
    | Listen => exact absurd (hli hs).1 hwf
    | _ => trivial
  obtain ⟨_, _, _, _, _, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, _, _, _, _,
    _, a26, _⟩ := hfr hft
  have keptIdleFields := TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
  have hI_eqs : rowI.send_cold = row.send_cold ∧
      rowI.incarnation.last_send = row.incarnation.last_send := by
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · exact ⟨rfl, rfl⟩
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> exact ⟨rfl, rfl⟩
  have hltI : rowI.send.una.val < rowI.send.max.val := by rw [keptIdleFields.send]; exact hlt
  have flight : rowI.send.max ≠ rowI.send.una := fun same => by
    rw [same] at hltI; exact Nat.lt_irrefl _ hltI
  have noR2AfterIdle : ¬ RtoR2Hit rowI clk := fun reached =>
    noR2 ((rtoR2Hit_idleKept hk).mp reached)
  obtain ⟨rtoRow, rtoRun, _, backoff⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    rowI clk (Nat.le_of_lt hltI) (by rw [keptIdleFields.send]; exact (span_of_room a6))
    (by rw [keptIdleFields.congestion]; exact a26.1) (by rw [keptIdleFields.rtt_config]; exact hinv.rtt_min_floor.2)
    (by rw [keptIdleFields.rtt_config]; exact a17) (by rw [keptIdleFields.rtt]; exact a18)
    (by rw [keptIdleFields.rtt]; exact a19) (by rw [keptIdleFields.rtt]; exact a20)
  have rtoEq : r2 = rtoRow := ok_inj (hstep.symm.trans rtoRun)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, afterRto, _⟩ :=
    ((backoff noR2AfterIdle).resolve_left (fun waiting => flight waiting.1)).2
  dsimp only at afterRto
  rw [hrow1, rtoEq]
  have hho_simp : ∀ r : conn.Conn Bf Rn,
      TcpLayerTopTimersTickRto.halfOpenArmed r = TcpEffect.armed r ∨
      TcpLayerTopTimersTickRto.halfOpenArmed r = r := fun r => by
    unfold TcpLayerTopTimersTickRto.halfOpenArmed; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  by_cases advice : RtoR1Due rowI clk <;>
    unfold RtoR1Due at advice <;>
    dsimp only at advice <;>
    simp only [advice, ↓reduceIte] at afterRto <;>
    rw [afterRto] <;>
    rcases hho_simp _ with hho | hho <;> rw [hho] <;>
    exact ⟨congrArg (·.path_mss) hI_eqs.1, congrArg (·.probe_seen) keptIdleFields.retrans, hI_eqs.2,
      congrArg (·.first_handoff) keptIdleFields.retrans, congrArg (·.probe_at) keptIdleFields.retrans,
      congrArg (·.first_syn_ack) hI_eqs.1⟩

/-- **`RowRecords` across an RTO backoff on a `SYN-SENT` row.** -/
theorem rowRecords_synSent_rto_backoff
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize}
    {row row1 : conn.Conn Bf Rn} {inc : Inc Msg}
    (hinv : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l clk ro ao slot row)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    (old : RowRecords deviceMtu (runsLaw laws) row inc)
    (hss : row.state = .SynSent)
    (hsent : row.send.iss.val < row.send.max.val)
    (hbr : TickRtoBackoff row clk)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row clk = ok row1)
    (retry : BackoffRetry (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc row clk)
    (containsAfter :
      let es := rtoEntries inc row row1.congestion clk
      let after := Inc.appendOwn inc (es.map Ev.entry)
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp row1.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto after.agreed (entries after.log)).estimate) :
    let es := rtoEntries inc row row1.congestion clk
    RowRecords deviceMtu (runsLaw laws) row1 (Inc.appendOwn inc (es.map Ev.entry)) := by
  dsimp only at containsAfter ⊢
  set es := rtoEntries inc row row1.congestion clk
  set afterInc := Inc.appendOwn inc (es.map Ev.entry)
  have hft : HasFourTuple row.state := by rw [hss]; trivial
  have hpre : TcpLayerTopTimersTickReturnRun.RunPre row := TcpLayerTopHandshakeSynSentDuePlus.runPre_of_slotInv hinv hft
  obtain ⟨backoffValues, backoffRun⟩ :=
    tick_rto_shape
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      hinv rfl hbr hrun
  have hk := backoffRun.idle.kept
  have hstep := backoffRun.retransmit_run
  have hack_s := backoffRun.ack_settled
  have hpers_s := backoffRun.persist_settled
  have hwt := backoffRun.wake_settled
  have hrow1 := backoffRun.result_row
  have hkarn_false := backoffRun.effects.karn_off
  have hdeadline := backoffRun.effects.retry_deadline
  have huna_since := backoffRun.effects.stall_origins
  have hprobe_since := backoffRun.effects.probe_since
  have hack_timer := backoffRun.effects.ack_deadline
  have hnext_rto := backoffRun.effects.next_send
  have hecn := backoffRun.effects.ecn
  have hcong := backoffRun.effects.congestion
  have hloss := backoffRun.effects.loss_window
  have fields := backoffRun.effects.host
  have keptParts := backoffRun.effects.preserved
  obtain ⟨hpath_mss, hprobe_seen, hlast_send, hfirst_handoff, hprobe_at, hfsa⟩ :=
    rto_backoff_extra_fields hinv hbr hk hstep hrow1
  obtain ⟨hnest, _, hproto_eq⟩ :=
    synSent_backoff_proto_eq matched old.2.1 hss hsent row1.congestion clk
  have hstate : row1.state = row.state := keptParts .state (by decide)
  have hstSs : row1.state = .SynSent := hstate.trans hss
  have hiss : row1.send.iss = row.send.iss := keptParts .sendIss (by decide)
  have huna : row1.send.una = row.send.una := keptParts .sendUna (by decide)
  have hsmax : row1.send.max = row.send.max := keptParts .sendMax (by decide)
  have hunaEqIss : row.send.una = row.send.iss := (hinv.syn_una_iss_sync hft).1 (Or.inl hss)
  have houtstanding : row.send.una.val < row.send.max.val := hbr.outstanding
  have hnow_le : row.now.val ≤ row1.now.val := by
    rw [fields.clock_eq]; exact hinv.row_now_le
  have hentries : entries afterInc.log = entries inc.log ++ es := by
    rw [appendOwn_entries, entries_map_entry]
  have hagreed : afterInc.agreed = inc.agreed := appendOwn_agreed _ _
  have hack_far0 : row.timers.ack = seq.FAR := (old.2.1.syn_sent hss).ack_far
  have hack_far1 : row1.timers.ack = seq.FAR := by
    rcases hack_timer with hfar | hsame
    · exact hfar
    · exact hsame.trans hack_far0
  have hack_eq : row1.timers.ack = row.timers.ack := hack_far1.trans hack_far0.symm
  -- 1. `RowRecovery row1 afterInc`
  have hRec1 : RowRecovery row1 afterInc := by
    have heo : earliestOutstanding inc.agreed inc.proto = some (UInt32.ofNat row.send.una.val) := by
      rw [TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched hft (hpre.iss hft)
        hpre.una hpre.diff, ite_eq_left houtstanding]
    have hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val :=
      (matched.snd_sync hft hsent).2.2.1
    have hrec_max : row1.congestion.recover.val + 1 = row.send.max.val := by
      have h0 := hcong.2.2.1
      omega
    have hcnt : row1.retrans.retransmissions.val =
        min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired clk.val])
          (UInt32.ofNat row.send.una.val)) U8.max := by
      rw [fields.counted_expiry]; exact retry.1
    let esRest : List (Entry Msg) := backoffRest clk.val (rtoCong inc row row1.congestion)
      (!TcpLayerTopTimersTickRtoShape.rtoProbe row && ectEver inc.proto) (rtoR1Hit row clk) (rtoR1Report row clk)
    have hlog_cons : entries afterInc.log = entries inc.log ++ .timerExpired clk.val :: esRest := by
      rw [hentries]
      exact congrArg (entries inc.log ++ ·) (rtoBackoffEntries_eq _ _ _ _ _)
    have hquiet : ∀ e ∈ esRest, TcpLayerTopRowRecovery.Quiet e :=
      fun _ he => quiet_of_restKind (restKind_of_mem he)
    have htimeout : row1.congestion.recovery = .Timeout := by
      have h0 := hcong.2.2.2.1
      simp only [hunaEqIss, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte] at h0
      exact h0
    have hlastText : TcpLayerTopRowRecovery.lastTextSendAt (entries afterInc.log) =
        TcpLayerTopRowRecovery.lastTextSendAt (entries inc.log) := by
      unfold TcpLayerTopRowRecovery.lastTextSendAt
      have hproj : proj (entries afterInc.log) = proj (entries inc.log) := hproto_eq
      rw [hproj]
    exact old.1.of_rto
      (iwCount := fun _ => TcpLayerTopRowIwCount.IwCount.of_not_est (hproto_eq.symm ▸ hagreed.symm ▸ hnest))
      (ltCredit := fun _ => TcpLayerTopRowIwCount.LtCredit.of_not_est (hproto_eq.symm ▸ hagreed.symm ▸ hnest)) fields (fun _ => hft) heo hnxt hiss huna hsmax hpre.diff hrec_max
      huna_since.2 hcnt hagreed hlog_cons hquiet houtstanding
      (by rw [hnext_rto, huna]; simp_all) (fun _ => htimeout)
      (fun oldEst _ => containsAfter (oldEst hft))
      (fun oldLs => TcpLayerTopRowRecovery.lastSendLe_of_same oldLs (fun _ => hft) hlast_send hlastText)
      (fun o => TcpLayerTopRowRecovery.DeferredOriginRowInv.of_flight
        (by rw [huna, hsmax]; exact houtstanding)
        (by rw [hfirst_handoff]; exact o.flight_no_handoff houtstanding)
        (by
          rw [hagreed, hlog_cons, show entries inc.log ++ .timerExpired clk.val :: esRest =
            (entries inc.log ++ [.timerExpired clk.val]) ++ esRest by simp]
          exact TcpLayerTopRowRecovery.syn_prefix_sync_append_quiet inc.agreed _ _ hquiet
            (TcpLayerTopRowRecovery.syn_prefix_sync_snoc_timer inc.agreed _ clk.val o.syn_prefix_sync)))
      (fun u => u.of_armed hft (Or.inl houtstanding)
        (fun h0 => by have hlt := hbr.retransmit_due.2; rw [h0] at hlt; exact Nat.lt_irrefl _ hlt)
        huna_since.2)
      (fun _ => .of_timeout hagreed hentries (by
        unfold earliestRtoPosition
        rw [show earliestOutstanding inc.agreed (proj (entries inc.log)) = _ from heo]
        rfl) (matched.rto_sync hft).2.2 backoffRun.effects.rto_doubled hdeadline
        (fun deferred => nomatch ((old.1.deferred_origin hft).flight_no_handoff houtstanding).symm.trans
          (hfirst_handoff.symm.trans deferred)))
      (fun old => old.of_timeout hagreed hentries
        (fun f => ⟨hft, fun t => f.2 (hstate.trans t)⟩) hdeadline hecn.2.1)
      (fun _ => TcpLayerTopRowRecovery.flightCover_of_syn_only
        (by rw [hsmax, hiss]; exact (hinv.pre_sync_clean.2.2 hss).2.2.1)
        (Nat.le_of_eq (by rw [hiss, huna, hunaEqIss])))
      (fun r => TcpLayerTopTimersTickRecordInputs.resentSync_backoff matched r (fun _ => hft) hft
        (hpre.iss hft) houtstanding heo hiss huna hsmax hloss.1 hcong.2.2.2.1 hagreed hlog_cons
        hquiet)
      (fun o => TcpLayerTopRowRecovery.FastGate.of_timeout o (fun _ => hft) (by rw [hstate])
        (by rw [show row1.agreed = row.agreed from keptParts .agreed (by decide)])
        (keptParts .repair (by decide)) (by rw [hsmax]; exact hrec_max)
        (fun hl => TcpLayerTopRowRecovery.LimitedOk.of_zero (fields.limited_zero hl))
        (by rw [htimeout]; exact fun h0 => nomatch h0))
        (TcpLayerTopRowRecovery.R1Row.tick_rto hinv matched old.1 hbr hrun retry)
  -- 2. `RowReads row1 afterInc`
  have hReads1 : RowReads deviceMtu row1 afterInc := by
    have hag : row1.agreed = row.agreed := keptParts .agreed (by decide)
    have hecn_eq : row1.agreed.ecn = row.agreed.ecn := congrArg (·.ecn) hag
    have hstamps_eq : row1.agreed.stamps = row.agreed.stamps := congrArg (·.stamps) hag
    have hece_eq : row1.ecn.ece_owed = row.ecn.ece_owed := hecn.1
    have hhold_eq : row1.ecn.timer_hold = row.ecn.timer_hold :=
      hecn.2.1.trans (old.2.1.syn_sent hss).hold_clear.symm
    have hece_clear1 : row1.ecn.ece_owed = false := hece_eq.trans (old.2.1.syn_sent hss).ece_clear
    have hprev_loss : row1.send_cold.prev_loss_end = row.send_cold.prev_loss_end :=
      (hloss.2.2 (old.2.1.syn_sent hss).not_fast).2
    have hts : row1.send_cold.ts_bytes = row.send_cold.ts_bytes ∧
        row1.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at :=
      keptParts .sendColdTs (by decide)
    have hsynFresh : (row.state = .SynSent → SynSentFresh row inc) →
        row1.state = .SynSent → SynSentFresh row1 afterInc :=
      fun oldSyn => TcpLayerTopRowReads.synSent_of_same oldSyn
        (fun credit => fields.limited_zero (fun nonzero => (nonzero credit).elim))
        (fun _ _ _ => by
          have h0 := hcong.2.2.2.1
          simp only [hunaEqIss, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte] at h0
          exact h0)
        hstate hack_eq
        (keptParts .recvUnack (by decide))
        (keptParts .recvColdUrgent (by decide)).1
        (keptParts .recvNext (by decide))
        (keptParts .recvEdge (by decide))
        (keptParts .recvColdFin (by decide))
        (fun ho => by rw [hagreed, hproto_eq]; exact ho)
        hts.1 hts.2 hnow_le hprev_loss hece_eq hhold_eq
        (fun hb => by rw [hproto_eq]; exact hb)
        hstamps_eq hprobe_since
        (fun hos => TcpLayerTopRowReads.ourSynIss_of_same hos hiss hsmax (by rw [hproto_eq]))
        hecn_eq (keptParts .opened (by decide))
        (fun _ => by
          -- the RTO sets `recover` to SND.MAX - 1, and SYN-SENT has SND.MAX = ISS + 1
          have h0 := hcong.2.2.1
          have hmax1 := ((hinv.pre_sync_clean).2.2 hss).2.2.1
          have hiv := congrArg UScalar.val hunaEqIss
          rw [hiss]
          apply UScalar.eq_of_val_eq
          omega)
        (TcpLayerTopRowReads.handoffSent_of_same hiss hsmax fields.handoff_eq)
        (fun _ => TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast hcong)
        (fun _ _ heq => by
          rw [hsmax, hiss, ← hunaEqIss] at heq
          exact (Nat.lt_irrefl _ (heq ▸ houtstanding)).elim)
    -- The row stays in SYN-SENT: only the clauses SYN-SENT leaves to prove.
    refine TcpLayerTopRowReads.RowReads.of_states [.SynSent]
      (TcpLayerTopRowReads.state_mem_single hstSs) ?_
    states_rest
    case first_syn_ack =>
      -- the RTO keeps `first_syn_ack`, and a SYN-SENT row does not owe the first <SYN,ACK>
      intro _
      refine ⟨fun sus => absurd sus (by rw [hstSs]; rintro (e | e | e) <;> cases e),
        fun ho => ?_⟩
      exact absurd hss ((old.2.1.first_syn_ack hft).2 (hfsa.symm.trans ho)).1
    case fin_past_iss =>
      exact TcpLayerTopRowReads.finPastIss_of_same old.2.1.fin_past_iss (fun f => hstate ▸ f)
        (keptParts .sendFin (by decide)) hiss hsmax
    case iss_guard =>
      cases hp : TcpLayerTopTimersTickRtoShape.rtoProbe row with
      | false =>
        exact TcpLayerTopRowReads.issGuard_of_max hecn.2.1
          (Nat.le_of_eq (by simp [hecn.2.2.2, hp, hsmax]))
          (by rw [huna, hsmax]; exact houtstanding)
      | true =>
        intro _ hu
        rw [huna, hiss] at hu
        simp [TcpLayerTopTimersTickRtoShape.rtoProbe, hu] at hp
    case fast_recover_lt_ru =>
      exact TcpLayerTopRowReads.fastRecoverLtRu_of_not_fast
        (TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast hcong)
    case syn_timers_quiet =>
      -- the SYN expiry stops or keeps the delayed ACK, keeps the probes, and arms persist only
      -- once the SYN is acknowledged
      intro _
      obtain ⟨_, p0, q0⟩ := old.2.1.syn_timers_quiet (Or.inl hss)
      refine ⟨hack_far1, ?_, (keptParts .probesUnanswered (by decide)).trans q0⟩
      rcases fields.persist_eq with far | ⟨_, ne⟩ | same
      · exact far
      · exact absurd ((hinv.syn_una_iss_sync hft).1 (Or.inl hss)) ne
      · exact same.trans p0
    case fast_una_le =>
      exact TcpLayerTopRowReads.fastUnaLe_of_not_fast
        (TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast hcong)
    case timer_resend_cursor =>
      exact fun _ t => TcpLayerTopTimersTickRtoOk.timer_resend_cursor_backoff hinv hbr hrun t
    case syn_sent_timeout =>
      -- the SYN RTO sets cwnd := SMSS (no zero-window probe at SND.UNA = ISS)
      exact TcpLayerTopRowReads.synSentTimeoutCwnd_of_le
        (TcpLayerTopTimersTickRtoShape.CongestionBackoff.cwnd_le_mss hcong hunaEqIss)
    case mss_pos =>
      -- the RTO keeps SMSS (`CongestionBackoff`)
      exact fun _ => by rw [hcong.1]; exact old.2.1.mss_pos hft
    case cwnd_le_largest =>
      have hfr0 := hinv.slot_wf.connected
      obtain ⟨_, _, _, _, _, fl0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cw0, _⟩ :=
        hfr0 hft
      exact fun _ => TcpLayerTopTimersTickRtoShape.CongestionBackoff.le_largest hcong
        (old.2.1.cwnd_le_largest hft).1 (old.2.1.cwnd_le_largest hft).2 cw0.1 (span_of_room fl0)
    case cwnd_floor =>
      -- the RTO keeps ssthresh and cwnd at least SMSS (`backoff_floor`), SND.UNA and the probe
      intro _
      obtain ⟨ss0, cw0, ord0⟩ := old.2.1.cwnd_floor hft
      obtain ⟨s1, c1⟩ := TcpLayerTopCongFloor.backoff_floor hcong ss0 cw0
        (TcpLayerTopCongFloor.fast_una_lt_max old.1 old.2.1 hft
          (by rw [← hunaEqIss]; exact houtstanding))
      exact ⟨s1, fun _ => c1, by rw [hprobe_at, huna, hiss]; exact ord0⟩
    case ka_off_probes =>
      exact TcpLayerTopRowReads.kaOffProbes_of_same old.2.1.ka_off_probes hstate
        (keptParts .keepAliveMs (by decide)) (keptParts .probesUnanswered (by decide))
    case ecn_off_quiet =>
      exact TcpLayerTopRowReads.ecnOffQuiet_of_clear hece_clear1
    case challenge_sync =>
        rw [hagreed, hentries]
        exact TcpLayerTopRowReads.challengeSync_of_append old.2.1.challenge_sync hstate
          hnow_le fields.challenge_eq
    case syn_sent =>
      exact hsynFresh old.2.1.syn_sent
    case probe_sync =>
      exact TcpLayerTopRowReads.probeSync_of_same old.2.1.probe_sync hstate
        hprobe_seen (keptParts .probeAnswered (by decide))
        (by unfold TcpLayerTopRowReads.effProbeAny; rw [hagreed, hproto_eq])
    case fin_ack_owed =>
      exact TcpLayerTopRowReads.finAckOwed_of_far hack_far1
    case syn_unseen =>
      exact TcpLayerTopRowReads.synUnseen_of_same old.2.1.syn_unseen hstate hiss huna
        hprobe_seen
    case synack_head =>
      exact TcpLayerTopRowReads.synackHead_of_log old.2.1.synack_head hstate hagreed
        hproto_eq
    case seat_reads =>
      exact TcpLayerTopRowReads.seatReads_of_sent (fun heq => by
        rw [hsmax, hiss, ← hunaEqIss] at heq
        exact (Nat.lt_irrefl _ (heq ▸ houtstanding)).elim)
    case rto_armed =>
      exact TcpLayerTopRowReads.rtoArmed_of_deadline_val (by rw [fields.clock_eq]; exact hdeadline)
  -- 3. `RowPathCong row1 afterInc`
  have hPath1 : RowPathCong deviceMtu row1 afterInc :=
    old.2.2.1.of_same (RowPathCong.same_state hstate)
      (congrArg (·.network) (keptParts .ends (by decide)))
      hpath_mss hcong.1 (congrArg (·.stamps) (keptParts .agreed (by decide)))
      (fun _ => by rw [hproto_eq])
      (sm := congrArg (·.send_mss) (keptParts .agreed (by decide)))
      (ss := fun s => by rwa [hstate] at s)
  -- 4. `RowSackCong (runsLaw laws) row1 afterInc`
  have hSack1 : RowSackCong (runsLaw laws) row1 afterInc :=
    RowSackCong.of_empty (by rw [fields.sacked_eq]; rfl)
      (fun _ => by
        rw [hagreed, hentries]
        exact TcpLayerTopTimersTickRtoRmiLog.sackedBlocks_rtoBackoff _ _ _ _ _ _ _)
      (by
        rcases fields.resend_none with hno | ⟨-, hnone⟩
        · exact TcpLayerTopRowSack.FirstOwed.of_not_first (by rw [hno]; intro h; cases h)
        · refine TcpLayerTopRowSack.FirstOwed.of_go_back (by rw [hnone]; intro h; cases h) (Nat.le_of_eq ?_)
          rw [hnext_rto, huna]
          by_cases hui : row.send.una = row.send.iss <;> simp [hui])
      (fun _ => fields.sack_dups_zero)
      (fun _ _ => by
        rw [hagreed, hentries]
        exact TcpLayerTopTimersTickRtoRmiLog.sackDupAcks_rtoBackoff _ _ _ _ _ _ _)
  exact ⟨hRec1, hReads1, hPath1, hSack1⟩

#print axioms rowRecords_synSent_rto_backoff

end TcpLayerTopHandshakeSynSentDuePlus
