import RfcFormTcpReading
import TcpLayer.Lemmas.Close.NoWireCloseEntries
import RttProofs
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import Pool
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynSent.Due.ArriveSynSentDue
import TcpLayer.Lemmas.Handshake.SynSent.Due.SynSentSentControlOnly
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus.RowsInvPlusOfRowsEquiv
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.R1.Tick
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.RowsInvPlus.Timers.TickRowOutReturnListenWithTimingPlus
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Calm
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Idle.TickRowOutCloseWithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.R2.TickRowOutR2WithTiming
import TcpLayer.Lemmas.Timers.Tick.Early
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Rto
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
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Lemmas.PathRetry.RtoBackoff
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus.RowRecordsRtoBackoff

/-! # The four branches of a due `SYN-SENT` tick over `TcpTopInvPlus`

`synSent_due_tick_plus` dispatches the four reachable branches of
`Tcp.tick_row_for_take` on a clock-stepped host holding a sent `SYN-SENT` row with a
due timer, carrying `RowsInvPlus` and `TcpTopInvPlus` across every branch. -/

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

protected theorem slot_row_eq
    {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, readA⟩ := first
  obtain ⟨_, _, _, readB⟩ := second
  rw [readA] at readB
  exact Option.some.inj (Result.ok_injective readB)

private theorem far_or_gt_of_not_due {t eff : U64}
    (h : ¬ (t.val ≤ eff.val ∧ t.val < seq.FAR.val)) :
    t = seq.FAR ∨ eff.val < t.val := by
  by_cases hlt : t.val < seq.FAR.val
  · right; omega
  · left
    have hfar : seq.FAR.val = 18446744073709551615 := seq.FAR_val
    have hb : t.val < 2 ^ 64 := t.hBounds
    exact UScalar.eq_of_val_eq (by omega)

private theorem idleKept_now {B E : Type} {row rowI : conn.Conn B E} {now : U64}
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn B E) with owes := true } : conn.Conn B E) rowI now) :
    rowI.now = now := by
  rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
  · rfl
  · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl

private theorem idleKept_user_timeout_at {B E : Type} {row rowI : conn.Conn B E} {now : U64}
    (hout : row.send.una.val < row.send.max.val)
    (hUtExact : row.idle = conn.Idle.On → row.user_timeout_at.val = userTimeoutDeadline row)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn B E) with owes := true } : conn.Conn B E) rowI now) :
    rowI.user_timeout_at = row.user_timeout_at := by
  rcases hk with rfl | ⟨r1, deadlines, rfl, rearmed⟩
  · rfl
  · apply UScalar.eq_of_val_eq
    change deadlines.user_timeout_at.val = row.user_timeout_at.val
    rw [rearmed.user_timeout_val, hUtExact rearmed.idle_on]
    rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;>
      (unfold userTimeoutDeadline
       simp only [TcpEffect.owedAckRow, TcpEffect.halfOpenPassive, TcpEffect.inSynReceived,
         TcpLayerReturnsToListen.returnsToListen, TcpLayerReturnsToListen.openedPassive,
         TcpLayerReturnsToListen.noFin, conn.Conn.user_timeout_ms, conn.Conn.state, conn.Conn.send,
         conn.Conn.probe_answered, conn.Conn.outstanding_since, hout, ↓reduceIte]
       try rfl)

private theorem synSent_idle_not_due_after
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s' : Tcp M Bf Rn Rw Ow} {cs' : Nat → List (Inc Msg)} {l' : List (CallsEv Msg)}
    {slot : Usize} {row row1 : conn.Conn Bf Rn} {eff : U64}
    (nb' : NotBeforeInv deviceMtu mem laws s' cs' l')
    (slot' : SlotSome mem s' slot row1)
    (hss1 : row1.state = .SynSent)
    (hnoIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row eff)
    (hut_eq : row1.user_timeout_at = row.user_timeout_at) :
    row1.timers.idle = seq.FAR ∨ eff.val < row1.timers.idle.val := by
  obtain ⟨e1, _, e3, e4, -⟩ := nb'.idle_deadlines_exact slot row1 slot'
  have hut : row1.user_timeout_at = seq.FAR ∨ eff.val < row1.user_timeout_at.val := by
    rw [hut_eq]; exact far_or_gt_of_not_due hnoIdle.1
  cases hi : row1.idle with
  | Off =>
    have hka := (e3 hi).1
    have hutF := (e3 hi).2.1
    left
    apply UScalar.eq_of_val_eq
    rw [e1, hka, hutF, Nat.min_self]
  | On =>
    have hka : row1.keep_alive_at.val = seq.FAR.val := by
      rw [(e4 hi).1]; unfold keepAliveDeadline; simp [hss1]
    rcases hut with hutF | hutGt
    · left
      apply UScalar.eq_of_val_eq
      rw [e1, hka, hutF, Nat.min_self]
    · right
      have hfar := TcpLayerTopTimersTickRow.u64_val_le_far row1.user_timeout_at
      rw [e1, hka, Nat.min_eq_right hfar]
      exact hutGt

/-- Dispatch the four reachable branches of `Tcp.tick_row_for_take` on a
clock-stepped host `s0` holding a sent `SYN-SENT` row with a due timer at
`eff = s0.clock`, carrying `RowsInvPlus` (`RecordsInv`) and `TcpTopInvPlus`
across every branch. -/
theorem synSent_due_tick_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s0 l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s0 cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s0 cs l)
    (hDue : DueInv deviceMtu mem laws s0 cs l)
    (hclk : s0.clock = eff)
    (hslot : SlotSome mem s0 slot row)
    (hss : row.state = .SynSent)
    (hsent : row.send.iss.val < row.send.max.val)
    (hwake : row.timers.wake.val ≤ eff.val ∧ row.timers.wake < seq.FAR)
    (hinputs : TcpLayerTopTimersTickRtoOk.TickRecordInputsCs deviceMtu laws config key cookieKey cs slot row eff) :
    ∃ closed after current events cs',
      Tcp.tick_row_for_take mem s0 slot eff = ok (closed, after) ∧
      TickFrame mem s0 after slot ∧
      SlotSome mem after slot current ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ events)) cs' (tcpCookieTags cookieKey) ∧
      RowsInvPlus mem laws config key cookieKey deviceMtu after cs' (l ++ events) ∧
      NotBeforeInv deviceMtu mem laws after cs' (l ++ events) ∧
      DueInv deviceMtu mem laws after cs' (l ++ events) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val events ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events eff.val eff.val ∧
      SynSentDueTickOutcome row eff closed current := by
  subst hclk
  have hRows := hRowsPlus.1
  have hRec := hRowsPlus.2
  have hdue : TcpLayerTopTimersTickEarly.TickDue row s0.clock := Or.inl ⟨hwake.1, hwake.2⟩
  have hinv := TcpLayerTopTimersTickSlot.slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hNB hDue hslot
  have hft : HasFourTuple row.state := by rw [hss]; trivial
  have hunaEq : row.send.una = row.send.iss := (hinv.syn_una_iss_sync hft).1 (Or.inl hss)
  have houtstanding : row.send.una.val < row.send.max.val := by rw [hunaEq]; exact hsent
  have hnotTw : ¬ TcpLayerTopTimersTickReturnRun.TwDue row s0.clock := by
    intro htw; have := htw.1; rw [hss] at this; cases this
  have noOrphan : TcpEffect.isFinWait2Due row s0.clock ≠ true :=
    TcpEffect.not_fin_wait_2_due_of_state (fun waiting => conn.State.noConfusion (hss.symm.trans waiting))
  obtain ⟨row1, back, closed, after, hrun0, hmut, htick, hdirect⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s0 s0.clock hinv hslot hdue
  have hrun_bumped : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if s0.clock > row.now then s0.clock else row.now } s0.clock = ok row1 :=
    (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ row s0.clock).trans hrun0
  have hle_now : row.now.val ≤ s0.clock.val := hinv.row_now_le
  have hpre : TcpLayerTopTimersTickReturnRun.RunPre row := TcpLayerTopHandshakeSynSentDuePlus.runPre_of_slotInv hinv hft
  by_cases hidle : (row.user_timeout_at.val ≤ s0.clock.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      TcpLayerTopTimersTickRow.idleUtAtFar row s0.clock
  · -- Branch 1: idle / user-timeout close (`closed = true`).
    obtain ⟨hcl_true, out, events, kept, atNow, _, cs', reads', rows', nb', due', off, onTime'⟩ :=
      TcpLayerTopTimersTickCloseIdle.tick_row_out_close_with_timing
        hR hRows hNB hDue hRel rfl hslot (Or.inr (Or.inr ⟨⟨hwake.1, hwake.2⟩, hnotTw,
          TcpEffect.not_fin_wait_2_due_of_state (by
            change row.state ≠ .FinWait2
            rw [hss]
            exact conn.State.noConfusion), ⟨Or.inl hidle, fun _ _ hsr _ _ => by rw [hss] at hsr; cases hsr⟩⟩)) htick
    obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := id out
    have hstClosed : cur.state = .Closed := closedIff.mp hcl_true
    subst hcl_true
    have hrec' : RecordsInv deviceMtu laws after cs' :=
      recordsInv_out_gone hRec hslot out
        (fun r hr => by rw [TcpLayerTopHandshakeSynSentDuePlus.slot_row_eq hr currentSlot, hstClosed]; exact id) off
    have hplus' : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h :=
      ⟨kept.kept, kept.clock_inv, kept.host_queue,
        ⟨cs', reads', ⟨rows', hrec'⟩, nb', due'⟩, kept.only_logged, kept.opened⟩
    exact ⟨true, after, cur, events, cs', htick, frame, currentSlot, hplus', reads',
      ⟨rows', hrec'⟩, nb', due', atNow, onTime', .closed cur hstClosed⟩
  · have hnoIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row s0.clock :=
      ⟨fun x => hidle (Or.inl x), fun x => hidle (Or.inr x),
        TcpLayerTopTimersTickRow.not_keepAliveAbortDue_of_slot_not_eligible hNB hslot
          (by simp [TcpEffect.KeepAliveEligible, show row.incarnation.state = .SynSent from hss])⟩
    by_cases hret : row.timers.retransmit.val ≤ s0.clock.val ∧
        row.timers.retransmit.val < seq.FAR.val
    · by_cases hr2 : RtoR2Hit row s0.clock
      · -- Branch 2: R2 active abort (`closed = true`).
        have hnsr : ¬ (row.state = .SynReceived ∧
            TcpLayerReturnsToListen.returnsToListen row = true) := by
          rintro ⟨hsr, _⟩; rw [hss] at hsr; cases hsr
        obtain ⟨out, events, kept, atNow, _, cs', reads', rows', nb', due', off, onTime'⟩ :=
          TcpLayerTopTimersTickCloseR2.tick_row_out_r2_with_timing_cs
            hR hRows hNB hDue hRel rfl hslot ⟨hwake.1, hwake.2⟩ ⟨hnoIdle.1, hnoIdle.2.1⟩ hret houtstanding hr2
            (hinputs.2.1 hft houtstanding hr2).2 hnsr htick
        obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := id out
        obtain ⟨_, _, _, _, _, _, hrow1Cl, _, _⟩ :=
          TcpLayerTopTimersTickCloseR2.tick_row_r2_rel_with_timing_cs
            hRel hR hRows hNB hDue rfl hslot hmut hrun_bumped ⟨hwake.1, hwake.2⟩ ⟨hnoIdle.1, hnoIdle.2.1⟩
            hret houtstanding hr2 (hinputs.2.1 hft houtstanding hr2).2 hnsr
        have hcl_true : closed = true := by
          rw [hdirect.1, hrow1Cl]; rfl
        have hstCl : cur.state = .Closed := closedIff.mp hcl_true
        subst hcl_true
        have hrec' : RecordsInv deviceMtu laws after cs' :=
          recordsInv_out_gone hRec hslot out
            (fun r hr => by rw [TcpLayerTopHandshakeSynSentDuePlus.slot_row_eq hr currentSlot, hstCl]; exact id) off
        have hplus' : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h :=
          ⟨kept.kept, kept.clock_inv, kept.host_queue,
            ⟨cs', reads', ⟨rows', hrec'⟩, nb', due'⟩, kept.only_logged, kept.opened⟩
        exact ⟨true, after, cur, events, cs', htick, frame, currentSlot, hplus', reads',
          ⟨rows', hrec'⟩, nb', due', atNow, onTime', .closed cur hstCl⟩
      · -- Branch 3: RTO backoff (stays `.SynSent`).
        have hbranch : TickRtoBackoff row s0.clock :=
          { time_wait_not_due := hnotTw, wake_due := ⟨hwake.1, hwake.2⟩, idle_kept := hnoIdle,
            retransmit_due := hret, outstanding := houtstanding, r2_not_hit := hr2,
            orphan_not_due := TcpEffect.not_fin_wait_2_due_of_state (by
          change row.state ≠ .FinWait2
          rw [hss]
          exact conn.State.noConfusion) }
        obtain ⟨inc, hlast, matched, _⟩ :=
          TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows hslot hft
        obtain ⟨init, hcs_last⟩ := List.getLast?_eq_some_iff.mp hlast
        have hrange : TimerResentRange row inc := (hinputs.1 hbranch init inc hcs_last).1
        have hretry : BackoffRetry (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc row s0.clock :=
          (hinputs.1 hbranch init inc hcs_last).2
        let nm := slotRecordId slot row
        let es := rtoEntries inc row row1.congestion s0.clock
        let evs := es.map (closeEv nm inc.pair)
        let tags := es.map (TcpLayerTopTimersTickReads.tickTag inc.pair)
        let afterInc := Inc.appendOwn inc (es.map Ev.entry)
        let records := TcpLayerTopTimersTickReads.csAppend cs nm init inc (es.map Ev.entry)
        let installed : Tcp M Bf Rn Rw Ow :=
          TcpLayerTickRowForTake.raiseFlags row1 { s0 with rows := back (some row1) }
        obtain ⟨backoffValues, backoffRun⟩ :=
          tick_rto_shape
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            hinv rfl hbranch hrun0
        have hk := backoffRun.idle.kept
        have hut_r1 : row1.user_timeout_at = backoffValues.idle_row.user_timeout_at :=
          (backoffRun.idle.unchanged (fun h => by
            have hsr := ((TcpEffect.halfOpenPassive_iff _).mp h.1).1
            have hstI := (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).state
            change backoffValues.idle_row.state = .SynReceived at hsr
            rw [hstI, hss] at hsr; cases hsr)).2.1
        have hack_s := backoffRun.ack_settled
        have hpers_s := backoffRun.persist_settled
        have hrow1_tail := backoffRun.result_row
        have hrt_val := backoffRun.effects.retry_deadline
        have hrto_val := backoffRun.effects.rto_doubled
        have fields := backoffRun.effects.host
        have keptParts := backoffRun.effects.preserved
        have hstate : row1.state = row.state := keptParts .state (by decide)
        have hstSs : row1.state = .SynSent := hstate.trans hss
        have hlive : row.state ≠ .Closed := TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft hft
        have hnamed : nm ∈ names (toHostLog l) := matched.in_names
        have hmember : inc ∈ cs nm := by rw [hcs_last]; simp
        have hvalid := (hR.1 nm hnamed).2.2.2.2.2.2.2.2 inc hmember
        have hsamples : RttSamplesOk inc.agreed (entries inc.log) := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sampleRule, _⟩ := hvalid
          exact sampleRule
        have holdTimes := hRel.clock_inv.host_time_le
        have htimed := TcpLayerTopTimersTickShared.ev_time_le_of_recReads (hR.1 nm hnamed)
          (fun ev found ta eq => holdTimes _ (TcpLayerTopRecoverable.mem_subLog found) ta eq)
          inc hmember
        have hresent := resent_by_timer_of_range matched hft (hpre.iss hft) houtstanding
          hpre.diff hrange
        have holdRec : RowRecords deviceMtu (runsLaw laws) row inc := (hRec.records slot row hslot).last inc hlast
        obtain ⟨hest_false, _, hproto_eq⟩ :=
          synSent_backoff_proto_eq matched holdRec.2.1 hss hsent row1.congestion s0.clock
        obtain ⟨validAfter, _, matchAfter, containsAfter⟩ :=
          row_matches_backoff hinv matched hbranch hrun0 hsamples hvalid htimed hresent hretry
            (fun he => by rw [hest_false] at he; cases he)
            (fun he => by rw [hest_false] at he; cases he)
            (TcpLayerTopNoWireClose.no_wire_close_of_hostReads hR hRel.only_logged matched.in_names hmember)
        have hhostRead : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
            (toHostLog (l ++ evs)) records (tcpCookieTags cookieKey) :=
          host_reads_backoff hR hnamed hcs_last holdTimes matched.not_ended
            hRows.handOffs_complete validAfter
        have hactual : TcpLayerTickRowForTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row s0.clock row1 := by
          simp only [TcpLayerTickRowForTake.TickRun, show (row.timers.wake.val ≤ s0.clock.val ∧
            row.timers.wake.val < seq.FAR.val) ∨ (s0.clock = seq.FAR ∧ row.incarnation.tw_at_far = true)
            from Or.inl ⟨hwake.1, hwake.2⟩, ↓reduceIte]
          exact hrun_bumped
        have hliveResult : TcpLayerTickRowForTake.stateClosed row.state = false := by
          rw [hss]; rfl
        have hselectedTick : Tcp.tick_row_for_take mem s0 slot s0.clock = ok (false, installed) := by
          rw [TcpLayerTickRowForTake.tick_row_for_take_spec mem s0 slot s0.clock row row1 back
            hmut hactual,
            show row1.incarnation.state = _ from hstate]
          simp only [Bool.false_eq_true, ↓reduceIte, hliveResult, installed]
        obtain ⟨hcl_eq, hinsta_eq⟩ := Prod.mk.inj (ok_inj (htick.symm.trans hselectedTick))
        subst hcl_eq; subst hinsta_eq
        obtain ⟨_, hframe, currentSlot, reportFlags, adviceFlags, step⟩ :=
          slot_step_backoff hinv hslot hmut hcs_last hbranch hrun0 hselectedTick
        have update := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) hmut
        have goodSlot := slot_inv_backoff hinv hbranch
          (fun _ far => hbranch.retransmit_due.2.ne (congrArg UScalar.val (holdRec.1.una_since_far hft (.inl hbranch.outstanding) far)))
          hrun0 reportFlags adviceFlags step matchAfter
        obtain ⟨_, _, _, pending, _⟩ := hRel.host_queue.pending_reports_match
        obtain ⟨pendingAfter, reportsAfter⟩ := backoff_reports fields (pending slot row hslot)
        have facts : ∀ e ∈ es,
            let x := closeEv nm inc.pair e
            let tag := TcpLayerTopTimersTickReads.tickTag inc.pair e
            x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧ x.time = some s0.clock.val ∧
            tag.ev.isOpen = false ∧ tag.ev.time = some s0.clock.val ∧
            ∀ owed, owedStep owed x = some owed := by
          intro e found
          change e ∈ rtoEntries inc row row1.congestion s0.clock at found
          rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
        have quiet : ∀ x ∈ evs,
            x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧ x.time = some s0.clock.val ∧
            ∀ owed, owedStep owed x = some owed := by
          intro x found
          obtain ⟨entry, member, rfl⟩ := (List.mem_map (f := closeEv nm inc.pair)).1 found
          obtain ⟨a, b, c, d, time, _, _, owed⟩ := facts entry member
          exact ⟨a, b, c, d, time, owed⟩
        have tagQuiet : ∀ x ∈ tags, x.ev.isOpen = false ∧ x.ev.time = some s0.clock.val := by
          intro x found
          obtain ⟨entry, member, rfl⟩ :=
            (List.mem_map (f := TcpLayerTopTimersTickReads.tickTag inc.pair)).1 found
          obtain ⟨_, _, _, _, _, openCall, time, _⟩ := facts entry member
          exact ⟨openCall, time⟩
        have hnewRec : RowRecords deviceMtu (runsLaw laws) row1 afterInc :=
          rowRecords_synSent_rto_backoff hinv matched holdRec hss hsent hbranch hrun0
            hretry containsAfter
        have hrec_nm : records (slotRecordId slot row) = init ++ [afterInc] := step.cs'_nm
        have hlastRec1 : LastRecords deviceMtu (runsLaw laws) row1 (records (slotRecordId slot row1)) := by
          rw [recordId_of_generation fields.generation_eq, hrec_nm]
          have holdRetry : TcpLayerPathRetry.RowRetry (runsLaw laws) row (init ++ [inc]) := by
            simpa only [hcs_last] using (hRec.records slot row hslot).retry
          exact LastRecords.snoc hnewRec
            (fun _ waiting => by rw [hstSs] at waiting; cases waiting)
            (TcpLayerPathRetry.retry_rto_backoff hinv hbranch hrun0 holdRetry)
            (expiry := TcpLayerTopTimersTickRtoRmiLog.syn_expiry_backoff
              ((hRec.records slot row hslot).expiry inc hlast) hlive
              (fun listening => by rw [hss] at listening; cases listening)
              (by rw [appendOwn_entries, entries_map_entry]; rfl) rfl
              (fun far => hbranch.retransmit_due.2.ne (congrArg UScalar.val far))
              hbranch.retransmit_due.1 (matchAfter.rto_sync (by rw [hstate]; exact hft)).1 hrt_val)
        have framed : TcpTopRel mem laws config key cookieKey deviceMtu installed (l ++ evs) h ∧
            ∃ cs',
              HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
                (toHostLog (l ++ evs)) cs' (tcpCookieTags cookieKey) ∧
              RowsInv mem laws config key cookieKey deviceMtu installed cs' (l ++ evs) ∧
              NotBeforeInv deviceMtu mem laws installed cs' (l ++ evs) ∧
              DueInv deviceMtu mem laws installed cs' (l ++ evs) ∧
              (∀ n, n ≠ slotRecordId slot row → cs' n = cs n) ∧ cs' = records := by
          refine TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log (xs := tags)
            (timer := TcpLayerTopTimersTickRtoRmiLog.backoff_timer hft)
            (recordsFit := fun cs' => cs' = records)
            (quiet := fun x found => CallsEv.sizeQuiet_of_below_nil (quiet x found).1)
            (receiveQuiet := fun x found => CallsEv.receiveQuiet_of_above_nil (quiet x found).2.1)
            (stillReopen := fun _ => fields.reopen_eq)
            (ordinary := TcpLayerTopTimersTickCloseLog.closeEvs_no_handoff TcpLayerTopTimersTickRtoRmiLog.backoff_no_handoff)
            (way := TcpLayerTopTimersTickCloseLog.closeEvs_oneWay TcpLayerTopTimersTickRtoRmiLog.backoff_oneWay)
            (hdtw := fun _ _ _ _ le => ⟨fun _ => le.trans_lt (backoffRun.effects.later hRel.clock_inv.clock_lt_far),
              .of_ne (by rw [hstSs]; intro h0; cases h0)⟩)
            hRel hslot update
            TcpLayerTopTimersTickHost.raiseFlags_ro TcpLayerTopTimersTickHost.raiseFlags_ao
            fields.generation_eq (keptParts .ends (by decide)) (keptParts .bound (by decide))
            (Or.inl fields.reset_eq) hlive (Or.inl hstate)
            (fun _ bit => ⟨hlive, fields.deferred_of bit⟩)
            (TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs nm inc.pair es)
            (TcpLayerTopTimersTickCloseLog.closeEvs_only_logged (by
              intro e found
              rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> rfl))
            (fun x found => (tagQuiet x found).1) (fun x found => (tagQuiet x found).2)
            (TcpLayerTopTimersTickFrameLog.SlotLogObservation.silent hRel.kept (fun x found => by obtain ⟨a, b, c, d, _⟩ := quiet x found; exact ⟨a, b, c, d⟩))
            (fun x found => (quiet x found).2.2.2.2.1)
            (fun _ owed x found => (quiet x found).2.2.2.2.2 owed)
            reportsAfter pendingAfter hR hRows hNB hDue ?_
          intro _
          refine ⟨records, afterInc, hhostRead, step.cs'_other, ?_, ?_, ?_, ?_, goodSlot,
            (fun impossible _ => (hlive (hstate.symm.trans impossible)).elim),
            (fun _ => matchAfter), rfl⟩
          · exact ⟨_, _, step.cs_nm, step.cs'_nm, step.start_eq, step.pair_eq,
                step.carried_eq, step.agreed_eq⟩
          · exact hRows.reopen_no_syn_data nm hnamed inc hmember
          · intro listening
            have ended := TcpLayerTopTimersTickEcnShape.ended_of_nextStart_listen
              afterInc.toConn listening
            change TcpProtoSpec.ended afterInc.proto = true at ended
            rw [hproto_eq, matched.not_ended] at ended
            cases ended
          · rw [hproto_eq]
            exact hRows.all_syns_ws nm hnamed inc hmember
        obtain ⟨kept, chosen, reads', rows', nb', due', off, rfl⟩ := framed
        have hrec' : RecordsInv deviceMtu laws installed records :=
          recordsInv_of_slotUpdate hRec update hslot off (fun _ => hlastRec1)
            (ends := fun _ => .of_four (by rw [hstSs]; trivial))
        have atNow : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At s0.clock.val evs :=
          TcpLayerTopTimersTickShared.at_of_time_list _ (fun x found => (quiet x found).2.2.2.2.1)
        have own : ∀ e ∈ evs, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e :=
          fun x found => ⟨(quiet x found).1, (quiet x found).2.1⟩
        have logEq : afterInc.proto = cwOpt (!TcpLayerTopTimersTickRtoShape.rtoProbe row && ectEver inc.proto) s0.clock.val inc.proto := by
          change proj (entries (Inc.appendOwn inc ((rtoEntries inc row row1.congestion s0.clock).map Ev.entry)).log) = _
          rw [appendOwn_entries, entries_map_entry, rtoEntries, proj_backoff]
          rfl
        have onTime' : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l evs s0.clock.val s0.clock.val :=
          (onTime_backoff_of_step hRel hR hRows kept reads' rows' step update.clock hlive hstate
            logEq atNow own
            (fun _ found t feedback same => by
              obtain ⟨x, _, rfl⟩ := List.mem_map.1 found
              cases x <;> simp [TcpLayerTopTimersTickCloseLog.closeEv] at same)).2.2
        have hnowEq : row1.now = s0.clock := fields.clock_eq
        have hendsEq : row1.ends = row.ends := keptParts .ends (by decide)
        have hsent1 : row1.send.iss.val < row1.send.max.val := by
          have hissEq : row1.send.iss = row.send.iss := keptParts .sendIss (by decide)
          have hmaxEq : row1.send.max = row.send.max := keptParts .sendMax (by decide)
          rw [hissEq, hmaxEq]; exact hsent
        have hrtoGt : row1.timers.retransmit = seq.FAR ∨ s0.clock.val < row1.timers.retransmit.val := by
          have hrto_lo : 1000 ≤ row.rtt.rto.val := hpre.rto_lo
          have hpos : 0 < row1.rtt.rto.val := by rw [hrto_val]; omega
          by_cases hltF : s0.clock.val + row1.rtt.rto.val < seq.FAR.val
          · right; rw [hrt_val, Nat.min_eq_left (Nat.le_of_lt hltF)]; omega
          · left; apply UScalar.eq_of_val_eq; rw [hrt_val, Nat.min_eq_right (Nat.le_of_not_lt hltF)]
        have hackGt : row1.timers.ack = seq.FAR ∨ s0.clock.val < row1.timers.ack.val := by
          have h1 : row1.timers.ack = backoffValues.ack_at := by rw [hrow1_tail]
          rw [h1]
          split at hack_s
          · exact Or.inl hack_s.2
          · rename_i hna
            rw [hack_s.2]
            exact far_or_gt_of_not_due hna
        have htwFar : row1.timers.time_wait = seq.FAR :=
          (nb'.time_wait_only slot row1 currentSlot (by unfold ClosingTimerInactive; rw [hstSs]; simp)).1
        have hpersGt : row1.timers.persist = seq.FAR ∨ s0.clock.val < row1.timers.persist.val := by
          have h1 : row1.timers.persist = backoffValues.persist_at := by rw [hrow1_tail]
          have hr2st : backoffValues.retransmit_row.state = .SynSent := by
            have : row1.state = backoffValues.retransmit_row.state := by rw [hrow1_tail]
            rw [← this, hstSs]
          rw [h1]
          split at hpers_s
          · exact Or.inl hpers_s
          · rename_i hnp
            rw [hpers_s]
            apply far_or_gt_of_not_due
            intro hdueP
            exact hnp ⟨hdueP, Or.inr (Or.inr (Or.inl hr2st))⟩
        have hut_eq : row1.user_timeout_at = row.user_timeout_at := by
          rw [hut_r1]
          exact idleKept_user_timeout_at houtstanding
            (fun hon => (hinv.idle_deadlines_exact.2.2.2.1 hon).2) hk
        have hidleGt : row1.timers.idle = seq.FAR ∨ s0.clock.val < row1.timers.idle.val :=
          synSent_idle_not_due_after nb' currentSlot hstSs hnoIdle hut_eq
        have hnotWake : ¬ (row1.timers.wake.val ≤ s0.clock.val ∧ row1.timers.wake < seq.FAR) :=
          synSent_stay_not_due_of_timers (nb'.timers_wake_eq slot row1 currentSlot)
            hrtoGt hackGt htwFar hpersGt hidleGt
        have hnotFar : ¬ (s0.clock = seq.FAR ∧ row1.incarnation.tw_at_far = true) := by
          intro hf
          have htf : row1.incarnation.tw_at_far = false :=
            (nb'.time_wait_only slot row1 currentSlot (by unfold ClosingTimerInactive; rw [hstSs]; simp)).2
          rw [htf] at hf; cases hf.2
        have hplus' : TcpTopInvPlus mem laws config key cookieKey deviceMtu installed (l ++ evs) h :=
          ⟨kept.kept, kept.clock_inv, kept.host_queue,
            ⟨records, reads', ⟨rows', hrec'⟩, nb', due'⟩, kept.only_logged, kept.opened⟩
        exact ⟨false, installed, row1, evs, records, hselectedTick, hframe, currentSlot,
          hplus', reads', ⟨rows', hrec'⟩, nb', due', atNow, onTime',
          .synSent row1 hstSs hnowEq hsent1 hendsEq hnotWake hnotFar⟩
    · -- Branch 4: Calm tick (stays `.SynSent`, logs `[]`).
      have hcalm : TcpLayerTopTimersTickCalm.TickCalm
          { row with now := if s0.clock > row.now then s0.clock else row.now } s0.clock := by
        exact ⟨hnotTw, (fun _ => ⟨hnoIdle.1, hnoIdle.2.1, hnoIdle.2.2, hret⟩), noOrphan⟩
      obtain ⟨out, kept, rows', nb', due'⟩ :=
        TcpLayerTopTimersTickRelCalm.tick_row_out_calm_with_records
          hRel hR hRows hNB hDue rfl hslot hdue hcalm htick
      obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := id out
      have hle_b : row.now.val ≤ (if s0.clock > row.now then s0.clock else row.now).val := by
        split
        · rename_i hg; have : row.now.val < s0.clock.val := hg; omega
        · exact le_refl _
      have hclkB : (if s0.clock > row.now then s0.clock else row.now).val ≤ s0.clock.val := by
        split
        · exact le_refl _
        · exact hle_now
      obtain ⟨_, hstEq, hgenEq, hendsEq, _, _, _, _, _, _⟩ :=
        TcpLayerTopTimersTickCalm.slotInv_tick_calm _ _ _ _
          (TcpLayerTopTimersTickNow.slotInv_now_bump hinv hle_b hclkB) hft rfl hcalm hrun_bumped
      have hcurEq : cur = row1 := by
        have hafterEq := hdirect.2
        obtain ⟨_, hrowsB⟩ := laws.rows.2.1 s0.rows slot row back hmut row1
        obtain ⟨_, _, _, hreadC⟩ := currentSlot
        rw [hafterEq] at hreadC
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row1)) slot = ok (some cur) at hreadC
        rw [hrowsB slot, ite_eq_left rfl] at hreadC
        exact (Option.some.inj (ok_inj hreadC)).symm
      subst cur
      have hstSs : row1.state = .SynSent := hstEq.trans hss
      have hclosedF : closed = false := by
        cases closed with
        | false => rfl
        | true => have := closedIff.mp rfl; rw [hstSs] at this; cases this
      subst hclosedF
      have hnowB : (if row.now.val < s0.clock.val then s0.clock else row.now) = s0.clock := by
        split
        · rfl
        · rename_i hn; exact UScalar.eq_of_val_eq (by omega)
      have hspec := TcpLayerTopTimersTickRto.output_tick_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row s0.clock hpre.iss hpre.una hpre.diff hpre.mss hpre.cfg hpre.valid hpre.bounded
        hpre.rto_lo hpre.rto_hi hpre.idle_exact
      dsimp only at hspec; rw [hnowB] at hspec
      obtain ⟨row', htick', _, _, hwakeS⟩ := hspec
      have hr1eq : row1 = row' := ok_inj (hrun0.symm.trans htick')
      subst hr1eq
      obtain ⟨clI, rowI, hidl, _, hcf⟩ := hwakeS.2
        ⟨TcpEffect.tickWakeDue_iff.mpr (Or.inl ⟨hwake.1, hwake.2⟩), hnotTw, noOrphan⟩
      obtain ⟨rI', hI'⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept_of
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ ({ row with now := s0.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        s0.clock hpre.iss hpre.idle_exact hnoIdle
      have hpairI : (clI, rowI) = (false, rI') := ok_inj (hidl.symm.trans hI')
      have hclI : clI = false := (Prod.mk.inj hpairI).1
      have hrI : rowI = rI' := (Prod.mk.inj hpairI).2
      subst hclI; subst hrI
      obtain ⟨hk, _⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ ({ row with now := s0.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        rowI s0.clock hpre.iss hpre.idle_exact hI'
      have keptIdleFields := TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
      obtain ⟨row2, hstep, a', at', pt', wt', hack_s, hpers_s, _, hrow1_tail⟩ := hcf rfl
      have hnoRtoI : ¬ (rowI.timers.retransmit.val ≤ s0.clock.val ∧
          rowI.timers.retransmit.val < seq.FAR.val) := by rw [keptIdleFields.timers_retransmit]; exact hret
      have hrow2Eq : row2 = rowI := by
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnoRtoI)] at hstep; exact hstep
      subst row2
      have hrec' : RecordsInv deviceMtu laws after cs :=
        recordsInv_of_tickFrame hRec frame hslot currentSlot (fun _ _ => rfl)
          (fun old => by
            rw [recordId_of_generation hgenEq]
            exact lastRecords_synSent_calm_tick old hss hstSs hle_now hk hack_s hrow1_tail
              (by split at hpers_s <;> simp [hpers_s]))
          (ends := fun _ => .of_four (by rw [hstSs]; trivial))
      have hnowEq : row1.now = s0.clock := by
        rw [hrow1_tail]; change rowI.now = s0.clock; exact idleKept_now hk
      have hsent1 : row1.send.iss.val < row1.send.max.val := by
        have hsendEq : row1.send = row.send := by rw [hrow1_tail]; exact keptIdleFields.send
        rw [hsendEq]; exact hsent
      have hrtoGt : row1.timers.retransmit = seq.FAR ∨ s0.clock.val < row1.timers.retransmit.val := by
        have hrtEq : row1.timers.retransmit = row.timers.retransmit := by rw [hrow1_tail]; exact keptIdleFields.timers_retransmit
        rw [hrtEq]; exact far_or_gt_of_not_due hret
      have hackGt : row1.timers.ack = seq.FAR ∨ s0.clock.val < row1.timers.ack.val := by
        have h1 : row1.timers.ack = at' := by rw [hrow1_tail]
        rw [h1]
        split at hack_s
        · exact Or.inl hack_s.2
        · rename_i hna; rw [hack_s.2]; exact far_or_gt_of_not_due hna
      have htwFar : row1.timers.time_wait = seq.FAR :=
        (nb'.time_wait_only slot row1 currentSlot (by unfold ClosingTimerInactive; rw [hstSs]; simp)).1
      have hpersGt : row1.timers.persist = seq.FAR ∨ s0.clock.val < row1.timers.persist.val := by
        have h1 : row1.timers.persist = pt' := by rw [hrow1_tail]
        have hrIst : rowI.state = .SynSent := keptIdleFields.state.trans hss
        rw [h1]
        split at hpers_s
        · exact Or.inl hpers_s
        · rename_i hnp; rw [hpers_s]
          exact far_or_gt_of_not_due (fun hdp => hnp ⟨hdp, Or.inr (Or.inr (Or.inl hrIst))⟩)
      have hut_eq : row1.user_timeout_at = row.user_timeout_at := by
        rw [hrow1_tail]; change rowI.user_timeout_at = row.user_timeout_at
        exact idleKept_user_timeout_at houtstanding
          (fun hon => (hinv.idle_deadlines_exact.2.2.2.1 hon).2) hk
      have hidleGt : row1.timers.idle = seq.FAR ∨ s0.clock.val < row1.timers.idle.val :=
        synSent_idle_not_due_after nb' currentSlot hstSs hnoIdle hut_eq
      have hnotWake : ¬ (row1.timers.wake.val ≤ s0.clock.val ∧ row1.timers.wake < seq.FAR) :=
        synSent_stay_not_due_of_timers (nb'.timers_wake_eq slot row1 currentSlot)
          hrtoGt hackGt htwFar hpersGt hidleGt
      have hnotFar : ¬ (s0.clock = seq.FAR ∧ row1.incarnation.tw_at_far = true) := by
        intro hf
        have htf : row1.incarnation.tw_at_far = false :=
          (nb'.time_wait_only slot row1 currentSlot (by unfold ClosingTimerInactive; rw [hstSs]; simp)).2
        rw [htf] at hf; cases hf.2
      have hplus' : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ []) h := by
        simpa only [List.append_nil] using
          (⟨kept.kept, kept.clock_inv, kept.host_queue,
            ⟨cs, hR, ⟨rows', hrec'⟩, nb', due'⟩, kept.only_logged, kept.opened⟩ :
            TcpTopInvPlus mem laws config key cookieKey deviceMtu after l h)
      exact ⟨false, after, row1, [], cs, htick, frame, currentSlot, hplus',
        by simpa only [List.append_nil] using hR,
        ⟨by simpa only [List.append_nil] using rows', hrec'⟩,
        by simpa only [List.append_nil] using nb',
        by simpa only [List.append_nil] using due',
        fun _ h0 => absurd h0 List.not_mem_nil,
        fun hr => by simpa only [List.append_nil] using hr,
        .synSent row1 hstSs hnowEq hsent1 hendsEq hnotWake hnotFar⟩

#print axioms synSent_due_tick_plus

end TcpLayerTopHandshakeSynSentDuePlus
