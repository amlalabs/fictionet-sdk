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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrival.Inputs.TimeWaitDueListener
import TcpLayer.Lemmas.Close.Arrival.Route.ArriveCloseTransport
import TcpLayer.Lemmas.Close.Arrive.Closing.Due.Close.ClosingTickClosesIff
import TcpLayer.Lemmas.Close.Arrive.Closing.Due.Close.FinishClosingAfterClosingTick
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Idle.TickRowOutCloseWithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.R2.TickRowOutR2WithTiming
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.ArrivalDueTickRecords
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersChosen
open TcpLayerStepClock
open TcpLayerTopAssembly TcpLayerTopCloseArriveUntaken
open TcpLayerTickRowForTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopCloseArriveCommon TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArrivalRoute TcpLayerTopCloseArrivalInputs
open TcpLayerTopTimersTickRow (idleUtAtFar)
open TcpLayerTopTimersTickReturnRun (R2Hit)
open TcpLayerTopTimersTickRtoOk (TickDeferredDue TickHeldDeferred DeferredDeadlineDue TickDeferredReceipt)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingDueClose

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type}

/-- `ArriveObl` for a `CLOSING` or `LAST-ACK` arrival whose due tick closes the
selected row via `idle_due` (`user_timeout_at` reached or `idleUtAtFar`). -/
theorem arrive_closing_due_idle_close
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} (rel : TcpTopRel mem laws config key cookieKey s l h)
    (total : PrepareTotal mem laws config key cookieKey)
    (offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key cookieKey s l b i row hasFin)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (wake : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val)
    (idle : ((row.user_timeout_at.val ≤ (effNow s now).val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      idleUtAtFar row (effNow s now)) ∨ TcpLayerTopTimersTickRow.KeepAliveAbortDue row (effNow s now))
    [noCookie : NoCookieKey cookieKey] :
    ArriveObl mem laws config key cookieKey s l h now b := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have phase : IsPhase3Arrival mem s b :=
    ⟨i, row, hasFin, selected.target, .inl (by rcases state with h0 | h0 <;> rw [h0] <;> trivial)⟩
  refine arrive_close_transport now b rel phase fun unicast => ?_
  obtain ⟨net, bytes, sy, ce, rows, startRel, observed, startTarget, publicRun⟩ :=
    closing_public_take_general now b rel selected.target state unicast
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  have effEq : effNow start now = effNow s now := rfl
  have ⟨_, _, _, _, _, _, _, _, _, dec0, _, _, startFind, startSlot, _⟩ := observed
  obtain ⟨_, reads, startRows, notBefore, dueBefore⟩ := startRel.witness
  let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > start.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  obtain ⟨step, sameRows, sameClock, clockTime, steppedRel, steppedReads,
    steppedRows, steppedNotBefore, steppedDue, atClock, onTimeClock⟩ :=
      TcpLayerTopTimersReset.step_clock_rel_with_reads now startRel reads startRows notBefore dueBefore
  have steppedSlot : SlotSome mem (stepped start now) i row := by
    unfold SlotSome
    rw [show (stepped start now).rows = start.rows from sameRows]
    exact startSlot
  have notTw : ¬ TcpLayerTopTimersTickReturnRun.TwDue row (stepped start now).clock := by
    rintro ⟨htw, _⟩
    rcases state with h0 | h0 <;> rw [h0] at htw <;> cases htw
  obtain ⟨closed, after, tickRun⟩ :=
    closing_tick_for_take_exists steppedRel steppedSlot state (effNow start now)
  have closedTrue : closed = true :=
    (closing_tick_closes_iff steppedRel steppedSlot state tickRun).mpr
      ⟨wake, .inl idle⟩
  subst closedTrue
  have tickAtClock : Tcp.tick_row_for_take mem (stepped start now) i (stepped start now).clock =
      ok (true, after) := by
    rwa [sameClock]
  have wakeClock : row.timers.wake.val ≤ (stepped start now).clock.val ∧
      row.timers.wake.val < seq.FAR.val := by
    rw [sameClock, effEq]; exact wake
  have idleClock : ((row.user_timeout_at.val ≤ (stepped start now).clock.val ∧
      row.user_timeout_at.val < seq.FAR.val) ∨
      idleUtAtFar row (stepped start now).clock) ∨
      TcpLayerTopTimersTickRow.KeepAliveAbortDue row (stepped start now).clock := by
    rw [sameClock, effEq]; exact idle
  have noOrphan : TcpEffect.isFinWait2Due row (stepped start now).clock ≠ true :=
    TcpEffect.not_fin_wait_2_due_of_state (by
      change row.state ≠ .FinWait2
      rcases state with h0 | h0 <;> rw [h0] <;> exact conn.State.noConfusion)
  obtain ⟨_, out, tickEvents, kept, atTick, _, _, _, _, _, _, _, onTimeTick⟩ :=
    TcpLayerTopTimersTickCloseIdle.tick_row_out_close_with_timing
      steppedReads steppedRows steppedNotBefore steppedDue steppedRel rfl steppedSlot
      (Or.inr (Or.inr ⟨wakeClock, notTw, noOrphan, idleClock⟩)) tickAtClock
  obtain ⟨_, _, _, _, frame, _, current, currentSlot, closedIff, _⟩ := out
  have currentClosed : current.state = .Closed := closedIff.mp rfl
  rw [sameClock] at atTick onTimeTick
  rw [← clockTime] at atClock onTimeClock
  have guard := idle_close_control_guard startRel startSlot idle
  refine finish_closing_after_closing_tick rel (prepare_owed total now rel) offerRead state unicast startRel observed
    startTarget publicRun step tickRun frame currentSlot currentClosed
    (events := clockEvents ++ tickEvents)
    (by simpa only [List.append_assoc] using kept)
    (fun e member t timeOf =>
      (List.mem_append.mp member).elim (fun b0 => atClock e b0 t timeOf)
        (fun a0 => atTick e a0 t timeOf))
    (fun recoverable => by
      simpa only [List.append_assoc] using onTimeTick (onTimeClock recoverable))
    ?_
  intro proto' dg' src' dst' decoded' seg' _ addr' net' data' dec' segOf' _ noRst'
  rw [dec0] at dec'
  injection (Result.ok_injective dec') with sameDec
  subst sameDec
  exact closing_due_controlOnly (h := h) (proto := proto') startRel state guard
    addr' net' data' dec0 segOf' startFind startSlot noRst'

/-- `ArriveObl` for a `CLOSING` or `LAST-ACK` arrival whose due tick closes the
selected row via an outstanding R2 abort (`SND.UNA < SND.MAX ∧ R2Hit`). -/
theorem arrive_closing_due_r2_close
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} (rel : TcpTopRel mem laws config key cookieKey s l h)
    (total : PrepareTotal mem laws config key cookieKey)
    (offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key cookieKey s l b i row hasFin)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (wake : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val)
    (noIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row (effNow s now))
    (retransmit : row.timers.retransmit.val ≤ (effNow s now).val ∧
      row.timers.retransmit.val < seq.FAR.val)
    (outstanding : row.send.una.val < row.send.max.val)
    (reached : R2Hit row (effNow s now))
    (retry : TcpLayerTopTimersTickCloseR2.R2RetryMatches laws l i row (effNow s now))
    [noCookie : NoCookieKey cookieKey] :
    ArriveObl mem laws config key cookieKey s l h now b := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have phase : IsPhase3Arrival mem s b :=
    ⟨i, row, hasFin, selected.target, .inl (by rcases state with h0 | h0 <;> rw [h0] <;> trivial)⟩
  refine arrive_close_transport now b rel phase fun unicast => ?_
  obtain ⟨net, bytes, sy, ce, rows, startRel, observed, startTarget, publicRun⟩ :=
    closing_public_take_general now b rel selected.target state unicast
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  have effEq : effNow start now = effNow s now := rfl
  have ⟨_, _, _, _, _, _, _, _, _, dec0, _, _, startFind, startSlot, _⟩ := observed
  obtain ⟨_, reads, startRows, notBefore, dueBefore⟩ := startRel.witness
  let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > start.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  obtain ⟨step, sameRows, sameClock, clockTime, steppedRel, steppedReads,
    steppedRows, steppedNotBefore, steppedDue, atClock, onTimeClock⟩ :=
      TcpLayerTopTimersReset.step_clock_rel_with_reads now startRel reads startRows notBefore dueBefore
  have steppedSlot : SlotSome mem (stepped start now) i row := by
    unfold SlotSome
    rw [show (stepped start now).rows = start.rows from sameRows]
    exact startSlot
  obtain ⟨closed, after, tickRun⟩ :=
    closing_tick_for_take_exists steppedRel steppedSlot state (effNow start now)
  have closedTrue : closed = true :=
    (closing_tick_closes_iff steppedRel steppedSlot state tickRun).mpr
      ⟨wake, .inr (.inl ⟨noIdle, retransmit, outstanding, reached⟩)⟩
  subst closedTrue
  have tickAtClock : Tcp.tick_row_for_take mem (stepped start now) i (stepped start now).clock =
      ok (true, after) := by
    rwa [sameClock]
  have sameHost : toHostLog (l ++ clockEvents) = toHostLog l := by
    dsimp only [clockEvents]
    split <;> simp [toHostLog_append, toHostLog]
  have retryClocked : TcpLayerTopTimersTickCloseR2.R2RetryMatches laws (l ++ clockEvents) i row
      (stepped start now).clock := by
    rw [sameClock, effEq]
    exact r2RetryMatches_of_same_host sameHost retry
  have notSynRecv : ¬ (row.state = .SynReceived ∧
      TcpLayerReturnsToListen.returnsToListen row = true) := by
    rintro ⟨hsr, _⟩
    rcases state with h0 | h0 <;> rw [h0] at hsr <;> cases hsr
  have wakeClock : row.timers.wake.val ≤ (stepped start now).clock.val ∧
      row.timers.wake.val < seq.FAR.val := by
    rw [sameClock, effEq]; exact wake
  have noIdleClock : ¬ (row.user_timeout_at.val ≤ (stepped start now).clock.val ∧
      row.user_timeout_at.val < seq.FAR.val) ∧
      ¬ idleUtAtFar row (stepped start now).clock := by
    rw [sameClock, effEq]; exact ⟨noIdle.1, noIdle.2.1⟩
  have retransmitClock : row.timers.retransmit.val ≤ (stepped start now).clock.val ∧
      row.timers.retransmit.val < seq.FAR.val := by
    rw [sameClock, effEq]; exact retransmit
  have reachedClock : R2Hit row (stepped start now).clock := by
    rw [sameClock, effEq]; exact reached
  obtain ⟨out, tickEvents, kept, atTick, _, _, _, _, _, _, _, onTimeTick⟩ :=
    TcpLayerTopTimersTickCloseR2.tick_row_out_r2_with_timing
      steppedReads steppedRows steppedNotBefore steppedDue steppedRel rfl steppedSlot
      wakeClock noIdleClock retransmitClock outstanding reachedClock
      retryClocked notSynRecv tickAtClock
  obtain ⟨_, _, _, _, frame, _, current, currentSlot, closedIff, _⟩ := out
  have currentClosed : current.state = .Closed := closedIff.mp rfl
  rw [sameClock] at atTick onTimeTick
  rw [← clockTime] at atClock onTimeClock
  refine finish_closing_after_closing_tick rel (prepare_owed total now rel) offerRead state unicast startRel observed
    startTarget publicRun step tickRun frame currentSlot currentClosed
    (events := clockEvents ++ tickEvents)
    (by simpa only [List.append_assoc] using kept)
    (fun e member t timeOf =>
      (List.mem_append.mp member).elim (fun b0 => atClock e b0 t timeOf)
        (fun a0 => atTick e a0 t timeOf))
    (fun recoverable => by
      simpa only [List.append_assoc] using onTimeTick (onTimeClock recoverable))
    ?_
  intro proto' dg' src' dst' decoded' seg' _ addr' net' data' dec' segOf' _ noRst'
  rw [dec0] at dec'
  injection (Result.ok_injective dec') with sameDec
  subst sameDec
  exact closing_due_controlOnly (h := h) (proto := proto') startRel state (.inl outstanding)
    addr' net' data' dec0 segOf' startFind startSlot noRst'

/-- `ArriveObl` for **any** `LAST-ACK` arrival whose due tick closes the
selected row (`ClosingTickCloses row (effNow s now)`): since `lastAck_una_lt_max`
rules out `TickDeferredDue`, no `TickDeferredReceipt` or extra `controlOnly`
premise is needed. -/
theorem arrive_lastAck_due_closed
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} (rel : TcpTopRel mem laws config key cookieKey s l h)
    (total : PrepareTotal mem laws config key cookieKey)
    (offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key cookieKey s l b i row hasFin)
    (state : row.state = .LastAck)
    (closes : ClosingTickCloses row (effNow s now))
    (retry : R2Hit row (effNow s now) →
      TcpLayerTopTimersTickCloseR2.R2RetryMatches laws l i row (effNow s now))
    [noCookie : NoCookieKey cookieKey] :
    ArriveObl mem laws config key cookieKey s l h now b := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨wake, idle | ⟨noIdle, retransmit, outstanding, reached⟩ | ⟨defDue, _⟩⟩ := closes
  · exact arrive_closing_due_idle_close rel total offerRead selected (.inr state) wake idle
  · exact arrive_closing_due_r2_close rel total offerRead selected (.inr state)
      wake noIdle retransmit outstanding reached (retry reached)
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, slot, _⟩ := selected.target
    have notOut : ¬ row.send.una.val < row.send.max.val :=
      defDue.elim (fun d => d.no_outstanding) (fun d => d.1.1.no_outstanding)
    exact False.elim (notOut (lastAck_una_lt_max rel slot state))

/-- Unified `ArriveObl` for **any** `CLOSING` or `LAST-ACK` arrival whose due
tick closes the selected row (`ClosingTickCloses row (effNow s now)`):
- `idle_due` close and outstanding `R2Hit` close (`SND.UNA < SND.MAX`) are
  discharged unconditionally (using `retry` on R2);
- the waiting-deferred-first-send R2 close (`ClosingDeferredDue ∧ R2Hit`,
  possible only on `CLOSING` with `Fin::Queued` and `SND.UNA = SND.MAX`) uses
  `TickDeferredReceipt` (`unheld` or `heldExpiry`) for the tick's `TcpTopRel`
  step and `deferredControl` only when the reset ring is full and the incoming
  segment is non-`<RST>`. -/
theorem arrive_closing_due_closed
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} (rel : TcpTopRel mem laws config key cookieKey s l h)
    (total : PrepareTotal mem laws config key cookieKey)
    (offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key cookieKey s l b i row hasFin)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (closes : ClosingTickCloses row (effNow s now))
    (retry : R2Hit row (effNow s now) →
      TcpLayerTopTimersTickCloseR2.R2RetryMatches laws l i row (effNow s now))
    (deferred : TickDeferredReceipt laws config key cookieKey)
    (deferredControl : ClosingDeferredDue row (effNow s now) →
      R2Hit row (effNow s now) →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      (∀ proto dg net bytes decoded seg,
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
        arrive.seg_of decoded (Slice.len bytes) = ok seg →
        ((seg.flags &&& arrive.RST) != 0#u8) = false →
        (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).controlOnly l
          (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))))))
    [noCookie : NoCookieKey cookieKey] :
    ArriveObl mem laws config key cookieKey s l h now b := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨wake, idle | ⟨noIdle, retransmit, outstanding, reached⟩ | ⟨defDue, reached⟩⟩ := closes
  · exact arrive_closing_due_idle_close rel total offerRead selected state wake idle
  · exact arrive_closing_due_r2_close rel total offerRead selected state
      wake noIdle retransmit outstanding reached (retry reached)
  · have phase : IsPhase3Arrival mem s b :=
      ⟨i, row, hasFin, selected.target, .inl (by rcases state with h0 | h0 <;> rw [h0] <;> trivial)⟩
    refine arrive_close_transport now b rel phase fun unicast => ?_
    obtain ⟨net, bytes, sy, ce, rows, startRel, observed, startTarget, publicRun⟩ :=
      closing_public_take_general now b rel selected.target state unicast
    let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
    have effEq : effNow start now = effNow s now := rfl
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, startSlot, _⟩ := observed
    obtain ⟨cs, reads, startRows, notBefore, dueBefore⟩ := startRel.witness
    let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > start.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    obtain ⟨step, sameRows, sameClock, clockTime, steppedRel, steppedReads,
      steppedRows, steppedNotBefore, steppedDue, atClock, onTimeClock⟩ :=
        TcpLayerTopTimersReset.step_clock_rel_with_reads now startRel reads startRows notBefore dueBefore
    have steppedSlot : SlotSome mem (stepped start now) i row := by
      unfold SlotSome
      rw [show (stepped start now).rows = start.rows from sameRows]
      exact startSlot
    obtain ⟨closed, after, tickRun⟩ :=
      closing_tick_for_take_exists steppedRel steppedSlot state (effNow start now)
    have closedTrue : closed = true :=
      (closing_tick_closes_iff steppedRel steppedSlot state tickRun).mpr
        ⟨wake, .inr (.inr ⟨defDue, reached⟩)⟩
    subst closedTrue
    have tickAtClock : Tcp.tick_row_for_take mem (stepped start now) i (stepped start now).clock =
        ok (true, after) := by
      rwa [sameClock]
    have defReceipt :
        TickRowOut mem laws config key none (stepped start now) (l ++ clockEvents) h i row
          (stepped start now).clock true after ∧
        TcpLayerTopTimersTickRtoOk.TickRowRecords laws config key none after cs (l ++ clockEvents) h
          (slotRecordId i row) (stepped start now).clock := by
      rcases defDue with unheldDue | heldDue
      · have unheldClock : TickDeferredDue row (stepped start now).clock := by
          rw [sameClock, effEq]; exact unheldDue
        exact deferred.unheld (stepped start now) after cs (l ++ clockEvents) h i row true
          steppedRel steppedReads steppedRows steppedNotBefore steppedDue steppedSlot
          unheldClock tickAtClock
      · have heldClock : TickHeldDeferred row (stepped start now).clock ∧
            DeferredDeadlineDue row (stepped start now).clock := by
          rw [sameClock, effEq]; exact heldDue
        exact deferred.heldExpiry (stepped start now) after cs (l ++ clockEvents) h i row true
          steppedRel steppedReads steppedRows steppedNotBefore steppedDue steppedSlot
          heldClock tickAtClock
    obtain ⟨out, tickEvents, kept, atTick, _, _, _, _, _, _, _, onTimeTick⟩ := defReceipt
    obtain ⟨_, _, _, _, frame, _, current, currentSlot, closedIff, _⟩ := out
    have currentClosed : current.state = .Closed := closedIff.mp rfl
    rw [sameClock] at atTick onTimeTick
    rw [← clockTime] at atClock onTimeClock
    refine finish_closing_after_closing_tick rel (prepare_owed total now rel) offerRead state unicast startRel observed
      startTarget publicRun step tickRun frame currentSlot currentClosed
      (events := clockEvents ++ tickEvents)
      (by simpa only [List.append_assoc] using kept)
      (fun e member t timeOf =>
        (List.mem_append.mp member).elim (fun b0 => atClock e b0 t timeOf)
          (fun a0 => atTick e a0 t timeOf))
      (fun recoverable => by
        simpa only [List.append_assoc] using onTimeTick (onTimeClock recoverable))
      ?_
    intro proto' dg' _ _ decoded' seg' input' _ _ data' dec' segOf' full noRst'
    exact deferredControl defDue reached full proto' dg' net bytes decoded' seg'
      input' data' dec' segOf' noRst'

#print axioms arrive_closing_due_idle_close
#print axioms arrive_closing_due_r2_close
#print axioms arrive_lastAck_due_closed
#print axioms arrive_closing_due_closed

end TcpLayerTopCloseArriveClosingDueClose
