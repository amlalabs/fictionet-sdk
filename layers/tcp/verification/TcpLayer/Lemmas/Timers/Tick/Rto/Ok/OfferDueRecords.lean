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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.R2.TickRowOutR2WithTiming
import TcpLayer.Lemmas.Timers.Tick.Early
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Step.ReturnListenKeepStepOnTime
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond.TimeoutStepOk
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.ArrivalDueTickRecords
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.TickRowOutBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickRtoShape
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond)
open TcpLayerTopTimersTickRtoShape (CongestionBackoff RtoR2Hit)
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickReads (extendMany extendMany_log)
open TcpLayerTopTimersTickRto (rtoExpiryCount)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRtoOk

open TcpLayerTopFrame
open TcpLayerTopTimersTickCloseLog (closeEv toHostLog_closeEvs)
open TcpLayerTopTimersTickLogParts (awaitsAt_append_conns names_subset_append)
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}

/-- An ACK can only narrow the tracked interval. The retained positions
keep the same recorded timer resends on the actual receive extension. -/
theorem timer_resent_range_received {row : conn.Conn Bf Rn} {l' : List (CallsEv Msg)}
    {after : Inc Msg} (rx : Rx) (more : RecvMore)
    (prior : TimerResentRange r inc)
    (una : r.send.una.val ≤ row.send.una.val) (maxSent : row.send.max = r.send.max)
    (frontier : row.send_cold.timer_resent_end = r.send_cold.timer_resent_end)
    (log : entries after.log = entries inc.log ++ [.received rx more])
    (settings : after.agreed = inc.agreed)
    (four : HasFourTuple row.state) (issUna : row.send.iss.val ≤ row.send.una.val)
    (flight : row.send.max.val - row.send.una.val ≤ 1073741826)
    (matched : RowMatchesInc lwB lwE l' nm row after) : TimerResentRange row after := by
  have afterProto : after.proto = inc.proto ++ [.received rx] := by
    change proj (entries after.log) = _
    rw [log, TcpLayerTopDataRfcRx.proj_snoc_received]
    rfl
  intro pos start finish
  have remaining := outstanding_pos_of_row matched four issUna flight start finish
  rw [settings, afterProto] at remaining
  change (timerResentPosition after.agreed (entries after.log) (UInt32.ofNat pos)).2 = _
  rw [settings, log, TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_received]
  simp only [show proj (entries inc.log) = inc.proto from rfl, remaining, Bool.and_true, frontier]
  exact prior pos (una.trans start) (by rw [maxSent] at finish; exact finish)

end

section

open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickSlot

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Deferring the chosen row retains its send cursor and resend coverage.
The deferral event leaves the protocol history unchanged. -/
theorem timer_resend_deferred_row {s : Tcp M Bf Rn Rw Ow} {i : Usize}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {l : List (CallsEv Msg)}
    (storage : TcpStorageLaws mem) (now : U64)
    (prepared : s.prepared = Prepared.Row i) (slot : SlotSome mem s i row)
    (cursor : TimerResendCursor row) (range : TimerResentRange row inc) :
    let es : List (CallsEv Msg) :=
      [.deferred (TcpLayerStepClock.effNow s now).val (slotRecordId i row)]
    ∃ after armed,
      output.Conn.arm_deferred_first mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s.built.plan
        (TcpLayerStepClock.effNow s now) = ok armed ∧
      (tcpTakes mem).LayerInst.deferred s now = ok after ∧
      SlotSome mem after i (TcpLayerTopTimersChosen.deferRow armed) ∧
      toHostLog (l ++ es) = toHostLog l ∧
      TimerResendCursor (TcpLayerTopTimersChosen.deferRow armed) ∧
      TimerResentRange (TcpLayerTopTimersChosen.deferRow armed) inc := by
  obtain ⟨count, counted, bound, observed⟩ := slot
  obtain ⟨armed, arm, fields⟩ := TcpLayerTopTimersChosen.arm_deferred_first_fields
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row s.built.plan (TcpLayerStepClock.effNow s now)
  obtain ⟨_, _, run, countAfter, _, readsAfter⟩ :=
    TcpLayerTopTimersChosen.deferred_chosen_row mem storage.rows s now i row armed count
      prepared counted bound observed arm
  refine ⟨_, armed, arm, run, ⟨count, countAfter, bound, ?_⟩, ?_, ?_⟩
  · simpa using readsAfter i
  · rw [toHostLog_append]; simp [toHostLog]
  · rcases fields with rfl | ⟨_, _, _, _, rfl, _, _⟩
    · exact ⟨cursor, range⟩
    · exact ⟨cursor, range⟩

#print axioms timer_resend_deferred_row

/-- The actual successful send preserves the timeout cursor when its
occupying plan is sequential and can mark a resend or carries the cursor
to the end of the flight with a FIN. -/
theorem timer_resend_cursor_of_sent {old row : conn.Conn Bf Rn}
    {built : output.Built} {now : U64}
    (prior : TimerResendCursor old)
    (sound : ColdMaskSound old)
    (planned : TcpLayerTopTimersBurstSent.PlanFacts old built.plan)
    (planCursor : TcpLayerTopTimersBurstSent.PlanCursor old built.plan)
    (permitted : 0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 →
      0 < old.send.window.val ∨ (built.plan.flags &&& arrive.SYN) ≠ 0#u8 ∨
        (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) ≠ 0#u8 ∧
          old.send.max.val ≤ built.plan.seq.val + built.plan.text.val + 1))
    (run : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst old built now = ok row) :
    ∃ endSeq, TcpLayerTopTimersBurstSent.SentCursor old built.plan row endSeq ∧
      TimerResendCursor row := by
  obtain ⟨endSeq, cursor, frontier⟩ := TcpLayerTopTimersBurstSent.sent_cursor_timeout
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    now old row built sound run
  have endBound : built.plan.seq.val ≤ endSeq.val := by rw [cursor.end_val]; omega
  refine ⟨endSeq, cursor, ?_⟩
  by_cases timeout : old.congestion.recovery = .Timeout
  · refine timer_resend_cursor_sent built.plan.seq endSeq (built.plan.flags &&& arrive.SYN) prior
      cursor.recovery cursor.resend_no cursor.una cursor.next_val cursor.max_val planned.seq_le_max
      endBound (fun occupied => (planCursor (prior timeout).1 (cursor.end_ne.mp occupied)).1)
      ?_ frontier
    intro occupied interior
    rcases permitted (cursor.end_ne.mp occupied) with window | syn | ⟨fin, reachesEnd⟩
    · exact Or.inl window
    · exact Or.inr (Or.inl syn)
    · simp only [cursor.end_val, bne_iff_ne.mpr fin, ↓reduceIte] at interior
      omega
  · intro afterTimeout
    rw [cursor.recovery] at afterTimeout
    exact (timeout afterTimeout).elim

#print axioms timer_resend_cursor_of_sent

/-- A prepared row that really writes its output returns the chosen row with
the timeout cursor preserved. The refused SEND uses a different call. -/
theorem timer_resend_cursor_of_write_chosen
    {s s' : Tcp M Bf Rn Rw Ow} {old : conn.Conn Bf Rn}
    {i : Usize} {now : U64} {out out' : Slice U8}
    (storage : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (present : SlotSome mem s i old) (prepared : s.prepared = .Row i)
    (prior : TimerResendCursor old) (sound : ColdMaskSound old)
    (planned : TcpLayerTopTimersBurstSent.PlanFacts old s.built.plan)
    (planCursor : TcpLayerTopTimersBurstSent.PlanCursor old s.built.plan)
    (permitted : 0 < s.built.plan.text.val ∨ (s.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 →
      0 < old.send.window.val ∨ (s.built.plan.flags &&& arrive.SYN) ≠ 0#u8 ∨
        (((s.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) ≠ 0#u8 ∧
          old.send.max.val ≤ s.built.plan.seq.val + s.built.plan.text.val + 1))
    (writes : ∀ b result, output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst old s.built out = ok (b, result) → b = true)
    (run : Tcp.write_chosen mem s now out = ok (s', out')) :
    ∃ row endSeq, SlotSome mem s' i row ∧
      TcpLayerTopTimersBurstSent.SentCursor old s.built.plan row endSeq ∧ TimerResendCursor row := by
  obtain ⟨count, counted, bound, observed⟩ := present
  obtain ⟨back, row, read, _, sent, _, rows, _⟩ :=
    TcpLayerTopTimersBurst.write_chosen_row_spec mem storage
      s s' now out out' i old prepared observed writes run
  obtain ⟨endSeq, cursor, kept⟩ :=
    timer_resend_cursor_of_sent (old := TcpLayerTopTimersBurst.rowAtClock
      (TcpLayerStepClock.effNow s now) old) prior sound (planned.at_clock _)
      (planCursor.at_clock _) permitted sent
  obtain ⟨sameCount, readBack⟩ := storage.2.1 s.rows i old back read row
  refine ⟨row, endSeq, ⟨count, ?_, bound, ?_⟩, cursor.before_clock, kept⟩
  · rw [rows]
    exact sameCount.trans counted
  · rw [rows, readBack]
    simp

#print axioms timer_resend_cursor_of_write_chosen

/-- Adding the timeout's reduction event does not rearm TIME-WAIT. -/
theorem twAnchor_cw (cr : Bool) (t : Nat) (p : List Event) (a : Agreed) :
    twAnchor a (cwOpt cr t p) = twAnchor a p := by
  cases cr with
  | false => rfl
  | true =>
    have wait := timeWait_cw true t p a
    change timeWait a (p ++ [.cwndReduced t]) = timeWait a p at wait
    simp only [cwOpt, twAnchor, TcpProtoSpec.Progress.withPrefix_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, wait]
    cases seen : timeWait a p <;> simp [seen]

/-- Backoff leaves the retransmission evidence available to every later slot. -/
theorem TickBackoffOut.other_timer_resent_range
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize}
    {r row : conn.Conn Bf Rn} {inc : Inc Msg}
    (tick : TickBackoffOut laws config key s s' cs l h i r row inc)
    (before : ∀ j later, i < j → SlotSome mem s j later → ∀ init next,
      cs (slotRecordId j later) = init ++ [next] → TimerResentRange later next) :
    let suffix := (rtoEntries inc r row.congestion s.clock).map (closeEv (slotRecordId i r) inc.pair)
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ suffix)) cs' ∧
      RowsInv mem laws config key s' cs' (l ++ suffix) ∧
      NotBeforeInv mem laws s' cs' (l ++ suffix) ∧ DueInv mem laws s' cs' (l ++ suffix) ∧
      ∀ j later, i < j → SlotSome mem s' j later → ∀ init next,
        cs' (slotRecordId j later) = init ++ [next] → TimerResentRange later next := by
  obtain ⟨_, _, _, _, _, _, _, frame, _, cs', reads, rows, notBefore, due, records⟩ := tick
  refine ⟨cs', reads, rows, notBefore, due, ?_⟩
  intro j later laterIndex present init next latest
  have other : j ≠ i := fun same => (lt_irrefl i) (same ▸ laterIndex)
  have different : slotRecordId j later ≠ slotRecordId i r :=
    fun same => other (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff same)
  rw [records _ different] at latest
  exact before j later laterIndex ((frame.slotSome_iff_of_ne other).mp present) init next latest

#print axioms TickBackoffOut.other_timer_resent_range

/-- The ordinary timeout leaves the row ready. It keeps or takes responsibility
for each old delayed ACK and adds no received segment to the log. -/
theorem changed_due_backoff {s s' : Tcp M Bf Rn Rw Ow}
    {cs cs' : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {init : List (Inc Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {r row : conn.Conn Bf Rn} {inc : Inc Msg}
    (slot : SlotInv laws config key cs l clk ro ao i r)
    (branch : TickRtoBackoff r clk)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r clk = ok row)
    (before : DueInv mem laws s cs l)
    (clock : clk.val ≤ s'.clock.val)
    (step : let es := rtoEntries inc r row.congestion clk
      TcpLayerTopFrameHost.SlotStep mem laws s s' cs cs' l
        (es.map (closeEv (slotRecordId i r) inc.pair)) clk.val i r row init inc
        (Inc.appendOwn inc (es.map Ev.entry))) :
    let es := rtoEntries inc r row.congestion clk
    TcpLayerTopFrameHostDue.ChangedDue mem laws s' cs'
      (l ++ es.map (closeEv (slotRecordId i r) inc.pair)) i row
      (Inc.appendOwn inc (es.map Ev.entry)) := by
  dsimp only at step ⊢
  obtain ⟨_, backoffRun⟩ := tick_rto_shape _ _ _ _ slot rfl branch run
  have deadline := backoffRun.effects.retry_deadline
  have keptAck := backoffRun.effects.ack_owed_preserved
  have owes := backoffRun.effects.owes
  have handled := backoffRun.effects.ack_handled
  have unchanged := backoffRun.effects.preserved
  have ready : RowReadyOrDeferred row := Or.inl owes
  have state : row.state = r.state := unchanged .state (by decide)
  have una : row.send.una = r.send.una := unchanged .sendUna (by decide)
  have maxSent : row.send.max = r.send.max := unchanged .sendMax (by decide)
  have outstanding : row.send.una.val < row.send.max.val := by rw [una, maxSent]; exact branch.outstanding
  let es := rtoEntries inc r row.congestion clk
  let after := Inc.appendOwn inc (es.map Ev.entry)
  have protoAfter : after.proto = cwOpt (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) clk.val inc.proto := by
    change proj (entries (Inc.appendOwn inc (es.map Ev.entry)).log) = _
    rw [appendOwn_entries, entries_map_entry]
    exact proj_backoff _ _ _ _ _ _
  have ackHistory : TcpLayerTopFrameHostDue.NoNewAck inc after := by
    intro idx rx received needs unanswered
    change after.proto[idx]? = some (.received rx) at received
    change needsAck inc.agreed (after.proto.take idx) rx = true at needs
    change ∀ k tx, idx < k → after.proto[k]? = some (.sent tx) →
      acksRx inc.agreed (after.proto.take idx) rx tx = false at unanswered
    rw [protoAfter] at received needs unanswered
    cases reduced : (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) <;>
      simp only [reduced, cwOpt] at received needs unanswered
    · exact ⟨received, needs, unanswered⟩
    · change (inc.proto ++ [Event.cwndReduced clk.val])[idx]? = some (.received rx) at received
      have earlier : idx < inc.proto.length := by
        by_contra late
        rw [List.getElem?_append_right (Nat.le_of_not_lt late)] at received
        cases offset : idx - inc.proto.length <;> simp [offset] at received
      rw [List.getElem?_append_left earlier] at received
      change needsAck inc.agreed ((inc.proto ++ [Event.cwndReduced clk.val]).take idx) rx = true at needs
      change ∀ k tx, idx < k → (inc.proto ++ [Event.cwndReduced clk.val])[k]? = some (.sent tx) →
        acksRx inc.agreed ((inc.proto ++ [Event.cwndReduced clk.val]).take idx) rx tx = false at unanswered
      rw [List.take_append_of_le_length (Nat.le_of_lt earlier)] at needs unanswered
      refine ⟨received, needs, fun k tx order sent => ?_⟩
      have oldIndex := (List.getElem?_eq_some_iff.mp sent).1
      exact unanswered k tx order (by rw [List.getElem?_append_left oldIndex]; exact sent)
  refine
    { owed_conn_replies := fun _ _ => ready
      active_open_syn_due := fun _ _ _ => Or.inl ready
      ack_deadline_armed := ?_
      unacked_rto_armed := fun _ _ _ => ⟨outstanding, Or.inl ready⟩
      unacked_retransmit_armed := fun _ _ => by
        by_cases saturated : row.timers.retransmit = seq.FAR
        · rw [saturated] at deadline
          have bounded : seq.FAR.val ≤ clk.val + row.rtt.rto.val := by
            rw [deadline]
            exact Nat.min_le_left _ _
          exact Or.inr (Or.inl (Or.inl
            (bounded.trans (Nat.add_le_add clock (Nat.le_max_right _ _)))))
        · exact Or.inl saturated
      zwp_armed := fun _ _ _ _ => ⟨fun _ => Or.inl ready, fun _ => Or.inl ready⟩
      fin_queued_progress := fun _ _ => Or.inl ready
      fin_queued_ready := fun _ _ _ _ _ => ready
      unsent_progress := fun _ _ _ _ _ => Or.inl ready
      pending_reset_tracked := fun _ => owes }
  intro idx rx active received needs unanswered
  obtain ⟨previousRx, previousNeed, previousUnanswered⟩ := ackHistory idx rx received needs unanswered
  have oldLive : r.state ≠ .Closed := by rw [← state]; exact active.2.1
  obtain ⟨closed, listen, syn, ack⟩ := before.ack_deadline_armed i r inc idx rx
    (TcpLayerTopFrameHost.active_before step oldLive) previousRx previousNeed previousUnanswered
  rw [state]
  refine ⟨closed, listen, syn, ?_⟩
  rcases ack with ⟨oldOwed, _⟩ | ⟨oldOwed, _, _⟩ | ⟨finite, deadline⟩
  · exact Or.inl ⟨keptAck oldOwed, owes⟩
  · exact Or.inl ⟨keptAck oldOwed, owes⟩
  rcases handled with timer | newlyOwed
  · exact Or.inr (Or.inr ⟨timer ▸ finite, timer ▸ deadline⟩)
  · exact Or.inl ⟨newlyOwed, owes⟩

/-- The inputs read only the slot's own record. -/
theorem TickRecordInputs.of_same {cs cs' : Nat → List (Inc Msg)} {i : Usize}
    {r : conn.Conn Bf Rn} {clk : U64}
    (same : cs' (slotRecordId i r) = cs (slotRecordId i r))
    (inputs : TickRecordInputs laws config key cs i r clk) :
    TickRecordInputs laws config key cs' i r clk := by
  obtain ⟨backoff, r2, release⟩ := inputs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro branch init inc latest
    exact backoff branch init inc (same ▸ latest)
  · intro hit
    obtain ⟨syn, counted⟩ := r2 hit
    refine ⟨?_, counted⟩
    intro inc latest
    exact syn inc (same ▸ latest)
  · intro held marker inc latest
    exact release.1 held marker inc (same ▸ latest)
  · exact release.2

/-- `TickRecordInputsCs` reads only the slot's own record. -/
theorem TickRecordInputsCs.of_same {cs cs' : Nat → List (Inc Msg)} {i : Usize}
    {r : conn.Conn Bf Rn} {clk : U64}
    (same : cs' (slotRecordId i r) = cs (slotRecordId i r))
    (inputs : TickRecordInputsCs laws config key cs i r clk) :
    TickRecordInputsCs laws config key cs' i r clk := by
  obtain ⟨backoff, r2, release⟩ := inputs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro branch init inc latest
    exact backoff branch init inc (same ▸ latest)
  · intro four out hit
    obtain ⟨syn, counted⟩ := r2 four out hit
    exact ⟨fun inc latest => syn inc (same ▸ latest),
      fun inc latest => counted inc (same ▸ latest)⟩
  · intro held marker inc latest
    exact release.1 held marker inc (same ▸ latest)
  · exact release.2

/-- A due nondeferred offer (`cs`-scoped `TickRecordInputsCs`) hands the planner
the checked row writer, the untouched row frame, and the histories from the same
tick writeback. -/
theorem offer_after_tick_records_cs {s : Tcp M Bf Rn Rw Ow} {now : U64}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {r : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r)
    (wake : r.timers.wake.val ≤ s.clock.val ∧ r.timers.wake.val < seq.FAR.val)
    (ready : (r.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (inputs : TickRecordInputsCs laws config key cs i r s.clock)
    (deferred : TickDeferredReceipt laws config key) :
    ∃ ticked planned back,
      Tcp.offer_after_tick mem s i (TcpLayerStepClock.clockAt now) s.clock =
        TcpLayerTopTimersProgress.offerTail mem ticked i (TcpLayerStepClock.clockAt now) planned back ∧
      SlotSome mem ticked i planned ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut ticked.rows i = ok (some planned, back) ∧
      TcpLayerTopTimersTickRelOut.TickFrame mem s ticked i ∧
      TickRowRecords laws config key ticked cs l h (slotRecordId i r) s.clock := by
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueBefore present
  obtain ⟨_, _, _, ticked, native, read, tick, _⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s s.clock inv present (Or.inl wake)
  obtain ⟨out, records⟩ :=
    tick_row_due_records_cs rel reads rows notBefore dueBefore present tick (Or.inl wake) inputs
      deferred
  obtain ⟨_, _, _, _, tickFrame, _, planned, plannedSlot, _, _⟩ := out
  have ⟨_, _, _, observed⟩ := plannedSlot
  obtain ⟨_, back, again, mutable⟩ := laws.rows.1 ticked.rows i
  rw [observed] at again
  cases TcpLayerScoreboard.ok_inj again
  exact ⟨ticked, planned, back,
    TcpLayerTopTimersProgress.offer_after_tick_of_row_tick mem read (Or.inl wake) ready native
      tick mutable, plannedSlot, mutable, tickFrame, records⟩

/-- A due nondeferred offer hands the planner the checked row writer, the
untouched row frame, and the histories from the same tick writeback. -/
theorem offer_after_tick_records {s : Tcp M Bf Rn Rw Ow} {now : U64}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {r : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r)
    (wake : r.timers.wake.val ≤ s.clock.val ∧ r.timers.wake.val < seq.FAR.val)
    (ready : (r.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (inputs : TickRecordInputs laws config key cs i r s.clock)
    (deferred : TickDeferredReceipt laws config key) :
    ∃ ticked planned back,
      Tcp.offer_after_tick mem s i (TcpLayerStepClock.clockAt now) s.clock =
        TcpLayerTopTimersProgress.offerTail mem ticked i (TcpLayerStepClock.clockAt now) planned back ∧
      SlotSome mem ticked i planned ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut ticked.rows i = ok (some planned, back) ∧
      TcpLayerTopTimersTickRelOut.TickFrame mem s ticked i ∧
      TickRowRecords laws config key ticked cs l h (slotRecordId i r) s.clock :=
  offer_after_tick_records_cs rel reads rows notBefore dueBefore present wake ready
    (inputs.toCs l rows present) deferred

/-- The due branch of the public offer (`cs`-scoped `TickRecordInputsCs`) first
writes back the observed row, then advances the clock and hands the actual tick
writeback to the planner. -/
theorem offer_due_records_cs {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i row)
    (mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (wake : row.timers.wake.val ≤ (TcpLayerStepClock.effNow s now).val ∧
      row.timers.wake.val < seq.FAR.val)
    (ready : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (inputs : TickRecordInputsCs laws config key cs i row (TcpLayerStepClock.effNow s now))
    (deferred : TickDeferredReceipt laws config key) :
    let eff := TcpLayerStepClock.effNow s now
    let t := (tcpHostForm config.receive_bytes key).clock l now
    let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    ∃ ticked planned planBack,
      Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = TcpLayerTopTimersProgress.offerTail mem ticked i (TcpLayerStepClock.clockAt now) planned planBack ∧
      SlotSome mem ticked i planned ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut ticked.rows i = ok (some planned, planBack) ∧
      TcpLayerTopTimersTickRelOut.TickFrame mem { s with clock := eff } ticked i ∧
      TickRowRecords laws config key ticked cs (l ++ clockEvents) h (slotRecordId i row) eff ∧
      (tcpHostForm config.receive_bytes key).At t clockEvents ∧
      Machines.Calls.OnTime (tcpHostForm config.receive_bytes key) l clockEvents t t := by
  dsimp only
  let written : Tcp M Bf Rn Rw Ow := { s with rows := back (some row) }
  obtain ⟨sameCount, writeReads⟩ := laws.rows.2.1 s.rows i row back mutable row
  obtain ⟨count, counted, inside, selected⟩ := present
  have sameRead (j : Usize) : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row written.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row)) j = _
    rw [writeReads j]
    split
    · rename_i same; simpa only [same] using selected.symm
    · rfl
  have observed : TcpLayerTopDataGeneralDefs.TcpObsEq mem written s := ⟨rfl, sameCount, sameRead⟩
  obtain ⟨writtenRel, writtenRows, writtenNotBefore, writtenDue⟩ :=
    TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq_with_records observed rel reads rows notBefore dueBefore
  let clocked := TcpLayerStepClock.stepped written now
  obtain ⟨_, rowsSame, clockSame, _, clockedRel, clockedReads, clockedRows, clockedNotBefore,
    clockedDue, atClock, timely⟩ := TcpLayerTopTimersReset.step_clock_rel_with_reads now
      writtenRel reads writtenRows writtenNotBefore writtenDue
  have clockedEq : clocked = { written with clock := TcpLayerStepClock.effNow s now } := by
    unfold clocked TcpLayerStepClock.stepped TcpLayerStepClock.effNow
    change (if TcpLayerStepClock.clockAt now > s.clock then { written with clock := TcpLayerStepClock.clockAt now } else written) =
      { written with clock := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock }
    split <;> rfl
  have clockedSlot : SlotSome mem clocked i row := by
    unfold SlotSome
    rw [show clocked.rows = written.rows from rowsSame, sameCount, sameRead i]
    exact ⟨count, counted, inside, selected⟩
  obtain ⟨ticked, planned, planBack, tail, slot, writer, frame, records⟩ :=
    offer_after_tick_records_cs (now := now) clockedRel clockedReads clockedRows clockedNotBefore
      clockedDue clockedSlot (by rw [clockSame]; exact wake) ready
      (by rw [clockSame]; exact inputs) deferred
  obtain ⟨selectedRow, writtenBack, rowRead, rowWrite⟩ := laws.rows.1 written.rows i
  rw [sameRead i, selected] at rowRead
  cases TcpLayerScoreboard.ok_inj rowRead
  have callAtClock : Tcp.offer_after_tick mem clocked i (TcpLayerStepClock.clockAt now) clocked.clock =
      Tcp.offer_after_tick mem written i (TcpLayerStepClock.clockAt now) (TcpLayerStepClock.effNow s now) := by
    rw [clockedEq]
    exact TcpLayerTopTimersProgress.offer_after_tick_clock_update mem now _ rowWrite
  have call := (TcpLayerTopTimersProgress.offer_of_due mem now mutable wake).trans
    (callAtClock.symm.trans tail)
  change TcpLayerTopTimersTickRelOut.TickFrame mem clocked ticked i at frame
  rw [clockedEq] at frame
  have originalFrame : TcpLayerTopTimersTickRelOut.TickFrame mem
      { s with clock := TcpLayerStepClock.effNow s now } ticked i :=
    { clock := frame.clock, key_eq := frame.key_eq, turn := frame.turn, owed := frame.owed,
      owed_start := frame.owed_start, owed_len := frame.owed_len, deferred_mask := frame.deferred_mask,
      deferred_at := frame.deferred_at, prepared := frame.prepared, built := frame.built,
      count := frame.count.trans sameCount, other := fun j different => (frame.other j different).trans (sameRead j) }
  rw [clockSame] at records
  exact ⟨ticked, planned, planBack, call, slot, writer, originalFrame, records, atClock, timely⟩

/-- The due branch of the public offer first writes back the observed row,
then advances the clock and hands the actual tick writeback to the planner. -/
theorem offer_due_records {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i row)
    (mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (wake : row.timers.wake.val ≤ (TcpLayerStepClock.effNow s now).val ∧
      row.timers.wake.val < seq.FAR.val)
    (ready : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (inputs : TickRecordInputs laws config key cs i row (TcpLayerStepClock.effNow s now))
    (deferred : TickDeferredReceipt laws config key) :
    let eff := TcpLayerStepClock.effNow s now
    let t := (tcpHostForm config.receive_bytes key).clock l now
    let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    ∃ ticked planned planBack,
      Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = TcpLayerTopTimersProgress.offerTail mem ticked i (TcpLayerStepClock.clockAt now) planned planBack ∧
      SlotSome mem ticked i planned ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut ticked.rows i = ok (some planned, planBack) ∧
      TcpLayerTopTimersTickRelOut.TickFrame mem { s with clock := eff } ticked i ∧
      TickRowRecords laws config key ticked cs (l ++ clockEvents) h (slotRecordId i row) eff ∧
      (tcpHostForm config.receive_bytes key).At t clockEvents ∧
      Machines.Calls.OnTime (tcpHostForm config.receive_bytes key) l clockEvents t t :=
  offer_due_records_cs now rel reads rows notBefore dueBefore present mutable wake ready
    (inputs.toCs l rows present) deferred

theorem tick_loop_due_run {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i count : Usize} {r : conn.Conn Bf Rn}
    (inv : SlotInv laws config key cs l s.clock s.reports_owed s.advice_owed i r)
    (present : SlotSome mem s i r)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (due : TcpLayerTopTimersTickEarly.TickDue r s.clock) :
    ∃ next row back closed after, i + 1#usize = ok next ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some r, back) ∧
      output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst r s.clock = ok row ∧
      Tcp.tick_row_for_take mem s i s.clock = ok (closed, after) ∧
      TcpLayerTopTimersTickHost.tickLoopOn mem s s.clock count i = TcpLayerTopTimersTickHost.tickLoopOn mem after s.clock count next := by
  have inside : i < count := by
    obtain ⟨actualCount, countEq, bound, _⟩ := present
    rw [counted] at countEq
    rw [TcpLayerScoreboard.ok_inj countEq]
    exact bound
  have room : i.val + (1#usize).val ≤ Usize.max := by scalar_tac
  obtain ⟨next, advance, _⟩ := TcpLayerScoreboard.ok_of_spec
    (Usize.add_spec (x := i) (y := 1#usize) room)
  obtain ⟨row1, back, closed, after, native, read, tick, _⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s s.clock inv present due
  exact ⟨next, row1, back, closed, after, advance, read, native, tick,
    (TcpLayerTopTimersTickHost.tick_loop_step_slot_spec s s.clock count i next r back
      inv inside read advance).2 row1 closed after due native tick⟩

/-- A due occupied iteration of the public tick loop produces the same
host events as the actual row tick before continuing at the next index. -/
theorem tick_loop_due_step {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i count : Usize} {r : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (due : TcpLayerTopTimersTickEarly.TickDue r s.clock)
    (inputs : TickRecordInputs laws config key cs i r s.clock)
    (deferred : TickDeferredReceipt laws config key) :
    ∃ next closed after, i + 1#usize = ok next ∧
      TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h i r s.clock closed after ∧
      TcpLayerTopTimersTickHost.tickLoopOn mem s s.clock count i = TcpLayerTopTimersTickHost.tickLoopOn mem after s.clock count next := by
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueBefore present
  obtain ⟨next, _, _, closed, after, advance, _, _, tick, loop⟩ :=
    tick_loop_due_run inv present counted due
  exact ⟨next, closed, after, advance,
    tick_row_out_dispatch rel reads rows notBefore dueBefore present tick inputs deferred,
    loop⟩

/-- The public tick loop runs ordinary backoff and continues at the next
index with its exact events and the histories of the other records. -/
theorem tick_loop_backoff_step {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i count : Usize} {r : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (last : cs (slotRecordId i r) = init ++ [inc])
    (branch : TickRtoBackoff r s.clock)
    (range : TimerResentRange r inc)
    (retry : BackoffRetry (tcpLocalConfigOf config.receive_bytes key) inc r s.clock) :
    ∃ next row after, i + 1#usize = ok next ∧
      TcpLayerTopTimersTickHost.tickLoopOn mem s s.clock count i = TcpLayerTopTimersTickHost.tickLoopOn mem after s.clock count next ∧
      TickBackoffOut laws config key s after cs l h i r row inc := by
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueBefore present
  obtain ⟨next, row, _, _, after, advance, read, native, tick, loop⟩ :=
    tick_loop_due_run inv present counted (Or.inl branch.wake_due)
  exact ⟨next, row, after, advance, loop,
    (tick_row_out_backoff rel reads rows notBefore dueBefore present read last branch native tick range
      retry).2⟩

/-- A completed loop owns its event suffix and preserves recoverability at
the host clock. -/
def TickLoopResult (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (s : Tcp M Bf Rn Rw Ow)
    (l : List (CallsEv Msg)) (h : List LayerEv) (count i : Usize) : Prop :=
  ∃ after es cs',
    TcpLayerTopTimersTickHost.tickLoopOn mem s s.clock count i = ok after ∧
    after.clock = s.clock ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after.rows = ok count ∧
    TcpTopRel mem laws config key after (l ++ es) h ∧
    (tcpHostForm config.receive_bytes key).At s.clock.val es ∧
    (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
    Machines.Calls.OnTime (tcpHostForm config.receive_bytes key) l es s.clock.val s.clock.val ∧
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs' ∧
    RowsInv mem laws config key after cs' (l ++ es) ∧
    NotBeforeInv mem laws after cs' (l ++ es) ∧ DueInv mem laws after cs' (l ++ es)

#print axioms offer_after_tick_records_cs
#print axioms offer_after_tick_records
#print axioms offer_due_records_cs
#print axioms offer_due_records

#print axioms tick_loop_backoff_step

#print axioms tick_loop_due_step

end

#print axioms timer_resent_range_received
#print axioms twAnchor_cw
#print axioms changed_due_backoff

end TcpLayerTopTimersTickRtoOk
