import TcpLayer.Effect.Output.ResumeWait
import TcpLayer.Effect.Output.StartWait
import TcpLayer.Effect.Output.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Late.Window.WaitedFrom
import TcpLayer.Lemmas.NothingLeft.RowAcked
import TcpLayer.Lemmas.Timers.Progress.PlanNothingExcludesQueuedFin
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Slot

/-! # `resume_wait` and `start_wait` keep the clauses of a slot (`slotInv_resume_wait`, `slotInv_waited`)

Each moves the persist timer to an earlier time, still after the row held its text back, and settles the wake
time. A CLOSED row owes no segment and a listener holds no text, so only a row with a peer can change. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersTickSlot

set_option autoImplicit false

namespace TcpLayerTopTimersOfferRow

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}

/-- The persist timer runs out after the time it started. -/
private theorem persistFrom_later {since : U64} (rto : 1 ≤ row.incarnation.rtt.rto.val) :
    min (since.val + 1) seq.FAR.val ≤ (TcpEffect.persistFrom row since).val := by
  have far := seq.FAR_val
  have top : U64.max = 18446744073709551615 := by simp [U64.max_def, U64.numBits]
  have delay : 1 ≤ (TcpEffect.persistMsOf row (TcpEffect.rtoMs row)).val := by
    have rto_ := TcpEffect.rtoMs_val row
    have override := output.SWS_OVERRIDE_MS_val
    unfold TcpEffect.persistMsOf
    split <;> omega
  dsimp only [TcpEffect.persistFrom]
  rw [Library.u64_saturating_add_val]
  omega

/-- A listener waits for nothing. -/
private theorem listener_idle (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (listens : row.state = .Listen) : TcpEffect.waitsWith row (TcpEffect.unsentOf row) = false := by
  refine TcpEffect.waitsWith_eq_false.mpr ⟨UScalar.eq_of_val_eq ?_, TcpEffect.finUnsent_none row
    (h.pre_sync_clean.2.1 listens).1⟩
  have empty : row.send_buffer.len = 0#usize := h.slot_wf.unconnected_empty.listen listens
  dsimp only [TcpEffect.unsentOf]
  rw [Library.u64_saturating_sub_val, empty]
  simp

/-- `wait_from` on a row that owes a segment, for a time not past the row's own. -/
private theorem slotInv_waitedFrom {since : U64}
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (past : HasFourTuple row.state → row.send.una = row.send.max → since.val ≤ row.now.val)
    (went : HasFourTuple row.state → ∀ at_ : U64, row.send.fin = .Sent at_ → at_.val < row.send.max.val) :
    SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i (TcpEffect.waitedFrom row since) := by
  unfold TcpEffect.waitedFrom
  rcases TcpEffect.waitTimersFrom_cases row since with same | ⟨settled, -, -, -, waits, -, moved⟩
  · rw [same]; exact h
  have notClosed : row.state ≠ .Closed := fun closed => by
    have quiet := (h.slot_wf.closed closed).1
    rw [owes, noReset] at quiet
    cases quiet
  have notListen : row.state ≠ .Listen := fun listens =>
    Bool.false_ne_true ((listener_idle h listens).symm.trans waits)
  have four : HasFourTuple row.state := by
    cases state : row.state <;> simp_all [HasFourTuple]
  have wf := h.slot_wf.connected four
  rw [moved]
  have back : ∀ inc, ActiveAt deviceMtu laws cs l i { row with incarnation := { row.incarnation with
      timers := TcpEffect.persistAt row.timers (TcpEffect.persistFrom row since) } } inc →
      ActiveAt deviceMtu laws cs l i row inc := fun _ => TcpLayerTopTimersTickNow.activeAt_back h rfl rfl
  exact { h with
    slot_wf := { h.slot_wf with
      closed := fun closed => absurd closed notClosed
      listener := fun listens => absurd listens notListen
      connected := fun _ => { wf with
        matched := wf.matched.imp fun _ found => ⟨found.1,
          TcpLayerTopTimersProgress.row_matches_planner_writeback mem found.2.1 row.owes row.now _ _ le_rfl,
          found.2.2⟩ } }
    reopen_saved_sync := fun inc active => h.reopen_saved_sync inc (back inc active)
    rto_floor := fun inc active => h.rto_floor inc (back inc active)
    persist_floor := fun _ _ _ => ⟨since.val, past four settled.symm,
      persistFrom_later (Nat.le_trans (by decide) wf.rto_min)⟩
    persist_at_una := fun _ _ _ =>
      .inl ⟨settled, (TcpLayerTopTimersWaits.waitsWith_iff (TcpEffect.unsent_val row)).mp waits⟩
    time_wait_exact := fun inc active => h.time_wait_exact inc (back inc active)
    timers_wake_eq := TcpEffect.wakeOf_val _
    owed_conn_replies := fun _ _ _ => .inl (.inl owes)
    active_open_syn_due := fun _ _ _ _ => .inl (.inl owes)
    ack_deadline_armed := fun inc idx rx active => h.ack_deadline_armed inc idx rx (back inc active)
    unacked_rto_armed := fun inc t0 active => h.unacked_rto_armed inc t0 (back inc active)
    unacked_retransmit_armed := fun inc active => h.unacked_retransmit_armed inc (back inc active)
    window_waits := fun inc active => by
      have found := back inc active
      have waited := (h.window_waits inc found).waitedFrom (since := since) found.2.2 h.slot_wf.connected
        (fun opens => (h.syn_una_iss_sync four).1 (.inl opens)) went fun four => past four
      rwa [TcpEffect.waitedFrom, moved] at waited
    fin_queued_progress := fun _ _ _ => .inl (.inl owes)
    fin_queued_ready := fun _ _ _ _ _ _ => .inl (.inl owes)
    text_kept := fun _ _ => .of_ready (.inl owes)
    resend_kept := fun inc active => (h.resend_kept inc (back inc active)).of_frame id
    unsent_progress := fun _ _ _ _ _ _ => .inl (.inl owes)
    pending_report_pullable := fun inc active => h.pending_report_pullable inc (back inc active) }

/-- `resume_wait` keeps the clauses of a slot whose row owes a segment. `retry` says that a first segment the
layer below put off has not waited since a time to come. -/
theorem slotInv_resume_wait {out : conn.Conn Bf Rn}
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (retry : HasFourTuple row.state → row.send.una = row.send.max → row.retrans.first_handoff = .Deferred →
      row.retrans.retry_since.val ≤ row.now.val)
    (went : HasFourTuple row.state → ∀ at_ : U64, row.send.fin = .Sent at_ → at_.val < row.send.max.val)
    (run : output.Conn.resume_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok out) :
    SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i out := by
  cases (TcpEffect.resume_wait_effect _ _ _ _ row out).mp run with
  | nothing | fits => exact h
  | closed => exact slotInv_waitedFrom h owes noReset (fun four _ => (h.slot_wf.connected four).una_since) went
  | held put_off =>
    unfold TcpEffect.heldSince
    split
    · exact slotInv_waitedFrom h owes noReset (fun four _ => (h.slot_wf.connected four).una_since) went
    · exact slotInv_waitedFrom h owes noReset (fun four idle => retry four idle put_off) went

/-- `start_wait` keeps the clauses of a slot whose row owes a segment or a reset. -/
theorem slotInv_waited (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (owes : row.owes = true)
    (went : HasFourTuple row.state → ∀ at_ : U64, row.send.fin = .Sent at_ → at_.val < row.send.max.val) :
    SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i (TcpEffect.waitedRow row) := by
  by_cases closed : row.state = .Closed
  · rw [TcpEffect.waitedRow_idle (h.slot_wf.unconnected_empty.closed closed)
      (TcpEffect.finUnsent_none row (h.closed_fin_none closed))]
    exact h
  · unfold TcpEffect.waitedRow TcpEffect.waitTimers
    split
    · exact slotInv_waitedFrom h owes (h.live_no_reset closed) (fun _ _ => le_rfl) went
    · exact h

end TcpLayerTopTimersOfferRow
