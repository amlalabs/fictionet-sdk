import TcpLayer.Effect.Output.ProbingFinNotSent
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsHeld
import TcpLayer.Lemmas.Frame.DeviceMssSync
import TcpLayer.Lemmas.Late.Window.Open
import TcpLayer.Lemmas.Timers.OfferRow.HeldTextKept
import TcpLayer.Lemmas.Timers.OfferRow.HeldWaits
import TcpLayer.Lemmas.Timers.Plan.HeldAsk

/-! # A row the offer holds keeps `WindowWaits`

What waits in the log waits in the row, and the window is closed in the one when it is in the other. A probe
that is due goes (`held_not_due`), so what the planner holds behind a closed window waits on (`ProbesTimed.held`), and
text held back for a larger one goes at the time of `HeldRun.text`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot (SlotInv ActiveAt)

set_option autoImplicit false

namespace TcpLayerTopTimersOfferRow

variable {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {i : Usize} {row after : conn.Conn Bf Rn} {clock : U64} {reports advice : Bool}

/-- What waits in the log of a held row waits in the row. -/
theorem idleWaits_of_held {inc : Inc Msg}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (slot : SlotInv laws (config.places (slotRecordId i row)) key cookieKey deviceMtu cs l clock reports advice i row)
    (active : ActiveAt deviceMtu laws cs l i row inc) (floor : TcpLayerTopRowReads.CwndFloor row)
    (mssPos : TcpLayerTopRowReads.MssPos row) (held : TcpLayerTopTimersWake.planOf mem row = ok .Held)
    (waits : DataWaits inc.agreed (entries inc.log)) :
    IdleWaits row ∧ queued inc.agreed (entries inc.log) = row.send_buffer.len.val := by
  have four := (plan_held_four_tuple mem row held).2.2.2.2
  have matched := active.2.2
  have wf := slot.slot_wf.connected four
  obtain ⟨stands, idle, what⟩ := waits
  obtain ⟨acked, una, buffered⟩ :=
    TcpLayerNothingLeft.row_acked matched four wf (Bool.and_eq_true_iff.mp stands).2 idle
  have notFast := (rest_of_passed reads slot active .held held acked una).2
  refine ⟨{
    acked := acked
    una := una
    next := UScalar.eq_of_val_eq (by
      have := wf.una_le_next; have := wf.next_le_max; have := congrArg UScalar.val una
      simp only [conn.Conn.send] at *
      omega)
    waits := what.imp (buffered ▸ ·) fun fin => TcpLayerNothingLeft.row_fin_queued matched four fin.1 fin.2
    notFast := notFast
    cwndPos := (mssPos four).trans_le ((floor four).2 notFast)
    mssPos := (mssPos four).trans_le (matched.smss_le_send_mss four)
    initial := slot.slot_wf.initial_none }, buffered⟩

/-- A synchronized row with a closed window takes the slow planners. -/
theorem cold_of_closed (sound : ColdMaskSound row) (notClosed : row.state ≠ .Closed) (notListen : row.state ≠ .Listen)
    (notSyn : row.state ≠ .SynSent) (window : row.send.window = 0#u64) :
    (row.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8 := fun clear => by
  refine sound.1 ?_ ((UScalar.val_and _ _).symm.trans (congrArg UScalar.val clear))
  unfold coldTx
  cases state : row.state <;> simp_all

/-- No probe of a held row that probes is due, and its persist timer has not run out. -/
private theorem held_quiet {config : RowPlaces} (slot : SlotInv laws config key cookieKey deviceMtu cs l clock reports advice i row)
    (held : TcpLayerTopTimersWake.planOf mem row = ok .Held) (atTime : row.now = clock)
    (early : clock.val < seq.FAR.val) (past : ProbePast clock row) (probing : TcpEffect.probing row = true) :
    row.retrans.probe_owed = .No ∧ clock.val < row.timers.persist.val := by
  subst atTime
  obtain ⟨notClosed, notListen, notSyn, notTimeWait, four⟩ := plan_held_four_tuple mem row held
  have quiet := TcpLayerTopTimersPlan.held_not_due probing (by rintro (is | is | is) <;> contradiction)
    (cold_of_closed slot.cold_mask_sound notClosed notListen notSyn (TcpEffect.probing_iff.mp probing).1)
    (runsLaw laws) slot.slot_wf.sack_board (slot.slot_wf.connected four).congestion_wf.1
    slot.slot_wf.flight.bounds.retry_end_le held
  exact ⟨quiet.1, past.later four notTimeWait probing early quiet.2⟩

/-- A held row that probes tries again after the time of the pull. -/
theorem probePast_held {config : RowPlaces} {persist wake : U64}
    (slot : SlotInv laws config key cookieKey deviceMtu cs l clock reports advice i row)
    (held : TcpLayerTopTimersWake.planOf mem row = ok .Held) (atTime : row.now = clock)
    (early : clock.val < seq.FAR.val) (past : ProbePast clock row)
    (holding : output.Conn.hold mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with owes := false } clock =
        ok { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } }) :
    ProbePast clock
      { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } } := by
  intro four _ probing
  have wf := slot.slot_wf.connected four
  obtain ⟨inc, -, matched, -⟩ := wf.matched
  have later := (held_quiet slot held atTime early past probing).2
  obtain ⟨armed, arms, -, least, -⟩ := TcpLayerTopTimersEmitRow.persist_of_hold_probing holding probing
    (fun over => Nat.not_le_of_lt later over.1)
    ((TcpLayerTopFrame.send_mss_le_device matched.device_mss_sync four).trans
      (Nat.le_of_lt_succ (TcpEffect.deviceMss_lt_65536 row.ends.network deviceMtu)))
  have rto := TcpEffect.rtoMs_val row
  have far := seq.FAR_val_max
  have started := Library.u64_saturating_add_val clock (TcpEffect.rtoMs row)
  have floor : _ ≤ row.incarnation.rtt.rto.val := wf.rto_min
  have armedLater : clock.val < armed.val := by
    rcases arms with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact later
    · change _ < (core.num.U64.saturating_add clock (TcpEffect.rtoMs row)).val
      omega
  exact .inl ((Nat.lt_min.mpr ⟨armedLater, Nat.lt_succ_self _⟩).trans_le least)

/-- **`hold` keeps the clause on what waits for the window.** -/
theorem windowWaits_held {persist wake : U64} {inc : Inc Msg}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (slot : SlotInv laws (config.places (slotRecordId i row)) key cookieKey deviceMtu cs l clock reports advice i row)
    (active : ActiveAt deviceMtu laws cs l i row inc) (floor : TcpLayerTopRowReads.CwndFloor row)
    (mssPos : TcpLayerTopRowReads.MssPos row) (held : TcpLayerTopTimersWake.planOf mem row = ok .Held)
    (stuck : TcpLayerTopTimersPlan.HeldFor row)
    (went : ∀ at_ : U64, row.send.fin = .Sent at_ → at_.val < row.send.max.val)
    (atTime : row.now = clock) (early : clock.val < seq.FAR.val) (past : ProbePast clock row)
    (resumed : output.Conn.resume_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok row)
    (holding : output.Conn.hold mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with owes := false } clock =
        ok { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } })
    (spent : TcpLayerTopTimersPlan.StampSpent row → persist.val ≤ clock.val + 1) :
    WindowWaits { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } }
      inc.agreed (entries inc.log) := by
  subst atTime
  obtain ⟨notClosed, notListen, notSyn, notTimeWait, four⟩ := plan_held_four_tuple mem row held
  have wf := slot.slot_wf.connected four
  have kept := slot.window_waits inc active
  have rests := idleWaits_of_held reads slot active floor mssPos held
  have shut (idle : IdleWaits row) := regime active.2.2 four wf notTimeWait idle.acked
  have run (idle : IdleWaits row) : HeldRun _ _ _ _ row persist :=
    { resumed := resumed
      left_ := TcpLayerTopTimersEmitRow.persistLeft_of_hold holding idle.una.symm idle.toWaits
      spent := spent
      due := fun probe => TcpLayerTopTimersPlan.held_due probe (runsLaw laws) slot.slot_wf.sack_board
        wf.congestion_wf.1 slot.slot_wf.flight.bounds.retry_end_le held
      fits := fun goes => TcpLayerTopTimersPlan.passed_fits goes (runsLaw laws) slot.slot_wf.sack_board
        wf.congestion_wf.1 slot.slot_wf.flight.bounds.retry_end_le .held held }
  have waiting (rested : Rested inc.agreed (entries inc.log)) : DataWaits inc.agreed (entries inc.log) := by
    have una := (TcpLayerNothingLeft.row_acked active.2.2 four wf (Bool.and_eq_true_iff.mp rested.1).2 rested.2).2.1
    refine TcpLayerNothingLeft.dataWaits_of_waits active.2.2 four wf rested went (stuck.imp (fun text => ?_) (·.1))
    have := wf.una_le_next; have := wf.next_le_max; have := congrArg UScalar.val una
    simp only [conn.Conn.send] at *
    omega
  have text {since : Nat} (waits : TextWaits inc.agreed (entries inc.log)) (unaSince : row.retrans.una_since.val ≤ since)
      (from_ : TextWaitsFrom row since) := by
    have ⟨idle, buffered⟩ := rests waits.1
    have window : row.send.window ≠ 0#u64 := of_decide_eq_false ((shut idle).symm.trans waits.2.2)
    have ⟨unprobed, unowed⟩ := no_probe fun probes =>
      window (TcpEffect.probing_iff.mp ((active.2.2.window_probe_sync.asks four notTimeWait).probing probes)).1
    exact (run idle).text (wake := wake) idle window unprobed unowed
      (waits.2.1.trans_eq buffered) (kept.counted notTimeWait ⟨waits.1.1, waits.1.2.1⟩) unaSince from_
  exact
    { since := kept.since
      counted := kept.counted
      closed := fun _ waits =>
        have idle := (rests waits.1).1
        have window : row.send.window = 0#u64 := of_decide_eq_true ((shut idle).symm.trans waits.2)
        have probing := TcpEffect.probing_iff_waits.mpr ⟨window, idle.una.symm, idle.acked, idle.toWaits⟩
        have quiet := held_quiet slot held rfl early past probing
        have counted := kept.counted notTimeWait ⟨waits.1.1, waits.1.2.1⟩
        have ⟨_, arms, sooner, _, whole⟩ := TcpLayerTopTimersEmitRow.persist_of_hold_probing holding probing
          (fun over => Nat.not_le_of_lt quiet.2 over.1)
          ((TcpLayerTopFrame.send_mss_le_device active.2.2.device_mss_sync four).trans
            (Nat.le_of_lt_succ (TcpEffect.deviceMss_lt_65536 row.ends.network deviceMtu)))
        (kept.closed notTimeWait waits).held quiet.1 quiet.2 counted
          (fun unprobed => (run idle).first_probe idle window unprobed quiet.1
            counted stuck) arms sooner whole
      asked := kept.asked
      calm := fun _ rested none_ => absurd (waiting rested.1) none_
      text := fun k x m stood at_ =>
        text stood.now
          (kept.since notTimeWait false k _ ⟨stood.1, fun j low high =>
            have before := stood.2 j low high
            ⟨⟨before.1.1, before.1.2.1⟩, before.2.2⟩⟩ at_)
          (kept.text k x m stood at_)
      retried := kept.retried
      put_off := fun _ waits put => text waits wf.una_since (kept.put_off notTimeWait waits put)
      timed := fun _ rested none_ => by
        have idle := (rests (waiting rested.1)).1
        refine .inr ?_
        rcases TcpLayerTopTimersEmitRow.runs_of_hold holding idle.una.symm idle.toWaits with new | held | ⟨runs, sooner⟩
        · exact .inl ((new.trans (Nat.add_le_add_left
            (TcpEffect.persistMsOf_open (rested.window active.2.2 four wf notTimeWait) _) _)).trans (le_max_right _ _))
        · exact .inr (.inl held)
        · rcases (kept.timed notTimeWait rested none_).resolve_left fun still => runs still.1 with due | held | put_off
          · exact .inl (sooner.trans due)
          · exact .inr (.inl ⟨held.1, sooner.trans held.2⟩)
          · exact nomatch none_.symm.trans put_off.1
      opening := fun opens => absurd opens notSyn }

end TcpLayerTopTimersOfferRow
