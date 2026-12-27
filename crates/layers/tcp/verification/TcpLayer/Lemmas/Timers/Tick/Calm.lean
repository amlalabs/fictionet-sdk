import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Calm.Tail.SlotInvTickTail
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 4 (`TcpLayerTopTimersTickCalm`): a row tick that logs nothing keeps the slot facts

`TickCalm row now` names the branches of `output.Conn.tick` (`crates/layers/tcp/src/output.rs`
`fn tick`) that log nothing:
* the early return: the wake is not reached and TIME-WAIT is not due;
* the wake is reached, TIME-WAIT is not due, `idle_due` does not close the row (the
  user timeout is not reached and the `now = FAR` user-timeout branch does not apply),
  and the retransmission timer is not reached.

The ECN branch with `ecn.timer_hold = true` releases a hold that `RowMatchesInc.ecn_sync`
ties to the log (a reaction to ECE with no `timerExpired` after it), so it logs a
`timerExpired` entry and is not covered here; neither is `retransmit_timeout`.

`slotInv_tick_calm`: on such a tick `SlotInv` holds for the ticked row, which keeps the
fields `rel_of_slot_update` (Frame A) asks for, and every incarnation the row matched it
still matches.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickCalmIdle
open TcpLayerTopTimersTickCalmTail
open TcpLayerTopTimersTickRow (idleUtAtFar KeepAliveAbortDue)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickCalm

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The branches of `output.Conn.tick` at `now` that log nothing (see the module
docstring), as conditions on the row before the tick. -/
structure TickCalm {B E : Type} (row : conn.Conn B E) (now : U64) : Prop where
  timeWait : ¬ (row.state = conn.State.TimeWait ∧
    ((row.timers.time_wait.val ≤ now.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
      (now = seq.FAR ∧ row.incarnation.tw_at_far = true)))
  timers : TcpEffect.tickWakeDue row now = true →
    ¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∧
    ¬ idleUtAtFar row now ∧
    ¬ KeepAliveAbortDue row now ∧
    ¬ (row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val)
  orphan : TcpEffect.isFinWait2Due row now ≠ true

theorem TickCalm.withNow {B E : Type} {row : conn.Conn B E} {now : U64}
    (calm : TickCalm row now) (clock : U64) : TickCalm { row with now := clock } now :=
  ⟨calm.timeWait, calm.timers, calm.orphan⟩

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **A row tick that logs nothing.** Slot `i` holds `row` with a four-tuple, the tick
runs at the host clock (`now = clk`) and takes a branch that logs nothing
(`TickCalm`). Then the ticked row `row1` satisfies `SlotInv`, keeps generation,
four-tuple, binding, state, reset, reports, advice flag and deferred bit, and matches
every incarnation `row` matched. When the delayed-ACK timer fires, the newly owed ACK
is backed by `RowMatchesInc.ack_timer_unacked`. -/
theorem slotInv_tick_calm
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (hft : HasFourTuple row.state)
    (hnow : now = clk)
    (hcalm : TickCalm row now)
    (hrun : output.Conn.tick bR bM eR eM row now = ok row1) :
    SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row1 ∧
    row1.state = row.state ∧ row1.generation = row.generation ∧ row1.ends = row.ends ∧
    row1.bound = row.bound ∧ row1.reset = row.reset ∧ row1.reports = row.reports ∧
    row1.retrans.negative_advice_owed = row.retrans.negative_advice_owed ∧
    (row1.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    (∀ inc, RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row1 inc) := by
  subst hnow
  have hfr := h.slot_wf.connected
  obtain ⟨_, a2, a3, a4, _, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, a21, _, _, _,
    _, a26, _⟩ := hfr hft
  have hle : row.now.val ≤ now.val := h.row_now_le
  have hnow' : (if row.now.val < now.val then now else row.now) = now := by
    split
    · rfl
    · rename_i hn
      exact UScalar.eq_of_val_eq (by omega)
  have hidle : row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
      (row.idle = conn.Idle.Off →
        row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR) ∧
      (row.idle = conn.Idle.On →
        row.keep_alive_at.val = keepAliveDeadline row ∧
        row.user_timeout_at.val = userTimeoutDeadline row) := by
    obtain ⟨e1, _, e3, e4, -⟩ := h.idle_deadlines_exact
    exact ⟨e1, fun hoff => ⟨(e3 hoff).1, (e3 hoff).2.1⟩, e4⟩
  have hspec := TcpLayerTopTimersTickRto.output_tick_spec bR bM eR eM row now (fun _ => a2)
    (by omega) (span_of_room a6) a26.1 h.rtt_min_floor.2 a17 a18 a19 a20 hidle
  dsimp only at hspec
  rw [hnow'] at hspec
  obtain ⟨row', htick, hearly, _, _, hwake⟩ := hspec
  rw [hrun] at htick
  have hr1 : row1 = row' := ok_inj htick
  subst hr1
  have h0 := slotInv_now_bump h hle (Nat.le_refl _)
  by_cases hw : TcpEffect.tickWakeDue row now = true
  swap
  · have heq := hearly ⟨hw, hcalm.timeWait⟩
    subst heq
    exact ⟨h0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun inc hm => TcpLayerTopTimersTickRfc.rmi_now_bump hm hle⟩
  obtain ⟨hut, hfar, hka, hret⟩ := hcalm.timers hw
  obtain ⟨closed, rowI, hidl, _, hcf⟩ := hwake ⟨hw, hcalm.timeWait, hcalm.orphan⟩
  have hA := slotInv_owes_true h0 hft
  obtain ⟨rI', hI'⟩ := idle_due_kept_of bR bM eR eM
    ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn) now
    (fun _ => a2) hidle ⟨hut, hfar, hka⟩
  have hpair : (closed, rowI) = (false, rI') := ok_inj (hidl.symm.trans hI')
  have hcl : closed = false := (Prod.mk.inj hpair).1
  have hrI : rowI = rI' := (Prod.mk.inj hpair).2
  subst hcl
  subst hrI
  obtain ⟨hk, _⟩ := idle_due_kept bR bM eR eM
    ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn) rowI now
    (fun _ => a2) hidle hI'
  have hB := slotInv_idle_kept (deviceMtu := deviceMtu) hA hft rfl rfl hk
  have keptIdleFields := idleKept_fields hk
  have g1 : rowI.state = row.state := keptIdleFields.state
  have g2 : rowI.generation = row.generation := keptIdleFields.generation
  have g3 : rowI.ends = row.ends := keptIdleFields.ends
  have g4 : rowI.bound = row.bound := keptIdleFields.bound
  have g5 : rowI.reset = row.reset := keptIdleFields.reset
  have g6 : rowI.reports = row.reports := keptIdleFields.reports
  have g7 : rowI.retrans = row.retrans := keptIdleFields.retrans
  have g8 : rowI.cold_mask = row.cold_mask := keptIdleFields.cold_mask
  have g9 : rowI.owes = true := keptIdleFields.owes
  have g10 : rowI.send = row.send := keptIdleFields.send
  have g11 : rowI.recv = row.recv := keptIdleFields.recv
  have g12 : rowI.ecn = row.ecn := keptIdleFields.ecn
  have g15 : rowI.timers.retransmit = row.timers.retransmit := keptIdleFields.timers_retransmit
  have hftI : HasFourTuple rowI.state := by rw [g1]; exact hft
  have hrmiI : ∀ inc, RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) rowI inc := fun inc hm =>
    rmi_idle_kept (TcpLayerTopTimersTickRfc.rmi_owes_true (TcpLayerTopTimersTickRfc.rmi_now_bump hm hle))
      rfl (fun _ => Nat.le_trans a21 hle)
      (fun hoff => (h.idle_deadlines_exact.2.2.1 hoff).1)
      (fun hon => (h.idle_deadlines_exact.2.2.2.1 hon).1) hk
  obtain ⟨row2, hstep, a', at', pt', wt', hack_s, hpers_s, hwt, hrow1⟩ := hcf rfl
  subst hrow1
  have noRto : ¬ (rowI.timers.retransmit.val ≤ now.val ∧
      rowI.timers.retransmit.val < seq.FAR.val) := by
    rw [g15]
    exact hret
  have hstep' : row2 = rowI := by
    rw [ite_eq_right_of_eq_false _ _ (eq_false noRto)] at hstep
    exact hstep
  subst hstep'
  have stops : (pt' = seq.FAR ∧ TcpLayerNothingLeft.Stopped row2) ∨ pt' = row2.timers.persist := by
    split at hpers_s
    case isTrue due => exact .inl ⟨hpers_s, due.2⟩
    case isFalse => exact .inr hpers_s
  have hT := slotInv_tick_tail hB hftI g9 (tick_ack_cases hack_s) stops hwt
  exact ⟨hT, g1, g2, g3, g4, g5, g6, congrArg conn.RetransLimits.negative_advice_owed g7,
    by rw [g8], fun inc hm => rmi_tick_tail_of (hrmiI inc hm) (tick_ack_cases hack_s)⟩


/-- What a calm tick keeps: the timers past a row that was put off, what the retransmission timer runs for, and the
recorded handoff. -/
structure CalmTimersFrame {B E : Type} (row row' : conn.Conn B E) : Prop where
  retransmit : row'.timers.retransmit = row.timers.retransmit
  send : row'.send = row.send
  retrans : row'.retrans = row.retrans
  deadline : row'.timers.time_wait = row.timers.time_wait
  atFar : row'.tw_at_far = row.tw_at_far
  reopen : row'.reopen = row.reopen

theorem tick_calm_timers_keep
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (hft : HasFourTuple row.state)
    (hnow : now = clk)
    (hcalm : TickCalm row now)
    (hrun : output.Conn.tick bR bM eR eM row now = ok row1) :
    CalmTimersFrame row row1 := by
  subst hnow
  have hfr := h.slot_wf.connected
  obtain ⟨_, a2, a3, a4, _, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, a21, _, _, _,
    _, a26, _⟩ := hfr hft
  have hle : row.now.val ≤ now.val := h.row_now_le
  have hnow' : (if row.now.val < now.val then now else row.now) = now := by
    split
    · rfl
    · rename_i hn
      exact UScalar.eq_of_val_eq (by omega)
  have hidle : row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
      (row.idle = conn.Idle.Off →
        row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR) ∧
      (row.idle = conn.Idle.On →
        row.keep_alive_at.val = keepAliveDeadline row ∧
        row.user_timeout_at.val = userTimeoutDeadline row) := by
    obtain ⟨e1, _, e3, e4, -⟩ := h.idle_deadlines_exact
    exact ⟨e1, fun hoff => ⟨(e3 hoff).1, (e3 hoff).2.1⟩, e4⟩
  have hspec := TcpLayerTopTimersTickRto.output_tick_spec bR bM eR eM row now (fun _ => a2)
    (by omega) (TcpLayerTopInv.span_of_room a6) a26.1 h.rtt_min_floor.2 a17 a18 a19 a20 hidle
  dsimp only at hspec
  rw [hnow'] at hspec
  obtain ⟨row', htick, hearly, _, _, hwake⟩ := hspec
  rw [hrun] at htick
  have hr1 : row1 = row' := ok_inj htick
  subst hr1
  by_cases hw : TcpEffect.tickWakeDue row now = true
  swap
  · have heq := hearly ⟨hw, hcalm.timeWait⟩
    subst heq
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hut, hfar, hka, hret⟩ := hcalm.timers hw
  obtain ⟨closed, rowI, hidl, _, hcf⟩ := hwake ⟨hw, hcalm.timeWait, hcalm.orphan⟩
  obtain ⟨rI', hI'⟩ := idle_due_kept_of bR bM eR eM
    ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn) now
    (fun _ => a2) hidle ⟨hut, hfar, hka⟩
  have hpair : (closed, rowI) = (false, rI') := ok_inj (hidl.symm.trans hI')
  have hcl : closed = false := (Prod.mk.inj hpair).1
  have hrI : rowI = rI' := (Prod.mk.inj hpair).2
  subst hcl
  subst hrI
  obtain ⟨hk, _⟩ := idle_due_kept bR bM eR eM
    ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn) rowI now
    (fun _ => a2) hidle hI'
  have keptIdleFields := idleKept_fields hk
  have hfarI : rowI.tw_at_far = row.tw_at_far := by
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have g15 : rowI.timers.retransmit = row.timers.retransmit := keptIdleFields.timers_retransmit
  obtain ⟨row2, hstep, a', at', pt', wt', hack_s, hpers_s, hwt, hrow1⟩ := hcf rfl
  subst hrow1
  have noRto : ¬ (rowI.timers.retransmit.val ≤ now.val ∧
      rowI.timers.retransmit.val < seq.FAR.val) := by
    rw [g15]
    exact hret
  have hstep' : row2 = rowI := by
    rw [ite_eq_right_of_eq_false _ _ (eq_false noRto)] at hstep
    exact hstep
  subst hstep'
  exact ⟨g15, keptIdleFields.send, keptIdleFields.retrans, keptIdleFields.timers_time_wait, hfarI, keptIdleFields.reopen⟩
end

#print axioms slotInv_tick_calm

end TcpLayerTopTimersTickCalm
