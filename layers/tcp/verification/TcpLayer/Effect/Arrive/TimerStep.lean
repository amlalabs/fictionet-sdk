import TcpLayer.Effect.Arrive.FrameKeeps
import TcpLayer.Effect.Arrive.HoldForRto
import TcpLayer.Effect.Conn.EnterTimeWait
import TcpLayer.Effect.Output.TickWaiter
import TcpLayer.Effect.Ring.Clear
import TcpLayer.Inv.TopInv.HoldLater

/-! # What an arriving segment does to the retransmission timer (`TimerStep`)

An arriving segment sends nothing: SND.MAX, the row's clock and the millisecond whose octets are counted for
Timestamps stay, and SND.UNA never goes back. The retransmission timer keeps its time and its RTO, or runs for one RTO
from now at least. An acknowledgment of everything may leave the end of an ECN-Echo's hold on it, which may have
passed; then SND.UNA moved and nothing is in flight.

SND.NXT stays back at SND.UNA after a timeout, and the octet that goes into a closed window stays owed, until SND.UNA
moves (`TimerView.Rewound`). Three steps in the middle of the receive path do not keep that by themselves: the new
window, the probe's answer, and the window of our SYN's acknowledgment. For these there is `TimerRuns`.

The files `AckTimerStep`, `TextTimerStep` and `OpenTimerStep` follow this through the receive path, as the files on
`Keeps` do. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerArrive

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- What `TimerStep` reads of a row: `due` is one RTO after its clock, `count` the timeouts since the last ACK. -/
structure TimerView where
  now : U64
  stamps : U64
  max : U64
  una : U64
  handoff : conn.FirstHandoff
  timer : U64
  due : U64
  iss : U64
  sndNxt : U64
  window : U64
  count : U8
  resend : conn.Resend
  len : Usize
  rxt : U64

abbrev timerView (row : conn.Conn B E) : TimerView where
  now := row.now
  stamps := row.send_cold.ts_bytes_at
  max := row.send.max
  una := row.send.una
  handoff := row.retrans.first_handoff
  timer := row.timers.retransmit
  due := rtoFromNow row
  iss := row.send.iss
  sndNxt := row.send.next
  window := row.send.window
  count := row.retrans.retransmissions
  resend := row.resend
  len := row.send_buffer.len
  rxt := row.send_cold.rxt

/-- SND.NXT is back at SND.UNA with octets outstanding, no octet past SND.UNA counts as retransmitted, and the octet that
goes into a closed window is owed (`TcpLayerTopInv.ProbeOwed`). -/
def TimerView.Rewound (row : TimerView) : Prop :=
  row.sndNxt = row.una ∧ row.una.val < row.max.val ∧ row.rxt.val ≤ row.una.val ∧
    (row.una ≠ row.iss → row.window = 0#u64 ∨ row.count = 0#u8 → row.resend = .First ∨ row.len = 0#usize)

/-- What a step of the receive path leaves of the send side: see the head of the file. -/
structure TimerView.Runs (next row : TimerView) : Prop where
  now : next.now = row.now
  stamps : next.stamps = row.stamps
  max : next.max = row.max
  una : row.una.val ≤ next.una.val
  handoff : next.handoff = .Deferred → row.handoff = .Deferred
  timer : next.una.val < next.max.val ∨ next.una = row.una →
    next.due.val ≤ next.timer.val ∨ (next.timer = row.timer ∧ next.due = row.due)

/-- The step leaves a row that a timeout took back as it is, unless SND.UNA moves. -/
structure TimerView.Step (next row : TimerView) : Prop extends next.Runs row where
  back : next.una = row.una → row.Rewound → next.Rewound

/-- The step from `row` to `next` is one inside the receive path. -/
abbrev TimerRuns (next row : conn.Conn B E) : Prop := (timerView next).Runs (timerView row)

/-- The step from `row` to `next` is one of the receive path. -/
abbrev TimerStep (next row : conn.Conn B E) : Prop := (timerView next).Step (timerView row)

theorem TimerView.Runs.trans {last next row : TimerView} (second : last.Runs next) (first : next.Runs row) :
    last.Runs row where
  now := second.now.trans first.now
  stamps := second.stamps.trans first.stamps
  max := second.max.trans first.max
  una := first.una.trans second.una
  handoff := first.handoff ∘ second.handoff
  timer runs := by
    have older := first.una
    have newer := second.una
    have max := congrArg UScalar.val second.max
    have here : last.una.val < last.max.val ∨ last.una = next.una :=
      runs.imp_right fun same => UScalar.eq_of_val_eq (by have := congrArg UScalar.val same; omega)
    have before : next.una.val < next.max.val ∨ next.una = row.una :=
      runs.imp (fun flight => by omega) fun same =>
        UScalar.eq_of_val_eq (by have := congrArg UScalar.val same; omega)
    refine (second.timer here).elim .inl fun ⟨timer, due⟩ => ?_
    exact (first.timer before).imp (fun later => by rwa [timer, due]) fun same =>
      ⟨timer.trans same.1, due.trans same.2⟩

theorem TimerView.Step.trans {last next row : TimerView} (second : last.Step next) (first : next.Step row) :
    last.Step row where
  toRuns := second.toRuns.trans first.toRuns
  back same rewound := by
    have older := first.una
    have newer := second.una
    have still : next.una = row.una := UScalar.eq_of_val_eq (by have := congrArg UScalar.val same; omega)
    exact second.back (same.trans still.symm) (first.back still rewound)

theorem TimerRuns.trans {last next row : conn.Conn B E} (second : TimerRuns last next) (first : TimerRuns next row) :
    TimerRuns last row :=
  TimerView.Runs.trans second first

theorem TimerStep.trans {last next row : conn.Conn B E} (second : TimerStep last next) (first : TimerStep next row) :
    TimerStep last row :=
  TimerView.Step.trans second first

/-- SND.UNA moved. -/
theorem TimerView.Step.of_moved {next row : TimerView} (runs : next.Runs row) (moved : row.una.val < next.una.val) :
    next.Step row :=
  ⟨runs, fun same => absurd (congrArg UScalar.val same).symm moved.ne⟩

/-- The timer is stopped. -/
theorem TimerStep.of_stopped {next row : conn.Conn B E} (stopped : next.timers.retransmit = seq.FAR)
    (now : next.now = row.now) (stamps : next.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at)
    (max : next.send.max = row.send.max) (una : next.send.una = row.send.una)
    (handoff : next.retrans.first_handoff = .Deferred → row.retrans.first_handoff = .Deferred)
    (back : (timerView row).Rewound → (timerView next).Rewound := by exact id) : TimerStep next row :=
  ⟨⟨now, stamps, max, (congrArg UScalar.val una).ge, handoff, fun _ => .inl (stopped.symm ▸ TcpLayerTopInv.le_far _ : _ ≤ next.timers.retransmit.val)⟩,
    fun _ => back⟩

/-- A step that writes nothing `TimerRuns` reads. -/
macro "timer_runs" : tactic => `(tactic| exact ⟨rfl, rfl, rfl, Nat.le_refl _, id, fun _ => .inr ⟨rfl, rfl⟩⟩)

/-- The step from the row whose clock is set to the arrival's. -/
theorem TimerStep.at_now {next row : conn.Conn B E} (step : TimerStep next row) :
    TimerStep next { row with now := next.now } := by
  rw [show next.now = row.now from step.now]
  exact step

/-- A step that writes nothing `TimerStep` reads, or owes the first segment again. -/
macro "timer_row" : tactic => `(tactic| exact ⟨by timer_runs, fun _ => by
  first
    | exact id
    | exact fun old => ⟨old.1, old.2.1, old.2.2.1, fun _ _ => .inl rfl⟩
    | exact fun old => ⟨old.1, old.2.1, Nat.le_refl _, fun _ _ => .inl rfl⟩⟩)

theorem refresh_cold_mask_timer {row next : conn.Conn B E}
    (run : conn.Conn.refresh_cold_mask iR iM eR eM row = ok next) : TimerStep next row := by
  obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM row
  obtain rfl := Library.ok_inj (run.symm.trans shaped)
  timer_row

theorem arm_idle_timer {row next : conn.Conn B E} (run : alive.Conn.arm_idle iR iM eR eM row = ok next) :
    TimerStep next row := by
  rw [arm_idle_eq] at run
  obtain rfl := Library.ok_inj run
  timer_row

theorem heard_timer {row next : conn.Conn B E} {now : U64}
    (run : alive.Conn.heard iR iM eR eM row now = ok next) : TimerStep next row := by
  cases (TcpLayerHeard.heard_effect iR iM eR eM row now next).mp run with
  | on _ arm =>
    have kept := arm_idle_timer arm
    exact kept
  | off => timer_row

theorem close_row_timer {row next : conn.Conn B E} (run : arrive.Conn.close_row iR iM eR eM row = ok next) :
    TimerStep next row := by
  rw [close_row_eq] at run
  obtain rfl := Library.ok_inj run
  exact .of_stopped (by unfold conn.Timers.NONE; rfl) rfl rfl rfl rfl nofun

theorem passive_back_to_listen_timer {row next : conn.Conn B E}
    (run : arrive.Conn.passive_back_to_listen iR iM eR eM row = ok next) : TimerStep next row := by
  cases (TcpLayerPassiveBackToListen.passive_back_to_listen_effect iR iM eR eM row next).mp run with
  | mk listen =>
    rw [listen_again_eq] at listen
    obtain rfl := Library.ok_inj listen
    unfold TcpLayerPassiveBackToListen.abandon
    split <;> exact .of_stopped (by unfold conn.Timers.NONE; rfl) rfl rfl rfl rfl nofun
      fun old => ⟨old.1, old.2.1, old.2.2.1, fun _ _ => .inr rfl⟩

theorem reset_timer {row next : conn.Conn B E} (run : arrive.Conn.reset iR iM eR eM row = ok next) :
    TimerStep next row := by
  cases (TcpLayerReset.reset_effect iR iM eR eM row next).mp run with
  | listen _ _ back refresh =>
    have kept := (refresh_cold_mask_timer refresh).trans (passive_back_to_listen_timer back)
    exact kept
  | close _ _ closed cleared _ _ refresh =>
    have kept := close_row_timer closed
    have masked := refresh_cold_mask_timer refresh
    rw [ring_clear_eq] at cleared
    obtain rfl := Library.ok_inj cleared
    refine masked.trans ⟨.trans (by timer_runs) kept.toRuns, fun same old => ?_⟩
    obtain ⟨back, out, rxt, -⟩ := kept.back same old
    exact ⟨back, out, rxt, fun _ _ => .inr rfl⟩

theorem enter_time_wait_timer {row next : conn.Conn B E} {now : U64}
    (run : conn.Conn.enter_time_wait iR iM eR eM row now = ok next) : TimerStep next row := by
  rw [conn.Conn.enter_time_wait_eq] at run
  simp only [lift, bind_ok, settle_eq] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  exact .of_stopped (by unfold conn.Timers.NONE; rfl) rfl rfl rfl rfl id

end TcpEffect
