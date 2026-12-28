import TcpLayer.Effect.Output.ResumeWait
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Lemmas.Timers.Quiet.OfferNoneOwed

/-! # The row `plan_row` plans is as quiet as the row it was given

Before it plans, `plan_row` moves the row's clock, seats the ISS of a SYN not sent yet, and starts the persist
timer of what waits (`resume_wait`). `planned_tickedQuiet` says that these steps keep `RowTickedQuiet` on a row
that owes output and no reset. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersQuiet

variable {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row seated planned : conn.Conn B E} {key : Array U8 32#usize} {micros clock now : U64} {unsent : Bool}

/-- The two outcomes of the step that seats an ISS. -/
theorem seated_cases (asked : user.Conn.syn_unsent iR iM eR eM { row with now := clock } = ok unsent)
    (seat : (if unsent then seat_syn_iss iR iM eR eM { row with now := clock } key micros now
      else ok { row with now := clock }) = ok seated) :
    seated = { row with now := clock } ∨ ∃ start sendCold,
      (row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived) ∧
      seated = { row with
        now := clock, incarnation.send := { row.incarnation.send with
          iss := start, una := start, next := start, max := start, wl2 := start },
        incarnation.congestion := { row.incarnation.congestion with recover := start },
        incarnation.isn := .Seated, incarnation.send_cold := sendCold,
        incarnation.isn_chosen_at := TcpEffect.isnTime now micros } := by
  cases unsent with
  | false => exact .inl (ok_inj seat).symm
  | true =>
    rw [TcpEffect.syn_unsent_eq] at asked
    obtain ⟨_, start, _, run, _, _, _, _, _, shape⟩ :=
      TcpLayerTopTimersEmitRow.seat_syn_iss_spec iR iM eR eM { row with now := clock } key micros now
    exact .inr ⟨start, _, ((TcpEffect.synUnsent_true _).mp (ok_inj asked)).2.1,
      (ok_inj (seat.symm.trans run)).trans shape⟩

private theorem seated_tickedQuiet {eff : U64} (quiet : RowTickedQuiet iR iM eR eM eff row)
    (asked : user.Conn.syn_unsent iR iM eR eM { row with now := clock } = ok unsent)
    (seat : (if unsent then seat_syn_iss iR iM eR eM { row with now := clock } key micros now
      else ok { row with now := clock }) = ok seated) : RowTickedQuiet iR iM eR eM eff seated := by
  obtain ⟨ack, wake, rto, mss, reset, wakeEq, waits⟩ := quiet
  rcases seated_cases asked seat with rfl | ⟨start, sendCold, syn, rfl⟩
  · exact ⟨ack, wake, rto, mss, reset, wakeEq, waits.closed, waits.opened⟩
  · refine ⟨ack, fun before => ?_, rto, mss, reset, wakeEq, waits.closed,
      fun _ past => absurd past (Nat.lt_irrefl _)⟩
    obtain ⟨retransmit, ack', timeWait, idle, persist | ⟨_, _, live, _⟩⟩ := wake before
    · exact ⟨retransmit, ack', timeWait, idle, .inl persist⟩
    · rcases syn with state | state <;> rw [state] at live <;> simp at live

private theorem waited_tickedQuiet {eff : U64} (quiet : RowTickedQuiet iR iM eR eM eff row)
    (owes : row.owes = true) (unreset : row.reset = .None) (since : U64) :
    RowTickedQuiet iR iM eR eM eff (TcpEffect.waitedFrom row since) := by
  unfold TcpEffect.waitedFrom
  rcases TcpEffect.waitTimersFrom_cases row since with same | ⟨-, -, -, past, waits, -, moved⟩
  · rw [same]; exact quiet
  · rw [moved]
    obtain ⟨ack, wake, rto, mss, reset, _, waitsOpen⟩ := quiet
    have live := waitsOpen.opened (fun closed => waitsOpen.closed closed (.inl owes) unreset) past
      ((TcpLayerTopTimersWaits.waitsWith_iff (TcpEffect.unsent_val row)).mp waits)
    refine ⟨ack, fun before => ?_, rto, mss, reset, TcpEffect.wakeOf_val _, waitsOpen.closed, waitsOpen.opened⟩
    obtain ⟨retransmit, ack', timeWait, idle, _⟩ := wake before
    exact ⟨retransmit, ack', timeWait, idle, .inr ⟨owes, unreset, live, _, conn.Conn.unsent_eq iR iM eR eM _, waits⟩⟩

/-- `plan_row` plans a row as quiet as the one it was given, that owes output and no reset too. -/
theorem planned_tickedQuiet {eff : U64} (quiet : RowTickedQuiet iR iM eR eM eff row)
    (owes : row.owes = true) (unreset : row.reset = .None)
    (asked : user.Conn.syn_unsent iR iM eR eM { row with now := clock } = ok unsent)
    (seat : (if unsent then seat_syn_iss iR iM eR eM { row with now := clock } key micros now
      else ok { row with now := clock }) = ok seated)
    (resume : output.Conn.resume_wait iR iM eR eM seated = ok planned) :
    RowTickedQuiet iR iM eR eM eff planned ∧ planned.owes = true ∧ planned.reset = .None := by
  have kept : seated.owes = true ∧ seated.reset = .None := by
    rcases seated_cases asked seat with rfl | ⟨_, _, _, rfl⟩ <;> exact ⟨owes, unreset⟩
  have quiet := seated_tickedQuiet quiet asked seat
  cases (TcpEffect.resume_wait_effect iR iM eR eM _ _).mp resume with
  | closed | held => exact ⟨waited_tickedQuiet quiet kept.1 kept.2 _, kept⟩
  | nothing | fits => exact ⟨quiet, kept⟩

/-- Before it plans, `plan_row` changes only the recovery point of the row's congestion state. -/
theorem planned_congestion (asked : user.Conn.syn_unsent iR iM eR eM { row with now := clock } = ok unsent)
    (seat : (if unsent then seat_syn_iss iR iM eR eM { row with now := clock } key micros now
      else ok { row with now := clock }) = ok seated)
    (resume : output.Conn.resume_wait iR iM eR eM seated = ok planned) :
    ∃ recover, planned.incarnation.congestion = { row.incarnation.congestion with recover := recover } := by
  obtain ⟨_, _, rfl⟩ := TcpEffect.resume_wait_shape resume
  rcases seated_cases asked seat with rfl | ⟨_, _, _, rfl⟩ <;> exact ⟨_, rfl⟩

end TcpLayerTopTimersQuiet
