import TcpLayer.Effect.Tcp.PlanRowWaiter
import TcpLayer.Effect.User.SynUnsent
import TcpLayer.Lemmas.Late.Rest.Held
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.OfferRow.PlanOpenUnaLeOrQuiet
import TcpLayer.Lemmas.Timers.OfferRow.ResumeSettled
import TcpLayer.Lemmas.Timers.Plan.PlanNeNothingOfUnsentPos
import TcpLayer.Lemmas.Walk

/-! # Planning a segment keeps the time text waits from

The planner always has a plan or a hold for text that waits, and with nothing in flight it plans nothing below
SND.MAX, so no retransmission is refused. A restart after idle changes the congestion window alone. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect TcpLayerTopInv TcpLayerTopTimersOfferRow

set_option autoImplicit false

namespace TcpLayerLate

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {law : PoolProofs.Lawful eR eM} {row out : conn.Conn B E} {now : U64}

private theorem TextRests.plans (rests : TextRests row) (nothing : output.Conn.plan iR iM eR eM row = ok .Nothing) : False :=
  TcpLayerTopTimersPlan.plan_ne_nothing_of_waits iR iM eR eM row _ rests.opened (conn.Conn.unsent_eq ..)
    ((TcpLayerTopTimersWaits.waitsWith_iff (unsent_val row)).mpr
      rests.waits) nothing

/-- What is planned that takes up sequence numbers starts at SND.MAX or after it. -/
private theorem TextRests.new_ (law : PoolProofs.Lawful eR eM) (rests : TextRests row) {plan : output.Plan}
    (run : output.Conn.plan iR iM eR eM row = ok (.Segment plan)) (before : plan.seq < row.incarnation.send.max)
    (occupies : (((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) || probing row) = true) : False := by
  rw [probing_of_window rests.window, Bool.or_false] at occupies
  cases (plan_effect iR iM eR eM row _).mp run with
  | ack state | syn state | synReceived state => rcases rests.opened with is | is | is | is | is | is <;> simp_all [AckOnly]
  | opened _ run =>
    rcases plan_open_una_le_or_quiet iR iM eR eM law row plan rests.acked.le (congrArg UScalar.val rests.next).ge run with
      hot | quiet
    · exact absurd (hot.1.trans_lt before) (by rw [rests.una]; exact Nat.lt_irrefl _)
    · exact absurd (quiet.1.symm.trans occupies) (by decide)

/-- A congestion window restarted after idle still takes octets (RFC 5681 section 4.1). -/
private theorem restarted {idle : Prop} [Decidable idle] {smss old new : Nat}
    (is : new = if idle then min (TcpProtoSpec.initialWindow smss) old else old) (pos : 0 < smss) (was : 0 < old) : 0 < new := by
  rw [is]
  split
  · exact Nat.lt_min.mpr ⟨pos.trans (TcpLayerTopRowReads.lt_initialWindow pos), was⟩
  · exact was

private theorem of_restart {again : Bool} (run : output.Conn.restart_after_idle iR iM eR eM row now = ok (again, out)) :
    RestKept law row out := by
  have kept (congestion : congestion.Congestion) (cc : conn.Cc) (same : row.incarnation.congestion.mss.val ≤ 65535 →
      congestion.mss = row.incarnation.congestion.mss ∧ congestion.recovery = row.incarnation.congestion.recovery ∧
        (0 < row.incarnation.congestion.mss.val → 0 < row.incarnation.congestion.cwnd.val → 0 < congestion.cwnd.val)) :
      RestKept law row { row with incarnation := { row.incarnation with congestion, cc } } := fun rests =>
    ⟨⟨rests.opened, rests.acked, rests.una, rests.next, rests.text, rests.window⟩, fun since counts =>
      have ⟨mss, recovery, cwnd⟩ := same counts.mss
      have frame : RestFrame row { row with incarnation := { row.incarnation with congestion, cc } } := { mss, recovery, cwnd }
      frame.counts counts rests.window (counts.waits.of_frame id)⟩
  cases (restart_after_idle_effect iR iM eR eM row now _).mp run with
  | put_off | unchanged => exact RestKept.refl row
  | reno _ _ _ _ _ _ restart =>
    refine kept _ _ fun mss => ?_
    obtain ⟨_, answers, cwnd, -, same, recovery, -⟩ := TcpLayerTopTimersEmitSent.idle_restart_spec _ _ _ mss
    obtain rfl := Library.ok_inj (restart.symm.trans answers)
    exact ⟨same, recovery, restarted cwnd⟩
  | cubic _ _ _ _ _ _ restart =>
    refine kept _ _ fun mss => ?_
    obtain ⟨_, _, answers, cwnd, -, same, recovery, -⟩ := TcpLayerTopTimersEmitSent.cubic_idle_restart_spec _ _ _ _ mss
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj (restart.symm.trans answers)
    exact ⟨same, recovery, restarted cwnd⟩

private theorem planned_row {code code' : U8} {built built' : output.Built}
    (run : ok (code, row, built) = ok (code', out, built')) : row = out :=
  (Prod.mk.inj (Library.ok_pair_inj run).2).1

/-- **Planning a segment keeps the time text waits from.** -/
theorem RestKept.of_plan_row {key : Array U8 32#usize} {micros : Std.U64} {built next : output.Built} {result : U8}
    (run : plan_row iR iM eR eM row key micros built now = ok (result, out, next)) : RestKept law row out := by
  rw [plan_row_eq] at run
  obtain ⟨clock, readClock, run⟩ := Library.bind_ok_inv run
  obtain ⟨want, unsent, run⟩ := Library.bind_ok_inv run
  obtain ⟨seated, seat, run⟩ := Library.bind_ok_inv run
  have time : row.now.val ≤ clock.val ∧ now.val ≤ clock.val := by
    split at readClock <;> obtain rfl := Library.ok_inj readClock <;> scalar_tac
  have first : RestKept law row seated ∧ (TextRests seated → now.val ≤ seated.now.val) := by
    cases want with
    | false =>
      obtain rfl := Library.ok_inj seat
      exact ⟨.of_frame {} fun _ _ waits => waits.of_frame id time.1, fun _ => time.2⟩
    | true =>
      rw [syn_unsent_eq] at unsent
      have syn := ((synUnsent_true _).mp (Library.ok_inj unsent)).2.1
      have ended : ¬ Opened seated.incarnation.state := by
        rw [seat_syn_iss_state seat]
        rcases syn with is | is <;> rw [is] <;> unfold Opened <;> simp
      exact ⟨.of_ended ended, fun rests => (ended rests.opened).elim⟩
  obtain ⟨resumed, resume, run⟩ := Library.bind_ok_inv run
  have settled := resume_wait_settled resume
  have second : RestKept law seated resumed ∧ resumed.now = seated.now := by
    rcases ((resume_wait_effect iR iM eR eM seated resumed).mp resume).sooner with rfl | ⟨_, -, sooner, rfl⟩
    · exact ⟨.refl _, rfl⟩
    · exact ⟨.of_frame {} fun _ _ waits => waits.of_frame id (persist := Nat.le_of_lt sooner), rfl⟩
  refine (first.1.trans second.1).trans ?_
  have time : TextRests resumed → now.val ≤ resumed.now.val := fun rests => second.2 ▸ first.2 (second.1 rests).1
  obtain ⟨planned, plan, run⟩ := Library.bind_ok_inv run
  cases planned with
  | Nothing =>
    obtain rfl := planned_row run
    have frame : RestFrame resumed { resumed with owes := false } := {}
    exact fun rests => ((frame.rests rests).plans plan).elim
  | Held =>
    obtain ⟨_, held, run⟩ := Library.bind_ok_inv run
    obtain rfl := planned_row run
    exact .of_hold time settled plan held
  | Segment p =>
    -- The row that is sent from: after a restart, or as it was.
    rcases TcpLayerWalk.ite_cases run with ⟨-, run⟩ | ⟨-, run⟩
    case' inl =>
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      rcases TcpLayerWalk.ite_cases run with ⟨-, run⟩ | ⟨-, run⟩
      case' inl =>
        obtain ⟨⟨_, _⟩, restart, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        have kept : RestKept law resumed _ := of_restart restart
        obtain ⟨_, _, -, rfl⟩ := restart_after_idle_shape iR iM eR eM restart
        rcases TcpLayerWalk.ite_cases run with ⟨-, run⟩ | ⟨-, run⟩
        case' inl => obtain rfl := planned_row run; exact kept
    all_goals
      rcases TcpLayerWalk.ite_cases run with ⟨before, run⟩ | ⟨-, run⟩
      · simp only [lift, bind_ok, probing_eq] at run
        rcases TcpLayerWalk.ite_cases run with ⟨occupies, run⟩ | ⟨-, run⟩
        · have none_ (same : TextRests out → TextRests resumed) : RestKept law resumed out := fun rests =>
            ((same rests).new_ law plan before occupies).elim
          obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
          rcases TcpLayerWalk.ite_cases run with ⟨-, run⟩ | ⟨-, run⟩
          · obtain ⟨sent, -, run⟩ := Library.bind_ok_inv run
            cases sent <;> obtain rfl := planned_row run <;> first | exact kept | exact .refl _
          · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
            obtain ⟨ack, -, run⟩ := Library.bind_ok_inv run
            cases ack with
            | none =>
              obtain rfl := planned_row run
              exact none_ fun ⟨opened, acked, una, next, text, window⟩ => ⟨opened, acked, una, next, text, window⟩
            | some =>
              obtain ⟨sent, -, run⟩ := Library.bind_ok_inv run
              cases sent <;> obtain rfl := planned_row run <;>
                exact none_ fun ⟨opened, acked, una, next, text, window⟩ => ⟨opened, acked, una, next, text, window⟩
        · obtain ⟨sent, -, run⟩ := Library.bind_ok_inv run
          cases sent <;> obtain rfl := planned_row run <;> first | exact kept | exact .refl _
      · obtain ⟨sent, -, run⟩ := Library.bind_ok_inv run
        cases sent <;> obtain rfl := planned_row run <;> first | exact kept | exact .refl _

end TcpLayerLate
