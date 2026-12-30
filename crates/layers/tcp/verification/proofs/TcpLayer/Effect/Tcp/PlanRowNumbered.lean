import TcpLayer.Effect.Output.ArmPersist
import TcpLayer.Effect.Output.Hold
import TcpLayer.Effect.Output.RestartAfterIdle
import TcpLayer.Effect.Output.ResumeWait
import TcpLayer.Effect.Tcp.LessonWalk
import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Effect.Tcp.SeatSynIss
import TcpLayer.Effect.User.SeatIss
import TcpLayer.Effect.User.SynUnsent

/-! # A row that was planned has its initial number

`plan_row` first gives a number to a SYN that has none, and nothing after that takes it away. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row out : conn.Conn B E} {key : Array U8 32#usize} {micros now : U64}

theorem seat_syn_iss_seated (run : seat_syn_iss iR iM eR eM row key micros now = ok out) :
    out.incarnation.isn = .Seated := by
  rw [seat_syn_iss_eq] at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, seat, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  exact (seat_iss_seated seat :)

theorem plan_row_numbered {built next : output.Built} {result : U8}
    (run : plan_row iR iM eR eM row key micros built now = ok (result, out, next)) : synUnsent out = false := by
  rw [plan_row_eq] at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨unsent, asked, run⟩ := Library.bind_ok_inv run
  obtain ⟨seated, seat, run⟩ := Library.bind_ok_inv run
  have numbered : synUnsent seated = false := by
    cases unsent with
    | true => simp [synUnsent, seat_syn_iss_seated seat]
    | false => obtain rfl := Library.ok_inj seat; exact Library.ok_inj ((syn_unsent_eq ..).symm.trans asked)
  obtain ⟨_, resume, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, rfl⟩ := resume_wait_shape resume
  obtain ⟨planned, -, run⟩ := Library.bind_ok_inv run
  cases planned with
  | Nothing => cases (Library.ok_pair_inj run).2; exact numbered
  | Held =>
    obtain ⟨_, held, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    cases (hold_effect ..).mp held with
    | mk arm => cases (arm_persist_effect ..).mp arm <;> exact numbered
  | Segment =>
    walk_lesson first
      | (with_reducible have same := (Library.ok_pair_inj run).2); cases same; exact numbered
      | obtain ⟨⟨_, _⟩, idle, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, _, rfl⟩ := restart_after_idle_shape _ _ _ _ idle

end TcpEffect
