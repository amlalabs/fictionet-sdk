import StackProofs.Acceptance.Late
import StackProofs.Top.Accept.FinalDone
import StackProofs.Top.Accept.FinalOpenTells
import StackProofs.Top.Accept.LateTcpEnded
import StackProofs.Top.Accept.ReadsStored
import StackProofs.Top.Glue.PollEndReasm

/-! # What is late after a poll in which the device refused a frame

`CallRan.lateRefused` is `PollDoes.late` for such a poll, by the arms of `Late`. Proved here: no reassembly is overdue
(`CallRan.ip_not_overdue`, whatever the device took), and no connection waits whose last ACK came. A Router Solicitation and what
TCP has to send may wait for a refused frame, by the text.

It is NOT proved: it reads the three arms of `FinalOpenTells`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

/-- After a poll that sends, no reassembly is overdue. -/
theorem CallRan.ip_not_overdue (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (sending : sends step.call = true) :
    ¬ IpNow s (r.and (recordsSeen seen items)) fun st => st.q.Overdue (msOf step.now + 1) := by
  rintro ⟨st, control, k, open_, inside, -, over⟩
  have runs := controlRun_runs control
  rw [c.holds.ip, c.records.ipLog] at runs
  obtain ⟨_, _, _, _, _, _, _, _, -, here, same, loop⟩ := c.sending_loop sending
  have later := egress_loop_reasm_later (public_poll_step_laws p) loop here
  rw [same] at later
  have early := ipNativeUnifiedRel_none_due (reached_ip c.there) later runs _ inside
  rw [last_now_eq_msOf c.there.lower.maxTime c.there.lower.timeRead, ← c.ran.shown.clock_after] at early
  dsimp only at early
  omega

/-- `PollDoes.late` when the device refused a frame. -/
theorem CallRan.lateRefused (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (sending : sends step.call = true) (refused : step.refused ≠ []) {polledAt : List (Nat × Records)} :
    ¬ Late codeOffsets s (r.and (recordsSeen seen items)) polledAt step.noRoom (msOf step.now) := by
  rintro (late | ⟨_, _, _, _, _, _, took⟩ | late | ⟨_, _, _, _, _, _, _, _, _, _, free⟩ |
    ⟨_, cs, c', log, named, reads, now_, took, live, over | closed | over⟩)
  · exact FinalOpen.link_late c sending refused late
  · exact took refused
  · exact c.ip_not_overdue sending late
  · exact free (.refused refused)
  · exact FinalOpen.time_wait_over c sending refused ⟨cs, c', log, named, reads, now_, took, live, over⟩
  · exact not_last_ack_waits c.there c.holds c.records ⟨cs, c', log, named, reads, now_, took, live, closed⟩
  · exact FinalOpen.user_timeout_over c sending refused ⟨cs, c', log, named, reads, now_, took, live, over⟩

#print axioms CallRan.ip_not_overdue

end StackAccept
