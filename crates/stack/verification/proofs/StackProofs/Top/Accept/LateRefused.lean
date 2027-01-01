import StackProofs.Acceptance.Late
import StackProofs.Top.Accept.FinalDone
import StackProofs.Top.Accept.LateLookup
import StackProofs.Top.Accept.LateSolicitation
import StackProofs.Top.Accept.LateTcpEnded
import StackProofs.Top.Accept.LinkLateRefused
import StackProofs.Top.Accept.ReadsStored
import StackProofs.Top.Accept.RefusedTcpEnds
import StackProofs.Top.Glue.PollEndReasm

/-! # What is late after a poll that was held up

`PollDoes.late` for a poll in which the device refused a frame (`CallRan.lateRefused`), or which sent all it has to inside the host
(`CallRan.lateFull`), by the arms of `Late`: no timer of Neighbor Discovery is late
(`CallRan.link_not_late`), no reassembly is overdue (`CallRan.ip_not_overdue`, whatever the device took), no connection
is over (`RefusedTcpEnds`), and none waits whose last ACK came. What TCP has to send may wait,
by the text, and a Router Solicitation and an ARP request for a refused frame. -/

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
  have runs := IpLayerTop.runs_any_start control.runs
  rw [c.holds.ip, c.records.ipLog] at runs
  obtain ⟨_, _, _, _, _, _, _, _, -, here, same, loop⟩ := c.sending_loop sending
  have later := egress_loop_reasm_later (public_poll_step_laws p) loop here
  rw [same] at later
  have early := ipNativeUnifiedRel_none_due (reached_ip c.there) later runs _ inside
  rw [last_now_eq_msOf c.there.lower.timeRead, ← c.ran.shown.clock_after] at early
  dsimp only at early
  omega

private theorem CallRan.late_held (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (sending : sends step.call = true) {full : Prop} (held : step.noRoom ∨ full)
    (solicited : ¬ LinkNow s (r.and (recordsSeen seen items)) fun q => SolicitationLate step.noRoom q (msOf step.now))
    (looked : s.link.bareIp = false → ¬ step.noRoom →
      ¬ LinkNow s (r.and (recordsSeen seen items)) fun q => ArpLate q.state (msOf step.now))
    {polledAt : List (Nat × Records)} : ¬ Late codeOffsets s (r.and (recordsSeen seen items)) polledAt step.noRoom full
        (msOf step.now) := by
  rintro (late | late | ⟨ether, taken, late⟩ | late | ⟨_, _, _, _, _, _, _, _, _, _, free⟩ |
    ⟨_, cs, c', log, named, reads, now_, took, live, over | closed | over⟩)
  · exact c.link_not_late sending late
  · exact solicited late
  · exact looked ether taken late
  · exact c.ip_not_overdue sending late
  · exact free (.refused held)
  · exact c.time_wait_not_over sending ⟨cs, c', log, named, reads, now_, took, live, over⟩
  · exact not_last_ack_waits c.there c.holds c.records ⟨cs, c', log, named, reads, now_, took, live, closed⟩
  · exact c.user_timeout_not_over sending ⟨cs, c', log, named, reads, now_, took, live, over⟩

/-- `PollDoes.late` when the device refused a frame. -/
theorem CallRan.lateRefused (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (sending : sends step.call = true) (refused : step.refused ≠ []) {polledAt : List (Nat × Records)}
    {full : Prop} : ¬ Late codeOffsets s (r.and (recordsSeen seen items)) polledAt step.noRoom full (msOf step.now) :=
  c.late_held sending (.inl refused) (fun ⟨_, _, _, _, _, _, took⟩ => took refused) fun _ taken => (taken refused).elim

/-- `PollDoes.late` when the device took every frame, and the poll sent all it has to inside the host. -/
theorem CallRan.lateFull (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (sending : sends step.call = true) {told : Program} (stood : Stood codeOffsets s n after next told
        (r.and (recordsSeen seen items)))
    (rest : LowerAtRest after (msOf step.now)) {full : Prop} (is : full) {polledAt : List (Nat × Records)} :
    ¬ Late codeOffsets s (r.and (recordsSeen seen items)) polledAt step.noRoom full (msOf step.now) :=
  c.late_held sending (.inr is) (fun ⟨q, runs, late⟩ =>
    solicitation_not_late_at_rest stood rest ⟨q, runs, late.imp_right (.imp_right (.imp_right (.imp_right fun _ => not_false)))⟩)
    fun ether _ => lookup_not_late_at_rest stood rest ether

#print axioms CallRan.lateRefused
#print axioms CallRan.lateFull

end StackAccept
