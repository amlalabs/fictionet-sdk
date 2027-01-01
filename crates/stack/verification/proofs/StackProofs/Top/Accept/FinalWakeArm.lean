import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.WakesForTcpRun
import StackProofs.Top.Accept.WakesForIpBothRun

/-! # `PollSays` from the fields of `WakesFor`, one by one

`WakeArm step F` is `F` of the time a question for the next poll counts from and of its answer, as
`PollSays` reads them off the step, and nothing for any other call. `WakeTcp` and `WakeIpBoth` are two
of them. `PollSays.of_arms` puts the eight fields together.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

/-- `F` of what a question for the next poll counts from and of its answer. -/
def WakeArm (step : Step) (F : Int → Option Int → Prop) : Prop :=
  match step.call with
  | .wakeAt asked due => F (countsFrom step.now asked.micros.val) (due.map (·.micros.val))
  | .wakeIn asked wait => F (countsFrom step.now asked.micros.val)
      (wait.map fun d => countsFrom step.now asked.micros.val + ClockEnd.micros d)
  | _ => True

theorem WakeArm.of_tcp {o : Offsets} {s : Settings} {r : Records} {step : Step} (wake : WakeTcp o s r step) :
    WakeArm step fun from_ due => ∀ t, Deadline (tcpRules o s) r.tcpLog t → Before from_ due t := by
  unfold WakeTcp at wake
  unfold WakeArm
  cases said : step.call <;> simp only [said] at wake ⊢ <;> exact wake

theorem WakeArm.of_ip {s : Settings} {r : Records} {step : Step} (wake : WakeIpBoth s r step) :
    WakeArm step fun from_ due =>
      ∀ t, Deadline (ipRules s) r.ipLog t ∨ Deadline (ipDuties s) r.ipLog t → Before from_ due t := by
  unfold WakeIpBoth at wake
  unfold WakeArm
  cases said : step.call <;> simp only [said] at wake ⊢ <;> exact wake

/-- A call that reaches no layer adds nothing to the records. -/
theorem CallRan.adds_nothing {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {before after : p.State}
    {call : PublicCall p before after} {m next : PublicModel p} {seen : List (PublicObservation p)}
    {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program}
    {r : Records} {step : Step} (c : CallRan o s n call m next seen entries calls items g r step)
    (free : call.layerFree = true) : r.and (recordsSeen seen items) = r := by
  obtain ⟨rfl, -⟩ := c.saw.of_free free
  obtain rfl := no_items c.items rfl
  exact r.and_nothing

/-- The eight fields, and the clause for every other call, give `PollSays`. -/
theorem PollSays.of_arms {o : Offsets} {s : Settings} {r more : Records} {g : Program} {step : Step}
    (others : (∀ asked due, step.call ≠ .wakeAt asked due) → (∀ asked wait, step.call ≠ .wakeIn asked wait) →
      PollSays o s r more g step)
    (link : WakeArm step fun from_ due =>
      ∀ t, Deadline (linkRules s) r.linkLog t ∨ Deadline (linkDuties s) r.linkLog t → Before from_ due t)
    (ip : WakeArm step fun from_ due =>
      ∀ t, Deadline (ipRules s) r.ipLog t ∨ Deadline (ipDuties s) r.ipLog t → Before from_ due t)
    (tcp : WakeArm step fun from_ due => ∀ t, Deadline (tcpRules o s) r.tcpLog t → Before from_ due t)
    (late : WakeArm step fun from_ due =>
      ∀ t, msOf from_ ≤ t →
        Late o s r (g.polledAt ++ [(msOf from_, r)]) False False t → Before from_ due (t + 1))
    (now : WakeArm step fun from_ due => due = some from_ ∨ NothingLeft o s r g False False step.addressing from_)
    (spaced : WakeArm step fun from_ due =>
      ∀ who, (∃ hop, Wants o s r g step.addressing (msOf from_) hop who ∧ NoRequestYet s r (msOf from_) hop) →
        (∀ hop, Wants o s r g step.addressing (msOf from_) hop who → ¬ LinkWaits s r hop) →
        ∀ t, msOf from_ < t → (∀ hop, Wants o s r g step.addressing (msOf from_) hop who → ¬ NoRequestYet s r t hop) →
          Before from_ due (t + 1))
    (spacedMessage : WakeArm step fun from_ due =>
      IpNow s r fun st => ∀ f rest, st.q.owed = f :: rest →
        NoRequestYet s r (msOf from_) f.nextHop → ¬ LinkWaits s r f.nextHop →
          ∀ t, msOf from_ < t → ¬ NoRequestYet s r t f.nextHop → Before from_ due (t + 1))
    (later : WakeArm step fun from_ due =>
      ∀ polled, g.settledAt = some polled → msOf polled = msOf from_ → msOf from_ < msOf (2 ^ 64 - 1) →
        ∀ at_, due = some at_ → msOf from_ < msOf at_) :
    PollSays o s r more g step := by
  unfold WakeArm at link ip tcp late now spaced spacedMessage later
  cases said : step.call with
  | wakeAt asked due =>
    unfold PollSays
    simp only [said] at link ip tcp late now spaced spacedMessage later ⊢
    exact ⟨link, ip, tcp, late, now, spaced, spacedMessage, later⟩
  | wakeIn asked wait =>
    unfold PollSays
    simp only [said] at link ip tcp late now spaced spacedMessage later ⊢
    exact ⟨link, ip, tcp, late, now, spaced, spacedMessage, later⟩
  | _ => exact others (by simp [said]) (by simp [said])

end StackAccept
