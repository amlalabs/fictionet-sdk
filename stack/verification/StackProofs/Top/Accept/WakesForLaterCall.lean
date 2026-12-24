import StackProofs.Top.Accept.FinalWakeArm
import StackProofs.Top.Accept.WakesForLater

/-! # `WakesFor.later` for one call of a program

A question for the next poll in the millisecond in which the last poll settled is answered with a later
one. From what stands before the call: `ProgramOf.settled` is stated of the state at which the question is
asked, and a call that can move the clock clears `settledAt` in the ledger.

That `settled` is kept over `poll` and `poll_egress` is not proved here: it is a part of `KeepsProgram`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {before after : p.State}
  {call : PublicCall p before after} {m next : PublicModel p} {seen : List (PublicObservation p)}
  {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)} {items : List UdpItem}
  {g : Program} {r : Records} {step : Step}

theorem CallRan.wakeLater (c : CallRan o s n call m next seen entries calls items g r step) :
    WakeArm step fun from_ due =>
      ∀ polled, g.settledAt = some polled → msOf polled = msOf from_ → msOf from_ < msOf (2 ^ 63 - 1) →
        ∀ at_, due = some at_ → msOf from_ < msOf at_ := by
  have stands := c.stood.with_.standsAt
  have shown := c.ran.shown
  unfold WakeArm
  rw [shown.said]
  cases call with
  | pollAt _ _ _ ran => exact wakeAt_later stands ran shown
  | pollDelay _ _ _ ran => exact wakeIn_later stands ran shown
  | _ => trivial

#print axioms CallRan.wakeLater

end StackAccept
