import StackProofs.Top.Accept.EgressRan
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Glue.PollInsideCounted

/-! # A poll that sent less inside the host than one poll has to

`RunStepOf.turns_left`: its records then have fewer packets sent inside the host than the limit, and the interface counted no more.
-/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {items : List UdpItem} {step : Step}

theorem RunStepOf.turns_left (run : RunStepOf call step) (valid : call.Valid p m next seen) (reached : PublicReached p before m)
    (sending : sends step.call = true) (took : step.refused = []) (room : ¬ InsideFull (recordsSeen seen items)) :
    after.ifaceState.local_turns < iface.egress.LOCAL_TURN_LIMIT := by
  obtain ⟨_, made, rows⟩ := valid.ipSteps
  obtain ⟨_, _, _, _, _, _, ⟨_, _, _, _, begins, listed, _, egress, loop, _⟩, _, same⟩ := run.egress_ran sending took made
  have ⟨⟨_, there, _, kind⟩, _⟩ := (begins.public_ reached).2
  have counted := (egress_loop_walked loop (kind.trans (congrArg _ there.lower.medium.symm)) egress).2
  have logged := rows.models.crossed_logged
  rw [listed, turnsInside, List.countP_append] at logged
  have few : List.countP _ (PublicObservation.ipSteps seen) < 64 := Nat.lt_of_not_le room
  rw [same]
  unfold iface.egress.LOCAL_TURN_LIMIT
  exact Nat.lt_of_le_of_lt (counted.trans ((Nat.le_add_left ..).trans logged)) few

#print axioms RunStepOf.turns_left

end StackAccept
