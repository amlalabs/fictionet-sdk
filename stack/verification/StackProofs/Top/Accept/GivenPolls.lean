import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Accept.ProgramOfFrame
import StackProofs.Top.Glue.PollCallsKeepContext
import StackProofs.Top.Glue.PollNetTraceCall
import StackProofs.Effect.InterfaceLists

/-! # `ProgramOf.given` over the polls

A poll leaves the interface's context, so the addresses and the routes the interface reads back are
the ones before it. That a poll leaves what `has_group4` and `has_group6` answer is IP's to state at its
Top; it is NOT proved here and is a premise of `GivenOf.of_context`.

Not a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- `GivenOf` moves to an interface state with the same context and the same answers on groups. -/
theorem GivenOf.of_context {R MB : Usize} {face face' : iface.InterfaceOf R MB} {g : Program} (before : GivenOf face g)
    (context : face'.cx = face.cx)
    (joined4 : ∀ group, Stack.has_group4 face'.stack group = Stack.has_group4 face.stack group)
    (joined6 : ∀ group, Stack.has_group6 face'.stack group = Stack.has_group6 face.stack group) :
    GivenOf face' g where
  groups4 := by simpa only [joined4] using before.groups4
  groups6 := by simpa only [joined6] using before.groups6
  asked := by rw [StackEffect.interface_ip_addrs_of_context context]; exact before.asked
  routes := by rw [StackEffect.interface_routes_of_context context]; exact before.routes

variable {p : PublicProfile} {before after : p.State}

/-- The four polls leave the interface's context. -/
theorem PublicCall.poll_keeps_context (call : PublicCall p before after) (polled : polls (shownBy call) = true) :
    after.ifaceState.cx = before.ifaceState.cx := by
  cases call with
  | poll _ _ _ ran => exact public_poll_keeps_context ran
  | pollEgress _ _ _ ran => exact poll_egress_keeps_context ran
  | pollIngressSingle _ _ _ ran => exact poll_ingress_single_keeps_context ran
  | pollMaintenance _ _ _ ran => exact poll_maintenance_keeps_context ran
  | _ => simp [shownBy, polls] at polled

/-- WAITS for IP's Top statement "a poll keeps what `has_group4` and `has_group6` answer": with it,
`GivenOf` is kept over the four polls. -/
private theorem givenOf_poll_of_ip_groups_kept {g : Program} (call : PublicCall p before after)
    (polled : polls (shownBy call) = true)
    (joined4 : ∀ group, Stack.has_group4 after.ifaceState.stack group = Stack.has_group4 before.ifaceState.stack group)
    (joined6 : ∀ group, Stack.has_group6 after.ifaceState.stack group = Stack.has_group6 before.ifaceState.stack group)
    (given : GivenOf before.ifaceState g) : GivenOf after.ifaceState g :=
  given.of_context (StackAccept.PublicCall.poll_keeps_context call polled) joined4 joined6

#print axioms GivenOf.of_context
#print axioms PublicCall.poll_keeps_context

end StackAccept
