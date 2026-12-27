import LinkLayer.Effect.ReceiveLimit.ConfigureAddress4
import LinkLayer.Effect.ReceiveLimit.ConfigureBroadcasts
import LinkLayer.Effect.ReceiveLimit.ConfigureRequest
import StackProofs.Top.Driven.States
import StackProofs.Top.Glue.PollEntryNativeConfigureStages

/-! # The Link calls of one configuration, one by one

A course lists the calls in order, each with the Link it returned. The same calls on
the comparison Link, whose receive limit is the maximum, return the comparison of
each of these Links, and every one keeps the actual limit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open StackEffect.Tx (linkMem)
open LinkReceiveLimit (unboundedReceive unboundedReceive_address4 unboundedReceive_request unboundedReceive_set_ipv4_broadcasts)

set_option autoImplicit false

namespace StackGlue.Poll

/-- A bind whose first call returned, up to unfolding. -/
theorem ReceiveLimit.bind_ran {α β : Type} {first : Result α} {rest : α → Result β} {value : α} {answer : Result β}
    (run : first = ok value) (more : rest value = answer) : (first >>= rest) = answer := by
  rw [run, bind_tc_eq, Std.bind_ok]; exact more

/-- The three Link calls a configuration makes. -/
inductive ConfigureLinkCall where
  | address4 (request : fictionet_interface_packets.Address4Request)
  | broadcasts (addresses : Slice U32)
  | request (request : fictionet_interface_packets.AddressRequest)

def ConfigureLinkCall.run (now : U64) (link : StackDriven.LinkState) :
    ConfigureLinkCall → Result StackDriven.LinkState
  | .address4 asked => Link.address4 linkMem link asked
  | .broadcasts addresses => Link.set_ipv4_broadcasts linkMem link addresses
  | .request asked => discovery.Link.request linkMem link now asked

/-- The calls from the first Link to the last, each with the Link it returned. -/
inductive ConfigureLinkCourse (now : U64) : StackDriven.LinkState →
    List (ConfigureLinkCall × StackDriven.LinkState) → StackDriven.LinkState → Prop
  | done (link : StackDriven.LinkState) : ConfigureLinkCourse now link [] link
  | call {link next out : StackDriven.LinkState} {call : ConfigureLinkCall}
      {rest : List (ConfigureLinkCall × StackDriven.LinkState)}
      (run : call.run now link = ok next) (more : ConfigureLinkCourse now next rest out) :
      ConfigureLinkCourse now link ((call, next) :: rest) out

/-- One call, on the comparison Link. -/
theorem ConfigureLinkCall.unbounded {now : U64} {call : ConfigureLinkCall} {before after : StackDriven.LinkState}
    (run : call.run now before = ok after) :
    call.run now (unboundedReceive before) = ok (unboundedReceive after) ∧
      after.receive_limit = before.receive_limit := by
  cases call with
  | address4 => exact unboundedReceive_address4 run
  | broadcasts => exact unboundedReceive_set_ipv4_broadcasts run
  | request => exact unboundedReceive_request run

/-- The whole course: the same calls in the same order on the comparison Link, with
the comparison of the actual Link at each return. Each actual Link has the limit of
the first. -/
theorem ConfigureLinkCourse.unbounded {now : U64} {before after : StackDriven.LinkState}
    {steps : List (ConfigureLinkCall × StackDriven.LinkState)}
    (course : ConfigureLinkCourse now before steps after) :
    ConfigureLinkCourse now (unboundedReceive before) (steps.map fun step => (step.1, unboundedReceive step.2))
        (unboundedReceive after) ∧
      (∀ step ∈ steps, step.2.receive_limit = before.receive_limit) ∧
      after.receive_limit = before.receive_limit := by
  induction course with
  | done link => exact ⟨.done _, fun _ no => (nomatch no), rfl⟩
  | call run _ ih =>
    obtain ⟨one, same⟩ := ConfigureLinkCall.unbounded run
    obtain ⟨rest, each, last⟩ := ih
    refine ⟨.call one rest, fun step here => ?_, last.trans same⟩
    rcases List.mem_cons.mp here with rfl | here
    · exact same
    · exact (each step here).trans same

theorem ConfigureLinkCourse.append {now : U64} {first middle last : StackDriven.LinkState}
    {steps more : List (ConfigureLinkCall × StackDriven.LinkState)}
    (one : ConfigureLinkCourse now first steps middle) (two : ConfigureLinkCourse now middle more last) :
    ConfigureLinkCourse now first (steps ++ more) last := by
  induction one with
  | done _ => exact two
  | call run _ ih => exact .call run (ih two)

#print axioms ConfigureLinkCall.unbounded
#print axioms ConfigureLinkCourse.unbounded

end StackGlue.Poll
