import StackProofs.Acceptance.OnMemory
import LinkLayer.Top.ConfigureAnyLimit
import StackProofs.Top.Driven.States
import StackProofs.Top.Glue.PollEntryNativeConfigureStages

/-! # The Link calls of one configuration, one by one

A course lists the calls in order, each with the Link it returned. The same calls on
the comparison Link, whose receive limit is the maximum, return the comparison of
each of these Links, and every one keeps the actual limit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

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

def ConfigureLinkCall.run (now : U64) (link : lm.State) :
    ConfigureLinkCall → Result lm.State
  | .address4 asked => Link.address4 lm.mem link asked
  | .broadcasts addresses => Link.set_ipv4_broadcasts lm.mem link addresses
  | .request asked => discovery.Link.request lm.mem link now asked

/-- The calls from the first Link to the last, each with the Link it returned. -/
inductive ConfigureLinkCourse (now : U64) : lm.State →
    List (ConfigureLinkCall × lm.State) → lm.State → Prop
  | done (link : lm.State) : ConfigureLinkCourse now link [] link
  | call {link next out : lm.State} {call : ConfigureLinkCall}
      {rest : List (ConfigureLinkCall × lm.State)}
      (run : call.run now link = ok next) (more : ConfigureLinkCourse now next rest out) :
      ConfigureLinkCourse now link ((call, next) :: rest) out

/-- A call does not read the limit, and leaves the one there is. -/
theorem ConfigureLinkCall.any_limit {now : U64} {call : ConfigureLinkCall} {before after : lm.State} (limit : Usize)
    (run : call.run now before = ok after) :
    call.run now (LinkLayerTop.limited limit before) = ok (LinkLayerTop.limited limit after) := by
  have set := set_receive_limit_eq lm.mem before limit
  obtain ⟨_, same, last⟩ : ∃ other, call.run now (LinkLayerTop.limited limit before) = ok other ∧
      fictionet_layer_link.Link.set_receive_limit lm.mem after limit = ok other := by
    cases call with
    | address4 => exact address4_any_receive_limit set run
    | broadcasts => exact set_ipv4_broadcasts_any_receive_limit set run
    | request => exact request_any_receive_limit set run
  cases Library.ok_inj ((set_receive_limit_eq lm.mem after limit).symm.trans last)
  exact same

/-- One call, on the comparison Link. -/
theorem ConfigureLinkCall.unbounded {now : U64} {call : ConfigureLinkCall} {before after : lm.State}
    (run : call.run now before = ok after) :
    call.run now (LinkLayerTop.limited core.num.Usize.MAX before) = ok (LinkLayerTop.limited core.num.Usize.MAX after) ∧
      after.receive_limit = before.receive_limit := by
  have own := any_limit before.receive_limit run
  rw [limited_same (receive_limit_eq lm.mem before)] at own
  refine ⟨any_limit _ run, Library.ok_inj ((receive_limit_eq lm.mem after).symm.trans ?_)⟩
  rw [Library.ok_inj (run.symm.trans own), limited_receive_limit]

/-- The whole course: the same calls in the same order on the comparison Link, with
the comparison of the actual Link at each return. Each actual Link has the limit of
the first. -/
theorem ConfigureLinkCourse.unbounded {now : U64} {before after : lm.State}
    {steps : List (ConfigureLinkCall × lm.State)}
    (course : ConfigureLinkCourse now before steps after) :
    ConfigureLinkCourse now (LinkLayerTop.limited core.num.Usize.MAX before)
        (steps.map fun step => (step.1, LinkLayerTop.limited core.num.Usize.MAX step.2))
        (LinkLayerTop.limited core.num.Usize.MAX after) ∧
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

theorem ConfigureLinkCourse.append {now : U64} {first middle last : lm.State}
    {steps more : List (ConfigureLinkCall × lm.State)}
    (one : ConfigureLinkCourse now first steps middle) (two : ConfigureLinkCourse now middle more last) :
    ConfigureLinkCourse now first (steps ++ more) last := by
  induction one with
  | done _ => exact two
  | call run _ ih => exact .call run (ih two)

#print axioms ConfigureLinkCall.unbounded
#print axioms ConfigureLinkCourse.unbounded

end StackGlue.Poll
