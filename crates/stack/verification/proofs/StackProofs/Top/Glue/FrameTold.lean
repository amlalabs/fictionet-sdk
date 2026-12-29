import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.Stack_deliver_frame
import IpLayer.Top.RouteEnds
import StackProofs.Effect.Ingress.RouteTold
import StackProofs.Lemmas.Driven.IpMemory
import StackProofs.Top.Glue.TransportDispatch

/-! # What the delivery of a frame tells the transports first

The delivery is that of the joined layers, but for one step: when Link hands a packet up, the
transports are told that they may try again if a route ends by now. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect (RouteTold)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue

variable {im : IpMemory} {U V : Type} {above : Upper U} {hosts : Upper V} {s : stackOn! lm im} {frame : Slice U8} {u told : U}

/-- `told` is `u` as the frame's packet finds it: told, when Link hands a packet up, that it may try again if a
route ends by now. -/
def FrameTold (above : Upper U) (s : stackOn! lm im) (frame : Slice U8) (u told : U) : Prop :=
  ∃ answer link, lm.takes.arrive s.link s.last_now { bytes := frame } = ok (answer, link) ∧
    match answer with
    | .Up _ => RouteTold above s.ip s.last_now u told
    | _ => told = u

namespace FrameTold

/-- A delivery that ran told the transports first. -/
theorem of_run {out : stackOn! lm im × U} (ran : Stack.deliver_frame lm.mem im.mem above s u frame = ok out) :
    ∃ told, FrameTold above s frame u told := by
  unfold Stack.deliver_frame at ran
  obtain ⟨⟨answer, _⟩, lower, ran⟩ := Library.bind_ok_inv ran
  cases answer with
  | Up =>
    obtain ⟨_, ran, _⟩ := Library.bind_ok_inv ran
    obtain ⟨_, ran, _⟩ := Library.bind_ok_inv ran
    unfold deliver_ip_packet at ran
    obtain ⟨_, first, _⟩ := RouteTold.of_run ran
    exact ⟨_, _, _, lower, first⟩
  | _ => exact ⟨u, _, _, lower, rfl⟩

/-- The transports can be told, when their `unblocked` returns. -/
theorem of_returns {answer link} (lower : lm.takes.arrive s.link s.last_now { bytes := frame } = ok (answer, link))
    (returns : ∃ next, above.unblocked u = ok next) : ∃ told, FrameTold above s frame u told := by
  obtain ⟨_, _, read4, _⟩ := StackDriven.ipMem_laws.lawR4 s.ip.host.routes4
  obtain ⟨_, _, read6, _⟩ := StackDriven.ipMem_laws.lawR6 s.ip.host.routes6
  obtain ⟨ends, read⟩ := IpLayerTop.route_ends_returns _ read4 read6 s.last_now
  obtain ⟨next, heard⟩ := returns
  cases answer with
  | Up => exact ⟨if ends then next else u, _, _, lower, ends, read, by cases ends <;> simp [heard]⟩
  | _ => exact ⟨u, _, _, lower, rfl⟩

/-- What it says for the answer Link gave. -/
theorem of_link (first : FrameTold above s frame u told) {answer link}
    (lower : lm.takes.arrive s.link s.last_now { bytes := frame } = ok (answer, link)) :
    match (generalizing := false) answer with
    | .Up _ => RouteTold above s.ip s.last_now u told
    | _ => told = u := by
  obtain ⟨_, _, again, first⟩ := first
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj (lower.symm.trans again)
  exact first

/-- What holds before holds after, when `unblocked` keeps it. -/
theorem keeps {P : U → Prop} (first : FrameTold above s frame u told) (same : P u)
    (heard : ∀ {next}, above.unblocked u = ok next → P next) : P told := by
  obtain ⟨answer, _, _, first⟩ := first
  cases answer with
  | Up => exact first.keeps same heard
  | _ => exact first ▸ same

/-- Told above, told below: `f u` reads of `u` what `hosts` has. -/
theorem read {f : U → V} (first : FrameTold above s frame u told)
    (heard : ∀ {next}, above.unblocked u = ok next → hosts.unblocked (f u) = ok (f next)) :
    FrameTold hosts s frame (f u) (f told) := by
  obtain ⟨answer, _, lower, first⟩ := first
  refine ⟨answer, _, lower, ?_⟩
  cases answer with
  | Up => exact first.read heard
  | _ => exact congrArg f first

end FrameTold

end StackGlue
