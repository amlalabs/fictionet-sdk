import FictionetLayerIp.Groups.Ip_route_ends
import FictionetStack.Groups.Upper
import StackProofs.Lemmas.StackMemory
import Library

/-! # What a packet's delivery tells the transports first

Before IP reads a packet, `deliver_ip_packet` tells the transports that they may try again when a
static route ends by the packet's time: what waited for its gateway can go another way. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {im : IpMemory} {U A : Type} {above : Upper U} {ip : StackIp im} {now : U64} {u told : U}

/-- `told` is `u`, told that it may try again if a static route ends by `now`. -/
def RouteTold (above : Upper U) (ip : StackIp im) (now : U64) (u told : U) : Prop :=
  ∃ ends, fictionet_layer_ip.Ip.route_ends (stackMem im) ip now = ok ends ∧
    (if ends then above.unblocked u else ok u) = ok told

namespace RouteTold

/-- What holds before holds after, when `unblocked` keeps it. -/
theorem keeps {P : U → Prop} (first : RouteTold above ip now u told) (same : P u)
    (heard : ∀ {next}, above.unblocked u = ok next → P next) : P told := by
  obtain ⟨_ | _, _, ran⟩ := first
  · exact Library.ok_inj ran ▸ same
  · exact heard ran

/-- Told above, told below: `f u` reads of `u` what `hosts` has. -/
theorem read {V : Type} {hosts : Upper V} {f : U → V} (first : RouteTold above ip now u told)
    (heard : ∀ {next}, above.unblocked u = ok next → hosts.unblocked (f u) = ok (f next)) :
    RouteTold hosts ip now (f u) (f told) := by
  obtain ⟨ends, read, ran⟩ := first
  refine ⟨ends, read, ?_⟩
  cases ends with
  | true => exact heard ran
  | false => exact congrArg (ok <| f ·) (Library.ok_inj ran)

/-- A call that tells the transports first goes on with what they are then. -/
theorem goes_on (first : RouteTold above ip now u told) (rest : U → Result A) :
    (do
      let ends ← fictionet_layer_ip.Ip.route_ends (stackMem im) ip now
      let next ← if ends then above.unblocked u else ok u
      rest next) = rest told := by
  obtain ⟨_, ends, ran⟩ := first
  simp only [ends, ran, Std.bind_ok]

/-- The same, read from a run of the call. -/
theorem of_run {rest : U → Result A} {out : A}
    (ran : (do
      let ends ← fictionet_layer_ip.Ip.route_ends (stackMem im) ip now
      let next ← if ends then above.unblocked u else ok u
      rest next) = ok out) : ∃ told, RouteTold above ip now u told ∧ rest told = ok out := by
  obtain ⟨ends, read, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨told, first, ran⟩ := Library.bind_ok_inv ran
  exact ⟨told, ⟨ends, read, first⟩, ran⟩

end RouteTold

end StackEffect
