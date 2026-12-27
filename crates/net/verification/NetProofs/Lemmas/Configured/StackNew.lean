import FictionetStack.Groups.Stack_configure_loop0
import FictionetStack.Groups.Stack_set_loopback
import FictionetStack.Groups.link_layer
import Library
import StackProofs.Effect.SetLoopback
import FictionetStack.Groups.Stack_new

/-! # Native stack initialization for the facade -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace NetTopCore

/-- The native initialization calls that supply the stack used by `Interface::new`. -/
def netStackNew (R MB : Usize) (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize)
    (mtu : Usize) (loopback : Bool) (sources : fictionet_layer_link.Sources) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) :
    Result (Option (Stack R MB)) := do
  let created ← Stack.new R MB medium address mtu sources ipv4Ids 0#u64
  match created with
  | none => ok none
  | some initialized =>
    let stack ← Stack.set_loopback initialized loopback
    ok (some stack)

/-- The facade constructor keeps both successful native initialization calls. -/
theorem netStackNew_some {R MB mtu : Usize} {medium : fictionet_layer_link.Medium}
    {address : Std.Array U8 6#usize} {loopback : Bool} {sources : fictionet_layer_link.Sources} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {st : Stack R MB} (run : netStackNew R MB medium address mtu loopback sources ipv4Ids = ok (some st)) :
    ∃ initialized, Stack.new R MB medium address mtu sources ipv4Ids 0#u64 = ok (some initialized) ∧
      Stack.set_loopback initialized loopback = ok st := by
  unfold netStackNew at run
  obtain ⟨created, hcreated, run⟩ := Library.bind_ok_inv run
  cases created with
  | none => simp at run
  | some initialized =>
    obtain ⟨st', hloopback, run⟩ := Library.bind_ok_inv run
    have h : st' = st := Option.some.inj (Library.ok_inj run)
    subst st'
    exact ⟨initialized, hcreated, hloopback⟩

/-- The facade constructor modifies only the initial IP loopback configuration. -/
theorem netStackNew_loopback {R MB mtu : Usize} {medium : fictionet_layer_link.Medium}
    {address : Std.Array U8 6#usize} {loopback : Bool} {sources : fictionet_layer_link.Sources} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {st : Stack R MB} (run : netStackNew R MB medium address mtu loopback sources ipv4Ids = ok (some st)) :
    ∃ initialized, Stack.new R MB medium address mtu sources ipv4Ids 0#u64 = ok (some initialized) ∧
      st = { initialized with ip := IpLayerBuild.withLoopback initialized.ip loopback } := by
  obtain ⟨initialized, created, applied⟩ := netStackNew_some run
  rw [StackEffect.set_loopback_eq] at applied
  exact ⟨initialized, created, (Library.ok_inj applied).symm⟩

end NetTopCore
