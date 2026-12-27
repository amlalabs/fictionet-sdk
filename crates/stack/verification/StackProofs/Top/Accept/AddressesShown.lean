import IpLayer.Top.Given.Lists
import IpLayer.Top.Given.Split
import StackProofs.Acceptance.WholeStack
import StackProofs.Effect.Iface.Addresses
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollPublicContextKept
import StackProofs.Top.Glue.PollPublicAddressesHeld
import StackProofs.Top.Glue.PollSetIpAddrsShown
import StackProofs.Top.Accept.GivenAsked

/-! # The interface shows the addresses the program gave

`SettingsAsked.addresses`: after a `set_ip_addrs` that answers yes the interface shows the addresses of
the call, each family in the order given, and after every other call the ones it showed before.

`AddrsHeld.shown` says it for one public call and every step it shows (`StepOf`), from a state whose interface
holds the addresses it was given (`AddressesHeld`) and a ledger that knows them (`AddrsHeld`). `AddrsHeld.start` gives it when the stack is made and `AddrsHeld.step`
after every public call, for every ledger `Program.after` gives.

`set_routes` makes the interface's addressing again from the addresses it was given last, which `AddressesHeld`
says it still holds.

The other fields of `SettingsAsked` are NOT proved here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The clause `addresses` of `SettingsAsked`, word for word. -/
def AddressesShown (g : Program) (step : Step) : Prop :=
  ∀ v6, heldBy step.addressing v6 = (match step.call with
    | .addresses asked true => askedOf asked v6
    | _ => g.addrs v6)

/-- It is the one of the text. -/
theorem SettingsAsked.addressesShown {s : Settings} {g : Program} {r more : Records} {step : Step}
    (asked : SettingsAsked s g r step more) : AddressesShown g step := asked.addresses

/-- The ledger knows the addresses the interface holds. -/
structure AddrsHeld (cx : iface.context.Context) (g : Program) : Prop where
  known : g.addrs = heldBy cx.addressing

variable {p : PublicProfile}

/-- **The addresses after one public call.** The interface shows those of a `set_ip_addrs` that answered yes, and
after every other call the ones before. -/
theorem _root_.StackGlue.Poll.PublicCall.addresses_after {before after : p.State} (call : PublicCall p before after)
    (held : AddressesHeld before.ifaceState.cx) :
    ∀ v6, heldBy after.ifaceState.cx.addressing v6 = (match shownBy call with
      | .addresses asked true => askedOf asked v6
      | _ => heldBy before.ifaceState.cx.addressing v6) := by
  have kept := call.context_kept
  cases call with
  | setIpAddrs cidrs answer next _ ran =>
    change ∀ v6, heldBy next.cx.addressing v6 = _
    have gives := (StackEffect.set_ip_addrs_ran ran).1
    rcases set_ip_addrs_made gives with
      ⟨-, rfl, rfl⟩ | ⟨addrs, v4, n4, v6, n6, routing, mid, listed, split, -, routed, taken, same⟩
    · exact fun _ => rfl
    · cases answer with
      | false =>
        obtain ⟨-, no, -⟩ | ⟨-, configured⟩ := taken
        · cases no
        obtain ⟨_, -, context⟩ := StackEffect.iface_configure_context configured
        obtain rfl : next = mid := same
        have kept' : next.cx = before.ifaceState.cx := context
        rw [kept']
        exact fun _ => rfl
      | true =>
        obtain ⟨four, six⟩ := split_takes split
        have taken : addrs.list = cidrs.val := by
          rcases Nat.lt_or_ge 8 cidrs.length with long | short
          · rw [(IpGiven.given_addrs_of_spec cidrs).1 long] at listed
            cases Library.ok_inj listed
          · obtain ⟨a, listed', _, same⟩ := (IpGiven.given_addrs_of_spec cidrs).2 short
            cases Library.ok_inj (listed'.symm.trans listed)
            exact same
        intro family
        show heldBy next.cx.addressing family = askedOf cidrs.val family
        rw [(set_ip_addrs_shown gives listed split routed).1]
        cases family
        · simp only [heldBy, Bool.false_eq_true, ↓reduceIte]
          rw [four, taken]
          exact fours_asked cidrs.val
        · simp only [heldBy, ↓reduceIte]
          rw [six, taken]
          exact sixes_asked cidrs.val
  | setRoutes routes answer next ran =>
    change ∀ v6, heldBy next.cx.addressing v6 = heldBy before.ifaceState.cx.addressing v6
    rcases StackEffect.iface_set_routes_made ran with ⟨-, -, rfl⟩ | ⟨-, _, _, _, _, _, _, _, -, split, -, -, rfl⟩
    · exact fun _ => rfl
    · cases Library.ok_inj (held.asGiven.symm.trans split)
      exact fun _ => rfl
  | connect | drawPort => exact fun _ => congrArg (heldBy ·.addressing _) kept
  | _ => exact fun _ => congrArg (heldBy ·.addressing _) kept

/-- What a step shows of the addresses is what the interface holds after the call. -/
theorem StepOf.addressing_eq {before after : p.State} {call : PublicCall p before after} {step : Step}
    (shown : StepOf call step) : step.addressing = after.ifaceState.cx.addressing :=
  (Library.ok_inj shown.addressing).symm

/-- **The clause for one public call.** -/
theorem AddrsHeld.shown {before after : p.State} {call : PublicCall p before after} {g : Program} {step : Step}
    (held : AddressesHeld before.ifaceState.cx) (ledger : AddrsHeld before.ifaceState.cx g)
    (shown : StepOf call step) : AddressesShown g step := by
  intro v6
  rw [shown.addressing_eq, shown.said, ledger.known]
  exact call.addresses_after held v6

/-- **After every public call** the ledger knows the addresses the interface holds. -/
theorem AddrsHeld.step {before after : p.State} {call : PublicCall p before after} {o : Offsets} {s : Settings}
    {told : Program} {step : Step} {r more : Records} {tcpNow : Nat}
    (shown : StepOf call step) : AddrsHeld after.ifaceState.cx (told.after o s step r more tcpNow) where
  known := by rw [← shown.addressing_eq]; rfl

/-- **When the stack is made** the interface has no address and the ledger knows none. -/
theorem AddrsHeld.start {initial : p.State} (start : PublicNetStart p initial) {g : Program}
    (none_ : g.addrs = fun _ => []) : AddrsHeld initial.ifaceState.cx g := by
  have made := StackEffect.iface_new_addresses start.ifaceNew
  have same : initial.ifaceState.cx = start.fresh.cx := by rw [start.iface]
  refine ⟨?_⟩
  rw [none_, same, made.1]
  funext v6
  cases v6 <;> simp [heldBy, iface.Addressing.NONE]

#print axioms AddrsHeld.shown
#print axioms AddrsHeld.step
#print axioms AddrsHeld.start

end StackAccept
