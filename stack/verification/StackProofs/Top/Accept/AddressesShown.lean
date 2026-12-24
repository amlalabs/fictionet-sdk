import IpLayer.Top.Given.Lists
import IpLayer.Top.Given.Split
import StackProofs.Acceptance.WholeStack
import StackProofs.Effect.Iface.Addresses
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollPublicContextKept
import StackProofs.Top.Glue.PollPublicAddressesHeld
import StackProofs.Top.Accept.GivenAsked

/-! # The interface shows the addresses the program gave

`SettingsAsked.addresses`: after a `set_ip_addrs` that answers yes the interface shows the addresses of
the call, each family in the order given, and after every other call the ones it showed before.

`AddrsHeld.shown` says it for one public call and every step it shows (`StepOf`), from a state and a
ledger that `AddrsHeld` holds of. `AddrsHeld.start` gives it when the stack is made and `AddrsHeld.step`
after every public call, for every ledger `Program.after` gives.

`set_routes` makes the interface's addressing again from the addresses it was given last, so what is
kept from call to call is `AddrsHeld`: the addressing holds the addresses given, split by family, and the
ledger knows them.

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

/-- The IPv6 addresses of the interface are the ones it was given last. `AddressesHeld` says it of the
IPv4 addresses. -/
structure SplitAsGiven (cx : iface.context.Context) : Prop where
  sixes : cx.addressing.v6.val.take cx.addressing.n6.val = IpGiven.sixes cx.given_addrs.list

/-- The interface holds the addresses it was given, and the ledger knows them. -/
structure AddrsHeld (cx : iface.context.Context) (g : Program) : Prop where
  split : SplitAsGiven cx
  known : g.addrs = heldBy cx.addressing

/-- Two addressings with the same addresses show the same. -/
private theorem heldBy_same {a b : iface.Addressing} (fours : a.v4.val.take a.n4.val = b.v4.val.take b.n4.val)
    (sixes : a.v6.val.take a.n6.val = b.v6.val.take b.n6.val) : heldBy a = heldBy b := by
  funext v6
  simp only [heldBy, fours, sixes]

/-- A context with the same addressing and the same addresses given shows the same. -/
private theorem SplitAsGiven.of_same {cx next : iface.context.Context} (held : SplitAsGiven cx)
    (addressing : next.addressing = cx.addressing) (given : next.given_addrs = cx.given_addrs) :
    SplitAsGiven next ∧ ∀ v6, heldBy next.addressing v6 = heldBy cx.addressing v6 :=
  ⟨⟨by rw [addressing, given]; exact held.sixes⟩,
    fun _ => by rw [addressing]⟩

variable {p : PublicProfile}

/-- **The addresses after one public call.** The interface's addresses stay the ones it was given, and
it shows those of a `set_ip_addrs` that answered yes, and after every other call the ones before. -/
theorem _root_.StackGlue.Poll.PublicCall.addresses_after {before after : p.State} (call : PublicCall p before after)
    (fours : AddressesHeld before.ifaceState.cx) (held : SplitAsGiven before.ifaceState.cx) :
    SplitAsGiven after.ifaceState.cx ∧ ∀ v6, heldBy after.ifaceState.cx.addressing v6 = (match shownBy call with
      | .addresses asked true => askedOf asked v6
      | _ => heldBy before.ifaceState.cx.addressing v6) := by
  have kept := call.context_kept
  cases call with
  | setIpAddrs cidrs answer next ran =>
    change SplitAsGiven next.cx ∧ ∀ v6, heldBy next.cx.addressing v6 = _
    rcases set_ip_addrs_made ran with
      ⟨-, rfl, rfl⟩ | ⟨addrs, v4, n4, v6, n6, routing, mid, listed, split, -, -, configured, same⟩
    · exact ⟨held, fun _ => rfl⟩
    · obtain ⟨_, -, context⟩ := StackEffect.iface_configure_context configured
      cases answer with
      | false =>
        obtain rfl : next = mid := same
        have kept' : next.cx = before.ifaceState.cx := context
        rw [kept']
        exact ⟨held, fun _ => rfl⟩
      | true =>
        obtain rfl : next = { mid with cx := { mid.cx with given_addrs := addrs } } := same
        have made : mid.cx = { before.ifaceState.cx with addressing := { v4, n4, v6, n6, routing } } := context
        obtain ⟨four, six⟩ := split_takes split
        have taken : addrs.list = cidrs.val := by
          rcases Nat.lt_or_ge 8 cidrs.length with long | short
          · rw [(IpGiven.given_addrs_of_spec cidrs).1 long] at listed
            cases Library.ok_inj listed
          · obtain ⟨a, listed', _, same⟩ := (IpGiven.given_addrs_of_spec cidrs).2 short
            cases Library.ok_inj (listed'.symm.trans listed)
            exact same
        refine ⟨⟨?_⟩, fun family => ?_⟩
        · show mid.cx.addressing.v6.val.take mid.cx.addressing.n6.val = IpGiven.sixes addrs.list
          rw [made]; exact six
        · show heldBy mid.cx.addressing family = askedOf cidrs.val family
          rw [made]
          cases family
          · simp only [heldBy, Bool.false_eq_true, ↓reduceIte]
            rw [four, taken]
            exact fours_asked cidrs.val
          · simp only [heldBy, ↓reduceIte]
            rw [six, taken]
            exact sixes_asked cidrs.val
  | setRoutes routes answer next ran =>
    change SplitAsGiven next.cx ∧ ∀ v6, heldBy next.cx.addressing v6 = heldBy before.ifaceState.cx.addressing v6
    rcases StackEffect.iface_set_routes_context ran with same | ⟨_, _, _, _, _, routing, split, same⟩
    · exact held.of_same (congrArg (·.addressing) same) (congrArg (·.given_addrs) same)
    · obtain ⟨four, six⟩ := split_takes split
      rw [same]
      have before4 : before.ifaceState.cx.addressing.v4.val.take before.ifaceState.cx.addressing.n4.val =
          IpGiven.fours before.ifaceState.cx.given_addrs.list := fours.asGiven
      exact ⟨⟨six⟩, fun _ => congrFun (heldBy_same (four.trans before4.symm) (six.trans held.sixes.symm)) _⟩
  | connect | drawPort => exact held.of_same (congrArg (·.addressing) kept) (congrArg (·.given_addrs) kept)
  | _ => exact held.of_same (congrArg (·.addressing) kept) (congrArg (·.given_addrs) kept)

/-- What a step shows of the addresses is what the interface holds after the call. -/
theorem StepOf.addressing_eq {before after : p.State} {call : PublicCall p before after} {step : Step}
    (shown : StepOf call step) : step.addressing = after.ifaceState.cx.addressing :=
  (Library.ok_inj shown.addressing).symm

/-- **The clause for one public call.** -/
theorem AddrsHeld.shown {before after : p.State} {call : PublicCall p before after} {g : Program} {step : Step}
    (fours : AddressesHeld before.ifaceState.cx) (held : AddrsHeld before.ifaceState.cx g)
    (shown : StepOf call step) : AddressesShown g step := by
  intro v6
  rw [shown.addressing_eq, shown.said, held.known]
  exact (call.addresses_after fours held.split).2 v6

/-- **After every public call** the interface holds the addresses given and the ledger knows them. -/
theorem AddrsHeld.step {before after : p.State} {call : PublicCall p before after} {o : Offsets} {s : Settings}
    {g told : Program} {step : Step} {r more : Records} {tcpNow : Nat}
    (fours : AddressesHeld before.ifaceState.cx) (held : AddrsHeld before.ifaceState.cx g)
    (shown : StepOf call step) : AddrsHeld after.ifaceState.cx (told.after o s step r more tcpNow) where
  split := (call.addresses_after fours held.split).1
  known := by rw [← shown.addressing_eq]; rfl

/-- **When the stack is made** the interface has no address and the ledger knows none. -/
theorem AddrsHeld.start {initial : p.State} (start : PublicNetStart p initial) {g : Program}
    (none_ : g.addrs = fun _ => []) : AddrsHeld initial.ifaceState.cx g := by
  have made := StackEffect.iface_new_addresses start.ifaceNew
  have same : initial.ifaceState.cx = start.fresh.cx := by rw [start.iface]
  refine ⟨⟨?_⟩, ?_⟩
  · rw [same, made.1, made.2.1]
    simp [iface.Addressing.NONE, given.GivenAddrs.list, given.GivenAddrs.NONE, IpGiven.sixes]
  · rw [none_, same, made.1]
    funext v6
    cases v6 <;> simp [heldBy, iface.Addressing.NONE]

#print axioms AddrsHeld.shown
#print axioms AddrsHeld.step
#print axioms AddrsHeld.start

end StackAccept
