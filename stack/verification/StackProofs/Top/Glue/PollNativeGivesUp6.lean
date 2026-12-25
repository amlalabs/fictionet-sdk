import IpLayer.Top.Fragment.Steps6
import StackProofs.Top.Glue.PollNativeFragment6
import StackProofs.Top.Glue.PollNativeWhole6

/-! # IP gives up an IPv6 packet it put together

The event that ends its reassembly shows the packet to the layer above, and nothing else. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {st st' : IpEvolvedState} {ev : Whole.Ev} {address : TakenAddress} {k : Key} {full : List UInt8}
  {group : Bool} {t : U64} {up : Whole.Up}

/-- The end of a reassembly that gives a packet to the layer above. -/
def GivesUp6 (t : U64) (k : Key) (full : List UInt8) (group : Bool) (ev : Whole.Ev) : Prop :=
  (∃ out, ev = .completeReasm6 k full group out) ∨ ∃ out act, ev = .completeReasmIcmp6 t.val k full group out act []

/-- It shows nothing but that packet. -/
theorem GivesUp6.shows (gives : GivesUp6 t k full group ev) :
    ipNativeRoutedBelow c₀ (routedEv ev t address none) = [] ∧
      ipNativeRoutedAbove c₀ (routedEv ev t address none) = [] ∧
      ipNativeRoutedDown c₀ (routedEv ev t address none) = [] ∧
      (ipNativeRoutedTime c₀ (routedEv ev t address none) = none ∨
        ipNativeRoutedTime c₀ (routedEv ev t address none) = some t.val) ∧
      (routedEv ev t address none).PreservesSix := by
  obtain ⟨below, above, -, down, time⟩ := routedEv_shows (c₀ := c₀) ev t address none
  rcases gives with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
  · exact ⟨below, above, down, .inl time, routedEv_preservesSix id _ _ _⟩
  · exact ⟨below, above, down, .inr time, routedEv_preservesSix id _ _ _⟩

/-- A datagram it gives up is for a transport, and the host accepts it. -/
theorem GivesUp6.accepted (gives : GivesUp6 t k full group ev)
    (named : (if address.v6.isSome then address else {}) = address)
    (step : IpNativeRoutedStep c₀ st (routedEv ev t address none) st')
    (shown : ipNativeRoutedUp c₀ (routedEv ev t address none) = [up]) {pr : U8}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)} (reads : ReadUp6 (.Upward (.Transport pr dg)) up) :
    ∃ protocol position, Accepted6 (hostConfigTaking (st.hostConfig c₀) address) full protocol position ∧
      protocol ≠ 58 := by
  rw [(routedEv_shows ..).2.2.1] at shown
  rcases gives with ⟨out, rfl⟩ | ⟨out, act, rfl⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, recv, _⟩ := named ▸ routedEv_own_step step id
    cases out with
    | transport protocol record =>
      obtain ⟨position, accepted, other, _⟩ := recv
      exact ⟨protocol, position, (accepted6_hostConfigWithStatic_iff _ _ _ _ _ _).mp accepted, other⟩
    | none => cases shown
    | error _ _ => cases shown; exact reads.elim
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, recv, _⟩ := named ▸ routedEv_own_step step id
    cases out with
    | transport _ _ => cases act <;> first | exact recv.elim | cases recv
    | none => cases shown
    | error _ _ => cases shown; exact reads.elim

/-- What it gives up is what the layer above may refuse. -/
theorem GivesUp6.handed (gives : GivesUp6 t k full group ev) (taken : address = st.takenFor6 c₀ t full)
    (step : IpNativeRoutedStep c₀ st (routedEv ev t address none) st')
    (shown : ipNativeRoutedUp c₀ (routedEv ev t address none) = [up]) {above : RfcFormIpReading.IpLayerUp}
    (reads : ReadUp6 above up) {cast : Bool} {link : fictionet_interface_datagrams.Datagram (Slice U8) → Bool}
    (packet : ∀ protocol d, above = .Upward (.Transport protocol d) → wire d.packet.val = full ∧ link d = cast)
    {host : HostConfig} (there : st.hostConfig c₀ = host) : Handed6 c₀ host st t above := by
  subst there
  refine ⟨by cases above with | Upward record => exact ⟨record, rfl⟩ | ProbeDue => cases up <;> exact reads.elim,
    fun protocol d is_ => ?_⟩
  subst is_
  rw [(packet protocol d rfl).1, ← taken]
  exact gives.accepted (taken ▸ by unfold IpEvolvedState.takenFor6; dsimp only; split <;> rfl) step shown reads

#print axioms GivesUp6.accepted
#print axioms GivesUp6.handed

end StackGlue.Poll
