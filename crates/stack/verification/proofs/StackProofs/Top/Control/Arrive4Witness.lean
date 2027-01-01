import StackProofs.Lemmas.SampleRoom
import StackProofs.Top.Control.Answered4Witness
import StackProofs.Top.Control.Without6
import StackProofs.Top.Glue.PollInterfaceConstructor
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV4

/-! # A native IPv4 arrival on a new interface, and a step of one refused

A new interface of the constructor is in the relation, so what it says of the record holds behind every IPv4
packet that comes to it. And the rules take an Echo Reply sent to a stranger on
the link, which is no step of an arrival. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open FictionetSpec.Ip FictionetSpec.Ip.Host.Whole
open fictionet_core fictionet_stack fictionet_layer_ip IpLayerWire IpLayerHost
open Machines Machines.Calls
open IpLayerTop IpLayerV4 IpLayerFrontFitting StackAccept
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll


/-- A bare-IP interface with an MTU of 1500 is made. Any IPv4 packet that comes to it from some time on, and is
not held, leaves a record of IP that reads the packet and in which every event is explained. -/
theorem arrive4_on_new_interface (sources : fictionet_layer_link.Sources)
    (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (made_ : fictionet_core.Time) (p : Slice U8)
    (link : fictionet_interface_packets.LinkCast) :
    ∃ (driver : device.Device Unit) (s : ifaceOn! _root_.Link.Calls.LinkMemory.owned .owned) (c₀ : Config) (ctor : State → Prop) (from_ : Nat),
      iface.InterfaceOf.new _root_.Link.Calls.LinkMemory.owned.mem IpMemory.owned.mem driver LinkLayerAcceptance.ownedArenas StackEffect.sampleIp none sources ports ipv4Ids 1500#usize () made_ = ok (some s, ()) ∧ from_ < U64.max ∧
      ∀ now : U64, from_ ≤ callTime now →
        ∃ a s', (ipTakes IpMemory.owned).arrive s.stack.ip now (.Packet (.Ipv4 p link)) = ok (a, s') ∧
          (a ≠ .Held → ∃ es xs st, ControlRun c₀ (ipEvolvedStart c₀ [] [] [] publicInitialSix ctor) es st ∧
            Kept (ipNativeRoutedRfc c₀ [] [] [] publicInitialSix) RfcFormIpReading.ipReading es xs ∧
            (xs = .below (.Packet (.Ipv4 p link)) :: answer a ∨ xs = [.offered (.Packet (.Ipv4 p link))])) := by
  obtain ⟨driver, s, -, made, -⟩ := standard_bare_ip_interface_witness StackEffect.sampleOwned_room StackEffect.sampleIp_room sources ports ipv4Ids made_
  obtain ⟨_, _, -, -, -, -, -, -, rel⟩ :=
    ipNativeUnifiedRel_start_of_iface_new driver none sources ports ipv4Ids () () made_ s made
  obtain ⟨c₀, ctor, rel⟩ : ∃ c₀ ctor, IpNativeUnifiedRel c₀ [] [] [] publicInitialSix ctor s.stack.ip [] [] := ⟨_, _, rel⟩
  refine ⟨driver, s, c₀, ctor, s.stack.ip.host.now.val, made, rel.now_below_max, fun now later => ?_⟩
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  obtain ⟨a, s', run, -, ⟨es, reached, -⟩ | ⟨rfl, -, es, -, reached, -⟩⟩ :=
    ipNativeUnifiedAt_arrive_v4 atSt now p link later
  · refine ⟨a, s', run, fun free => ?_⟩
    have next := reached free
    obtain ⟨st, control⟩ := next.controlled (covered_without6 next.kept next.crossed (by cases a <;> rfl))
    exact ⟨_, _, st, control, next.kept, .inl rfl⟩
  · refine ⟨_, s', run, fun _ => ?_⟩
    obtain ⟨st, control⟩ := reached.controlled (covered_without6 reached.kept reached.crossed rfl)
    exact ⟨_, _, st, control, reached.kept, .inr rfl⟩

/-- A step the rules take that does not go into such a record. -/
theorem arrive4_refuses_a_stranger : ∃ c₀ st e st', IpNativeRoutedStep c₀ st e st' ∧
    ¬ ControlRun c₀ (· = st) [e] st' := by
  obtain ⟨out, st', step, wrong⟩ := Echo4.echo4_by_a_stranger
  refine ⟨_, _, _, st', step, fun run => wrong ?_⟩
  generalize one : [_] = log at run
  cases run with
  | nil => cases one
  | next before _ _ routed _ =>
    obtain ⟨empty, last⟩ := List.append_inj' (show [] ++ [_] = _ ++ [_] from one) rfl
    cases last
    cases before with
    | nil made => subst made; exact routed
    | next => exact absurd empty.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))

end StackGlue.Poll
