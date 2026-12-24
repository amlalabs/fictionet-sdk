import StackProofs.Top.Glue.PollEntryIpNativePrepareExpire6
import StackProofs.Top.Glue.PollNativeIpRingUnique
import StackProofs.Top.Glue.PollNativeOwedHop6Route
import StackProofs.Top.Glue.PollNativeReasmSweep
import StackProofs.Top.Glue.PollNativeEndOwed6
import StackProofs.Top.Glue.PollNativeRoutedLiftHeaderInv

/-! # Why the timer ends an IPv6 reassembly with a message, or with none

The host owes a Time Exceeded to a first hop of its path, or has one of the reasons of `QuietEnd6`
for none. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- What the event of an IPv6 reassembly that ends at `now` leaves to say: the reason for no message,
or a first hop of the message `owe`. -/
def EndReason6 (cfg : HostConfig) (r4 : List routes.Route4) (r6 : List routes.Route6) (q : Whole.State)
    (now : Nat) (k : Key) (owe : Option StackBoundary.Frame) : Prop :=
  (owe = none → ∃ r, (k, r) ∈ q.reasm ∧ QuietEnd6 cfg r4 r6 q now r) ∧
  ∀ f, owe = some f → byteAt f.bytes 0 / 16 = 6 ∧
    OrderedFirstHopWithStatic cfg r4 r6 q.paths now (Whole.key6 f.bytes) f.nextHop

/-- The cached IPv4 routes give no reason for silence over IPv6. -/
theorem _root_.IpLayerTop.QuietEnd6.of_routes6 {cfg : HostConfig} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {q : Whole.State} {now : Nat} {r : FictionetSpec.Ip.Host.Reassembly}
    (quiet : QuietEnd6 cfg r4 r6
      { q with paths := { q.paths with routes := q.paths.routes.filter (fun e => e.key.ipv6) } } now r) :
    QuietEnd6 cfg r4 r6 q now r := by
  rcases quiet with first | overlap | ⟨z, first, forbidden | limit | ring | noHop | noAddress⟩
  · exact .inl first
  · exact .inr (.inl overlap)
  · exact .inr (.inr ⟨z, first, .inl forbidden⟩)
  · exact .inr (.inr ⟨z, first, .inr (.inl limit)⟩)
  · exact .inr (.inr ⟨z, first, .inr (.inr (.inl ring))⟩)
  · exact .inr (.inr ⟨z, first, .inr (.inr (.inr (.inl
      (noFirstHop6_of_route rfl (filter_v6_route_eq rfl).symm noHop))))⟩)
  · exact .inr (.inr ⟨z, first, .inr (.inr (.inr (.inr noAddress)))⟩)

/-- What the end leaves in the record without the IPv4 routes gives its reason, or its route, in the
whole record. -/
theorem EndOwed6.reason {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
    {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {redirect : Option (U32 × U32 × U8 × U32)}
    {q : Whole.State} {now : Nat} {k : Key} {owe : Option StackBoundary.Frame} {sg6 : Option U128}
    (owed : EndOwed6 c e4 e6 r4 r6 g4 g6 none
      { q with paths := { q.paths with routes := q.paths.routes.filter (fun e => e.key.ipv6) } } now k owe sg6)
    (kept : RoutedPaths c redirect q.paths) (clean : IpNativeStaticRoutes6Clean r6 q.paths) :
    EndReason6 (hostOf c e4 e6 g4 g6) r4 r6 q now k owe := by
  refine ⟨fun none => ?_, fun f some => ?_⟩
  · obtain ⟨r, member, quiet⟩ := owed.1 none
    exact ⟨r, member, quiet.of_routes6⟩
  · have frame := owed.2 f some
    have hop := frame.firstHop kept clean (r4 := r4) none
    rw [hostConfigTaking_none] at hop
    exact ⟨frame.version, hop⟩

#print axioms EndOwed6.reason
#print axioms IpLayerTop.QuietEnd6.of_routes6

end StackGlue.Poll
