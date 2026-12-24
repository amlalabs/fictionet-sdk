import StackProofs.Top.Glue.PollNativeQuietError6
import StackProofs.Top.Glue.PollNativeOwedHop6

/-! # What the end of an IPv6 reassembly leaves

A message that goes over the longest static route to its destination, or a reason for none. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

/-- The reassembly of `k` ends at `now`: with no message owed it has a reason of `QuietEnd6`, and a
message owed goes over `sg6`, the longest static route to its destination. -/
def EndOwed6 (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (r4 : List routes.Route4)
    (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128) (redirect : Option (U32 × U32 × U8 × U32))
    (q : Whole.State) (now : Nat) (k : Key) (owe : Option StackBoundary.Frame) (sg6 : Option U128) : Prop :=
  (owe = none → ∃ r, (k, r) ∈ q.reasm ∧ QuietEnd6 (hostOf c e4 e6 g4 g6) r4 r6 q now r) ∧
  ∀ f, owe = some f → RoutedFrame6 c e4 e6 r6 g4 g6 redirect now sg6 f

/-- A host with no IPv6 address holds none to send the message from. -/
theorem EndOwed6.of_no_address {c : Config} {e4 : List Cidr4} {r4 : List routes.Route4}
    {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {redirect : Option (U32 × U32 × U8 × U32)}
    {q : Whole.State} {now : Nat} {k : Key} {r : FictionetSpec.Ip.Host.Reassembly}
    (member : (k, r) ∈ q.reasm) : EndOwed6 c e4 [] r4 r6 g4 g6 redirect q now k none none := by
  refine ⟨fun _ => ⟨r, member, ?_⟩, nofun⟩
  cases first : r.zero with
  | none => exact .inl first
  | some z => exact .inr (.inr ⟨z, first, .inr (.inr (.inr (.inr (no_own_unicast6 c e4 g4 g6))))⟩)

#print axioms EndOwed6.of_no_address

end StackGlue.Poll
