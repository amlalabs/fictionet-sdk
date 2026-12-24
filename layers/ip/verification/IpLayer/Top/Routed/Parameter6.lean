import IpLayer.Lemmas.V6.Send.V6Parameter
import IpLayer.Top.Routed.Frame

/-! # The host after a Parameter Problem about an IPv6 packet

`v6.parameter` writes the messages owed and the limits on errors, and the host agrees with the rules after it
(`Parameter6.left`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {wide : HostConfig} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
  {now : U64} {cast : fictionet_interface_packets.LinkCast} {p : Slice U8} {problem : v6.Problem} {err : Ipv6Error}
  {h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {owe : Option StackBoundary.Frame}

/-- Only the messages owed and the limits on errors change. -/
theorem Parameter6.wrote (made : Parameter6 mem c e4 e6 r4 r6 g4 g6 wide s q now cast p problem err h' owe) :
    h' = withOwed s.host (hostOwed h') :=
  kept_of_owed (IpLayerMoves.v6_parameter_owed ..) made.run

/-- The host agrees with the rules after the call. -/
theorem Parameter6.left (made : Parameter6 mem c e4 e6 r4 r6 g4 g6 wide s q now cast p problem err h' owe)
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (clock : s.host.now = now) :
    RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := h' } { q.owe q.paths owe with
      errors6 := q.errors6 ++ (owe.map fun _ => now.val).toList } := by
  have left := inv.owing (o := hostOwed h') (by rw [clock]; exact made.last) made.owes made.core.icmp_count
    made.size made.limit (by show h'.limit4.tokens.val ≤ 10; rw [made.core.limit4]; exact inv.limit4)
    (fun f inside => by
      obtain ⟨_, fits, _, goes⟩ := made.sent f (by simpa using inside)
      exact ⟨fits, goes.tos⟩)
  rw [← made.wrote] at left
  exact left

#print axioms Parameter6.left

end IpLayerV6
