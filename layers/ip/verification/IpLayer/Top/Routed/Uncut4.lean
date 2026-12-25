import IpLayer.Top.Routed.Inv

/-! # Nobody may cut an ICMPv4 message that IP owes: it has the flag Don't Fragment -/

open FictionetSpec.Ip FictionetSpec.Ip.Host
open fictionet_layer_ip IpLayerHost

set_option autoImplicit false

namespace IpLayerTop

theorem RoutedInv.uncut4 {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {g4 : List Aeneas.Std.U32} {g6 : List Aeneas.Std.U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) {f : StackBoundary.Frame} (owed : f ∈ q.owed)
    (version : byteAt f.bytes 0 / 16 = 4) (icmp : v4Protocol f.bytes = 1) : v4DF f.bytes = true :=
  ((inv.owedWire f owed).2.2 version icmp).2

#print axioms RoutedInv.uncut4

end IpLayerTop
