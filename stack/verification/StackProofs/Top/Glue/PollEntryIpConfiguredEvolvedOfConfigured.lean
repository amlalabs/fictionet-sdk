import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedInv
import StackProofs.Top.Glue.PollEntryIpConfiguredInv

/-! The invariant of a configured IP host gives the evolved one, with its route caches. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip
open IpLayerHost FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

theorem IpEvolvedInv.of_configuredInv
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (hrc : IpConfiguredRouteCache c e6 r4 r6 s) :
    IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q :=
  { h with routeCache := hrc }

#print axioms IpEvolvedInv.of_configuredInv

end StackGlue.Poll
