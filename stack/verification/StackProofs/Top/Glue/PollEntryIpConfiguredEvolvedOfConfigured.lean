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
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (hrc : IpConfiguredRouteCache c e6 r4 r6 s) :
    IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q where
  memLaws := h.memLaws; within := IpTimes.within_steady _; stored := h.cfgEq; cfgOk := h.cfgOk; pmax := h.pmax
  addr4 := h.addr4; addr6 := h.addr6
  groups4Len := h.groups4Len; groups4Take := h.groups4Take
  groups6Len := h.groups6Len; groups6Take := h.groups6Take
  last4 := h.last4; last4Redir := h.last4Redir; redirGateway := h.redirGateway
  routeCache := hrc; slots := .ofConfigured h.reasm; owed := h.owed
  icmpCountHalf := h.icmpCountHalf; icmpSizeMtu := h.icmpSizeMtu; icmpSizeMax := h.icmpSizeMax
  owedWire := h.owedWire; limit := h.limit; limit4 := h.limit4
  limitLeNow := h.limitLeNow; nowBelowMax := h.nowBelowMax
  paths := h.paths; ident4Valid := h.ident4Valid; ident4Clock := h.ident4Clock
  ident4Deadline := h.ident4Deadline; sent4Ids := h.sent4Ids; heldNone := h.heldNone
  routes4Len := h.routes4Len; routes4Take := h.routes4Take
  routes6Len := h.routes6Len; routes6Take := h.routes6Take
  expiry6Min := h.expiry6Min; expiry4Min := h.expiry4Min; agedLe := h.agedLe
  slotsFrozen := h.slotsFrozen; ringFrozen := h.ringFrozen; dataRoom := h.dataRoom
  reassemblyData4 := h.reassemblyData4; sound := h.sound; v4Live := h.v4Live
  pmtu := h.pmtu; pmtu4 := h.pmtu4; acquiring4 := h.acquiring4
  sixLen := h.sixLen; six := h.six; sixValid := h.sixValid; holdNone := h.holdNone

#print axioms IpEvolvedInv.of_configuredInv

end StackGlue.Poll
