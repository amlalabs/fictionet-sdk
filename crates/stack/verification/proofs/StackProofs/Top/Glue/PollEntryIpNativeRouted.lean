import IpLayer.Top.Routed.Frame
import IpLayer.Top.Settings.CallsAt
import StackProofs.Top.Driven.Seams
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInv

/-! # The stack's IP invariant and IP's own

`IpNativeEvolvedInv` is IP's `RoutedInv` on the stack's memory, with the IPv6 addresses held the first of those
assigned. So what IP proves of a host with static routes is read here with `routed` and `of_routed`. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerHost IpLayerTop
open FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {s : StackDriven.IpState im} {q : Whole.State}

theorem IpNativeEvolvedInv.routed (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) :
    RoutedInv (ipMem im) c e4 e6 r4 r6 g4 g6 s q :=
  { inv with
    routeCache := { inv.routeCache with }
    routes4Take := ⟨s.host.routes4.to_slice, rfl, by simpa using inv.routes4Len, by simpa [triedRoutes4, liveRoutes4] using inv.routes4Take⟩
    routes6Take := ⟨s.host.routes6.to_slice, rfl, by simpa using inv.routes6Len, by simpa [triedRoutes6, liveRoutes6] using inv.routes6Take⟩
    six := { inv.six with } }

theorem IpNativeEvolvedInv.of_routed (inv : RoutedInv (ipMem im) c e4 e6 r4 r6 g4 g6 s q)
    (held : q.six.held = q.six.assigned.take (min 4 s.host.address_limits.2.val)) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q := by
  obtain ⟨rows4, read4, len4, take4⟩ := inv.routes4Take
  obtain ⟨rows6, read6, len6, take6⟩ := inv.routes6Take
  obtain rfl : s.host.routes4.to_slice = rows4 := Library.ok_inj read4
  obtain rfl : s.host.routes6.to_slice = rows6 := Library.ok_inj read6
  exact { inv with
    routeCache := { inv.routeCache with }
    routes4Len := by simpa using len4
    routes4Take := by simpa [triedRoutes4, liveRoutes4] using take4
    routes6Len := by simpa using len6
    routes6Take := by simpa [triedRoutes6, liveRoutes6] using take6
    six := { inv.six with held_assigned := held } }

/-- The same, between two calls. -/
theorem _root_.IpLayerTop.CallsAt.native {c₀ : Config} {limits : memory.Limits} {h : Hosted} {k : Carried} {st : IpEvolvedState}
    (here : CallsAt (ipMem im) c₀ limits h k s st) :
    IpNativeEvolvedInv h.config h.addresses4 h.addresses6 h.routes4 h.routes6 h.groups4 h.groups6 s st.q := by
  obtain ⟨places, read, room⟩ := here.room6
  obtain rfl : s.host.v6.to_slice = places := Library.ok_inj read
  refine .of_routed here.at_.inv ?_
  rw [here.held, here.addresses, Nat.min_eq_right (by simpa using room)]

end StackGlue.Poll
