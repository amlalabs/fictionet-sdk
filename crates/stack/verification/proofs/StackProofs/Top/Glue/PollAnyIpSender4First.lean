import StackProofs.Top.Glue.PollAnyIpSender4Native
import StackProofs.Top.Glue.PollNativeRoutedRedirectInv

/-! The next hop of an IPv4 send from any source the host sends from is the RFC first hop at the
host with the source among its own. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The operative view keeps only the active Redirect among IPv4 routes. -/
theorem noStaleRoute4_staticRoutePathView
    (redir : Option (U32 × U32 × U8 × U32)) (paths : HostPaths) :
    NoStaleRoute4 redir (staticRoutePathView paths redir false) := by
  intro entry member family
  rcases of_decide_eq_true (List.mem_filter.mp member).2 with other | active
  · exact absurd family other
  · cases redir with
    | none => simp [activeRedirect] at active
    | some value =>
      obtain ⟨rs, rd, rt, rg⟩ := value
      simp only [activeRedirect, Option.map_some, Option.some.injEq] at active
      exact ⟨rs, rd, rt, rg, rfl, (congrArg Prod.fst active).symm, (congrArg Prod.snd active).symm⟩

/-- The first hop in the view of the paths a wrap reads is the hop the host chose. -/
theorem IpNativeEvolvedInv.sender_firstHop4
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State} {rq : IpSend U32 Unit} {sa da : Std.Array U8 4#usize}
    {selected : Option U32} {clock : U64}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (source : rq.source = .V4 sa) (destination : rq.destination = .V4 da)
    (longest : LongestPrefixRoute4 (r4.map toSpecRoute4) (core.num.U32.from_be_bytes da).bv clock.val
      (selected.map UScalar.bv)) (hop : List UInt8) :
    FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) selected none)
        (senderOf c e4 e6 r4 r6 clock rq)) (staticRoutePathView q.paths (redirOf s.host) false)
      ⟨false, natBytes 4 (core.num.U32.from_be_bytes sa).val, natBytes 4 (core.num.U32.from_be_bytes da).val,
        rq.tos.val⟩ hop ↔
    ∃ next, senderHop4 c e4 r4 s.host.redirect4_router (redirOf s.host) clock selected (core.num.U32.from_be_bytes sa)
      (core.num.U32.from_be_bytes da) rq.tos = some next ∧ hop = natBytes 4 next.val := by
  have noRow : r4 = [] → selected = none := by
    rintro rfl
    cases selected with
    | none => rfl
    | some gateway => obtain ⟨_, member, _⟩ := longest; cases member
  rw [senderOf_v4 source destination]
  exact firstHop4_sender (firstHop_hostConfigWithStatic_iff_hop4Routed
    (staticRoutePathView_pathsInv false inv.paths) (redirUnicast_of_host inv.redirGateway)
    (Or.inr (noStaleRoute4_staticRoutePathView _ _)) selected noRow _ _ _ hop)

#print axioms noStaleRoute4_staticRoutePathView
#print axioms IpNativeEvolvedInv.sender_firstHop4

end StackGlue.Poll
