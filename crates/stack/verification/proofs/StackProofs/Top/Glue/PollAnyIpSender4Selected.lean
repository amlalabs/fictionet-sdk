import StackProofs.Top.Glue.PollAnyIpSender4Native
import StackProofs.Top.Glue.PollNativeRoutedRedirectInv

/-! The route row behind an IPv4 send from any source the host sends from. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The native hop of an IPv4 send, from the last-route cache or the table, is
the hop of the earliest longest-prefix row. -/
theorem ipNativeRouted_hop4_selected
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State} {src dst top : U32} {tos : U8} {hop : Option U32}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (topValue : top.val = src.val / 2 ^ 24)
    (sourceOk : top ≠ 0#u32 → e4.any (fun e => e.address == src) = true ∨
      takenSender4 c e4 r4 s.host.now src = true)
    (found : IpEffect.Hop4 (ipMem im) s.host top src dst tos hop) :
    ∃ selected, OrderedRoute4Match r4 dst.bv s.host.now.val selected ∧
      senderHop4 c e4 r4 s.host.redirect4_router (redirOf s.host) s.host.now selected src dst tos = hop := by
  have own : takenSender4 c e4 r4 s.host.now src = true ∨ OwnSource4 (ipMem im) s.host src := by
    by_cases zero : top = 0#u32
    · exact .inr (own_source4_of_zero (by rw [← topValue, zero]; rfl))
    · exact (sourceOk zero).symm.imp id (own_source4_of_any inv.addr4)
  obtain ⟨tableRun, _, lookup⟩ := inv.sender_lookup4 src dst tos own
  obtain ⟨selected, table, ordered⟩ :=
    lookup4_ordered_spec s.host.routes4.to_slice s.host.routes4_len s.host.default4 dst s.host.now
  cases Library.ok_inj (tableRun.symm.trans table)
  rw [show triedOrder (·.prefix_len) s.host.default4.val (s.host.routes4.to_slice.val.take s.host.routes4_len.val) = r4 by
    simpa only [Array.val_to_slice, triedRoutes4, liveRoutes4] using inv.routes4_tried] at ordered
  refine ⟨_, ordered, ?_⟩
  cases found with
  | lookup _ route => exact Library.ok_inj (lookup.symm.trans route)
  | @cached hop assigned cache =>
    have last : s.host.last4 = (dst, some hop) := by
      rcases h : s.host.last4 with ⟨cachedDst, cachedHop⟩
      cases cachedHop with
      | none => simp [IpEffect.cachedHop4, h] at cache
      | some kept =>
        by_cases same : cachedDst = dst
        · simp only [IpEffect.cachedHop4, h, same, ↓reduceIte, Option.some.injEq] at cache
          rw [same, cache]
        · simp [IpEffect.cachedHop4, h, same] at cache
    have empty : r4 = [] := by
      by_contra nonempty
      have none := inv.routeCache.last4_empty nonempty
      rw [last] at none
      cases none
    subst empty
    obtain ⟨noRedirect, hopEq⟩ := inv.last4 _ _ last
    have redir : redirOf s.host = none := by simp [redirOf, noRedirect]
    rw [senderHop4_of_no takenSender4_nil, hop4Routed_of_routed (.inl redir), redir]
    exact hopEq src tos
      (fun h => assigned (UScalar.eq_of_val_eq (by rw [topValue, h]; rfl))) (by
        rw [← (sourceOk assigned).resolve_right (by rw [takenSender4_nil]; simp)]
        exact List.any_congr rfl fun e => by by_cases h : e.address = src <;> simp [h])

#print axioms ipNativeRouted_hop4_selected

end StackGlue.Poll
