import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressIpClockDrain
import StackProofs.Top.Glue.PollNativeUnifiedIpHeader
import IpLayer.Effect.Host.Route6For

/-! # What one IPv6 send asks of the last IPv6 route -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams
open Machines IpLayerHost
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The condition of one send: if the kept entry is for its source and
destination, the kept next hop is the one the route table gives now. An entry
for any other pair, expired or not, does not matter. -/
def LastRoute6Answers (host : StackIpHost R MB) (source destination : U128) : Prop :=
  ∀ hop, source ≠ 0#u128 → host.last6 = (source, destination, some hop) →
    Host.next_hop6 (ipMem R MB) host destination =
      ok (some (.V6 (core.num.U128.to_be_bytes hop)))

/-- Native `route6_for` gives the route table's next hop if and only if that
condition holds, so no weaker one is enough. -/
theorem route6_for_eq_table_iff {host : StackIpHost R MB} {request : IpSend U32 Unit}
    {sa : Array U8 16#usize} {destination : U128} {hop : Option addresses.Address}
    (source : request.source = .V6 sa)
    (run : Host.route6_for (ipMem R MB) host request destination = ok (.Ok hop)) :
    Host.next_hop6 (ipMem R MB) host destination = ok hop ↔
      LastRoute6Answers host (core.num.U128.from_be_bytes sa) destination := by
  have found := (IpEffect.route6_for_effect (ipMem R MB) host request destination _).mp run
  cases found with
  | checked from_ _ _ _ _ _ _ pick =>
    cases source.symm.trans from_
    cases pick with
    | unspecified zero _ table => exact ⟨fun _ _ given => (given zero).elim, fun _ => table⟩
    | lookup _ missed looked =>
      have table : Host.next_hop6 (ipMem R MB) host destination = ok hop := by
        cases looked with
        | held _ table => exact table
        | anyIp _ _ table => exact table
      refine ⟨fun _ kept _ entry => ?_, fun _ => table⟩
      rw [entry] at missed
      simp [IpEffect.cachedHop6] at missed
    | cached given hit made =>
      rcases entry : host.last6 with ⟨cachedSource, cachedDestination, cachedHop⟩
      rw [entry] at hit
      cases cachedHop with
      | none => cases hit
      | some kept =>
        simp only [IpEffect.cachedHop6] at hit
        split at hit
        · rename_i same
          obtain ⟨rfl, rfl⟩ := same
          obtain rfl := Option.some.inj hit
          simp only [addresses.Address.v6, lift, bind_ok, ok.injEq] at made
          subst made
          constructor
          · intro table other _ named
            rw [entry] at named
            cases named
            exact table
          · intro answers
            exact answers kept given entry
        · cases hit

/-- An entry that had ended by the poll clock is gone after the settling call,
so the next header of any IPv6 send reads the route table at the poll clock. -/
theorem LastRoute6Settled.ended_entry_reads_table {tick : U64}
    {before after : StackDriven.IpState R MB} (settled : LastRoute6Settled tick before after)
    (installed : liveRoutes6 before ≠ []) (ended : before.host.last6_until.val ≤ callTime tick)
    {request : IpSend U32 Unit} {sa : Array U8 16#usize} {destination : U128}
    {hop : Option addresses.Address} (source : request.source = .V6 sa)
    (run : Host.route6_for (ipMem R MB) after.host request destination = ok (.Ok hop)) :
    lastRoute6 after = noLastRoute6 ∧ after.host.now.val = callTime tick ∧
      Host.next_hop6 (ipMem R MB) after.host destination = ok hop := by
  have gone : lastRoute6 after = noLastRoute6 := by
    rw [settled.entry installed, lastRoute6At]
    exact ite_eq_left (by change before.host.last6_until.val ≤ _; rw [callNow_val]; exact ended)
  refine ⟨gone, settled.clock installed, (route6_for_eq_table_iff source run).mpr ?_⟩
  intro _ _ entry
  have none := congrArg (fun kept => kept.1) gone
  change after.host.last6 = _ at none
  rw [entry] at none
  have empty := congrArg (fun last => last.2.2) none
  cases empty

/-- At a fresh poll clock the reached IP relation gives the condition for every
pair, so every native IPv6 answer is the route table's at the poll clock. -/
theorem IpNativeUnifiedRel.lastRoute6_answers {s : Stack R MB}
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : FictionetSpec.Ip.Host.Whole.Six} {ctor : FictionetSpec.Ip.Host.Whole.State → Prop}
    {l : List IpNativeRoutedEv} {h : List IpLayerTop.IpEv}
    (live : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s.ip l h)
    (fresh : IpLast6FreshAtPollClock s) (source destination : U128) :
    LastRoute6Answers s.ip.host source destination := by
  intro hop _ entry
  obtain ⟨c, e4, e6, r4, r6, st, live⟩ := live
  have routed := live.inv.shadowRouted
  have take : liveRoutes6 s.ip = r6 := routed.routes6Take
  have answered := (routed.routeCache.last6_selectRoute6_of_fresh (take ▸ fresh.2) entry).2
  obtain ⟨addrs, read, bound, held⟩ := routed.addr6
  unfold Host.next_hop6
  rw [next_hop6_at_static_exact (ipMem R MB) s.ip.host addrs s.ip.host.routes6.to_slice read bound rfl]
  have config : s.ip.host.config = { c with reassembly_timeout_ms := st.times.stored } := routed.stored
  have held : addrs.val.take s.ip.host.v6_len.val = e6 := held
  rw [held, config, Array.val_to_slice]
  change ok ((hop6Of ((selectRoute6 (liveRoutes6 s.ip) destination s.ip.host.now).getD c.gateway6) e6
    destination).map _) = _
  rw [take]
  change hop6Of ((selectRoute6 r6 destination s.ip.host.now).getD c.gateway6) e6 destination = some hop
    at answered
  rw [answered]
  rfl

/-- The header, wrap and refusals of any IPv6 send at a fresh poll clock, in
the reached IP model. -/
theorem IpNativeUnifiedRel.header_v6_at_poll_clock {s : Stack R MB}
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : FictionetSpec.Ip.Host.Whole.Six} {ctor : FictionetSpec.Ip.Host.Whole.State → Prop}
    {l : List IpNativeRoutedEv} {h : List IpLayerTop.IpEv}
    (live : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s.ip l h)
    (fresh : IpLast6FreshAtPollClock s) (request : IpSend U32 Unit) {da : Array U8 16#usize}
    (destination : request.destination = .V6 da) :
    IpNativeUnifiedHeaderClause c₀ e4₀ g4 g6 six₀ ctor s.ip l h request := by
  obtain ⟨c, e4, e6, r4, r6, st, at_⟩ := live
  have take : liveRoutes6 s.ip = r6 := at_.inv.shadowRouted.routes6Take
  exact at_.header_v6 request
    (fun installed kept => (fresh.2 (take ▸ installed)).resolve_left kept) destination

#print axioms route6_for_eq_table_iff
#print axioms LastRoute6Settled.ended_entry_reads_table
#print axioms IpNativeUnifiedRel.lastRoute6_answers
#print axioms IpNativeUnifiedRel.header_v6_at_poll_clock

end StackGlue.Poll
