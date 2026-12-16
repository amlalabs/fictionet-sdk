import StackProofs.Top.Glue.PollNativeRoutedLiftPreparedOps
import StackProofs.Top.Glue.PollTcpSentIpWrapFields

/-! Native readback of an IPv4 header answer and of the IPv4 wrap that follows it, on
the routed IP invariant with any installed static routes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The route row and next hop behind a native IPv4 header answer: the earliest
longest-prefix row at the header clock, and the hop the answer names. -/
def NativeWrap4Selected (c : Config) (e4 : List Cidr4) (r4 : List routes.Route4)
    (redir : Option (U32 × U32 × U8 × U32)) (rq : IpSend U32 Unit)
    (hd : layer.Header (Frame U32)) (clock : U64) (selected : Option U32) : Prop :=
  ∃ (sa da : Array U8 4#usize) (hop : U32),
    rq.source = .V4 sa ∧ rq.destination = .V4 da ∧
    OrderedRoute4Match r4 (core.num.U32.from_be_bytes da).bv clock.val selected ∧
    hop4WithStatic c e4 redir selected (core.num.U32.from_be_bytes sa)
      (core.num.U32.from_be_bytes da) rq.tos = some hop ∧
    hd.requested.next_hop = .V4 (core.num.U32.to_be_bytes hop)

private theorem header4_now_readback
    {s : StackDriven.IpState R MB} {rq : IpSend U32 Unit} {src dst : U32}
    {address : Option addresses.Address} {hd : layer.Header (Frame U32)}
    (header : Host.header4 (ipMem R MB) s.host rq src dst address = ok (.Now hd)) :
    IpEffect.Ready4 (ipMem R MB) s.host rq src dst ∧
      (∃ most, Host.payload_max4 (ipMem R MB) s.host dst = ok most ∧ rq.payload.val ≤ most.val) ∧
      address = some hd.requested.next_hop := by
  refine ⟨IpEffect.header4_ready (ipMem R MB) header, ?_⟩
  unfold fictionet_layer_ip.Host.header4 at header
  obtain ⟨most, limit, tail⟩ := CodecMeaning.bind_eq_ok header
  obtain ⟨answer, answered, tail⟩ := CodecMeaning.bind_eq_ok tail
  cases answer with
  | Now sent =>
    have same : sent = hd := by
      simp only [bind_ok, ↓reduceIte] at tail
      obtain ⟨df, _, tail⟩ := CodecMeaning.bind_eq_ok tail
      cases df with
      | Set =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at tail
        cases Library.ok_inj tail; rfl
      | Clear =>
        simp only [bind_ok, ↓reduceIte] at tail
        obtain ⟨wake, _, tail⟩ := CodecMeaning.bind_eq_ok tail
        cases wake <;> simp at tail
        exact tail
    subst same
    cases (IpEffect.header_to_effect rq v4.HEADER most address (.Now sent)).mp answered with
    | now within _ _ => exact ⟨⟨most, limit, by scalar_tac⟩, rfl⟩
  | Later => simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq, reduceCtorEq] at tail
  | Never _ => simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq, reduceCtorEq] at tail

/-- Everything `Ip.wrap` needs from the actual IPv4 header answer: legal arguments, a
payload within the path limit, an identification ready to take, and the
selected route row with the answered next hop. -/
theorem ipNativeRouted_header4_now
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {sa da : Array U8 4#usize} {hd : layer.Header (Frame U32)}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (source : rq.source = .V4 sa) (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd)) :
    let src := core.num.U32.from_be_bytes sa
    let dst := core.num.U32.from_be_bytes da
    (rq.hop_limit.getD c.hop_limit).val ≠ 0 ∧
    ((src.val / 2 ^ 24 = 0 ∧ rq.initializing = true ∧ rq.protocol.val = 17 ∧
        src.val = 0 ∧ dst.val = 4294967295) ∨
      (src.val / 2 ^ 24 ≠ 0 ∧ e4.any (fun e => e.address == src) = true)) ∧
    dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧
    IpEffect.Ready4 (ipMem R MB) s.host rq src dst ∧
    (∃ most, Host.payload_max4 (ipMem R MB) s.host dst = ok most ∧ rq.payload.val ≤ most.val) ∧
    ∃ selected, NativeWrap4Selected c e4 r4 (redirOf s.host) rq hd s.host.now selected := by
  intro src dst
  have top (x : U32) : ∃ r, x >>> 24#i32 = ok r ∧ r.val = x.val / 2 ^ 24 :=
    ok_of_spec (show x >>> 24#i32 ⦃ r => r.val = x.val / 2 ^ 24 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
  obtain ⟨s24, hs24, hs24v⟩ := top src
  obtain ⟨d24, hd24, hd24v⟩ := top dst
  obtain ⟨selected, _, ordered, lookup⟩ :=
    ipNativeRouted_next_hop4_at_ordered_lookup inv src dst rq.tos s.host.now
          (.of_off _ (by rw [inv.cfgEq]; exact inv.anyIpOff) _)
  have ttl (nonzero : IpEffect.ttl4 s.host rq ≠ 0#u8) : (rq.hop_limit.getD c.hop_limit).val ≠ 0 := by
    intro zero
    apply nonzero
    unfold IpEffect.ttl4
    rw [inv.cfgEq]
    exact UScalar.eq_of_val_eq (by rw [zero]; rfl)
  have routed (sourceOk : s24 ≠ 0#u32 → e4.any (fun e => decide (e.address = src)) = true)
      (run : IpEffect.Route4 (ipMem R MB) s.host rq s24 src dst (.Now hd)) :
      dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧
      IpEffect.Ready4 (ipMem R MB) s.host rq src dst ∧
      (∃ most, Host.payload_max4 (ipMem R MB) s.host dst = ok most ∧ rq.payload.val ≤ most.val) ∧
      ∃ selected, NativeWrap4Selected c e4 r4 (redirOf s.host) rq hd s.host.now selected := by
    cases run with
    | routed first notZero notLoopback found made headerRun =>
      cases Library.ok_inj (first.symm.trans hd24)
      obtain ⟨ready, most, address⟩ := header4_now_readback headerRun
      rw [address] at made
      cases made with
      | @some hop _ address =>
        have nextHop : hd.requested.next_hop = .V4 (core.num.U32.to_be_bytes hop) :=
          Library.ok_inj (address.symm.trans (addrOf_v4 hop).1)
        refine ⟨fun h => notZero (UScalar.eq_of_val_eq (by rw [hd24v, h]; rfl)),
          fun h => notLoopback (UScalar.eq_of_val_eq (by rw [hd24v, h]; rfl)), ready, most,
          selected, sa, da, hop, source, destination, ordered, ?_, nextHop⟩
        cases found with
        | lookup _ route => exact Library.ok_inj (lookup.symm.trans route)
        | cached assigned cache =>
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
          have noRow : selected = none := by
            cases selected with
            | none => rfl
            | some gateway =>
              have row := ordered.toLongestPrefixRoute4
              rw [empty] at row
              obtain ⟨_, member, _⟩ := row
              cases member
          obtain ⟨noRedirect, hopEq⟩ := inv.last4 _ _ last
          have redir : redirOf s.host = none := by simp [redirOf, noRedirect]
          rw [noRow, redir]
          exact hopEq src rq.tos
            (fun h => assigned (UScalar.eq_of_val_eq (by rw [hs24v, h]; rfl))) (sourceOk assigned)
  have run := (IpEffect.header_for_effect (ipMem R MB) s.host rq (.Now hd)).mp header
  cases run with
  | unspecified dest srcEq nonzero shifted zero initial run =>
    cases addresses.Address.V4.inj (dest.symm.trans destination)
    cases addresses.Address.V4.inj (srcEq.symm.trans source)
    cases Library.ok_inj (shifted.symm.trans hs24)
    rw [IpEffect.initialization4_eq] at initial
    have boot : (rq.initializing && decide (rq.protocol = UDP) &&
        decide (src = 0#u32) && decide (dst = core.num.U32.MAX)) = true := Library.ok_inj initial
    simp only [Bool.and_eq_true, decide_eq_true_eq] at boot
    obtain ⟨⟨⟨initializing, protocol⟩, srcZero⟩, dstMax⟩ := boot
    exact ⟨ttl nonzero, Or.inl ⟨by rw [← hs24v, zero]; rfl, initializing,
      by rw [protocol]; unfold UDP; rfl, by rw [srcZero]; rfl, by rw [dstMax]; rfl⟩,
      routed (fun h => absurd zero h) run⟩
  | held dest srcEq nonzero shifted assigned holds run =>
    cases addresses.Address.V4.inj (dest.symm.trans destination)
    cases addresses.Address.V4.inj (srcEq.symm.trans source)
    cases Library.ok_inj (shifted.symm.trans hs24)
    obtain ⟨addrs, read, bound, entries⟩ := inv.addr4
    obtain ⟨answer, ran, value⟩ := ok_of_spec (holds4_spec (ipMem R MB) s.host addrs read bound src)
    rw [Library.ok_inj (ran.symm.trans holds), entries] at value
    have held : e4.any (fun e => e.address == src) = true := by
      rw [show (e4.any fun e => e.address == src) = e4.any fun e => decide (e.address = src) from
        List.any_congr rfl fun e => by by_cases h : e.address = src <;> simp [h]]
      exact value.symm
    exact ⟨ttl nonzero, Or.inr ⟨fun h => assigned (UScalar.eq_of_val_eq (by rw [hs24v, h]; rfl)), held⟩,
      routed (fun _ => value.symm) run⟩
  | anyIp _ srcEq _ _ _ _ ours _ =>
    cases addresses.Address.V4.inj (srcEq.symm.trans source)
    cases Library.ok_inj (ours.symm.trans (IpLayerAnyIpOff.any_ip_ours4_off (ipMem R MB) s.host
      (core.num.U32.from_be_bytes sa) (by rw [inv.cfgEq]; exact inv.anyIpOff)))
  | v6 dest _ _ | v6Refused dest _ => rw [destination] at dest; cases dest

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
      exact ⟨rs, rd, rt, rg, rfl, by rw [← active]; exact ⟨rfl, rfl⟩⟩

/-- Clearing the active Redirect leaves no IPv4 route in the cache. -/
theorem noStaleRoute4_redirectEvictedPaths
    {rs rd : U32} {rt : U8} {rg : U32} {paths : HostPaths}
    (noStale : NoStaleRoute4 (some (rs, rd, rt, rg)) paths) :
    NoStaleRoute4 none (redirectEvictedPaths paths rs rd rt) := by
  intro entry member family
  obtain ⟨old, other⟩ := List.mem_filter.mp member
  obtain ⟨_, _, _, _, same, key, _⟩ := noStale entry old family
  cases same
  exact absurd key (of_decide_eq_true other)

/-- The IPv4 wrap writes neither field of the native IPv6 hop cache. -/
theorem ip_wrap4_keeps_last6
    {s s' : StackDriven.IpState R MB} {now : U64} {rq : IpSend U32 Unit}
    {sa da : Array U8 4#usize} {out out' : Slice U8}
    (source : rq.source = .V4 sa) (destination : rq.destination = .V4 da)
    (h : (ipLayer R MB).wrap s now rq out = ok (s', out')) :
    s'.host.last6 = s.host.last6 ∧ s'.host.last6_until = s.host.last6_until := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
    (ipMem R MB) s now rq out = ok (s', out') at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair, source, destination] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨host, cached, h⟩ := Library.bind_ok_inv h
  have kept : host.last6 = s.host.last6 ∧ host.last6_until = s.host.last6_until := by
    split at cached
    · unfold Host.cache_hop4 at cached
      obtain ⟨⟨_, _⟩, _, cached⟩ := Library.bind_ok_inv cached
      simp only [uncurry_apply_pair] at cached
      obtain ⟨_, _, cached⟩ := Library.bind_ok_inv cached
      obtain ⟨_, _, cached⟩ := Library.bind_ok_inv cached
      split at cached
      · obtain ⟨_, _, cached⟩ := Library.bind_ok_inv cached
        cases Library.ok_inj cached; exact ⟨rfl, rfl⟩
      · cases Library.ok_inj cached; exact ⟨rfl, rfl⟩
    · cases Library.ok_inj cached; exact ⟨rfl, rfl⟩
  obtain ⟨df, _, h⟩ := Library.bind_ok_inv h
  cases df with
  | Set =>
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    cases (Library.ok_pair_inj h).1; exact kept
  | Clear =>
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨taken, _⟩, _, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    cases taken with
    | none =>
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h
      · cases (Library.ok_pair_inj h).1; exact kept
      · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        cases (Library.ok_pair_inj h).1; exact kept
    | some _ =>
      obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases (Library.ok_pair_inj h).1; exact kept

#print axioms ipNativeRouted_header4_now
#print axioms noStaleRoute4_staticRoutePathView
#print axioms noStaleRoute4_redirectEvictedPaths
#print axioms ip_wrap4_keeps_last6

end StackGlue.Poll
