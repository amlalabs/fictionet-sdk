import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedInv
import StackProofs.Top.Glue.PollNativeLowerQuietCache
import StackProofs.Top.Glue.PollTcpSentIpWrapFields

/-! # The IPv6 route cache after one native IP wrap

Native `Ip.wrap` moves the host clock to the call time. Between two IPv6
addresses it also renews the IPv6 route cache when a static route is
installed. Any other wrap leaves that cache and its deadline alone, so the
deadline has to lie after the call time already. This holds on both media. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams
open Machines
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Between two IPv6 addresses with a static route installed, the wrap leaves a
deadline after the call time, whatever the cache held. -/
private theorem wrap6_deadline_after_call {s next : StackDriven.IpState R MB} {now : U64}
    {rq : IpSend U32 Unit} {a b : Array U8 16#usize} {out out' : Slice U8}
    (count : s.host.routes6_len ≠ 0#usize)
    (source : rq.source = .V6 a) (destination : rq.destination = .V6 b)
    (run : (ipLayer R MB).wrap s now rq out = ok (next, out')) :
    callNow now < next.host.last6_until := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
    (ipMem R MB) s now rq out = _ at run
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap at run
  rw [call_time_eq, bind_ok] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair, source, destination] at run
  obtain ⟨host, set, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨last, _⟩, wrapped, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases (Library.ok_pair_inj run).1
  have installed : (s.host.routes6_len != 0#usize) = true := by simpa using count
  rw [ite_eq_left installed, IpLayerHost.set_now_route_cache_eq, callNow_callNow_eq] at set
  have reached := Library.ok_inj set
  have clock : (callNow now).val ≤ host.now.val := by
    rw [← reached]
    dsimp only
    split_ifs with later
    · exact Nat.le_refl _
    · exact Nat.le_of_not_lt later
  have deadline : callNow now < host.last6_until := by
    rw [← reached]
    dsimp only
    split
    · exact callNow_lt_u64_max now
    · rename_i later; exact lt_of_not_ge later
  have renewed {u : U64}
      (chosen : (if host.routes6_len > 0#usize then do
          let table ← (ipMem R MB).coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6
          routes.earliest_expiry6 table host.routes6_len host.now
        else ok host.last6_until) = ok u) : callNow now < u := by
    split at chosen
    · obtain ⟨_, _, chosen⟩ := Library.bind_ok_inv chosen
      exact earliest_expiry6_gt_of_le clock (callNow_lt_u64_max now) chosen
    · cases Library.ok_inj chosen; exact deadline
  unfold wrap6 at wrapped
  obtain ⟨_, _, wrapped⟩ := Library.bind_ok_inv wrapped
  obtain ⟨_, _, wrapped⟩ := Library.bind_ok_inv wrapped
  obtain ⟨⟨_, _, _, _⟩, cache, wrapped⟩ := Library.bind_ok_inv wrapped
  simp only [uncurry_apply_pair] at wrapped
  obtain ⟨⟨_, _⟩, _, wrapped⟩ := Library.bind_ok_inv wrapped
  cases (Library.ok_pair_inj wrapped).1
  have looked {key : U128 × U128} {found : U128 × U128 × Option U128 × U64}
      (run : (do
        let hop ← Host.next_hop6_v6 (ipMem R MB) host key.1 key.2
        let u ← (if host.routes6_len > 0#usize then do
            let table ← (ipMem R MB).coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6
            routes.earliest_expiry6 table host.routes6_len host.now
          else ok host.last6_until)
        ok (key.1, key.2, hop, u)) = ok found) : callNow now < found.2.2.2 := by
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, chosen, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact renewed chosen
  split at cache
  · exact looked (key := (_, _)) cache
  · split at cache
    · exact looked (key := (_, _)) cache
    · split at cache
      · split at cache
        · exact looked (key := (_, _)) cache
        · cases Library.ok_inj cache; exact deadline
      · cases Library.ok_inj cache; exact deadline

/-- A returned native wrap leaves the host at the call time with a fresh IPv6
route cache over the same routes. -/
theorem ip_wrap_last6Fresh_of_admitted {s next : StackDriven.IpState R MB} {now : U64}
    {rq : IpSend U32 Unit} {out out' : Slice U8}
    (admitted : s.host.now.val ≤ callTime now)
    (ahead : (∀ a b, rq.source = .V6 a → rq.destination ≠ .V6 b) → liveRoutes6 s ≠ [] →
      s.host.last6.2.2 ≠ none → callTime now < s.host.last6_until.val)
    (run : (ipLayer R MB).wrap s now rq out = ok (next, out')) :
    next.host.now.val = callTime now ∧ liveRoutes6 next = liveRoutes6 s ∧
      Last6Fresh (liveRoutes6 next) next := by
  have fields := ip_wrap_fields_preserved run
  have tick : (callNow now).val = callTime now := callNow_val now
  have clock : next.host.now.val = callTime now := by
    rw [fields.now_eq, core.cmp.impls.OrdU64.max_val, tick]
    exact Nat.max_eq_left admitted
  have routes : liveRoutes6 next = liveRoutes6 s := by
    rw [liveRoutes6, liveRoutes6, fields.routes6, fields.routes6_len]
  refine ⟨clock, routes, fun nonempty cached => ?_⟩
  rw [routes] at nonempty
  have count : s.host.routes6_len ≠ 0#usize := fun zero =>
    nonempty (by rw [liveRoutes6, zero]; rfl)
  rw [clock, ← tick]
  by_cases six : ∃ a b, rq.source = .V6 a ∧ rq.destination = .V6 b
  · obtain ⟨a, b, source, destination⟩ := six
    exact wrap6_deadline_after_call count source destination run
  · have fresh : s.host.last6.2.2 = none ∨ callNow now < s.host.last6_until := by
      by_cases empty : s.host.last6.2.2 = none
      · exact .inl empty
      · refine .inr ?_
        change (callNow now).val < s.host.last6_until.val
        rw [tick]
        exact ahead (fun a b source destination => six ⟨a, b, source, destination⟩) nonempty empty
    exact (fields.last6_fresh_at_tick count fresh).resolve_left cached

/-- At a reached poll clock the cache is fresh, and its deadline lies after
the call time of the next wrap. -/
theorem IpLast6FreshAtPollClock.fresh_and_ahead {s : Stack R MB} (cache : IpLast6FreshAtPollClock s) :
    Last6Fresh (liveRoutes6 s.ip) s.ip ∧
      (liveRoutes6 s.ip ≠ [] → s.ip.host.last6.2.2 ≠ none →
        callTime s.last_now < s.ip.host.last6_until.val) := by
  obtain ⟨clock, fresh⟩ := cache
  have after : liveRoutes6 s.ip ≠ [] → s.ip.host.last6.2.2 ≠ none →
      s.ip.host.now.val < s.ip.host.last6_until.val :=
    fun nonempty cached => (fresh nonempty).resolve_left cached
  exact ⟨after, fun nonempty cached => clock (.of_routes6 nonempty) ▸ after nonempty cached⟩

/-- The returned clock and cache are the ones a following send starts from. -/
theorem ipLast6FreshAtPollClock_of_returned {s : Stack R MB}
    (clock : s.ip.host.now.val = callTime s.last_now) (fresh : Last6Fresh (liveRoutes6 s.ip) s.ip) :
    IpLast6FreshAtPollClock s :=
  ⟨fun _ => clock, fun nonempty => or_iff_not_imp_left.mpr (fresh nonempty)⟩

#print axioms ip_wrap_last6Fresh_of_admitted
#print axioms IpLast6FreshAtPollClock.fresh_and_ahead
#print axioms ipLast6FreshAtPollClock_of_returned

end StackGlue.Poll
