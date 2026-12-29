import LinkLayer.Inv.State.Invariant
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.PassRouter

/-! # `CachePure`: what every step of `timers_loop1` keeps, needing no RFC state

`cachePure_of_stateInv` reads it off the state relation; `CachePure.pass_router`
keeps it across `pass_router`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore

set_option autoImplicit false

namespace LinkLayerNdBridge

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Pure invariant preserved by every step of `timers_loop1`, needing no `q : State`. -/
structure CachePure (s : lm.State) : Prop where
  retrans_pos : 0 < s.nd.retrans_ms.val
  reachable_pos : 0 < s.nd.reachable_ms.val
  own_len_le : s.nd.own_len.val ≤ 4
  owed_start_lt : s.owed_start.val < 8
  owed_len_le : s.owed_len.val ≤ 8
  owed_up_start_lt : s.owed_up_start.val < s.owed_up.val.length
  owed_up_len_le : s.owed_up_len.val ≤ s.owed_up.val.length
  cache_nodup : ∀ i j, i < s.nd.cache.val.length → j < s.nd.cache.val.length → i ≠ j → ∀ n1 n2,
    s.nd.cache.val[i]? = some n1 → s.nd.cache.val[j]? = some n2 →
    n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → n1.address ≠ n2.address
  cache_deadline_eq : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.failed = false →
    n.want_ns = .Nothing → n.deadline.val = cacheDeadline s.nd n
  want_ns_live : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
    n.failed = false ∧ (n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe)
  upward_notices_le : s.upward_notices.val ≤ s.owed_up.val.length
  router_next_lt : s.nd.router_next.val < 2

/-- An emptied place keeps `CachePure`. -/
theorem CachePure.empty {s s' : lm.State} (pure : CachePure s) {place : Nat}
    (kept : LinkRecord.Keeps [.ndCache, .ndNsUnheld, .owedUp, .owedUpLen] s s')
    (cache : s'.nd.cache.val = s.nd.cache.val.set place nd.NO_NEIGHBOUR6)
    (ups : s'.owed_up.val.length = s.owed_up.val.length) (len : s'.owed_up_len.val ≤ s'.owed_up.val.length) :
    CachePure s' := by
  have stays {n : nd.Neighbour6} (member : n ∈ s'.nd.cache.val) (held : n.address ≠ 0#u128) : n ∈ s.nd.cache.val := by
    rw [cache] at member
    exact (List.mem_or_eq_of_mem_set member).resolve_right fun same => held (by simp [same, LinkEffect.no_neighbour6_eq])
  have there {i : Nat} {n : nd.Neighbour6} (read : s'.nd.cache.val[i]? = some n) (held : n.address ≠ 0#u128) :
      s.nd.cache.val[i]? = some n := by
    rw [cache, List.getElem?_set] at read
    split at read
    · split at read
      · obtain rfl := Option.some.inj read
        simp [LinkEffect.no_neighbour6_eq] at held
      · cases read
    · exact read
  have deadline (n : nd.Neighbour6) : cacheDeadline s'.nd n = cacheDeadline s.nd n := by
    unfold cacheDeadline; rw [kept.nd_reachable_ms, kept.nd_retrans_ms]
  exact {
    retrans_pos := by rw [kept.nd_retrans_ms]; exact pure.retrans_pos
    reachable_pos := by rw [kept.nd_reachable_ms]; exact pure.reachable_pos
    own_len_le := by rw [kept.nd_own_len]; exact pure.own_len_le
    owed_start_lt := by rw [kept.owed_start]; exact pure.owed_start_lt
    owed_len_le := by rw [kept.owed_len]; exact pure.owed_len_le
    owed_up_start_lt := by rw [kept.owed_up_start, ups]; exact pure.owed_up_start_lt
    owed_up_len_le := len
    cache_nodup := fun i j hi hj other a b readA readB heldA heldB =>
      pure.cache_nodup i j (by simpa [cache] using hi) (by simpa [cache] using hj) other a b (there readA heldA) (there readB heldB) heldA heldB
    cache_deadline_eq := fun n member held live waits =>
      (pure.cache_deadline_eq n (stays member held) held live waits).trans (deadline n).symm
    want_ns_live := fun n member held => pure.want_ns_live n (stays member held) held
    upward_notices_le := by rw [kept.upward_notices, ups]; exact pure.upward_notices_le
    router_next_lt := by rw [kept.nd_router_next]; exact pure.router_next_lt }

theorem cachePure_of_stateInv {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) : CachePure s :=
  ⟨by have := inv.retrans_bounds.1; omega,
   by have := inv.reachable_bounds.1; omega,
   inv.own_len_le,
   inv.owed_start_lt, inv.owed_len_le,
   inv.owed_up_start_lt, inv.owed_up_len_le,
   inv.cache_nodup,
   fun n hn hnz hlive _ => (inv.cache_fields n hn hnz).deadline_eq hlive,
   fun n hn hnz hwn =>
     ⟨LinkLayerNdCore.live_of_want inv hn hnz hwn, ((inv.cache_fields n hn hnz).want_ns_sent hwn).2⟩,
   inv.notice_places.room.notices, inv.router_next.2⟩

/-- `pass_router` keeps `CachePure`: it changes no neighbour row, only the
router generation, where selection in turn starts, the router told of and
the notices up, within their places. -/
theorem CachePure.pass_router {s s' : lm.State} {router : U128} (h : CachePure s)
    (post : LinkLayerNdCore.PassRouterPost s router s') : CachePure s' := by
  have len := post.len_le h.owed_up_len_le
  have next := post.next_lt h.router_next_lt
  have ups := (tablePlaces_eq.mp post.places).2.2
  rw [post.frame] at ups ⊢
  exact ⟨h.retrans_pos, h.reachable_pos, h.own_len_le, h.owed_start_lt,
    h.owed_len_le, h.owed_up_start_lt.trans_eq ups.symm, len, h.cache_nodup, h.cache_deadline_eq, h.want_ns_live,
    h.upward_notices_le.trans_eq ups.symm, next⟩

end LinkLayerNdBridge
