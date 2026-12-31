import LinkLayer.Top.NeighbourRecordBounds
import StackProofs.Top.Accept.HopCooled
import StackProofs.Top.Accept.LookupUnasked6

/-! # IPv6 restrictions on requesting a neighbour end before the clock ceiling -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerForm LinkLayerState LinkLayerTop StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat}
  {state : p.State} {m : PublicModel p} {g : Program} {r : Records}

private theorem record_bounds (stood : Stood o s n state m g r) (ethernet : s.medium = .Ethernet) :
    LinkNow s r fun q => (∀ a, q.state.nd.cache a = none) ∨
      NeighbourRecordBounds q.state facade.MAX_INSTANT_MS.val := by
  have reached := stood.with_.reached
  have medium : m.base.medium = .Ethernet := stood.with_.holds.medium.symm.trans ethernet
  obtain ⟨clock, early, stage, _⟩ := reached.arp_stage medium
  have bounded : clock.val ≤ facade.MAX_INSTANT_MS.val := early.trans reached.lower.maxTime
  rw [m.base.linkClock_stage, medium] at stage
  apply reached.linkNow stood.with_.holds stood.starts stood.with_.records
    (P := fun q => (∀ a, q.nd.cache a = none) ∨ NeighbourRecordBounds q facade.MAX_INSTANT_MS.val)
    (timeless := fun _ _ => Or.imp id (fun h => ⟨h.retrans, h.since, h.sent, h.listed⟩))
  by_cases ipv6 : 1280 ≤ m.base.mtu.val
  · rw [configuredLinkStage_ethernet ipv6] at stage
    obtain ⟨cs, runs, facts⟩ := stage.1.neighbour_record_bounds
    exact ⟨cs, runs, .inr ⟨facts.retrans, fun a e cached => (facts.since a e cached).trans bounded,
      fun a t sent => (facts.sent a t sent).trans bounded, facts.listed⟩⟩
  · rw [configuredLinkStage_disabledV6 ipv6] at stage
    obtain ⟨cs, runs, empty⟩ := stage.1.no_neighbour_entries
    exact ⟨cs, runs, .inl empty⟩

/-- The record of a reached stack has no IPv6 restriction on asking at the
last finite native wake time. -/
theorem no_request_yet6_at_ceiling (stood : Stood o s n state m g r)
    {hop : List UInt8} (six : hop.length = 16) :
    ¬ NoRequestYet s r (U64.max - 1) hop := by
  intro waited
  have places := stood.with_.sizes.neighbour6
  obtain ⟨ethernet, q, runs, cause⟩ := waited.resolve_left (fun ⟨four, _⟩ => by omega)
  obtain ⟨q', runs', bounds⟩ := record_bounds stood ethernet
  have agree := link_once stood runs runs'
  have caches a : q.state.nd.cache a = q'.state.nd.cache a :=
    congrFun agree.cache_eq a
  rcases bounds with empty | bounds
  · have none_ : ∀ a, q.state.nd.cache a = none := fun a => (caches a).trans (empty a)
    rcases cause with ⟨_, _, _, _, others, _, most, kept⟩ | ⟨a, _, ⟨e, cached, _⟩, _⟩
    · obtain ⟨b, member⟩ := List.exists_mem_of_length_pos (by omega : 0 < others.length)
      obtain ⟨e, cached, _⟩ := kept b member
      simp [none_ b] at cached
    · simp [none_ a] at cached
  have max64 : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  have max32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  have expired {t : Nat} (time : t ≤ facade.MAX_INSTANT_MS.val) :
      ¬ U64.max - 1 < t + q.state.nd.vars.retransTimer := by
    have retrans := bounds.retrans
    rw [← agree.retransTimer_eq, max32] at retrans
    rw [max_instant_ms_val] at time
    rw [max64]
    omega
  have since_expired {a e} (cached : q.state.nd.cache a = some e) :
      ¬ U64.max - 1 < q.state.nd.since a + q.state.nd.vars.retransTimer := by
    apply expired
    rw [agree.since_eq]
    exact bounds.since a e ((caches a).symm.trans cached)
  have forgot {hop : List UInt8} :
      ¬ Forgot6 q.state.nd (U64.max - 1) hop := by
    rintro ⟨a, _, ⟨e, cached, _⟩, _, recent, _⟩
    exact since_expired cached recent
  obtain ⟨a, _, _, _, others, nodup, most, kept⟩ := cause.resolve_right forgot
  have listed : ∀ b ∈ others, (q'.state.nd.routers b).isSome = true := by
    intro b member
    rw [← agree.routers_eq]
    obtain ⟨e, cached, router | ⟨_, _, recent, _⟩ | ⟨_, ⟨until_, failed, live⟩, _⟩⟩ := kept b member
    · exact router
    · rcases recent with ⟨_, since⟩ | ⟨t, last, recent⟩ | forgotten
      · exact (since_expired cached since).elim
      · have mem : t ∈ q'.state.nd.nsTimes b := by
          rw [← agree.nsTimes_eq]
          exact List.mem_of_getLast? (show (q.state.nd.nsTimes b).getLast? = some t from last)
        exact (expired (bounds.sent b t mem) recent).elim
      · exact (forgot forgotten).elim
    · have capped := cooldown6_bounded runs stood.with_.made.refused failed
      rw [max64] at live
      omega
  have count := bounds.listed others nodup listed
  omega

#print axioms no_request_yet6_at_ceiling

end StackAccept
