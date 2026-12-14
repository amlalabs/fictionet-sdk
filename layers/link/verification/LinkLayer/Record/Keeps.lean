import LinkLayer.Record.Link

/-! # `Keeps`: every part a step does not change

`Keeps changed s s'` says `s'` keeps every native `Part` of `s` outside
`changed`: the step states the parts it changes and nothing else. It is the
`same` premise of the invariant frames. A step builds it from its own update
with `frame_same [e]`, steps compose with `Keeps.trans`, and a reader takes one
kept field by its Rust name (`h.now : s'.now = s.now`, `h.nd_cache`), with the
part's absence from `changed` checked by `decide`. -/

open Aeneas Aeneas.Std
open fictionet_layer_link

set_option autoImplicit false

namespace LinkRecord

variable {M A N O N6 R6 D6 W OU : Type}

/-- `s'` keeps every part of `s` outside `changed`. -/
def Keeps (changed : List Part) (s s' : Link M A N O N6 R6 D6 W OU) : Prop :=
  ∀ p, p ∉ changed → p.Same s s'

variable {cs cs₁ cs₂ : List Part} {s s₁ s' : Link M A N O N6 R6 D6 W OU}

theorem Keeps.refl (cs : List Part) (s : Link M A N O N6 R6 D6 W OU) : Keeps cs s s :=
  fun p _ => Part.Same.refl p s

theorem Keeps.of_eq (h : s' = s) : Keeps cs s s' :=
  fun p _ => same_of_eq h p

theorem Keeps.trans (h1 : Keeps cs₁ s s₁) (h2 : Keeps cs₂ s₁ s') : Keeps (cs₁ ++ cs₂) s s' :=
  same_trans h1 h2

theorem Keeps.mono (h : Keeps cs₁ s s') (hsub : ∀ p ∈ cs₁, p ∈ cs₂ := by decide) : Keeps cs₂ s s' :=
  same_mono hsub h

theorem Keeps.symm (h : Keeps cs s s') : Keeps cs s' s :=
  fun p hp => (h p hp).symm

theorem Keeps.medium (h : Keeps cs s s') (hp : Part.medium ∉ cs := by decide) :
    s'.medium = s.medium := h _ hp

theorem Keeps.receive_limit (h : Keeps cs s s') (hp : Part.receiveLimit ∉ cs := by decide) :
    s'.receive_limit = s.receive_limit := h _ hp

theorem Keeps.device_mtu (h : Keeps cs s s') (hp : Part.deviceMtu ∉ cs := by decide) :
    s'.device_mtu = s.device_mtu := h _ hp

theorem Keeps.address (h : Keeps cs s s') (hp : Part.address ∉ cs := by decide) :
    s'.address = s.address := h _ hp

theorem Keeps.addresses (h : Keeps cs s s') (hp : Part.addresses ∉ cs := by decide) :
    s'.addresses = s.addresses := h _ hp

theorem Keeps.addresses_len (h : Keeps cs s s') (hp : Part.addressesLen ∉ cs := by decide) :
    s'.addresses_len = s.addresses_len := h _ hp

theorem Keeps.ipv4_broadcasts (h : Keeps cs s s') (hp : Part.ipv4Broadcasts ∉ cs := by decide) :
    s'.ipv4_broadcasts = s.ipv4_broadcasts := h _ hp

theorem Keeps.broadcasts_capacity (h : Keeps cs s s') (hp : Part.broadcastsCapacity ∉ cs := by decide) :
    s'.broadcasts_capacity = s.broadcasts_capacity := h _ hp

theorem Keeps.broadcasts_len (h : Keeps cs s s') (hp : Part.broadcastsLen ∉ cs := by decide) :
    s'.broadcasts_len = s.broadcasts_len := h _ hp

theorem Keeps.neighbours (h : Keeps cs s s') (hp : Part.neighbours ∉ cs := by decide) :
    s'.neighbours = s.neighbours := h _ hp

theorem Keeps.neighbours_used (h : Keeps cs s s') (hp : Part.neighboursUsed ∉ cs := by decide) :
    s'.neighbours_used = s.neighbours_used := h _ hp

theorem Keeps.neighbour_hint (h : Keeps cs s s') (hp : Part.neighbourHint ∉ cs := by decide) :
    s'.neighbour_hint = s.neighbour_hint := h _ hp

theorem Keeps.keep_ms (h : Keeps cs s s') (hp : Part.keepMs ∉ cs := by decide) :
    s'.keep_ms = s.keep_ms := h _ hp

theorem Keeps.unreachable_ms (h : Keeps cs s s') (hp : Part.unreachableMs ∉ cs := by decide) :
    s'.unreachable_ms = s.unreachable_ms := h _ hp

theorem Keeps.owed (h : Keeps cs s s') (hp : Part.owed ∉ cs := by decide) :
    s'.owed = s.owed := h _ hp

theorem Keeps.owed_start (h : Keeps cs s s') (hp : Part.owedStart ∉ cs := by decide) :
    s'.owed_start = s.owed_start := h _ hp

theorem Keeps.owed_len (h : Keeps cs s s') (hp : Part.owedLen ∉ cs := by decide) :
    s'.owed_len = s.owed_len := h _ hp

theorem Keeps.owed_up (h : Keeps cs s s') (hp : Part.owedUp ∉ cs := by decide) :
    s'.owed_up = s.owed_up := h _ hp

theorem Keeps.owed_up_start (h : Keeps cs s s') (hp : Part.owedUpStart ∉ cs := by decide) :
    s'.owed_up_start = s.owed_up_start := h _ hp

theorem Keeps.owed_up_len (h : Keeps cs s s') (hp : Part.owedUpLen ∉ cs := by decide) :
    s'.owed_up_len = s.owed_up_len := h _ hp

theorem Keeps.upward_notices (h : Keeps cs s s') (hp : Part.upwardNotices ∉ cs := by decide) :
    s'.upward_notices = s.upward_notices := h _ hp

theorem Keeps.now (h : Keeps cs s s') (hp : Part.now ∉ cs := by decide) :
    s'.now = s.now := h _ hp

theorem Keeps.due (h : Keeps cs s s') (hp : Part.due ∉ cs := by decide) :
    s'.due = s.due := h _ hp

theorem Keeps.arp_due (h : Keeps cs s s') (hp : Part.arpDue ∉ cs := by decide) :
    s'.arp_due = s.arp_due := h _ hp

theorem Keeps.deferred (h : Keeps cs s s') (hp : Part.deferred ∉ cs := by decide) :
    s'.deferred = s.deferred := h _ hp

theorem Keeps.last_deferral (h : Keeps cs s s') (hp : Part.lastDeferral ∉ cs := by decide) :
    s'.last_deferral = s.last_deferral := h _ hp

theorem Keeps.prior_deferral (h : Keeps cs s s') (hp : Part.priorDeferral ∉ cs := by decide) :
    s'.prior_deferral = s.prior_deferral := h _ hp

theorem Keeps.nd_own (h : Keeps cs s s') (hp : Part.ndOwn ∉ cs := by decide) :
    s'.nd.own = s.nd.own := h _ hp

theorem Keeps.nd_own_len (h : Keeps cs s s') (hp : Part.ndOwnLen ∉ cs := by decide) :
    s'.nd.own_len = s.nd.own_len := h _ hp

theorem Keeps.nd_cache (h : Keeps cs s s') (hp : Part.ndCache ∉ cs := by decide) :
    s'.nd.cache = s.nd.cache := h _ hp

theorem Keeps.nd_routers (h : Keeps cs s s') (hp : Part.ndRouters ∉ cs := by decide) :
    s'.nd.routers = s.nd.routers := h _ hp

theorem Keeps.nd_base_reachable_ms (h : Keeps cs s s') (hp : Part.ndBaseReachableMs ∉ cs := by decide) :
    s'.nd.base_reachable_ms = s.nd.base_reachable_ms := h _ hp

theorem Keeps.nd_reachable_ms (h : Keeps cs s s') (hp : Part.ndReachableMs ∉ cs := by decide) :
    s'.nd.reachable_ms = s.nd.reachable_ms := h _ hp

theorem Keeps.nd_retrans_ms (h : Keeps cs s s') (hp : Part.ndRetransMs ∉ cs := by decide) :
    s'.nd.retrans_ms = s.nd.retrans_ms := h _ hp

theorem Keeps.nd_cur_hop_limit (h : Keeps cs s s') (hp : Part.ndCurHopLimit ∉ cs := by decide) :
    s'.nd.cur_hop_limit = s.nd.cur_hop_limit := h _ hp

theorem Keeps.nd_link_mtu (h : Keeps cs s s') (hp : Part.ndLinkMtu ∉ cs := by decide) :
    s'.nd.link_mtu = s.nd.link_mtu := h _ hp

theorem Keeps.nd_dad_transmits (h : Keeps cs s s') (hp : Part.ndDadTransmits ∉ cs := by decide) :
    s'.nd.dad_transmits = s.nd.dad_transmits := h _ hp

theorem Keeps.nd_solicitations (h : Keeps cs s s') (hp : Part.ndSolicitations ∉ cs := by decide) :
    s'.nd.solicitations = s.nd.solicitations := h _ hp

theorem Keeps.nd_solicit_at (h : Keeps cs s s') (hp : Part.ndSolicitAt ∉ cs := by decide) :
    s'.nd.solicit_at = s.nd.solicit_at := h _ hp

theorem Keeps.nd_random (h : Keeps cs s s') (hp : Part.ndRandom ∉ cs := by decide) :
    s'.nd.random = s.nd.random := h _ hp

theorem Keeps.nd_nonces (h : Keeps cs s s') (hp : Part.ndNonces ∉ cs := by decide) :
    s'.nd.nonces = s.nd.nonces := h _ hp

theorem Keeps.nd_generation (h : Keeps cs s s') (hp : Part.ndGeneration ∉ cs := by decide) :
    s'.nd.generation = s.nd.generation := h _ hp

theorem Keeps.nd_router_told (h : Keeps cs s s') (hp : Part.ndRouterTold ∉ cs := by decide) :
    s'.nd.router_told = s.nd.router_told := h _ hp

theorem Keeps.nd_router_next (h : Keeps cs s s') (hp : Part.ndRouterNext ∉ cs := by decide) :
    s'.nd.router_next = s.nd.router_next := h _ hp

theorem Keeps.nd_dests (h : Keeps cs s s') (hp : Part.ndDests ∉ cs := by decide) :
    s'.nd.dests = s.nd.dests := h _ hp

theorem Keeps.nd_enabled (h : Keeps cs s s') (hp : Part.ndEnabled ∉ cs := by decide) :
    s'.nd.enabled = s.nd.enabled := h _ hp

theorem Keeps.nd_enabled_at (h : Keeps cs s s') (hp : Part.ndEnabledAt ∉ cs := by decide) :
    s'.nd.enabled_at = s.nd.enabled_at := h _ hp

theorem Keeps.nd_rs_delay (h : Keeps cs s s') (hp : Part.ndRsDelay ∉ cs := by decide) :
    s'.nd.rs_delay = s.nd.rs_delay := h _ hp

theorem Keeps.nd_last_rs (h : Keeps cs s s') (hp : Part.ndLastRs ∉ cs := by decide) :
    s'.nd.last_rs = s.nd.last_rs := h _ hp

theorem Keeps.nd_ns_unheld (h : Keeps cs s s') (hp : Part.ndNsUnheld ∉ cs := by decide) :
    s'.nd.ns_unheld = s.nd.ns_unheld := h _ hp

theorem Keeps.nd_dest_next (h : Keeps cs s s') (hp : Part.ndDestNext ∉ cs := by decide) :
    s'.nd.dest_next = s.nd.dest_next := h _ hp

/-- The parts of the `nd` record. -/
def ndParts : List Part :=
  [.ndOwn, .ndOwnLen, .ndCache, .ndRouters, .ndBaseReachableMs, .ndReachableMs, .ndRetransMs, .ndCurHopLimit, .ndLinkMtu,
    .ndDadTransmits, .ndSolicitations, .ndSolicitAt, .ndRandom, .ndNonces, .ndGeneration, .ndRouterTold, .ndRouterNext, .ndDests,
    .ndEnabled, .ndEnabledAt, .ndRsDelay, .ndLastRs, .ndNsUnheld, .ndDestNext]

/-- A step that keeps every `nd` part keeps `nd` whole. -/
theorem Keeps.nd (h : Keeps cs s s') (hp : ∀ p ∈ ndParts, p ∉ cs := by decide) : s'.nd = s.nd := by
  have own := h.nd_own (hp _ (by decide))
  have own_len := h.nd_own_len (hp _ (by decide))
  have cache := h.nd_cache (hp _ (by decide))
  have routers := h.nd_routers (hp _ (by decide))
  have base_reachable_ms := h.nd_base_reachable_ms (hp _ (by decide))
  have reachable_ms := h.nd_reachable_ms (hp _ (by decide))
  have retrans_ms := h.nd_retrans_ms (hp _ (by decide))
  have cur_hop_limit := h.nd_cur_hop_limit (hp _ (by decide))
  have link_mtu := h.nd_link_mtu (hp _ (by decide))
  have dad_transmits := h.nd_dad_transmits (hp _ (by decide))
  have solicitations := h.nd_solicitations (hp _ (by decide))
  have solicit_at := h.nd_solicit_at (hp _ (by decide))
  have random := h.nd_random (hp _ (by decide))
  have nonces := h.nd_nonces (hp _ (by decide))
  have generation := h.nd_generation (hp _ (by decide))
  have router_told := h.nd_router_told (hp _ (by decide))
  have router_next := h.nd_router_next (hp _ (by decide))
  have dests := h.nd_dests (hp _ (by decide))
  have enabled := h.nd_enabled (hp _ (by decide))
  have enabled_at := h.nd_enabled_at (hp _ (by decide))
  have rs_delay := h.nd_rs_delay (hp _ (by decide))
  have last_rs := h.nd_last_rs (hp _ (by decide))
  have ns_unheld := h.nd_ns_unheld (hp _ (by decide))
  have dest_next := h.nd_dest_next (hp _ (by decide))
  generalize s'.nd = a at *
  generalize s.nd = b at *
  cases a; cases b
  simp only at *
  subst_vars
  rfl

end LinkRecord
