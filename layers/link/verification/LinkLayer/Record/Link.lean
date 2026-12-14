import FictionetLayerLink

/-! # Parts of the translated link record

`Part` names each field of `fictionet_layer_link.Link`, splitting its `nd`
record (`fictionet_layer_link.nd.Nd`) into its fields. `Part.Same p s s'`
says `s'` keeps part `p` of `s`.

Effect lemmas and invariant frames name only the `Part`s a step changes;
every untouched part is carried automatically. -/

open Aeneas Aeneas.Std
open fictionet_layer_link

set_option autoImplicit false

namespace LinkRecord

/-- One field of `fictionet_layer_link.Link` (with `nd` split into its
fields). -/
inductive Part where
  | medium | receiveLimit | deviceMtu | address | addresses | addressesLen | ipv4Broadcasts
  | broadcastsCapacity | broadcastsLen | neighbours | neighboursUsed | neighbourHint
  | keepMs | unreachableMs | resolutionSerial | owed | owedStart | owedLen | owedUp | owedUpStart | owedUpLen | upwardNotices
  | now | due | arpDue | deferred | lastDeferral | priorDeferral
  | ndOwn | ndOwnLen | ndCache | ndRouters | ndBaseReachableMs | ndReachableMs
  | ndRetransMs | ndCurHopLimit | ndLinkMtu | ndDadTransmits
  | ndSolicitations | ndSolicitAt | ndRandom | ndNonces | ndGeneration | ndRouterTold | ndRouterNext | ndDests | ndEnabled
  | ndEnabledAt | ndRsDelay | ndLastRs | ndNsUnheld | ndDestNext
  deriving DecidableEq, Repr

section Same

variable {M A N O N6 R6 D6 W OU : Type}

/-- `s'` keeps part `p` of `s`. -/
def Part.Same : Part → Link M A N O N6 R6 D6 W OU → Link M A N O N6 R6 D6 W OU → Prop
  | .medium, s, s' => s'.medium = s.medium
  | .receiveLimit, s, s' => s'.receive_limit = s.receive_limit
  | .deviceMtu, s, s' => s'.device_mtu = s.device_mtu
  | .address, s, s' => s'.address = s.address
  | .addresses, s, s' => s'.addresses = s.addresses
  | .addressesLen, s, s' => s'.addresses_len = s.addresses_len
  | .ipv4Broadcasts, s, s' => s'.ipv4_broadcasts = s.ipv4_broadcasts
  | .broadcastsCapacity, s, s' => s'.broadcasts_capacity = s.broadcasts_capacity
  | .broadcastsLen, s, s' => s'.broadcasts_len = s.broadcasts_len
  | .neighbours, s, s' => s'.neighbours = s.neighbours
  | .neighboursUsed, s, s' => s'.neighbours_used = s.neighbours_used
  | .neighbourHint, s, s' => s'.neighbour_hint = s.neighbour_hint
  | .keepMs, s, s' => s'.keep_ms = s.keep_ms
  | .unreachableMs, s, s' => s'.unreachable_ms = s.unreachable_ms
  | .resolutionSerial, s, s' => s'.resolution_serial = s.resolution_serial
  | .owed, s, s' => s'.owed = s.owed
  | .owedStart, s, s' => s'.owed_start = s.owed_start
  | .owedLen, s, s' => s'.owed_len = s.owed_len
  | .owedUp, s, s' => s'.owed_up = s.owed_up
  | .owedUpStart, s, s' => s'.owed_up_start = s.owed_up_start
  | .owedUpLen, s, s' => s'.owed_up_len = s.owed_up_len
  | .upwardNotices, s, s' => s'.upward_notices = s.upward_notices
  | .now, s, s' => s'.now = s.now
  | .due, s, s' => s'.due = s.due
  | .arpDue, s, s' => s'.arp_due = s.arp_due
  | .deferred, s, s' => s'.deferred = s.deferred
  | .lastDeferral, s, s' => s'.last_deferral = s.last_deferral
  | .priorDeferral, s, s' => s'.prior_deferral = s.prior_deferral
  | .ndOwn, s, s' => s'.nd.own = s.nd.own
  | .ndOwnLen, s, s' => s'.nd.own_len = s.nd.own_len
  | .ndCache, s, s' => s'.nd.cache = s.nd.cache
  | .ndRouters, s, s' => s'.nd.routers = s.nd.routers
  | .ndBaseReachableMs, s, s' => s'.nd.base_reachable_ms = s.nd.base_reachable_ms
  | .ndReachableMs, s, s' => s'.nd.reachable_ms = s.nd.reachable_ms
  | .ndRetransMs, s, s' => s'.nd.retrans_ms = s.nd.retrans_ms
  | .ndCurHopLimit, s, s' => s'.nd.cur_hop_limit = s.nd.cur_hop_limit
  | .ndLinkMtu, s, s' => s'.nd.link_mtu = s.nd.link_mtu
  | .ndDadTransmits, s, s' => s'.nd.dad_transmits = s.nd.dad_transmits
  | .ndSolicitations, s, s' => s'.nd.solicitations = s.nd.solicitations
  | .ndSolicitAt, s, s' => s'.nd.solicit_at = s.nd.solicit_at
  | .ndRandom, s, s' => s'.nd.random = s.nd.random
  | .ndNonces, s, s' => s'.nd.nonces = s.nd.nonces
  | .ndGeneration, s, s' => s'.nd.generation = s.nd.generation
  | .ndRouterTold, s, s' => s'.nd.router_told = s.nd.router_told
  | .ndRouterNext, s, s' => s'.nd.router_next = s.nd.router_next
  | .ndDests, s, s' => s'.nd.dests = s.nd.dests
  | .ndEnabled, s, s' => s'.nd.enabled = s.nd.enabled
  | .ndEnabledAt, s, s' => s'.nd.enabled_at = s.nd.enabled_at
  | .ndRsDelay, s, s' => s'.nd.rs_delay = s.nd.rs_delay
  | .ndLastRs, s, s' => s'.nd.last_rs = s.nd.last_rs
  | .ndNsUnheld, s, s' => s'.nd.ns_unheld = s.nd.ns_unheld
  | .ndDestNext, s, s' => s'.nd.dest_next = s.nd.dest_next

/-- Every part in `ps` is kept from `s` to `s'`. -/
def LinkAgree (ps : List Part) (s s' : Link M A N O N6 R6 D6 W OU) : Prop :=
  ∀ p ∈ ps, p.Same s s'

theorem Part.Same.refl (p : Part) (s : Link M A N O N6 R6 D6 W OU) : p.Same s s := by
  cases p <;> rfl

theorem Part.Same.symm {p : Part} {s s' : Link M A N O N6 R6 D6 W OU}
    (h : p.Same s s') : p.Same s' s := by
  cases p <;> exact Eq.symm h

theorem Part.Same.trans {p : Part} {s s₁ s₂ : Link M A N O N6 R6 D6 W OU}
    (h1 : p.Same s s₁) (h2 : p.Same s₁ s₂) : p.Same s s₂ := by
  cases p <;> exact Eq.trans h2 h1

theorem same_of_eq {s s' : Link M A N O N6 R6 D6 W OU} (h : s' = s) (p : Part) :
    p.Same s s' := by
  subst h; exact Part.Same.refl p _

theorem same_mono {cs₁ cs₂ : List Part} {s s' : Link M A N O N6 R6 D6 W OU}
    (hsub : ∀ p ∈ cs₁, p ∈ cs₂) (h : ∀ p, p ∉ cs₁ → p.Same s s') :
    ∀ p, p ∉ cs₂ → p.Same s s' :=
  fun p hp => h p (fun h1 => hp (hsub p h1))

theorem same_trans {cs₁ cs₂ : List Part} {s s₁ s₂ : Link M A N O N6 R6 D6 W OU}
    (h1 : ∀ p, p ∉ cs₁ → p.Same s s₁) (h2 : ∀ p, p ∉ cs₂ → p.Same s₁ s₂) :
    ∀ p, p ∉ cs₁ ++ cs₂ → p.Same s s₂ := by
  intro p hp
  rw [List.mem_append, not_or] at hp
  exact (h1 p hp.1).trans (h2 p hp.2)

end Same

end LinkRecord
