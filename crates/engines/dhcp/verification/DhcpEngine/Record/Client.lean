import FictionetEngineDhcp

/-! # Parts of the translated DHCP client record

`Part` names each field of `fictionet_engine_dhcp.Client`, splitting its
`arenas` record into its four arenas (`values`, `defaults`, `vendors`,
`scratch`). `Part.Same p c c'` says `c'` keeps part `p` of `c`.

Effect lemmas and invariant frames name only the `Part`s a step changes;
every untouched part is carried automatically. -/

open Aeneas Aeneas.Std
open fictionet_engine_dhcp

namespace DhcpClientRecord

/-- One field of `fictionet_engine_dhcp.Client` (with `arenas` split into its
four fields). -/
inductive Part where
  | now | nextAt | chooseAt | phase | xid | lastXid | entropyIndex | tries
  | startedAt | requestAt | discoverSecs | discoverDestination | knownTried
  | discoverSent | rebootRejected | nakBackoffMs | informAddress | previousAddress
  | offerCount | lease | candidate | chosen | remembered | releasing
  | releaseAhead | offers | outputs | config | hostRows | fallbackBroadcast
  | fallbackMask | index
  | arenasValues | arenasDefaults | arenasVendors | arenasScratch
  deriving DecidableEq, Repr

section Same

variable {B M V D W S : Type} {OFFERS OUT : Usize}

/-- `c'` keeps part `p` of `c`. -/
def Part.Same : Part → Client B M V D W S OFFERS OUT →
    Client B M V D W S OFFERS OUT → Prop
  | .now, c, c' => c'.now = c.now
  | .nextAt, c, c' => c'.next_at = c.next_at
  | .chooseAt, c, c' => c'.choose_at = c.choose_at
  | .phase, c, c' => c'.phase = c.phase
  | .xid, c, c' => c'.xid = c.xid
  | .lastXid, c, c' => c'.last_xid = c.last_xid
  | .entropyIndex, c, c' => c'.entropy_index = c.entropy_index
  | .tries, c, c' => c'.tries = c.tries
  | .startedAt, c, c' => c'.started_at = c.started_at
  | .requestAt, c, c' => c'.request_at = c.request_at
  | .discoverSecs, c, c' => c'.discover_secs = c.discover_secs
  | .discoverDestination, c, c' => c'.discover_destination = c.discover_destination
  | .knownTried, c, c' => c'.known_tried = c.known_tried
  | .discoverSent, c, c' => c'.discover_sent = c.discover_sent
  | .rebootRejected, c, c' => c'.reboot_rejected = c.reboot_rejected
  | .nakBackoffMs, c, c' => c'.nak_backoff_ms = c.nak_backoff_ms
  | .informAddress, c, c' => c'.inform_address = c.inform_address
  | .previousAddress, c, c' => c'.previous_address = c.previous_address
  | .offerCount, c, c' => c'.offer_count = c.offer_count
  | .lease, c, c' => c'.lease = c.lease
  | .candidate, c, c' => c'.candidate = c.candidate
  | .chosen, c, c' => c'.chosen = c.chosen
  | .remembered, c, c' => c'.remembered = c.remembered
  | .releasing, c, c' => c'.releasing = c.releasing
  | .releaseAhead, c, c' => c'.release_ahead = c.release_ahead
  | .offers, c, c' => c'.offers = c.offers
  | .outputs, c, c' => c'.outputs = c.outputs
  | .config, c, c' => c'.config = c.config
  | .hostRows, c, c' => c'.host_rows = c.host_rows
  | .fallbackBroadcast, c, c' => c'.fallback_broadcast = c.fallback_broadcast
  | .fallbackMask, c, c' => c'.fallback_mask = c.fallback_mask
  | .index, c, c' => c'.index = c.index
  | .arenasValues, c, c' => c'.arenas.values = c.arenas.values
  | .arenasDefaults, c, c' => c'.arenas.defaults = c.arenas.defaults
  | .arenasVendors, c, c' => c'.arenas.vendors = c.arenas.vendors
  | .arenasScratch, c, c' => c'.arenas.scratch = c.arenas.scratch

/-- Every part in `ps` is kept from `c` to `c'`. -/
def ClientAgree (ps : List Part) (c c' : Client B M V D W S OFFERS OUT) : Prop :=
  ∀ p ∈ ps, p.Same c c'

theorem Part.Same.refl (p : Part) (c : Client B M V D W S OFFERS OUT) : p.Same c c := by
  cases p <;> rfl

theorem Part.Same.symm {p : Part} {c c' : Client B M V D W S OFFERS OUT}
    (h : p.Same c c') : p.Same c' c := by
  cases p <;> exact Eq.symm h

theorem Part.Same.trans {p : Part} {c c₁ c₂ : Client B M V D W S OFFERS OUT}
    (h1 : p.Same c c₁) (h2 : p.Same c₁ c₂) : p.Same c c₂ := by
  cases p <;> exact Eq.trans h2 h1

theorem same_of_eq {c c' : Client B M V D W S OFFERS OUT} (h : c' = c) (p : Part) :
    p.Same c c' := by
  subst h; exact Part.Same.refl p _

theorem same_mono {cs₁ cs₂ : List Part} {c c' : Client B M V D W S OFFERS OUT}
    (hsub : ∀ p ∈ cs₁, p ∈ cs₂) (h : ∀ p, p ∉ cs₁ → p.Same c c') :
    ∀ p, p ∉ cs₂ → p.Same c c' :=
  fun p hp => h p (fun h1 => hp (hsub p h1))

theorem same_trans {cs₁ cs₂ : List Part} {c c₁ c₂ : Client B M V D W S OFFERS OUT}
    (h1 : ∀ p, p ∉ cs₁ → p.Same c c₁) (h2 : ∀ p, p ∉ cs₂ → p.Same c₁ c₂) :
    ∀ p, p ∉ cs₁ ++ cs₂ → p.Same c c₂ := by
  intro p hp
  rw [List.mem_append, not_or] at hp
  exact (h1 p hp.1).trans (h2 p hp.2)

end Same

end DhcpClientRecord
