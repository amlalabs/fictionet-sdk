import RfcFormLinkCalls

/-! # Parts of the RFC host state the link refines

`SpecPart` names each field of `Link.Calls.State`, splitting its `arp`
record (`Link.Station.State`) and its `nd` record (`Link.Calls.NdState`)
into their fields. `SpecPart.Same p q q'` says `q'` keeps part `p` of `q`.

Invariant frames name the `SpecPart`s a step changes next to the native
`LinkRecord.Part`s; every untouched part is carried automatically. -/

set_option autoImplicit false

namespace LinkRecord

/-- One field of `Link.Calls.State` (with `arp` and `nd` split into their
fields). -/
inductive SpecPart where
  | arpTable | arpOwed | arpAsked | arpClock | arpUnanswered
  | addrs4 | dups | failed4
  | ndCache | ndResolutionSerial | ndFailedUntil | ndSince | ndSent | ndOwn | ndStarted | ndDadTimes
  | ndRouters | ndDest | ndVars | ndOwedNa | ndOwedNs | ndNsTimes | ndLost | ndRs | ndRas
  | ndEnabled | ndOwedUp | ndIpv6Disabled | ndRetransChangedAt | ndDadFinished
  | ndMissedDeadline | ndDadRefused | ndDadNonce | ndDeferrals | ndRouterTold
  | ndRouterPlaces | ndRouterNext
  deriving DecidableEq, Repr

/-- `q'` keeps part `p` of `q`. -/
def SpecPart.Same : SpecPart → _root_.Link.Calls.State → _root_.Link.Calls.State → Prop
  | .arpTable, q, q' => q'.arp.table = q.arp.table
  | .arpOwed, q, q' => q'.arp.owed = q.arp.owed
  | .arpAsked, q, q' => q'.arp.asked = q.arp.asked
  | .arpClock, q, q' => q'.arp.clock = q.arp.clock
  | .arpUnanswered, q, q' => q'.arp.unanswered = q.arp.unanswered
  | .addrs4, q, q' => q'.addrs4 = q.addrs4
  | .dups, q, q' => q'.dups = q.dups
  | .failed4, q, q' => q'.failed4 = q.failed4
  | .ndCache, q, q' => q'.nd.cache = q.nd.cache
  | .ndResolutionSerial, q, q' => q'.nd.resolutionSerial = q.nd.resolutionSerial
  | .ndFailedUntil, q, q' => q'.nd.failedUntil = q.nd.failedUntil
  | .ndSince, q, q' => q'.nd.since = q.nd.since
  | .ndSent, q, q' => q'.nd.sent = q.nd.sent
  | .ndOwn, q, q' => q'.nd.own = q.nd.own
  | .ndStarted, q, q' => q'.nd.started = q.nd.started
  | .ndDadTimes, q, q' => q'.nd.dadTimes = q.nd.dadTimes
  | .ndRouters, q, q' => q'.nd.routers = q.nd.routers
  | .ndDest, q, q' => q'.nd.dest = q.nd.dest
  | .ndVars, q, q' => q'.nd.vars = q.nd.vars
  | .ndOwedNa, q, q' => q'.nd.owedNa = q.nd.owedNa
  | .ndOwedNs, q, q' => q'.nd.owedNs = q.nd.owedNs
  | .ndNsTimes, q, q' => q'.nd.nsTimes = q.nd.nsTimes
  | .ndLost, q, q' => q'.nd.lost = q.nd.lost
  | .ndRs, q, q' => q'.nd.rs = q.nd.rs
  | .ndRas, q, q' => q'.nd.ras = q.nd.ras
  | .ndEnabled, q, q' => q'.nd.enabled = q.nd.enabled
  | .ndOwedUp, q, q' => q'.nd.owedUp = q.nd.owedUp
  | .ndIpv6Disabled, q, q' => q'.nd.ipv6Disabled = q.nd.ipv6Disabled
  | .ndRetransChangedAt, q, q' => q'.nd.retransChangedAt = q.nd.retransChangedAt
  | .ndDadFinished, q, q' => q'.nd.dadFinished = q.nd.dadFinished
  | .ndMissedDeadline, q, q' => q'.nd.missedDeadline = q.nd.missedDeadline
  | .ndDadRefused, q, q' => q'.nd.dadRefused = q.nd.dadRefused
  | .ndDadNonce, q, q' => q'.nd.dadNonce = q.nd.dadNonce
  | .ndDeferrals, q, q' => q'.nd.deferrals = q.nd.deferrals
  | .ndRouterTold, q, q' => q'.nd.routerTold = q.nd.routerTold
  | .ndRouterPlaces, q, q' => q'.nd.routerPlaces = q.nd.routerPlaces
  | .ndRouterNext, q, q' => q'.nd.routerNext = q.nd.routerNext

/-- Every part in `ps` is kept from `q` to `q'`. -/
def SpecAgree (ps : List SpecPart) (q q' : _root_.Link.Calls.State) : Prop :=
  ∀ p ∈ ps, p.Same q q'

theorem SpecPart.Same.refl (p : SpecPart) (q : _root_.Link.Calls.State) : p.Same q q := by
  cases p <;> rfl

theorem SpecPart.Same.symm {p : SpecPart} {q q' : _root_.Link.Calls.State}
    (h : p.Same q q') : p.Same q' q := by
  cases p <;> exact Eq.symm h

theorem SpecPart.Same.trans {p : SpecPart} {q q₁ q₂ : _root_.Link.Calls.State}
    (h1 : p.Same q q₁) (h2 : p.Same q₁ q₂) : p.Same q q₂ := by
  cases p <;> exact Eq.trans h2 h1

theorem spec_same_of_eq {q q' : _root_.Link.Calls.State} (h : q' = q) (p : SpecPart) :
    p.Same q q' := by
  subst h; exact SpecPart.Same.refl p _

theorem spec_same_mono {cs₁ cs₂ : List SpecPart} {q q' : _root_.Link.Calls.State}
    (hsub : ∀ p ∈ cs₁, p ∈ cs₂) (h : ∀ p, p ∉ cs₁ → p.Same q q') :
    ∀ p, p ∉ cs₂ → p.Same q q' :=
  fun p hp => h p (fun h1 => hp (hsub p h1))

theorem spec_same_trans {cs₁ cs₂ : List SpecPart} {q q₁ q₂ : _root_.Link.Calls.State}
    (h1 : ∀ p, p ∉ cs₁ → p.Same q q₁) (h2 : ∀ p, p ∉ cs₂ → p.Same q₁ q₂) :
    ∀ p, p ∉ cs₁ ++ cs₂ → p.Same q q₂ := by
  intro p hp
  rw [List.mem_append, not_or] at hp
  exact (h1 p hp.1).trans (h2 p hp.2)

/-- A step that changes only what is owed to IP and the router IP was told
of keeps every other part. -/
theorem spec_same_of_told {q : _root_.Link.Calls.State} {n' : _root_.Link.Calls.NdState}
    (h : ∃ o r, n' = { q.nd with owedUp := o, routerTold := r }) :
    ∀ p, p ∉ [SpecPart.ndOwedUp, SpecPart.ndRouterTold] → p.Same q { q with nd := n' } := by
  obtain ⟨o, r, rfl⟩ := h
  intro p hp
  cases p <;> first
    | (exfalso; revert hp; decide)
    | rfl

end LinkRecord
