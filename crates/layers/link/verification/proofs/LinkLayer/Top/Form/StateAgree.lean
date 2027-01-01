import RfcFormLinkCalls.State

/-! # When two states of Link's rules agree -/

set_option autoImplicit false

namespace LinkLayerProgress

/-- Two `Link.Calls.State` values agree on everything observable in `Overdue`,
`missedDeadline`, `Done`, and `Step` transitions (everything except the randomly
sampled `vars.reachableTime` and list ordering of `owedNa`/`owedNs`/`owedUp`). -/
structure StateAgree (q₁ q₂ : _root_.Link.Calls.State) : Prop where
  arp_eq : q₁.arp = q₂.arp
  addrs4_eq : q₁.addrs4 = q₂.addrs4
  failed4_eq : q₁.failed4 = q₂.failed4
  dups_eq : q₁.dups = q₂.dups
  cache_eq : q₁.nd.cache = q₂.nd.cache
  since_eq : q₁.nd.since = q₂.nd.since
  entered_eq : q₁.nd.entered = q₂.nd.entered
  sent_eq : q₁.nd.sent = q₂.nd.sent
  own_eq : q₁.nd.own = q₂.nd.own
  started_eq : q₁.nd.started = q₂.nd.started
  dadTimes_eq : q₁.nd.dadTimes = q₂.nd.dadTimes
  routers_eq : q₁.nd.routers = q₂.nd.routers
  dest_eq : q₁.nd.dest = q₂.nd.dest
  linkMtu_eq : q₁.nd.vars.linkMtu = q₂.nd.vars.linkMtu
  curHopLimit_eq : q₁.nd.vars.curHopLimit = q₂.nd.vars.curHopLimit
  baseReachable_eq : q₁.nd.vars.baseReachableTime = q₂.nd.vars.baseReachableTime
  retransTimer_eq : q₁.nd.vars.retransTimer = q₂.nd.vars.retransTimer
  owedNa_perm : q₁.nd.owedNa.Perm q₂.nd.owedNa
  owedNs_perm : q₁.nd.owedNs.Perm q₂.nd.owedNs
  nsTimes_eq : q₁.nd.nsTimes = q₂.nd.nsTimes
  lost_eq : q₁.nd.lost = q₂.nd.lost
  rs_eq : q₁.nd.rs = q₂.nd.rs
  ras_eq : q₁.nd.ras = q₂.nd.ras
  enabled_eq : q₁.nd.enabled = q₂.nd.enabled
  owedUp_perm : q₁.nd.owedUp.Perm q₂.nd.owedUp
  ipv6Disabled_eq : q₁.nd.ipv6Disabled = q₂.nd.ipv6Disabled
  retransChangedAt_eq : q₁.nd.retransChangedAt = q₂.nd.retransChangedAt
  dadFinished_eq : q₁.nd.dadFinished = q₂.nd.dadFinished
  missedDeadline_eq : q₁.nd.missedDeadline = q₂.nd.missedDeadline
  dadRefused_eq : q₁.nd.dadRefused = q₂.nd.dadRefused
  dadNonce_sent_eq : ∀ o ∈ q₁.nd.own, ∀ d, o.status = .tentative d → d.sent ≠ 0 →
    q₁.nd.dadNonce o.address = q₂.nd.dadNonce o.address
  deferrals_eq : q₁.nd.deferrals = q₂.nd.deferrals
  routerTold_eq : q₁.nd.routerTold = q₂.nd.routerTold

end LinkLayerProgress
