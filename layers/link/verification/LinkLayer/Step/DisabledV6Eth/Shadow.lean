import LinkLayer.Lemmas.Arp.Frame
import LinkLayer.Lemmas.Eth.Arrive
import LinkLayer.Top.Deps.Calls
import LinkLayer.Top.Deps.Wake
import LinkLayer.Inv.State.Mark
import LinkLayer.Lemmas.Nd.Bridge.Arrive.HeldBack
import LinkLayer.Top.Deps.Deferred
import LinkLayer.Effect.Constants
import LinkLayer.Effect.Ipv6Disabled

/-! # Ethernet link with IPv6 disabled (`device_mtu < 1280`)

RFC 8200 section 5 requires every IPv6 link to have an MTU of at least 1280
octets. When `Link::new` constructs an Ethernet link with `device_mtu < 1280`,
IPv4 and ARP operate normally up to `device_mtu`, while IPv6 ingress, egress,
address installation, and Neighbor Discovery scheduling are disabled.

We prove `Machines.Calls.MeetsRfc` for this regime by pairing the real link
state `s` and RFC state `q` (with `device_mtu < 1280` and `q.nd.ipv6Disabled = true`)
with a shadow 1500-octet Ethernet state `shadowLink s` / `shadowState q`
satisfying `StateInv (shadowCfg c)`. Because ND remains completely empty
(`due = U64.MAX`, `own_len = 0`, empty cache/routers, no ND owed items),
every ARP/IPv4/pull/prepare/emit/unsent/wake operation commutes with
`shadowLink`, while IPv6-specific operations follow the disabled-IPv6 paths
directly. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerTop
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerDisabledV6Eth

/-! ## Section 1: Shadow maps, invariant, and relation -/

/-- Replace the configured device and initial link MTUs with 1500 while keeping
every other configuration parameter identical. -/
def shadowCfg (c : _root_.Link.Calls.Config) : _root_.Link.Calls.Config :=
  { c with
    station := { c.station with deviceMtu := 1500 }
    vars₀ := { c.vars₀ with linkMtu := 1500 }
    deviceMtu := 1500 }

/-- Replace `device_mtu` and `nd.link_mtu` with `mtu`. -/
def withMtu (mtu : U32) (s : ArrayLink) : ArrayLink :=
  { s with
    device_mtu := mtu
    nd := { s.nd with link_mtu := mtu } }

/-- Shadow 1500-octet link state sharing all non-MTU fields with `s`. -/
abbrev shadowLink (s : ArrayLink) : ArrayLink := withMtu 1500#u32 s

/-- Shadow RFC state with `ipv6Disabled = false` and `vars.linkMtu = 1500`. -/
def shadowState (q : _root_.Link.Calls.State) : _root_.Link.Calls.State :=
  { q with
    nd := { q.nd with
      ipv6Disabled := false
      vars := { q.nd.vars with linkMtu := 1500 } } }

/-- Restore `ipv6Disabled = true`, `missedDeadline = false`, and `vars.linkMtu = mtu`. -/
def unshadowState (mtu : Nat) (q : _root_.Link.Calls.State) : _root_.Link.Calls.State :=
  { q with
    nd := { q.nd with
      ipv6Disabled := true
      missedDeadline := false
      vars := { q.nd.vars with linkMtu := mtu } } }

@[simp] theorem withMtu_withMtu (m1 m2 : U32) (s : ArrayLink) :
    withMtu m1 (withMtu m2 s) = withMtu m1 s := rfl

theorem withMtu_self {s : ArrayLink} (h : s.nd.link_mtu = s.device_mtu) :
    withMtu s.device_mtu s = s := by
  cases s with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ _ =>
    cases nd0; simp only [withMtu] at h ⊢; rw [h]

theorem shadowLink_withMtu (mtu : U32) (s : ArrayLink) :
    shadowLink (withMtu mtu s) = shadowLink s := rfl

theorem shadowState_unshadowState {q : _root_.Link.Calls.State} {mtu : Nat}
    (hdis : q.nd.ipv6Disabled = false) (hmiss : q.nd.missedDeadline = false)
    (hmtu : q.nd.vars.linkMtu = 1500) :
    shadowState (unshadowState mtu q) = q := by
  cases q with
  | mk arp addrs4 dups nd0 failed4 =>
    cases nd0 with
    | mk cache failedUntil since sent serial own started dadTimes routers dest vars
        owedNa owedNs nsTimes rs ras enabled owedUp routerTold routerPlaces routerNext ipv6Disabled retransChangedAt
        dadFinished missedDeadline dadRefused =>
      cases vars
      simp only [shadowState, unshadowState] at hdis hmiss hmtu ⊢
      subst hdis hmiss hmtu
      rfl

theorem unshadowState_shadowState {q : _root_.Link.Calls.State} {mtu : Nat}
    (hdis : q.nd.ipv6Disabled = true) (hmiss : q.nd.missedDeadline = false)
    (hmtu : q.nd.vars.linkMtu = mtu) :
    unshadowState mtu (shadowState q) = q := by
  cases q with
  | mk arp addrs4 dups nd0 failed4 =>
    cases nd0 with
    | mk cache failedUntil since sent serial own started dadTimes routers dest vars
        owedNa owedNs nsTimes rs ras enabled owedUp routerTold routerPlaces routerNext ipv6Disabled retransChangedAt
        dadFinished missedDeadline dadRefused =>
      cases vars
      simp only [shadowState, unshadowState] at hdis hmiss hmtu ⊢
      subst hdis hmiss hmtu
      rfl

/-- All Neighbor Discovery structures are permanently empty and idle. -/
structure NdEmpty (s : ArrayLink) (q : _root_.Link.Calls.State) : Prop where
  due_max : s.due = core.num.U64.MAX
  own_len_zero : s.nd.own_len = 0#usize
  cache_empty : ∀ nb ∈ s.nd.cache.val, nb.address = 0#u128
  routers_empty : ∀ r ∈ s.nd.routers.val, r.address = 0#u128
  router_told_zero : s.nd.router_told = 0#u128
  router_next_zero : s.nd.router_next = 0#usize
  enabled_no : s.nd.enabled = .No
  solicit_at_max : s.nd.solicit_at = core.num.U64.MAX
  owed_no_nd : ∀ out, Owed.Nd out ∉ ringElems s.owed.val s.owed_start.val s.owed_len.val 8
  q_own_nil : q.nd.own = []
  q_dups_nil : q.dups = []
  q_cache_none : ∀ a, q.nd.cache a = none
  q_routers_none : ∀ a, q.nd.routers a = none
  q_owedNa_nil : q.nd.owedNa = []
  q_owedNs_nil : q.nd.owedNs = []
  q_enabled_none : q.nd.enabled = none
  q_rs_nil : q.nd.rs = []

/-- Invariant for an Ethernet `ArrayLink` with `device_mtu < 1280` (IPv6 disabled). -/
structure DisabledV6EthInv (c : _root_.Link.Calls.Config) (s : ArrayLink)
    (q : _root_.Link.Calls.State) : Prop where
  device_mtu_eq : c.deviceMtu = s.device_mtu.val
  station_device_mtu_eq : c.station.deviceMtu = s.device_mtu.val
  device_mtu_lt : s.device_mtu.val < 1280
  s_link_mtu : s.nd.link_mtu = s.device_mtu
  q_link_mtu : q.nd.vars.linkMtu = s.device_mtu.val
  q_ipv6_disabled : q.nd.ipv6Disabled = true
  q_missed_false : q.nd.missedDeadline = false
  now_lt_max : s.now.val < U64.max
  nd_empty : NdEmpty s q
  shadow : StateInv (shadowCfg c) (shadowLink s) (shadowState q)
  cap : ResolutionCapacity (shadowLink s)
  fresh : ∀ ea ∈ q.arp.table, q.arp.clock < ea.2 + c.station.timeout

/-- Refinement relation for an Ethernet link with IPv6 disabled (`device_mtu < 1280`). -/
def DisabledV6EthRel (c : _root_.Link.Calls.Config) (s : ArrayLink)
    (l : List _root_.Link.Calls.Ev)
    (h : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)) : Prop :=
  ∃ q : _root_.Link.Calls.State,
    Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q ∧
    Machines.Calls.Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading l h ∧
    DisabledV6EthInv c s q

theorem DisabledV6EthInv.router_told_none {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : DisabledV6EthInv c s q) :
    q.nd.routerTold = none := by
  have read := inv.shadow.router_told
  change q.nd.routerTold = routerOf s.nd.router_told at read
  simpa [routerOf, inv.nd_empty.router_told_zero] using read

/-- With no router selected or previously reported, the upward event only
removes the queue head, including at the ordinary notice limit. -/
theorem disabled_up_step {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    {item : _root_.Link.Calls.Up} {rest : List _root_.Link.Calls.Up}
    (empty : ∀ a, q.nd.routers a = none) (told : q.nd.routerTold = none)
    (head : q.nd.owedUp = item :: rest) :
    _root_.Link.Calls.Step c q (.up item none) { q with nd := { q.nd with owedUp := rest } } := by
  refine ⟨[], rest, head, ?_⟩
  split
  · exact ⟨empty, by simp only [told, ↓reduceIte, List.nil_append]⟩
  · rfl

theorem DisabledV6EthInv.solicit_inv {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : DisabledV6EthInv c s q) :
    SolicitAtInv (shadowLink s) :=
  fun h => absurd inv.nd_empty.solicit_at_max h

theorem DisabledV6EthInv.ipv6_disabled_true {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : DisabledV6EthInv c s q) :
    Link.ipv6_disabled Mem s = ok true := by
  rw [LinkEffect.ipv6_disabled_eq]
  have hlt : s.device_mtu < nd.MIN_LINK_MTU := by
    change s.device_mtu.val < nd.MIN_LINK_MTU.val
    simp [LinkEffect.min_link_mtu_eq]
    exact inv.device_mtu_lt
  simp [hlt]

theorem DisabledV6EthInv.not_overdue_real {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : DisabledV6EthInv c s q) (t : Nat) :
    ¬ q.nd.Overdue c t := by
  intro hod
  have h := hod.1
  rw [inv.q_ipv6_disabled] at h
  cases h

theorem DisabledV6EthInv.not_overdue_shadow {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : DisabledV6EthInv c s q) (t : Nat) :
    ¬ (shadowState q).nd.Overdue (shadowCfg c) t := by
  intro hod
  rcases hod.2 with ⟨a, d, ht, -⟩ | ⟨a, en, hc, -⟩ | ⟨a, act, hns, -⟩ |
      ⟨sol, hna, -⟩ | ⟨r, dl, hr, -⟩
  · simp [_root_.Link.Calls.NdState.test, shadowState, inv.nd_empty.q_own_nil] at ht
  · rw [show (shadowState q).nd.cache a = none from inv.nd_empty.q_cache_none a] at hc
    cases hc
  · rw [show (shadowState q).nd.owedNs = [] from inv.nd_empty.q_owedNs_nil] at hns
    cases hns
  · rw [show (shadowState q).nd.owedNa = [] from inv.nd_empty.q_owedNa_nil] at hna
    cases hna
  · rw [show (shadowState q).nd.routers r = none from inv.nd_empty.q_routers_none r] at hr
    cases hr

theorem missedAt_false_of_not_overdue {c : _root_.Link.Calls.Config}
    {n : _root_.Link.Calls.NdState} {t : Nat}
    (hnm : n.missedDeadline = false) (hnod : ¬ n.Overdue c t) :
    _root_.Link.Calls.missedAt c n t false := by
  simp [_root_.Link.Calls.missedAt, hnm, hnod]

theorem missedAt_eq_false {c : _root_.Link.Calls.Config}
    {n : _root_.Link.Calls.NdState} {t : Nat} {m : Bool}
    (hnm : n.missedDeadline = false) (hnod : ¬ n.Overdue c t)
    (hm : _root_.Link.Calls.missedAt c n t m) : m = false := by
  cases m with
  | false => rfl
  | true =>
    rcases hm.mp rfl with h1 | h2
    · rw [hnm] at h1; cases h1
    · exact absurd h2 hnod

/-! ## Section 2: Lifting ARP-only RFC steps from `shadowCfg` to `c` -/

theorem station_step_shadow_iff {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    {e : _root_.Link.Station.Ev} {arp' : _root_.Link.Station.State}
    (hnsend : ∀ f w, e ≠ .send f w) :
    _root_.Link.Station.Step ((shadowState q).station (shadowCfg c)) (shadowState q).arp e arp' ↔
      _root_.Link.Station.Step (q.station c) q.arp e arp' := by
  cases e with
  | send f w => exact absurd rfl (hnsend f w)
  | _ => rfl

/-- Lift an `.address4` step on `(shadowCfg c, shadowState q)` back to `(c, q)`. -/
theorem unshadow_address4 {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q q_sh' : _root_.Link.Calls.State} {rq : StackBoundary.Address4Request}
    (inv : DisabledV6EthInv c s q)
    (hst : _root_.Link.Calls.Step (shadowCfg c) (shadowState q) (.address4 rq) q_sh') :
    _root_.Link.Calls.Step c q (.address4 rq) (unshadowState s.device_mtu.val q_sh') ∧
    q_sh'.nd.ipv6Disabled = false ∧ q_sh'.nd.missedDeadline = false ∧
    q_sh'.nd.vars.linkMtu = 1500 ∧
    (unshadowState s.device_mtu.val q_sh').nd.own = [] ∧
    (unshadowState s.device_mtu.val q_sh').dups = [] ∧
    (∀ a, (unshadowState s.device_mtu.val q_sh').nd.cache a = none) ∧
    (∀ a, (unshadowState s.device_mtu.val q_sh').nd.routers a = none) ∧
    (unshadowState s.device_mtu.val q_sh').nd.owedNa = [] ∧
    (unshadowState s.device_mtu.val q_sh').nd.owedNs = [] ∧
    (unshadowState s.device_mtu.val q_sh').nd.enabled = none ∧
    (unshadowState s.device_mtu.val q_sh').nd.rs = [] := by
  have hne := inv.nd_empty
  have hq_un : unshadowState s.device_mtu.val (shadowState q) = q :=
    unshadowState_shadowState inv.q_ipv6_disabled inv.q_missed_false inv.q_link_mtu
  cases rq with
  | install a =>
    simp only [_root_.Link.Calls.Step] at hst ⊢
    by_cases hcond : a.length = 4 ∧ (etherTypeIPv4, a) ∉ q.addrs4 ∧
        (!(c.maxAddrs4.any (· ≤ q.addrs4.length))) = true
    · have hcond' : a.length = 4 ∧ (etherTypeIPv4, a) ∉ (shadowState q).addrs4 ∧
          (!((shadowCfg c).maxAddrs4.any (· ≤ (shadowState q).addrs4.length))) = true := hcond
      rw [ite_eq_left hcond'] at hst
      rw [ite_eq_left hcond]
      subst hst
      refine ⟨?_, rfl, inv.q_missed_false, rfl, hne.q_own_nil, hne.q_dups_nil, hne.q_cache_none,
        hne.q_routers_none, hne.q_owedNa_nil, hne.q_owedNs_nil, hne.q_enabled_none, hne.q_rs_nil⟩
      cases q with
      | mk arp addrs4 dups nd0 failed4 =>
        cases nd0 with
        | mk cache failedUntil since sent serial own started dadTimes routers dest vars
            owedNa owedNs nsTimes rs ras enabled owedUp routerTold routerPlaces routerNext ipv6Disabled retransChangedAt
            dadFinished missedDeadline dadRefused =>
          cases vars
          have hdis := inv.q_ipv6_disabled
          have hmiss := inv.q_missed_false
          have hmt := inv.q_link_mtu
          simp only [shadowState, unshadowState] at hdis hmiss hmt ⊢
          subst hdis hmiss hmt
          rfl
    · have hcond' : ¬ (a.length = 4 ∧ (etherTypeIPv4, a) ∉ (shadowState q).addrs4 ∧
          (!((shadowCfg c).maxAddrs4.any (· ≤ (shadowState q).addrs4.length))) = true) := hcond
      rw [ite_eq_right hcond'] at hst
      rw [ite_eq_right hcond]
      subst hst
      exact ⟨hq_un, rfl, inv.q_missed_false, rfl, hne.q_own_nil, hne.q_dups_nil, hne.q_cache_none,
        hne.q_routers_none, hne.q_owedNa_nil, hne.q_owedNs_nil, hne.q_enabled_none, hne.q_rs_nil⟩
  | withdraw a =>
    simp only [_root_.Link.Calls.Step] at hst ⊢
    subst hst
    refine ⟨?_, rfl, inv.q_missed_false, rfl, hne.q_own_nil, hne.q_dups_nil, hne.q_cache_none,
      hne.q_routers_none, hne.q_owedNa_nil, hne.q_owedNs_nil, hne.q_enabled_none, hne.q_rs_nil⟩
    cases q with
    | mk arp addrs4 dups nd0 failed4 =>
      cases nd0 with
      | mk cache failedUntil since sent serial own started dadTimes routers dest vars
          owedNa owedNs nsTimes rs ras enabled owedUp routerTold routerPlaces routerNext ipv6Disabled retransChangedAt
          dadFinished missedDeadline dadRefused =>
        cases vars
        have hdis := inv.q_ipv6_disabled
        have hmiss := inv.q_missed_false
        have hmt := inv.q_link_mtu
        simp only [shadowState, unshadowState] at hdis hmiss hmt ⊢
        subst hdis hmiss hmt
        rfl

end LinkLayerDisabledV6Eth
