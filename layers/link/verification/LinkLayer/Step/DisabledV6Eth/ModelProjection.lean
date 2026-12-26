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

/-! ## Section 2b: Projecting `shadowCfg` ARP/IPv4 runs to `c` -/

theorem nd_wire_len_gt_60 {maxMtu : Nat} {s : Sender} {cause : Cause} {body : Body}
    {opts : List RawOption} {ip : IpFields} {icmp : _root_.Link.Bytes}
    {r : _root_.Link.Eth.Request} {w : _root_.Link.Bytes}
    (h : EncodesInEthernetUpTo maxMtu s cause body opts ip icmp r w) :
    60 < w.length := by
  obtain ⟨hend, -, -, heth, pkt, hbody, hpm, -⟩ := h
  obtain ⟨-, -, -, -, -, pad, -, hwire⟩ := heth
  have hhdr_ge : 14 ≤ (_root_.Link.Eth.header r).length := by
    unfold _root_.Link.Eth.header
    cases r.tag <;> cases r.body <;> simp [List.length_append] <;> omega
  have hpkt_ge : 40 + icmp.length ≤ pkt.length := by
    obtain ⟨h, payload, _, hpkt, hlen, -, -, -, -, -, -, hpay, -⟩ := hpm
    rw [hpkt, List.length_append, hlen, hpay]
    omega
  have hicmp_ge : 8 ≤ icmp.length := by
    obtain ⟨-, -, -, hge, -⟩ := hend
    have hk : 8 ≤ body.kind.fixedLen := by
      cases body <;> simp [_root_.Link.Nd.Body.kind, _root_.Link.Nd.Kind.fixedLen]
    omega
  have hdata : r.body.data = pkt := by rw [hbody]; rfl
  rw [hwire, hdata, List.length_append, List.length_append]
  omega

private theorem act_owedUp_cases (n : _root_.Link.Calls.NdState) (a : Ip6)
    (acts : List Action) (cap : Option Nat) :
    (n.act a acts cap).owedUp = n.owedUp ∨
    (n.act a acts cap).owedUp = n.owedUp ++ [.unreachable a.toList] := by
  dsimp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.pushOwedUp]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl (List.append_nil _)

private theorem applyNud_owedUp_cases (n : _root_.Link.Calls.NdState) (cap : Option Nat)
    (hold t : Nat) (a : Ip6) (ev : Event) :
    (n.applyNud cap hold t a ev).owedUp = n.owedUp ∨
    (n.applyNud cap hold t a ev).owedUp = n.owedUp ++ [.unreachable a.toList] := by
  unfold _root_.Link.Calls.NdState.applyNud
  dsimp only
  split_ifs
  · exact Or.inl rfl
  · cases ev <;> exact act_owedUp_cases (n.setEntry t a _ false) a _ cap
  · cases ev <;> exact act_owedUp_cases (n.setEntry t a _ false) a _ cap

/-- A neighbor timer owes IP what it owed, then at most the neighbor's
unreachable notice and the link's parameters. -/
private theorem afterNud_owedUp_extra (n : _root_.Link.Calls.NdState) (c : _root_.Link.Calls.Config)
    (t : Nat) (a : Ip6) (ev : Event) (router : Option Ip6) :
    ∃ extra, (n.afterNud c t a ev router).owedUp = n.owedUp ++ extra ∧
      ∀ u ∈ extra, u = .unreachable a.toList ∨ ∃ p, u = .parameters p := by
  have passed : (n.passedNud c t a ev).owedUp =
      (n.applyNud c.resolutionOwedUp c.unreachableMs t a ev).owedUp := by
    unfold _root_.Link.Calls.NdState.passedNud
    dsimp only
    split <;> rfl
  have base : ∃ e1, (n.applyNud c.resolutionOwedUp c.unreachableMs t a ev).owedUp = n.owedUp ++ e1 ∧
      ∀ u ∈ e1, u = .unreachable a.toList ∨ ∃ p, u = .parameters p := by
    rcases applyNud_owedUp_cases n c.resolutionOwedUp c.unreachableMs t a ev with h | h
    · exact ⟨[], by simp [h], by simp⟩
    · exact ⟨_, h, by simp⟩
  obtain ⟨e1, h1, k1⟩ := base
  unfold _root_.Link.Calls.NdState.afterNud
  dsimp only
  split
  · unfold _root_.Link.Calls.NdState.tell
    split
    · exact ⟨e1, by rw [passed, h1], k1⟩
    · refine ⟨e1 ++ [.parameters ((n.passedNud c t a ev).vars.parameters router)],
        by simp [passed, h1], ?_⟩
      intro u hu
      rcases List.mem_append.mp hu with h | h
      · exact k1 u h
      · exact Or.inr ⟨_, List.mem_singleton.mp h⟩
  · exact ⟨e1, by rw [passed, h1], k1⟩

private theorem evict_frame {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {t : Nat} {claim : _root_.Link.Calls.EvictClaim} {a : Ip6}
    (run : _root_.Link.Calls.Step c q (.evict t claim a) q') :
    q.arp.clock ≤ t ∧ q'.arp = (q.at t).arp ∧ q'.addrs4 = q.addrs4 ∧
      q'.dups = q.dups ∧ q'.failed4 = q.failed4 ∧
      (q'.nd.owedUp = q.nd.owedUp ∨ q'.nd.owedUp = q.nd.owedUp ++ [.unreachable a.toList]) := by
  obtain ⟨_, step⟩ := LinkStep.evict_iff.mp run
  have body := step.body
  refine ⟨step.clock_le, ?_⟩
  cases claim with
  | peer =>
    rcases body with ⟨_, _, _, _, _, next⟩ | ⟨_, _, next⟩ <;> subst next <;>
      exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
  | send =>
    rcases body with ⟨_, _, _, _, _, next⟩ | ⟨_, _, _, _, next⟩ | ⟨_, _, next⟩ <;> subst next
    · exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
  | router =>
    rcases body with ⟨_, _, _, _, next⟩ | ⟨_, _, _, next⟩ | ⟨_, _, next⟩ <;> subst next
    · exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩

private theorem router_change_owedUp {n n' : _root_.Link.Calls.NdState}
    {cap : Option Nat} {selected : Option Ip6} (changed : n.RoutersChanged cap selected n') :
    n'.owedUp = n.owedUp ∨ ∃ parameters, n'.owedUp = n.owedUp ++ [.parameters parameters] := by
  rw [changed.2]
  split
  · exact Or.inl rfl
  · unfold _root_.Link.Calls.NdState.tell
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩

/-- Any `Step (shadowCfg c)` with `above = []`, `up = []`, and `below` empty or ARP-only never
removes from `owedUp`. -/
private theorem step_owedUp_prefix {c : _root_.Link.Calls.Config}
    {q_a q_b : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (habove : (_root_.Link.Calls.rfc (shadowCfg c)).above e = [])
    (hup : (_root_.Link.Calls.rfc (shadowCfg c)).up e = [])
    (hbelow_ok : (_root_.Link.Calls.rfc (shadowCfg c)).below e = [] ∨
      ∃ b f, (_root_.Link.Calls.rfc (shadowCfg c)).below e = [.frame b] ∧
        _root_.Link.Eth.Receives b (.ok f) ∧ (_root_.Link.Arp.ofFrame f).isSome)
    (hst : _root_.Link.Calls.Step (shadowCfg c) q_a e q_b) :
    ∃ extra, q_b.nd.owedUp = q_a.nd.owedUp ++ extra := by
  cases e with
  | station _ => obtain ⟨_, _, _, _, hq', -⟩ := hst; subst hq'; exact ⟨[], by simp⟩
  | ipv6DisabledDrop _ _ => obtain ⟨-, -, -, -, hq'⟩ := hst; subst hq'; exact ⟨[], by simp⟩
  | tick _ => obtain ⟨-, _, -, hq'⟩ := hst; subst hq'; exact ⟨[], by simp⟩
  | deferred _ =>
    exfalso
    rcases hbelow_ok with hnil | ⟨b', f', hbe, -, -⟩
    · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hnil
    · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hbe
  | arpResolutionFailed nh => obtain ⟨-, -, -, -, -, -, -, -, hq'⟩ := hst; subst hq'; exact ⟨[.unreachable nh], rfl⟩
  | nd b f _ _ _ _ _ =>
    exfalso
    obtain ⟨-, -, hcar, -⟩ := hst
    rcases hbelow_ok with hnil | ⟨b', f', hbe, hrec', hof'⟩
    · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hnil
    · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hbe; subst b'
      have hf_eq := _root_.Link.Eth.Receives.ok_unique hrec' hcar.1
      subst hf_eq
      obtain ⟨d, hd, -⟩ := hcar.2.2
      simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hd, _root_.Link.Eth.etherTypeIPv6, _root_.Link.Eth.etherTypeArp] at hof'
  | na _ _ _ _ _ _ _ _ =>
    rcases hst with ⟨-, -, -, _, _, _, -, -, -, -, -, -, -, hq'⟩
    subst hq'; exact ⟨[], by simp⟩
  | dropUnresolvedNa _ _ =>
    rcases hst with ⟨-, -, _, _, _, -, -, -, -, -, hq'⟩
    subst hq'; exact ⟨[], by simp⟩
  | expireUnresolvedAnycastNa _ _ =>
    rcases hst with ⟨-, -, _, _, _, -, -, -, -, -, -, hq'⟩
    subst hq'; exact ⟨[], by simp⟩
  | ns _ _ _ _ _ _ _ _ =>
    rcases hst with ⟨-, -, -, -, -, -, -, _, -, hq'⟩
    subst hq'; exact ⟨[], by simp⟩
  | nsUnsendable _ _ _ =>
    rcases hst with ⟨-, -, -, -, _, -, hq'⟩
    subst hq'; exact ⟨[], by simp⟩
  | nsEnds _ _ =>
    obtain ⟨_, _, step⟩ := LinkStep.nsEnds_iff.mp hst
    rw [step.next]
    exact ⟨_, rfl⟩
  | dadNs _ _ _ _ _ _ _ =>
    obtain ⟨_, _, step⟩ := LinkStep.dadNs_iff.mp hst
    obtain rfl := step.next
    exact ⟨[], by simp [_root_.Link.Calls.NdState.setTest]⟩
  | dadEnd _ _ =>
    rcases hst with ⟨-, _, -, -, n', _, hends, -, hq'⟩
    subst hq'
    rcases hends with ⟨_, _, -, hnd'⟩
    subst hnd'
    dsimp only [_root_.Link.Calls.pushOwedUp]
    split_ifs
    · exact ⟨[], by simp⟩
    · exact ⟨_, rfl⟩
  | rs _ _ _ _ _ _ =>
    rcases hst with ⟨-, -, -, -, -, -, _, -, hq'⟩
    subst hq'; exact ⟨[], by simp⟩
  | nud t a ev _ =>
    rcases hst with ⟨-, -, -, _, -, -, hq'⟩
    subst hq'
    obtain ⟨extra, grown, -⟩ := afterNud_owedUp_extra q_a.nd (shadowCfg c) t a ev _
    exact ⟨extra, grown⟩
  | resolve t a =>
    obtain ⟨_, step⟩ := LinkStep.resolve_iff.mp hst
    obtain rfl := step.next
    let stp := nudStep none (.send (q_a.nd.routers a).isSome)
    rcases act_owedUp_cases (q_a.nd.setEntry t a stp.1 false) a stp.2 none with h1 | h2
    · exact ⟨[], by simpa [_root_.Link.Calls.NdState.setEntry] using h1⟩
    · exact ⟨[.unreachable a.toList], by simpa [_root_.Link.Calls.NdState.setEntry] using h2⟩
  | send6 _ _ _ _ _ => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at habove
  | collect _ _ =>
    obtain ⟨_, _, step⟩ := LinkStep.collect_iff.mp hst
    rw [step.next]
    exact ⟨[], by simp [_root_.Link.Calls.NdState.setEntry]⟩
  | retargetNa _ _ =>
    obtain ⟨_, _, step⟩ := LinkStep.retargetNa_iff.mp hst
    rw [step.next]
    exact ⟨[], by simp⟩
  | evict _ _ a =>
    obtain ⟨_, _, _, _, _, kept | reported⟩ := evict_frame hst
    · exact ⟨[], by simpa using kept⟩
    · exact ⟨[.unreachable a.toList], reported⟩
  | collectDest _ => subst hst; exact ⟨[], by simp⟩
  | collectRouter _ _ _ =>
    rcases hst with ⟨-, -, _, -, _, changed, rfl⟩
    rcases router_change_owedUp changed with kept | ⟨parameters, reported⟩
    · exact ⟨[], by simpa using kept⟩
    · exact ⟨[.parameters parameters], reported⟩
  | routerExpires _ _ _ =>
    rcases hst with ⟨-, _, -, -, _, -, _, changed, rfl⟩
    rcases router_change_owedUp changed with kept | ⟨parameters, reported⟩
    · exact ⟨[], by simpa using kept⟩
    · exact ⟨[.parameters parameters], reported⟩
  | age _ _ _ =>
    rcases hst with ⟨-, -, _, -, hq'⟩
    subst hq'
    dsimp only [_root_.Link.Calls.pushOwedUp]
    split_ifs
    · exact ⟨[], by simp⟩
    · exact ⟨_, rfl⟩
  | address4 _ => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hup
  | request _ _ _ _ => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hup
  | confirm _ _ => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hup
  | queryReport _ _ => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hup
  | queryParameters _ => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hup
  | sendRefused _ _ _ => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hup
  | deviceRefusedSend _ _ _ => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hup
  | deviceRefusedOwn _ _ =>
    exfalso
    rcases hbelow_ok with hnil | ⟨_, _, hbe, -⟩
    · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hnil
    · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hbe
  | up _ _ => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hup
  | bareIpIn _ _ => obtain ⟨-, hq', -⟩ := hst; subst hq'; exact ⟨[], by simp⟩
  | bareIpOut _ => obtain ⟨-, hq', -⟩ := hst; subst hq'; exact ⟨[], by simp⟩

private theorem runs_owedUp_prefix {c : _root_.Link.Calls.Config}
    {q_a q_b : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (habove : es.flatMap (_root_.Link.Calls.rfc (shadowCfg c)).above = [])
    (hup : es.flatMap (_root_.Link.Calls.rfc (shadowCfg c)).up = [])
    (hbelow_ok : ∀ e ∈ es, (_root_.Link.Calls.rfc (shadowCfg c)).below e = [] ∨
      ∃ b f, (_root_.Link.Calls.rfc (shadowCfg c)).below e = [.frame b] ∧
        _root_.Link.Eth.Receives b (.ok f) ∧ (_root_.Link.Arp.ofFrame f).isSome)
    (hrun : Machines.Rfc.Runs (fun x => x = q_a) (_root_.Link.Calls.Step (shadowCfg c)) es q_b) :
    ∃ extra, q_b.nd.owedUp = q_a.nd.owedUp ++ extra := by
  induction hrun with
  | nil heq => subst heq; exact ⟨[], by simp⟩
  | @snoc l' qm qf e hpref hst ih =>
    rw [List.flatMap_append, List.append_eq_nil_iff] at habove hup
    obtain ⟨ex1, h1⟩ := ih habove.1 hup.1 (fun x hx => hbelow_ok x (List.mem_append_left _ hx))
    obtain ⟨ex2, h2⟩ := step_owedUp_prefix (by simpa using habove.2) (by simpa using hup.2)
      (hbelow_ok e (List.mem_append_right _ (List.mem_singleton_self _))) hst
    exact ⟨ex1 ++ ex2, by rw [h2, h1, List.append_assoc]⟩

/-- Project any `shadowCfg c` run with `above = []`, `up = []`, `below` empty or ARP,
`down` empty or 60-byte wire, and `owedUp` growing only by 4-byte IPv4 unreachable
notices onto a valid `c` run from `q` ending at `{ q_sh' with nd := { q.nd with owedUp := q_sh'.nd.owedUp } }`. -/
theorem project_arp_runs {c : _root_.Link.Calls.Config}
    {q q_sh' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (hbare : c.bareIp = false)
    (hdis : q.nd.ipv6Disabled = true) (hmiss : q.nd.missedDeadline = false)
    (habove : es.flatMap (_root_.Link.Calls.rfc (shadowCfg c)).above = [])
    (hup : es.flatMap (_root_.Link.Calls.rfc (shadowCfg c)).up = [])
    (hbelow_ok : ∀ e ∈ es, (_root_.Link.Calls.rfc (shadowCfg c)).below e = [] ∨
      ∃ b f, (_root_.Link.Calls.rfc (shadowCfg c)).below e = [.frame b] ∧
        _root_.Link.Eth.Receives b (.ok f) ∧ (_root_.Link.Arp.ofFrame f).isSome)
    (hdown_ok : ∀ e ∈ es, (_root_.Link.Calls.rfc (shadowCfg c)).down e = [] ∨
      ∃ w, (_root_.Link.Calls.rfc (shadowCfg c)).down e = [.frame w] ∧ w.length = 60)
    (howedUp_v4 : ∀ u ∈ q_sh'.nd.owedUp.drop q.nd.owedUp.length,
      ∃ nh, u = .unreachable nh ∧ nh.length = 4)
    (hrun : Machines.Rfc.Runs (fun x => x = shadowState q)
      (_root_.Link.Calls.Step (shadowCfg c)) es q_sh') :
    ∃ es',
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es'
        { q_sh' with nd := { q.nd with owedUp := q_sh'.nd.owedUp } } ∧
      es'.flatMap (_root_.Link.Calls.rfc c).below = es.flatMap (_root_.Link.Calls.rfc (shadowCfg c)).below ∧
      es'.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es'.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es'.flatMap (_root_.Link.Calls.rfc c).down = es.flatMap (_root_.Link.Calls.rfc (shadowCfg c)).down ∧
      (∀ e' ∈ es', ∃ e ∈ es, (_root_.Link.Calls.rfc c).time e' = (_root_.Link.Calls.rfc (shadowCfg c)).time e ∧
        (e' = e ∨ ∃ t, e' = .tick t)) := by
  -- Stronger invariant along the induction: track `q_sh` directly!
  have haux : ∀ {es1 : List _root_.Link.Calls.Ev} {qm : _root_.Link.Calls.State},
      Machines.Rfc.Runs (fun x => x = shadowState q) (_root_.Link.Calls.Step (shadowCfg c)) es1 qm →
      es1.flatMap (_root_.Link.Calls.rfc (shadowCfg c)).above = [] →
      es1.flatMap (_root_.Link.Calls.rfc (shadowCfg c)).up = [] →
      (∀ e ∈ es1, (_root_.Link.Calls.rfc (shadowCfg c)).below e = [] ∨
        ∃ b f, (_root_.Link.Calls.rfc (shadowCfg c)).below e = [.frame b] ∧
          _root_.Link.Eth.Receives b (.ok f) ∧ (_root_.Link.Arp.ofFrame f).isSome) →
      (∀ e ∈ es1, (_root_.Link.Calls.rfc (shadowCfg c)).down e = [] ∨
        ∃ w, (_root_.Link.Calls.rfc (shadowCfg c)).down e = [.frame w] ∧ w.length = 60) →
      (∀ u ∈ qm.nd.owedUp.drop q.nd.owedUp.length, ∃ nh, u = .unreachable nh ∧ nh.length = 4) →
      ∃ es',
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es'
          { qm with nd := { q.nd with owedUp := qm.nd.owedUp } } ∧
        es'.flatMap (_root_.Link.Calls.rfc c).below = es1.flatMap (_root_.Link.Calls.rfc (shadowCfg c)).below ∧
        es'.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
        es'.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
        es'.flatMap (_root_.Link.Calls.rfc c).down = es1.flatMap (_root_.Link.Calls.rfc (shadowCfg c)).down ∧
        (∀ e' ∈ es', ∃ e ∈ es1, (_root_.Link.Calls.rfc c).time e' = (_root_.Link.Calls.rfc (shadowCfg c)).time e ∧
          (e' = e ∨ ∃ t, e' = .tick t)) := by
    intro es1 qm hrun1
    induction hrun1 with
    | nil heq =>
      subst heq; intro _ _ _ _ _
      refine ⟨[], .nil ?_, rfl, rfl, rfl, rfl, by simp⟩
      cases q with | mk _ _ _ nd0 _ => cases nd0; rfl
    | @snoc l' qm qf e hpref hst ih =>
      intro hab hup' hbel hdn hv4
      rw [List.flatMap_append, List.append_eq_nil_iff] at hab hup'
      have he_ab : (_root_.Link.Calls.rfc (shadowCfg c)).above e = [] := by simpa using hab.2
      have he_up : (_root_.Link.Calls.rfc (shadowCfg c)).up e = [] := by simpa using hup'.2
      have he_bel := hbel e (List.mem_append_right _ (List.mem_singleton_self _))
      have he_dn := hdn e (List.mem_append_right _ (List.mem_singleton_self _))
      obtain ⟨ex_m, hqm_ou⟩ := runs_owedUp_prefix hab.1 hup'.1
        (fun x hx => hbel x (List.mem_append_left _ hx)) hpref
      obtain ⟨ex_e, hqf_ou⟩ := step_owedUp_prefix he_ab he_up he_bel hst
      have hsh_ou : (shadowState q).nd.owedUp = q.nd.owedUp := rfl
      rw [hsh_ou] at hqm_ou
      have hv4_m : ∀ u ∈ qm.nd.owedUp.drop q.nd.owedUp.length, ∃ nh, u = .unreachable nh ∧ nh.length = 4 := by
        intro u hu
        apply hv4 u
        rw [hqf_ou, hqm_ou, List.append_assoc, List.drop_left]
        rw [hqm_ou, List.drop_left] at hu
        exact List.mem_append_left _ hu
      have hv4_ex : ∀ u ∈ ex_e, ∃ nh, u = .unreachable nh ∧ nh.length = 4 := by
        intro u hu
        apply hv4 u
        rw [hqf_ou, hqm_ou, List.append_assoc, List.drop_left]
        exact List.mem_append_right _ hu
      have onlyIPv4 (a : Ip6)
          (frames : qf.nd.owedUp = qm.nd.owedUp ∨
            qf.nd.owedUp = qm.nd.owedUp ++ [.unreachable a.toList]) :
          qf.nd.owedUp = qm.nd.owedUp := by
        rcases frames with keep | report
        · exact keep
        · exfalso
          have added : ex_e = [.unreachable a.toList] :=
            List.append_cancel_left (hqf_ou.symm.trans report)
          obtain ⟨nh, same, four⟩ := hv4_ex (.unreachable a.toList) (by simp [added])
          cases same
          have sixteen : a.toList.length = 16 := by simp
          omega
      have noParameters (frames : qf.nd.owedUp = qm.nd.owedUp ∨
          ∃ p, qf.nd.owedUp = qm.nd.owedUp ++ [.parameters p]) : qf.nd.owedUp = qm.nd.owedUp := by
        rcases frames with kept | ⟨p, reported⟩
        · exact kept
        · have added := List.append_cancel_left (hqf_ou.symm.trans reported)
          obtain ⟨_, impossible, _⟩ := hv4_ex (.parameters p) (by simp [added])
          cases impossible
      obtain ⟨es_m, hrun_m, hbm, ham, hum, hdm, htm⟩ :=
        ih hab.1 hup'.1
          (fun x hx => hbel x (List.mem_append_left _ hx))
          (fun x hx => hdn x (List.mem_append_left _ hx))
          hv4_m
      let q_real_m : _root_.Link.Calls.State := { qm with nd := { q.nd with owedUp := qm.nd.owedUp } }
      let q_real_f : _root_.Link.Calls.State := { qf with nd := { q.nd with owedUp := qf.nd.owedUp } }
      have hnod_real : ∀ t, ¬ q_real_m.nd.Overdue c t := fun t hod => by
        have h := hod.1; dsimp only [q_real_m] at h; rw [hdis] at h; cases h
      have hmiss_m : q_real_m.nd.missedDeadline = false := hmiss
      -- Helper for projecting an ND-internal event at time `t` onto `.tick t`
      have htick_proj : ∀ (t : Nat),
          (_root_.Link.Calls.rfc (shadowCfg c)).below e = [] →
          (_root_.Link.Calls.rfc (shadowCfg c)).down e = [] →
          (_root_.Link.Calls.rfc (shadowCfg c)).time e = some t →
          qm.arp.clock ≤ t →
          qf.arp = (qm.at t).arp → qf.addrs4 = qm.addrs4 → qf.dups = qm.dups → qf.failed4 = qm.failed4 →
          qf.nd.owedUp = qm.nd.owedUp →
          ∃ es',
            Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es' q_real_f ∧
            es'.flatMap (_root_.Link.Calls.rfc c).below = (l' ++ [e]).flatMap (_root_.Link.Calls.rfc (shadowCfg c)).below ∧
            es'.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
            es'.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
            es'.flatMap (_root_.Link.Calls.rfc c).down = (l' ++ [e]).flatMap (_root_.Link.Calls.rfc (shadowCfg c)).down ∧
            (∀ e' ∈ es', ∃ e0 ∈ l' ++ [e], (_root_.Link.Calls.rfc c).time e' = (_root_.Link.Calls.rfc (shadowCfg c)).time e0 ∧
              (e' = e0 ∨ ∃ t, e' = .tick t)) := by
        intro t hbe hde hte hclk harp haddr hdups hfail hou
        have hst_t : _root_.Link.Calls.Step c q_real_m (.tick t) q_real_f := by
          refine ⟨hclk, false, missedAt_false_of_not_overdue hmiss_m (hnod_real t), ?_⟩
          cases qf with | mk arp2 addrs2 dups2 nd2 fail2 =>
          cases qm with | mk arp1 addrs1 dups1 nd1 fail1 =>
          cases q with | mk _ _ _ nd0 _ =>
          cases nd0
          simp only [q_real_f, q_real_m, _root_.Link.Calls.State.at] at harp haddr hdups hfail hou ⊢
          subst harp haddr hdups hfail
          rw [hou]
          have := hmiss; simp only at this; subst this; rfl
        refine ⟨es_m ++ [.tick t], .snoc hrun_m hst_t,
          by
            rw [List.flatMap_append, List.flatMap_append, hbm,
              List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.flatMap_cons, List.flatMap_nil, List.append_nil, hbe]
            rfl,
          by rw [List.flatMap_append, ham]; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
          by rw [List.flatMap_append, hum]; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
          by
            rw [List.flatMap_append, List.flatMap_append, hdm,
              List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.flatMap_cons, List.flatMap_nil, List.append_nil, hde]
            rfl, ?_⟩
        intro e' he'
        rcases List.mem_append.mp he' with h1 | h2
        · obtain ⟨e0, he0, ht0⟩ := htm e' h1
          exact ⟨e0, List.mem_append_left _ he0, ht0⟩
        · simp at h2; subst h2
          exact ⟨e, List.mem_append_right _ (List.mem_singleton_self _), by rw [hte]; rfl, .inr ⟨t, rfl⟩⟩
      cases e with
      | tick t =>
        obtain ⟨hclk, _, -, hq'⟩ := hst; subst hq'
        exact htick_proj t rfl rfl rfl hclk rfl rfl rfl rfl rfl
      | deferred _ =>
        exfalso
        rcases he_bel with hnil | ⟨b', f', hbe, -, -⟩
        · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hnil
        · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hbe
      | station se =>
        cases hse : se with
        | send _ _ => rw [hse] at he_ab; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at he_ab
        | taken => rw [hse] at he_ab; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at he_ab
        | ip b f out =>
          exfalso
          rw [hse] at hst he_bel
          obtain ⟨_, _, hst_s, -⟩ := LinkStep.station_iff.mp hst
          rcases he_bel with hnil | ⟨b', f', hbe, hrec', hof'⟩
          · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hnil
          · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hbe
            subst b'
            have hf_eq := _root_.Link.Eth.Receives.ok_unique hrec' hst_s.1
            subst hf_eq
            rw [hst_s.2.1] at hof'; cases hof'
        | _ =>
          obtain ⟨arp', m, hst_s, hm, hq', -, hmed⟩ := LinkStep.station_iff.mp hst
          subst hq'
          have hst_real : _root_.Link.Calls.Step c q_real_m (.station se) q_real_f := by
            refine LinkStep.station_iff.mpr ⟨arp', false,
              { station := (station_step_shadow_iff (q := q_real_m) (fun _ _ hc => by rw [hse] at hc; cases hc)).mp hst_s,
                missed := by rw [hse]; first | exact missedAt_false_of_not_overdue hmiss_m (hnod_real _) | exact hmiss_m.symm,
                next := by cases q with | mk _ _ _ nd0 _ => cases nd0; simp only [q_real_f, q_real_m]; have := hmiss; simp only at this; subst this; rfl,
                ip_not_nd := (fun _ _ _ hc => by rw [hse] at hc; cases hc),
                medium := Or.inr hbare }⟩
          refine ⟨es_m ++ [.station se], .snoc hrun_m hst_real,
            by rw [List.flatMap_append, List.flatMap_append, hbm, hse]; rfl,
            by rw [List.flatMap_append, ham, hse]; rfl,
            by rw [List.flatMap_append, hum, hse]; rfl,
            by rw [List.flatMap_append, List.flatMap_append, hdm, hse]; rfl, ?_⟩
          intro e' he'
          rcases List.mem_append.mp he' with h1 | h2
          · obtain ⟨e0, he0, ht0⟩ := htm e' h1; exact ⟨e0, List.mem_append_left _ he0, ht0⟩
          · simp at h2; subst h2; exact ⟨.station se, List.mem_append_right _ (by rw [hse]; exact List.mem_singleton_self _), rfl, .inl rfl⟩
      | arpResolutionFailed nh =>
        obtain ⟨hbr, h4, hnb, hnm, hnc, hex, hnt, hcap, hq'⟩ := hst
        subst hq'
        have hst_real : _root_.Link.Calls.Step c q_real_m (.arpResolutionFailed nh) q_real_f :=
          ⟨hbr, h4, hnb, hnm, hnc, hex, hnt, hcap, rfl⟩
        refine ⟨es_m ++ [.arpResolutionFailed nh], .snoc hrun_m hst_real,
          by rw [List.flatMap_append, List.flatMap_append, hbm]; rfl,
          by rw [List.flatMap_append, ham]; rfl,
          by rw [List.flatMap_append, hum]; rfl,
          by rw [List.flatMap_append, List.flatMap_append, hdm]; rfl, ?_⟩
        intro e' he'
        rcases List.mem_append.mp he' with h1 | h2
        · obtain ⟨e0, he0, ht0⟩ := htm e' h1; exact ⟨e0, List.mem_append_left _ he0, ht0⟩
        · simp at h2; subst h2; exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, .inl rfl⟩
      | dropUnresolvedNa t _ =>
        rcases hst with ⟨hclk, -, _, _, _, -, -, -, -, -, hq'⟩; subst hq'
        exact htick_proj t rfl rfl rfl hclk rfl rfl rfl rfl rfl
      | expireUnresolvedAnycastNa t _ =>
        rcases hst with ⟨hclk, -, _, _, _, -, -, -, -, -, -, hq'⟩; subst hq'
        exact htick_proj t rfl rfl rfl hclk rfl rfl rfl rfl rfl
      | nsUnsendable t _ _ =>
        rcases hst with ⟨hclk, -, -, -, _, -, hq'⟩; subst hq'
        exact htick_proj t rfl rfl rfl hclk rfl rfl rfl rfl rfl
      | nsEnds t a =>
        obtain ⟨_, _, step⟩ := LinkStep.nsEnds_iff.mp hst
        have clock := step.clock_le
        have next := step.next
        have kept : qf.nd.owedUp = qm.nd.owedUp := onlyIPv4 a (by rw [next]; dsimp only; split <;> simp)
        subst next
        exact htick_proj t rfl rfl rfl clock rfl rfl rfl rfl kept
      | resolve t a =>
        obtain ⟨_, step⟩ := LinkStep.resolve_iff.mp hst
        have hclk := step.clock_le
        have hq' := step.next
        have hou_eq : qf.nd.owedUp = qm.nd.owedUp := onlyIPv4 a (by
          rw [hq']
          exact act_owedUp_cases (qm.nd.setEntry t a _ false) a _ none)
        subst hq'
        exact htick_proj t rfl rfl rfl hclk rfl rfl rfl rfl hou_eq
      | collect t _ =>
        obtain ⟨_, _, step⟩ := LinkStep.collect_iff.mp hst
        obtain rfl := step.next
        exact htick_proj t rfl rfl rfl step.clock_le rfl rfl rfl rfl rfl
      | retargetNa _ _ =>
        obtain ⟨_, _, step⟩ := LinkStep.retargetNa_iff.mp hst
        have next := step.next
        subst next
        refine ⟨es_m, hrun_m, by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using hbm, ham, hum,
          by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using hdm,
          fun e' he' => by obtain ⟨e0, he0, ht0⟩ := htm e' he'; exact ⟨e0, List.mem_append_left _ he0, ht0⟩⟩
      | evict t _ a =>
        obtain ⟨clock, arp, addresses, duplicates, failed, owed⟩ := evict_frame hst
        exact htick_proj t rfl rfl rfl clock arp addresses duplicates failed (onlyIPv4 a owed)
      | collectDest _ =>
        subst hst
        refine ⟨es_m, hrun_m, by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using hbm, ham, hum,
          by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using hdm,
          fun e' he' => by obtain ⟨e0, he0, ht0⟩ := htm e' he'; exact ⟨e0, List.mem_append_left _ he0, ht0⟩⟩
      | collectRouter t _ _ =>
        rcases hst with ⟨hclk, -, _, -, _, changed, rfl⟩
        have frame := router_change_owedUp changed
        exact htick_proj t rfl rfl rfl hclk rfl rfl rfl rfl (noParameters frame)
      | routerExpires t _ _ =>
        rcases hst with ⟨hclk, _, -, -, _, -, _, changed, rfl⟩
        have frame := router_change_owedUp changed
        exact htick_proj t rfl rfl rfl hclk rfl rfl rfl rfl (noParameters frame)
      | dadEnd t a =>
        rcases hst with ⟨hclk, _, -, -, n', _, hends, -, hq'⟩
        rcases hends with ⟨_, reps, -, hnd'⟩
        have hou_eq : qf.nd.owedUp = qm.nd.owedUp := by
          rw [hq', hnd'] at hqf_ou ⊢
          dsimp only [_root_.Link.Calls.pushOwedUp] at hqf_ou ⊢
          split_ifs at hqf_ou ⊢
          · rfl
          · cases hreps : reps with
            | nil => simp
            | cons r rs =>
              exfalso
              have hex_eq : ex_e = (r :: rs).map _root_.Link.Calls.Up.report := by
                rw [hreps] at hqf_ou; exact List.append_cancel_left hqf_ou.symm
              obtain ⟨nh, hcon, -⟩ := hv4_ex (.report r) (by rw [hex_eq]; exact List.mem_cons_self)
              cases hcon
        subst hq' hnd'
        exact htick_proj t rfl rfl rfl hclk rfl rfl rfl rfl hou_eq
      | age t own' reps =>
        rcases hst with ⟨hclk, -, _, -, hq'⟩
        have hou_eq : qf.nd.owedUp = qm.nd.owedUp := by
          rw [hq'] at hqf_ou ⊢
          dsimp only [_root_.Link.Calls.pushOwedUp] at hqf_ou ⊢
          split_ifs at hqf_ou ⊢
          · rfl
          · cases hreps : reps with
            | nil => simp
            | cons r rs =>
              exfalso
              have hex_eq : ex_e = (r :: rs).map _root_.Link.Calls.Up.report := by
                rw [hreps] at hqf_ou; exact List.append_cancel_left hqf_ou.symm
              obtain ⟨nh, hcon, -⟩ := hv4_ex (.report r) (by rw [hex_eq]; exact List.mem_cons_self)
              cases hcon
        subst hq'
        exact htick_proj t rfl rfl rfl hclk rfl rfl rfl rfl hou_eq
      | nud t a ev _ =>
        rcases hst with ⟨hclk, -, -, _, -, -, hq'⟩
        have hou_eq : qf.nd.owedUp = qm.nd.owedUp := by
          obtain ⟨extra, grown, kinds⟩ := afterNud_owedUp_extra qm.nd (shadowCfg c) t a ev _
          have hext : qf.nd.owedUp = qm.nd.owedUp ++ extra := by rw [hq']; exact grown
          have same : extra = ex_e := List.append_cancel_left (hext.symm.trans hqf_ou)
          cases extra with
          | nil => simpa using hext
          | cons u us =>
            exfalso
            obtain ⟨nh, hu, four⟩ := hv4_ex u (by rw [← same]; exact List.mem_cons_self)
            rcases kinds u List.mem_cons_self with h | ⟨p, h⟩
            · rw [h] at hu
              cases hu
              have sixteen : a.toList.length = 16 := by simp
              omega
            · rw [h] at hu
              cases hu
        subst hq'
        exact htick_proj t rfl rfl rfl hclk rfl rfl rfl rfl hou_eq
      | na _ _ _ _ _ _ _ w =>
        exfalso
        rcases hst with ⟨-, -, -, _, _, _, -, -, -, henc, -⟩
        rcases he_dn with hnil | ⟨w', hde, hlen⟩
        · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hnil
        · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hde; subst w'
          have := nd_wire_len_gt_60 henc; omega
      | ns _ _ _ _ _ _ _ w =>
        exfalso
        rcases hst with ⟨-, -, -, -, -, -, henc, -⟩
        rcases he_dn with hnil | ⟨w', hde, hlen⟩
        · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hnil
        · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hde; subst w'
          have := nd_wire_len_gt_60 henc; omega
      | dadNs _ _ _ _ _ _ w =>
        exfalso
        obtain ⟨_, _, step⟩ := LinkStep.dadNs_iff.mp hst
        rcases he_dn with hnil | ⟨w', hde, hlen⟩
        · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hnil
        · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hde; subst w'
          have := nd_wire_len_gt_60 step.encodes; omega
      | rs _ _ _ _ _ w =>
        exfalso
        rcases hst with ⟨-, -, -, -, -, henc, -⟩
        rcases he_dn with hnil | ⟨w', hde, hlen⟩
        · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hnil
        · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hde; subst w'
          have := nd_wire_len_gt_60 henc; omega
      | nd b f _ _ _ _ _ =>
        exfalso
        obtain ⟨-, -, hcar, -⟩ := hst
        rcases he_bel with hnil | ⟨b', f', hbe, hrec', hof'⟩
        · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hnil
        · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hbe; subst b'
          have hf_eq := _root_.Link.Eth.Receives.ok_unique hrec' hcar.1
          subst hf_eq
          obtain ⟨d, hd, -⟩ := hcar.2.2
          simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hd, _root_.Link.Eth.etherTypeIPv6, _root_.Link.Eth.etherTypeArp] at hof'
      | ipv6DisabledDrop b f =>
        exfalso
        obtain ⟨-, -, hrec, ⟨d, hd⟩, -⟩ := hst
        rcases he_bel with hnil | ⟨b', f', hbe, hrec', hof'⟩
        · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hnil
        · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hbe; subst b'
          have hf_eq := _root_.Link.Eth.Receives.ok_unique hrec' hrec
          subst hf_eq
          simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hd, _root_.Link.Eth.etherTypeIPv6, _root_.Link.Eth.etherTypeArp] at hof'
      | send6 _ _ _ _ _ => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at he_ab
      | address4 _ => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at he_ab
      | request _ _ _ _ => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at he_ab
      | confirm _ _ => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at he_ab
      | queryReport _ _ => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at he_ab
      | queryParameters _ => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at he_ab
      | sendRefused _ _ _ => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at he_ab
      | deviceRefusedSend _ _ _ => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at he_ab
      | deviceRefusedOwn _ _ =>
        exfalso
        rcases he_bel with hnil | ⟨_, _, hbe, -⟩
        · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hnil
        · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hbe
      | up _ _ => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at he_up
      | bareIpIn _ _ => exact absurd hst.1 (by simp [shadowCfg, hbare])
      | bareIpOut _ => exact absurd hst.1 (by simp [shadowCfg, hbare])
  exact haux hrun habove hup hbelow_ok hdown_ok howedUp_v4

theorem stateInv_replace_nd {c : _root_.Link.Calls.Config} {s1 s2 : ArrayLink}
    {q1 q2 : _root_.Link.Calls.State}
    (inv1 : StateInv c s1 q1) (inv2 : StateInv c s2 q2)
    (hnd : s2.nd = s1.nd) (hnow : s2.now = s1.now)
    (hserial : s2.resolution_serial = s1.resolution_serial)
    (hno_nd : ∀ out, Owed.Nd out ∉ ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8)
    (hona : q1.nd.owedNa = []) (hdef : q2.nd.deferrals = q1.nd.deferrals) :
    StateInv c s2 { q2 with nd := { q1.nd with owedUp := q2.nd.owedUp } } :=
  { inv2 with
    deferrals_rel := by
      show ∀ t, _ → (q1.nd.deferrals t).isSome = _
      rw [← hdef]; exact inv2.deferrals_rel
    owed_nd_rel := ⟨[], [], by simp [hona], by simp, by
      have : owedNds (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8) = [] := by
        unfold owedNds; rw [List.filterMap_eq_nil_iff]
        intro item hmem; cases item with
        | Arp _ => rfl
        | Nd out => exact absurd hmem (hno_nd out)
      rw [this]; exact .nil⟩
    ipv6_enabled := inv1.ipv6_enabled
    own_eq := by rw [hnd]; exact inv1.own_eq
    own_dad_inv := by rw [hnd, hnow]; exact inv1.own_dad_inv
    own_refused_inv := by rw [hnd, hnow]; exact inv1.own_refused_inv
    own_nonce_inv := by rw [hnd]; exact inv1.own_nonce_inv
    cache_eq := by rw [hnd]; exact inv1.cache_eq
    cache_fields := by rw [hnd, hnow]; exact inv1.cache_fields
    resolution_serial_eq := by rw [hserial]; exact inv1.resolution_serial_eq
    nd_cooldown := by rw [hnd, hnow]; exact inv1.nd_cooldown
    owedNs_perm := by rw [hnd]; exact inv1.owedNs_perm
    nsTimes_bound := by rw [hnd]; exact inv1.nsTimes_bound
    ns_sourced := by rw [hnd]; exact inv1.ns_sourced
    retransChangedAt_le := by rw [hnow]; exact inv1.retransChangedAt_le
    router_told := by rw [hnd]; exact inv1.router_told
    routers_eq := by rw [hnd]; exact inv1.routers_eq
    router_places := by rw [hnd]; exact inv1.router_places
    router_next := by rw [hnd]; exact inv1.router_next
    dests_eq := by rw [hnd]; exact inv1.dests_eq
    vars_eq := by rw [hnd]; exact inv1.vars_eq
    enabled_eq := by rw [hnd]; exact inv1.enabled_eq
    rs_len := by rw [hnd, hnow]; exact inv1.rs_len
    rs_last := by rw [hnd, hnow]; exact inv1.rs_last
    rs_solicit_at := by rw [hnd]; exact inv1.rs_solicit_at
    rs_asked := by rw [hnd]; exact inv1.rs_asked }


end LinkLayerDisabledV6Eth
