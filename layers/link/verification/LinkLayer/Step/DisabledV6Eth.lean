import LinkLayer.Effect.ArpFrame
import LinkLayer.Effect.Arp
import LinkLayer.Effect.Arrive
import LinkLayer.Effect.Header
import LinkLayer.Effect.New
import LinkLayer.Effect.Prepare
import LinkLayer.Effect.RequestHeader
import LinkLayer.Effect.Resolve4
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Lemmas.Arp.Frame
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Lemmas.Arp.Receive
import LinkLayer.Lemmas.Arp.Request
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Eth.Arrive
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Lemmas.Progress.OnTime
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.WakeProgress.Burst
import LinkLayer.Step.Arp.Free
import LinkLayer.Step.Arp.Resolve4
import LinkLayer.Top.Deps.Calls
import LinkLayer.Top.Deps.Emit
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.Now
import LinkLayer.Top.Deps.Takes
import LinkLayer.Top.Deps.TopDeps
import LinkLayer.Top.Deps.Wake
import LinkLayer.Inv.State.Mark
import LinkLayer.Effect.Unblocked
import LinkLayer.Effect.Deferred
import LinkLayer.Effect.Wake
import LinkLayer.Lemmas.Progress.KeepsDeferrals
import LinkLayer.Inv.State.MarkDeferred
import LinkLayer.Lemmas.Nd.Bridge.Arrive.HeldBack
import LinkLayer.Top.Deps.Deferred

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
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ _ =>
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
    | mk cache failedUntil since sent own started dadTimes routers dest vars
        owedNa owedNs nsTimes rs ras enabled owedUp ipv6Disabled retransChangedAt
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
    | mk cache failedUntil since sent own started dadTimes routers dest vars
        owedNa owedNs nsTimes rs ras enabled owedUp ipv6Disabled retransChangedAt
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

theorem DisabledV6EthInv.solicit_inv {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : DisabledV6EthInv c s q) :
    SolicitAtInv (shadowLink s) :=
  fun h => absurd inv.nd_empty.solicit_at_max h

theorem DisabledV6EthInv.ipv6_disabled_true {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : DisabledV6EthInv c s q) :
    Link.ipv6_disabled Mem s = ok true := by
  unfold Link.ipv6_disabled
  have hlt : s.device_mtu < nd.MIN_LINK_MTU := by
    change s.device_mtu.val < nd.MIN_LINK_MTU.val
    simp [nd.MIN_LINK_MTU]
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
        | mk cache failedUntil since sent own started dadTimes routers dest vars
            owedNa owedNs nsTimes rs ras enabled owedUp ipv6Disabled retransChangedAt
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
      | mk cache failedUntil since sent own started dadTimes routers dest vars
          owedNa owedNs nsTimes rs ras enabled owedUp ipv6Disabled retransChangedAt
          dadFinished missedDeadline dadRefused =>
        cases vars
        have hdis := inv.q_ipv6_disabled
        have hmiss := inv.q_missed_false
        have hmt := inv.q_link_mtu
        simp only [shadowState, unshadowState] at hdis hmiss hmt ⊢
        subst hdis hmiss hmt
        rfl

/-! ## Section 2b: Projecting `shadowCfg` ARP/IPv4 runs to `c` -/

private theorem nd_wire_len_gt_60 {maxMtu : Nat} {s : Sender} {cause : Cause} {body : Body}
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
    obtain ⟨_, _, _, _, _, next⟩ := body
    subst next
    exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
  | send =>
    rcases body with ⟨_, _, _, _, _, next⟩ | ⟨_, _, _, _, next⟩ <;> subst next
    · exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩
  | router =>
    rcases body with ⟨_, _, _, _, next⟩ | ⟨_, _, _, next⟩ | ⟨_, _, next⟩ <;> subst next
    · exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩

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
  | nud t a ev =>
    rcases hst with ⟨-, -, -, _, -, hq'⟩
    subst hq'
    rcases applyNud_owedUp_cases q_a.nd (shadowCfg c).resolutionOwedUp (shadowCfg c).unreachableMs t a ev with h1 | h2
    · exact ⟨[], by simp [h1]⟩
    · exact ⟨[.unreachable a.toList], h2⟩
  | resolve t a =>
    rcases hst with ⟨-, -, -, -, -, -, -, -, _, -, hq'⟩
    subst hq'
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
  | collectRouter _ _ =>
    rcases hst with ⟨-, -, _, -, hq'⟩
    subst hq'; exact ⟨[], by simp⟩
  | routerExpires _ _ =>
    rcases hst with ⟨-, _, -, -, _, -, hq'⟩
    subst hq'; exact ⟨[], by simp⟩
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
  | up _ => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hup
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
      (∀ e' ∈ es', ∃ e ∈ es, (_root_.Link.Calls.rfc c).time e' = (_root_.Link.Calls.rfc (shadowCfg c)).time e) := by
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
        (∀ e' ∈ es', ∃ e ∈ es1, (_root_.Link.Calls.rfc c).time e' = (_root_.Link.Calls.rfc (shadowCfg c)).time e) := by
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
            (∀ e' ∈ es', ∃ e0 ∈ l' ++ [e], (_root_.Link.Calls.rfc c).time e' = (_root_.Link.Calls.rfc (shadowCfg c)).time e0) := by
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
          exact ⟨e, List.mem_append_right _ (List.mem_singleton_self _), by rw [hte]; rfl⟩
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
          · simp at h2; subst h2; exact ⟨.station se, List.mem_append_right _ (by rw [hse]; exact List.mem_singleton_self _), rfl⟩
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
        · simp at h2; subst h2; exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
      | dropUnresolvedNa t _ =>
        rcases hst with ⟨hclk, -, _, _, _, -, -, -, -, -, hq'⟩; subst hq'
        exact htick_proj t rfl rfl rfl hclk rfl rfl rfl rfl rfl
      | expireUnresolvedAnycastNa t _ =>
        rcases hst with ⟨hclk, -, _, _, _, -, -, -, -, -, -, hq'⟩; subst hq'
        exact htick_proj t rfl rfl rfl hclk rfl rfl rfl rfl rfl
      | nsUnsendable t _ _ =>
        rcases hst with ⟨hclk, -, -, -, _, -, hq'⟩; subst hq'
        exact htick_proj t rfl rfl rfl hclk rfl rfl rfl rfl rfl
      | resolve t a =>
        rcases hst with ⟨hclk, -, -, -, -, -, -, -, _, -, hq'⟩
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
      | collectRouter t _ =>
        rcases hst with ⟨hclk, -, _, -, hq'⟩; subst hq'
        exact htick_proj t rfl rfl rfl hclk rfl rfl rfl rfl rfl
      | routerExpires t _ =>
        rcases hst with ⟨hclk, _, -, -, _, -, hq'⟩; subst hq'
        exact htick_proj t rfl rfl rfl hclk rfl rfl rfl rfl rfl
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
      | nud t a ev =>
        rcases hst with ⟨hclk, -, -, _, -, hq'⟩
        have hou_eq : qf.nd.owedUp = qm.nd.owedUp := onlyIPv4 a (by
          rw [hq']
          exact applyNud_owedUp_cases qm.nd (shadowCfg c).resolutionOwedUp (shadowCfg c).unreachableMs t a ev)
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
      | up _ => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at he_up
      | bareIpIn _ _ => exact absurd hst.1 (by simp [shadowCfg, hbare])
      | bareIpOut _ => exact absurd hst.1 (by simp [shadowCfg, hbare])
  exact haux hrun habove hup hbelow_ok hdown_ok howedUp_v4

private theorem stateInv_replace_nd {c : _root_.Link.Calls.Config} {s1 s2 : ArrayLink}
    {q1 q2 : _root_.Link.Calls.State}
    (inv1 : StateInv c s1 q1) (inv2 : StateInv c s2 q2)
    (hnd : s2.nd = s1.nd) (hnow : s2.now = s1.now)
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
    nd_cooldown := by rw [hnd, hnow]; exact inv1.nd_cooldown
    owedNs_perm := by rw [hnd]; exact inv1.owedNs_perm
    nsTimes_bound := by rw [hnd]; exact inv1.nsTimes_bound
    retransChangedAt_le := by rw [hnow]; exact inv1.retransChangedAt_le
    routers_eq := by rw [hnd]; exact inv1.routers_eq
    dests_eq := by rw [hnd]; exact inv1.dests_eq
    vars_eq := by rw [hnd]; exact inv1.vars_eq
    enabled_eq := by rw [hnd]; exact inv1.enabled_eq
    rs_len := by rw [hnd, hnow]; exact inv1.rs_len
    rs_last := by rw [hnd, hnow]; exact inv1.rs_last
    rs_solicit_at := by rw [hnd]; exact inv1.rs_solicit_at }

/-! ## Section 3: Recoverability, `OnTime`, `clock`, `tick`, and `wake` -/

private theorem drain_owedUp_steps {c : _root_.Link.Calls.Config} :
    ∀ (us : List _root_.Link.Calls.Up) (q : _root_.Link.Calls.State),
      q.nd.owedUp = us →
      ∃ q', Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) (us.map .up) q' ∧
        q' = { q with nd := { q.nd with owedUp := [] } } := by
  intro us
  induction us with
  | nil =>
    intro q hq
    exact ⟨q, .nil rfl, by cases q with | mk _ _ _ nd0 _ => cases nd0; simp only at hq; subst hq; rfl⟩
  | cons u rest ih =>
    intro q hq
    let q1 : _root_.Link.Calls.State := { q with nd := { q.nd with owedUp := rest } }
    have hst : _root_.Link.Calls.Step c q (.up u) q1 := ⟨[], rest, hq, rfl⟩
    obtain ⟨q', hr', hq'⟩ := ih q1 rfl
    refine ⟨q', ?_, by rw [hq']⟩
    have h1 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [.up u] q1 :=
      .snoc (log := []) (.nil rfl) hst
    simpa [List.singleton_append] using runs_append h1 hr'

/-- Any state under `DisabledV6EthInv` is `Recoverable` at every time `t`:
draining ARP replies and upward reports uses only untimed own events and reaches `Done`. -/
theorem disabled_recoverable_any {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State}
    (hrun : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q)
    (inv : DisabledV6EthInv c s q) (t : Nat) :
    (_root_.Link.Calls.rfc c).Recoverable l t := by
  have henc := LinkLayerProgress.arp_owed_encodable_of_stateInv inv.shadow
  obtain ⟨ext1, hown1, htime1, hrun1⟩ :=
    LinkLayerProgress.drain_arp_owed (c := c) inv.shadow.bareIp_false q.arp.owed.length q rfl henc
  let q1 : _root_.Link.Calls.State := { q with arp := { q.arp with owed := [] } }
  obtain ⟨q2, hrun2, hq2⟩ := drain_owedUp_steps (c := c) q1.nd.owedUp q1 rfl
  refine ⟨ext1 ++ q1.nd.owedUp.map .up, ?_, ?_, q2,
    runs_append hrun (runs_append hrun1 hrun2), ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact hown1 e h1
    · rw [List.mem_map] at h2; obtain ⟨u, -, rfl⟩ := h2; exact ⟨rfl, rfl⟩
  · intro e he t' ht'
    rcases List.mem_append.mp he with h1 | h2
    · rw [htime1 e h1] at ht'; cases ht'
    · rw [List.mem_map] at h2; obtain ⟨u, -, rfl⟩ := h2; cases ht'
  · subst hq2
    refine ⟨⟨rfl, ?_⟩, rfl, inv.q_missed_false, fun h => by rw [inv.q_ipv6_disabled] at h; cases h⟩
    intro ea hea
    exact inv.fresh ea hea

theorem disabled_onTime {c : _root_.Link.Calls.Config} {s' : ArrayLink}
    {l es : List _root_.Link.Calls.Ev} {q' : _root_.Link.Calls.State}
    (hrun : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) (l ++ es) q')
    (inv' : DisabledV6EthInv c s' q') (t t' : Nat) :
    Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es t t' :=
  fun _ => disabled_recoverable_any hrun inv' t

theorem disabled_clock_eq_max {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State}
    (hrun : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q)
    (inv : DisabledV6EthInv c s q) (now : U64) :
    (_root_.Link.Calls.rfc c).clock l now = max s.now.val (min now.val (U64.max - 1)) := by
  have hclk : q.arp.clock = s.now.val := inv.shadow.clock_eq
  simp only [Machines.Rfc.clock, Machines.callTime, ← LinkLayerTop.runs_clock_eq_latest hrun, hclk]
  omega

/-- Flush expired ARP table entries (keeping `q.arp.table` fresh) with zero RFC side-effects. -/
theorem disabled_flush_arp {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv_sh : StateInv (shadowCfg c) (shadowLink s) (shadowState q))
    (hdis : q.nd.ipv6Disabled = true) (hmiss : q.nd.missedDeadline = false)
    (hmtu : q.nd.vars.linkMtu = s.device_mtu.val)
    (hne : NdEmpty s q) :
    ∃ es qf,
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es qf ∧
      (∀ e ∈ es, LinkSilentStamped c q.arp.clock e) ∧
      qf.arp.clock = q.arp.clock ∧
      (∀ ea ∈ qf.arp.table, qf.arp.clock < ea.2 + c.station.timeout) ∧
      StateInv (shadowCfg c) (shadowLink s) (shadowState qf) ∧
      qf.nd = q.nd ∧ qf.dups = q.dups := by
  obtain ⟨es, q_sh', post⟩ := inv_sh.flush_expired_with_nd
  have hnod_sh : ¬ (shadowState q).nd.Overdue (shadowCfg c) (shadowState q).arp.clock := by
    intro hod
    rcases hod.2 with ⟨a, d, ht, -⟩ | ⟨a, en, hc, -⟩ | ⟨a, act, hns, -⟩ |
        ⟨sol, hna, -⟩ | ⟨r, dl, hr, -⟩
    · simp [_root_.Link.Calls.NdState.test, shadowState, hne.q_own_nil] at ht
    · rw [show (shadowState q).nd.cache a = none from hne.q_cache_none a] at hc; cases hc
    · rw [show (shadowState q).nd.owedNs = [] from hne.q_owedNs_nil] at hns; cases hns
    · rw [show (shadowState q).nd.owedNa = [] from hne.q_owedNa_nil] at hna; cases hna
    · rw [show (shadowState q).nd.routers r = none from hne.q_routers_none r] at hr; cases hr
  have hnd_f : q_sh'.nd = (shadowState q).nd := post.nd_kept hmiss hnod_sh
  obtain ⟨es', hrun_r, hbr, har, hur, hdr, htr⟩ :=
    project_arp_runs (c := c) inv_sh.bareIp_false hdis hmiss
      (List.flatMap_eq_nil_iff.mpr fun e he => (post.silent e he).above_nil)
      (List.flatMap_eq_nil_iff.mpr fun e he => (post.silent e he).up_nil)
      (fun e he => Or.inl (post.silent e he).below_nil)
      (fun e he => Or.inl (post.silent e he).down_nil)
      (by
        rw [hnd_f]
        have : (shadowState q).nd.owedUp = q.nd.owedUp := rfl
        rw [this, List.drop_length]; simp)
      post.runs
  let qf : _root_.Link.Calls.State := { q_sh' with nd := { q.nd with owedUp := q_sh'.nd.owedUp } }
  have hqf_nd : qf.nd = q.nd := by
    dsimp only [qf]
    have hou : q_sh'.nd.owedUp = q.nd.owedUp := by rw [hnd_f]; rfl
    cases q with | mk _ _ _ nd0 _ =>
      cases nd0; simp only at hou ⊢; rw [hou]
  have hsh_qf : shadowState qf = q_sh' := by
    have hnd_eq : (shadowState qf).nd = q_sh'.nd := by
      rw [hnd_f]; simp only [shadowState, hqf_nd]
    cases q_sh'; dsimp only [shadowState, qf] at hnd_eq ⊢; congr 1
  have hdups : qf.dups = q.dups := by
    rw [hne.q_dups_nil]
    cases hd : q_sh'.dups with
    | nil => rfl
    | cons x _ =>
      exfalso
      obtain ⟨o, ho, -⟩ := (post.inv.dups_mem x.1).mp ⟨x.2, by rw [hd]; exact List.mem_cons_self⟩
      have htake : (shadowLink s).nd.own.val.take (shadowLink s).nd.own_len.val = [] := by
        change s.nd.own.val.take s.nd.own_len.val = []
        rw [hne.own_len_zero]; rfl
      rw [htake] at ho; cases ho
  refine ⟨es', qf, hrun_r, fun e he => ?_, post.clock_eq, post.fresh, by rw [hsh_qf]; exact post.inv, hqf_nd, hdups⟩
  obtain ⟨e0, he0, hte0⟩ := htr e he
  exact
    { below_nil := List.flatMap_eq_nil_iff.mp (hbr.trans (List.flatMap_eq_nil_iff.mpr fun x hx => (post.silent x hx).below_nil)) e he
      above_nil := List.flatMap_eq_nil_iff.mp har e he
      up_nil := List.flatMap_eq_nil_iff.mp hur e he
      down_nil := List.flatMap_eq_nil_iff.mp (hdr.trans (List.flatMap_eq_nil_iff.mpr fun x hx => (post.silent x hx).down_nil)) e he
      time_eq := hte0.trans (post.silent e0 he0).time_eq }

/-- Advance `s` to `now` under `DisabledV6EthInv`, emitting `[.tick now1]` and flushing stale ARP. -/
theorem disabled_tick {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : DisabledV6EthInv c s q) (now : U64) :
    let now1 : U64 := if callNow now > s.now then callNow now else s.now
    let s1 : ArrayLink := { s with now := now1 }
    ∃ es q1,
      Link.advance Mem s now = ok s1 ∧
      now1.val = max s.now.val (min now.val (U64.max - 1)) ∧
      s.now.val ≤ now1.val ∧
      now1.val < U64.max ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q1 ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
        (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
        ((_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some now1.val)) ∧
      q1.arp.clock = now1.val ∧
      q1.nd = q.nd ∧ q1.dups = q.dups ∧
      DisabledV6EthInv c s1 q1 := by
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have hlt_max : now1.val < U64.max := by
    rw [hnow1_val]
    have h1 := inv.now_lt_max
    have h2 : min now.val (U64.max - 1) < U64.max := by
      have := u64_max_nat; omega
    omega
  have hstep_t : _root_.Link.Calls.Step c q (.tick now1.val) (q.at now1.val) := by
    have hclk : q.arp.clock = s.now.val := inv.shadow.clock_eq
    refine ⟨by rw [hclk]; exact hle, false,
      missedAt_false_of_not_overdue inv.q_missed_false (inv.not_overdue_real now1.val), ?_⟩
    cases q with | mk arp _ _ nd0 _ =>
      cases arp; cases nd0
      have hm := inv.q_missed_false; simp only [_root_.Link.Calls.State.at] at hm ⊢; subst hm; rfl
  have inv1_sh : StateInv (shadowCfg c) (shadowLink s1) (shadowState (q.at now1.val)) :=
    inv.shadow.tick now1 hle
  have hne1 : NdEmpty s1 (q.at now1.val) :=
    { inv.nd_empty with }
  obtain ⟨es_f, q1, hrun_f, hsil_f, hclk_f, hfresh_f, inv1_sh', hnd1, hdups1⟩ :=
    disabled_flush_arp inv1_sh inv.q_ipv6_disabled inv.q_missed_false inv.q_link_mtu hne1
  have hrun1 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) (.tick now1.val :: es_f) q1 :=
    runs_append (runs_single hstep_t) hrun_f
  refine ⟨.tick now1.val :: es_f, q1, advance_spec s now, hnow1_val, hle, hlt_max, hrun1, ?_, ?_, hnd1, hdups1, ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | hmem
    · exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩
    · have hs := hsil_f e hmem
      exact ⟨hs.below_nil, hs.above_nil, hs.up_nil, hs.down_nil, Or.inr hs.time_eq⟩
  · exact hclk_f
  · exact
      { device_mtu_eq := inv.device_mtu_eq
        station_device_mtu_eq := inv.station_device_mtu_eq
        device_mtu_lt := inv.device_mtu_lt
        s_link_mtu := inv.s_link_mtu
        q_link_mtu := by rw [hnd1]; exact inv.q_link_mtu
        q_ipv6_disabled := by rw [hnd1]; exact inv.q_ipv6_disabled
        q_missed_false := by rw [hnd1]; exact inv.q_missed_false
        now_lt_max := hlt_max
        nd_empty :=
          { due_max := inv.nd_empty.due_max
            own_len_zero := inv.nd_empty.own_len_zero
            cache_empty := inv.nd_empty.cache_empty
            routers_empty := inv.nd_empty.routers_empty
            enabled_no := inv.nd_empty.enabled_no
            solicit_at_max := inv.nd_empty.solicit_at_max
            owed_no_nd := inv.nd_empty.owed_no_nd
            q_own_nil := by rw [hnd1]; exact inv.nd_empty.q_own_nil
            q_dups_nil := by rw [hdups1]; exact inv.nd_empty.q_dups_nil
            q_cache_none := by rw [hnd1]; exact inv.nd_empty.q_cache_none
            q_routers_none := by rw [hnd1]; exact inv.nd_empty.q_routers_none
            q_owedNa_nil := by rw [hnd1]; exact inv.nd_empty.q_owedNa_nil
            q_owedNs_nil := by rw [hnd1]; exact inv.nd_empty.q_owedNs_nil
            q_enabled_none := by rw [hnd1]; exact inv.nd_empty.q_enabled_none
            q_rs_nil := by rw [hnd1]; exact inv.nd_empty.q_rs_nil }
        shadow := inv1_sh'
        cap := inv.cap.frame rfl rfl (le_refl _)
        fresh := hfresh_f }

/-! ## Section 4: Commutation between `s` and `shadowLink s` under `NdEmpty` -/

theorem wake_eq_shadow (s : ArrayLink) :
    linkLayer.wake s = linkLayer.wake (shadowLink s) := rfl

private theorem nd_ready_idle_raw {s : ArrayLink} {now : U64}
    (hown0 : s.nd.own_len = 0#usize)
    (hce : ∀ nb ∈ s.nd.cache.val, nb.address = 0#u128)
    (hsol : s.nd.solicit_at = core.num.U64.MAX) :
    discovery.Link.ready_dad Mem s now = ok 0#usize ∧
    discovery.Link.ready_ns Mem s now = ok 8#usize ∧
    discovery.Link.ready_rs Mem s now = ok false ∧
    discovery.Link.nd_ready_len Mem s now = ok 0#usize := by
  have hlen4 : s.nd.own_len.val ≤ 4 := by rw [hown0]; decide
  obtain ⟨dad, p_dad⟩ := LinkLayerNdWire.ready_dad_spec s now hlen4
  have hdad0 : dad = 0#usize := by
    have hle := p_dad.le; rw [hown0] at hle
    exact UScalar.eq_of_val_eq (by have h0 : (0#usize).val = 0 := rfl; omega)
  obtain ⟨ns, src, p_ns⟩ := LinkLayerNdWire.ready_ns_spec s now hlen4
  have hns8 : ns = 8#usize := by
    apply UScalar.eq_of_val_eq
    by_contra hne8
    have hlt8 : ns.val < 8 := by have hle := p_ns.idx_le; have h8 : (8#usize).val = 8 := rfl; omega
    obtain ⟨-, n, hget, hpred⟩ := p_ns.found hlt8
    exact hpred.1 (hce n (List.mem_of_getElem? hget))
  obtain ⟨rs, hrs_run, hrs_iff⟩ := LinkLayerNdWire.ready_rs_spec s now
  have hrsf : rs = false := by
    cases rs with
    | false => rfl
    | true => exact absurd hsol (hrs_iff.mp rfl).1
  have hdad_run : discovery.Link.ready_dad Mem s now = ok 0#usize := by
    have h := p_dad.run; rw [hdad0] at h; exact h
  have hns_run : discovery.Link.ready_ns Mem s now = ok 8#usize := by
    have h := p_ns.run; rw [hns8] at h; exact h
  have hrs_run' : discovery.Link.ready_rs Mem s now = ok false := by
    rw [hrsf] at hrs_run; exact hrs_run
  obtain ⟨len, dad', ns', _, rs', post⟩ := LinkLayerNdWire.nd_ready_len_spec s now hlen4
  have hd_eq : dad' = 0#usize := ok.injEq.mp (post.dad_run.symm.trans hdad_run)
  have hn_eq : ns' = 8#usize := ok.injEq.mp (post.ns_run.symm.trans hns_run)
  have hr_eq : rs' = false := ok.injEq.mp (post.rs_run.symm.trans hrs_run')
  have hlen0 : len = 0#usize := UScalar.eq_of_val_eq <|
    post.len_idle (by rw [hd_eq, hown0]) (by rw [hn_eq]; rfl) hr_eq
  have hlen_run : discovery.Link.nd_ready_len Mem s now = ok 0#usize := by
    have h := post.len_run; rw [hlen0] at h; exact h
  exact ⟨hdad_run, hns_run, hrs_run', hlen_run⟩

theorem nd_ready_len_zero {s : ArrayLink} {now : U64} {q : _root_.Link.Calls.State}
    (hne : NdEmpty s q) :
    discovery.Link.nd_ready_len Mem s now = ok 0#usize :=
  (nd_ready_idle_raw hne.own_len_zero hne.cache_empty hne.solicit_at_max).2.2.2

theorem ready_dad_zero {s : ArrayLink} {now : U64} {q : _root_.Link.Calls.State}
    (hne : NdEmpty s q) :
    discovery.Link.ready_dad Mem s now = ok 0#usize :=
  (nd_ready_idle_raw hne.own_len_zero hne.cache_empty hne.solicit_at_max).1

private theorem ring_at_mem {s : ArrayLink} {k idx : Usize} {item : Owed}
    (hklt : k.val < s.owed_len.val)
    (hidxv : idx.val = (s.owed_start.val + k.val) % 8)
    (hitem : Slice.index_usize s.owed.to_slice idx = ok item) :
    item ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 := by
  have hlt8 : (s.owed_start.val + k.val) % 8 < s.owed.val.length := by
    rw [owed_len_8]; exact Nat.mod_lt _ (by decide)
  have hget : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]? = some item := by
    simp only [ringElems, List.getElem?_map, List.getElem?_range hklt, Option.map_some, List.getD_eq_getElem _ _ hlt8]
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, hidxv, List.getElem?_eq_getElem hlt8] at hitem
    rw [ok.injEq] at hitem; rw [hitem]
  exact List.mem_of_getElem? hget

theorem prune_owed_noop {s : ArrayLink} {now : U64}
    (hnot_due : ¬ (now >= s.due))
    (hst : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8)
    (hno_nd : ∀ out, Owed.Nd out ∉ ringElems s.owed.val s.owed_start.val s.owed_len.val 8) :
    discovery.Link.prune_owed Mem s now = ok s := by
  have h8 : s.owed.to_slice.len = 8#usize :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.owed.property])
  have arpAt (k : Usize) (inRing : k.val < s.owed_len.val) :
      ∃ idx a next,
        ring_at s.owed_start k 8#usize = ok idx ∧
        Slice.index_usize s.owed.to_slice idx = ok (Owed.Arp a) ∧
        k + 1#usize = ok next ∧ next.val = k.val + 1 := by
    have kBelowCapacity : k.val < 8 := by omega
    obtain ⟨idx, index, indexVal⟩ := ring_at_spec s.owed_start k 8#usize hst kBelowCapacity (by decide)
    have idxVal : idx.val = (s.owed_start.val + k.val) % 8 := by simpa using indexVal
    have idxBelowCapacity : idx.val < 8 := by rw [idxVal]; exact Nat.mod_lt _ (by decide)
    obtain ⟨item, read, -⟩ := Library.ok_of_spec
      (Slice.index_usize_spec s.owed.to_slice idx (by simpa [Slice.length, Array.val_to_slice, s.owed.property] using idxBelowCapacity))
    cases item with
    | Nd out => exact (hno_nd out (ring_at_mem inRing idxVal read)).elim
    | Arp a =>
      obtain ⟨next, advance, advanceVal⟩ := Library.ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      exact ⟨idx, a, next, index, read, advance, by simpa using advanceVal⟩
  have hexp_loop : ∀ (m : Nat) (k : Usize),
      k.val ≤ s.owed_len.val → s.owed_len.val - k.val = m →
      discovery.Link.expire_anycast_owed_loop Mem s now 8#usize k =
        ok (s.medium, s.receive_limit, s.device_mtu, s.address, s.addresses, s.addresses_len,
          s.ipv4_broadcasts, s.broadcasts_capacity, s.broadcasts_len, s.neighbours,
          s.neighbours_used, s.neighbour_hint, s.keep_ms, s.unreachable_ms, s.nd, s.owed,
          s.owed_start, s.owed_len, s.owed_up, s.owed_up_start, s.owed_up_len,
          s.upward_notices, s.now, s.due, s.arp_due, s.deferred, s.last_deferral, s.prior_deferral) := by
    intro m; induction m with
    | zero =>
      intro k hk hm
      have hge : ¬ (k < s.owed_len) := fun h => by have : k.val < s.owed_len.val := h; omega
      rw [discovery.Link.expire_anycast_owed_loop.eq_1, ite_eq_right hge]
    | succ m ih =>
      intro k hk hm
      have hklt : k.val < s.owed_len.val := by omega
      have hlt : k < s.owed_len := hklt
      obtain ⟨idx, a, next, index, read, advance, advanceVal⟩ := arpAt k hklt
      rw [discovery.Link.expire_anycast_owed_loop.eq_1, ite_eq_left hlt, index, Std.bind_ok]
      simp only [array_as_ref_eq, Std.bind_ok, read, Bool.false_eq_true, ↓reduceIte, advance]
      exact ih next (by omega) (by omega)
  have hexp : discovery.Link.expire_anycast_owed Mem s now = ok s := by
    unfold discovery.Link.expire_anycast_owed
    simp only [array_as_ref_eq, Std.bind_ok, h8]
    rw [hexp_loop s.owed_len.val 0#usize (Nat.zero_le _) (by simp), Std.bind_ok]
    rfl
  rw [LinkEffect.prune_owed_eq, ite_eq_right hnot_due, Std.bind_ok]
  exact hexp

theorem up_capacity_withMtu (mtu : U32) (s : ArrayLink) :
    Link.up_capacity Mem (withMtu mtu s) = Link.up_capacity Mem s := rfl

theorem neighbours_len_withMtu (mtu : U32) (s : ArrayLink) :
    Link.neighbours_len Mem (withMtu mtu s) = Link.neighbours_len Mem s := rfl

theorem wanted_withMtu (mtu : U32) (s : ArrayLink) (now : U64) :
    Link.wanted Mem (withMtu mtu s) now = Link.wanted Mem s now := rfl

theorem arp_group4_withMtu (mtu : U32) (s : ArrayLink) (a : U32) :
    Link.arp_group4 Mem (withMtu mtu s) a = Link.arp_group4 Mem s a := by
  obtain ⟨b1, h1, iff1⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.arp_group4_spec (mi := Mem) (withMtu mtu s) s.ipv4_broadcasts.to_slice rfl a)
  obtain ⟨b2, h2, iff2⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.arp_group4_spec (mi := Mem) s s.ipv4_broadcasts.to_slice rfl a)
  rw [h1, h2]; congr 1
  exact Bool.eq_iff_iff.mpr (iff1.trans iff2.symm)

theorem ours_withMtu (mtu : U32) (s : ArrayLink) (a : U32) :
    Link.ours Mem (withMtu mtu s) a = Link.ours Mem s a := rfl

theorem place_of_withMtu (mtu : U32) (s : ArrayLink) (a : U32) :
    Link.place_of Mem (withMtu mtu s) a = Link.place_of Mem s a := rfl

theorem held_withMtu (mtu : U32) (s : ArrayLink) (k : Usize) (now : U64) :
    Link.held Mem (withMtu mtu s) k now = Link.held Mem s k now := rfl

private theorem first_free_loop_withMtu (mtu : U32) (s : ArrayLink) (now : U64) (count : Usize) :
    ∀ (m : Nat) (k : Usize), k.val ≤ count.val → count.val - k.val = m →
      Link.first_free_loop Mem (withMtu mtu s) now count k = Link.first_free_loop Mem s now count k := by
  intro m; induction m with
  | zero =>
    intro k hk hm
    have hge : ¬ (k < count) := fun h => by have : k.val < count.val := h; omega
    rw [Link.first_free_loop.eq_1, Link.first_free_loop.eq_1, ite_eq_right hge, ite_eq_right hge]
  | succ m ih =>
    intro k hk hm
    have hklt : k.val < count.val := by omega
    have hlt : k < count := hklt
    rw [Link.first_free_loop.eq_1, Link.first_free_loop.eq_1, ite_eq_left hlt, ite_eq_left hlt]
    have hfree : Link.free Mem (withMtu mtu s) k now = Link.free Mem s k now := rfl
    rw [hfree]
    congr 1; funext b
    cases b with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (by have := count.hBounds; scalar_tac))
      simp only [hk1, Std.bind_ok]
      exact ih k1 (by scalar_tac) (by scalar_tac)

theorem free_place_withMtu (mtu : U32) (s : ArrayLink) (now : U64) :
    Link.free_place Mem (withMtu mtu s) now = Link.free_place Mem s now := by
  unfold Link.free_place Link.first_empty Link.first_free Link.neighbours_len
  dsimp only [withMtu]
  congr 1; funext empty; congr 1; funext i
  split_ifs
  · rfl
  · congr 1; funext count
    exact first_free_loop_withMtu mtu s now count count.val 0#usize (Nat.zero_le _) (by simp)

theorem place_for_withMtu (mtu : U32) (s : ArrayLink) (now : U64) (orig : Origin) :
    Link.place_for Mem (withMtu mtu s) now orig = Link.place_for Mem s now orig := by
  unfold Link.place_for Link.oldest_of
  rw [neighbours_len_withMtu, free_place_withMtu]
  rfl

theorem place4_withMtu (mtu : U32) (s : ArrayLink) (a : U32) :
    Link.place4 Mem (withMtu mtu s) a = Link.place4 Mem s a := rfl

theorem next_arp_withMtu (mtu : U32) (s : ArrayLink) :
    Link.next_arp Mem (withMtu mtu s) = Link.next_arp Mem s := by
  obtain ⟨r1, hr1, h01, ha1⟩ := next_arp_spec (withMtu mtu s)
  obtain ⟨r2, hr2, h02, ha2⟩ := next_arp_spec s
  rw [hr1, hr2]; congr 1
  apply UScalar.eq_of_val_eq
  by_cases h0 : s.addresses_len.val = 0
  · rw [h01 h0, h02 h0]
  · have hpos : s.addresses_len.val > 0 := Nat.pos_of_ne_zero h0
    have p1 := ha1 hpos
    have p2 := ha2 hpos
    have hmax_val := u64_max_nat
    have hle1 : r1.val ≤ r2.val := by
      rcases p2.reached with hmax | ⟨n, hmem, hk, hw, heq⟩
      · have := r1.hBounds; rw [hmax]; scalar_tac
      · rw [heq]; exact p1.below n hmem hk hw
    have hle2 : r2.val ≤ r1.val := by
      rcases p1.reached with hmax | ⟨n, hmem, hk, hw, heq⟩
      · have := r2.hBounds; rw [hmax]; scalar_tac
      · rw [heq]; exact p2.below n hmem hk hw
    omega

theorem write_arp_withMtu (mtu : U32) (s : ArrayLink) (arp : ArpOut) (out : Slice U8) :
    Link.write_arp Mem (withMtu mtu s) arp out = Link.write_arp Mem s arp out := rfl

theorem failed4_withMtu (mtu : U32) (s : ArrayLink) (now : U64) (a : U32) :
    Link.failed4 Mem (withMtu mtu s) now a = Link.failed4 Mem s now a := rfl

theorem freed_at_withMtu (mtu : U32) (s : ArrayLink) :
    Link.freed_at Mem (withMtu mtu s) = Link.freed_at Mem s := by
  obtain ⟨r1, hr1, hall1, hex1⟩ := freed_at_spec (withMtu mtu s)
  obtain ⟨r2, hr2, hall2, hex2⟩ := freed_at_spec s
  dsimp only [withMtu] at hall1 hex1
  rw [hr1, hr2]; congr 1
  apply UScalar.eq_of_val_eq
  obtain ⟨n1, hn1, heq1⟩ := hex1
  obtain ⟨n2, hn2, heq2⟩ := hex2
  have h1 := hall1 n2 hn2
  have h2 := hall2 n1 hn1
  omega

theorem ready_at_withMtu (mtu : U32) (s : ArrayLink) (p : Usize) :
    Link.ready_at Mem (withMtu mtu s) p = Link.ready_at Mem s p := rfl

theorem has_resolution_credit_withMtu (mtu : U32) (s : ArrayLink) (ipv6 : Bool) :
    Link.has_resolution_credit Mem (withMtu mtu s) ipv6 = Link.has_resolution_credit Mem s ipv6 := rfl

theorem ask_at_withMtu (mtu : U32) (s : ArrayLink) (at_ : U64) :
    ∀ s', Link.ask_at Mem s at_ = ok s' →
      Link.ask_at Mem (withMtu mtu s) at_ = ok (withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
  intro s' h
  unfold Link.ask_at at h ⊢
  obtain ⟨at1, hat1, h⟩ := bind_ok_elim h; rw [hat1, Std.bind_ok]
  by_cases hlt : at1 < s.arp_due
  · rw [ite_eq_left hlt] at h
    have hlt' : at1 < (withMtu mtu s).arp_due := hlt
    rw [ite_eq_left hlt']
    rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right hlt] at h
    have hlt' : ¬ (at1 < (withMtu mtu s).arp_due) := hlt
    rw [ite_eq_right hlt']
    rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem queue_up_withMtu (mtu : U32) (s : ArrayLink) (item : OwedUp) (limit : Usize) :
    ∀ b s', Link.queue_up Mem s item limit = ok (b, s') →
      Link.queue_up Mem (withMtu mtu s) item limit = ok (b, withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
  intro b s' h
  unfold Link.queue_up at h ⊢
  rw [up_capacity_withMtu]
  by_cases hlt : s.owed_up_len < limit
  · rw [ite_eq_left hlt] at h
    have hlt' : (withMtu mtu s).owed_up_len < limit := hlt
    rw [ite_eq_left hlt']
    dsimp only [withMtu]
    obtain ⟨cap, hcap, h⟩ := bind_ok_elim h; rw [hcap, Std.bind_ok]
    obtain ⟨at0, hat0, h⟩ := bind_ok_elim h; rw [hat0, Std.bind_ok]
    obtain ⟨at1, hat1, h⟩ := bind_ok_elim h; rw [hat1, Std.bind_ok]
    simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h ⊢
    obtain ⟨s1, hs1, h⟩ := bind_ok_elim h; rw [hs1, Std.bind_ok]
    obtain ⟨nlen, hnlen, h⟩ := bind_ok_elim h; rw [hnlen, Std.bind_ok]
    rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right hlt] at h
    have hlt' : ¬ ((withMtu mtu s).owed_up_len < limit) := hlt
    rw [ite_eq_right hlt']
    rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pop_owed_withMtu (mtu : U32) (s : ArrayLink) (off : Usize) :
    ∀ item s', Link.pop_owed Mem s off = ok (item, s') →
      Link.pop_owed Mem (withMtu mtu s) off = ok (item, withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due := by
  intro item s' h
  unfold Link.pop_owed at h ⊢
  dsimp only [withMtu]
  simp only [array_as_ref_eq, Std.bind_ok] at h ⊢
  obtain ⟨idx, hidx, h⟩ := bind_ok_elim h; rw [hidx, Std.bind_ok]
  obtain ⟨it, hit, h⟩ := bind_ok_elim h; rw [hit, Std.bind_ok]
  obtain ⟨⟨p1, p2⟩, hp, h⟩ := bind_ok_elim h
  have hp' : (if off = 0#usize then do let i1 ← after s.owed_start s.owed.to_slice.len; ok (s.owed, i1)
      else do let (s1, as_mut_back) ← Mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut s.owed
              let s2 ← shift_owed s1 s.owed_start s.owed_len off
              ok (as_mut_back s2, s.owed_start)) = ok (p1, p2) := hp
  rw [hp', Std.bind_ok]
  simp only [uncurry_apply_pair] at h ⊢
  obtain ⟨nlen, hnlen, h⟩ := bind_ok_elim h; rw [hnlen, Std.bind_ok]
  rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem fail_due_arp_withMtu (mtu : U32) (now : U64) :
    ∀ (m : Nat) (k : Usize) (s s' : ArrayLink),
      k.val ≤ 8 → 8 - k.val = m →
      Link.fail_due_arp_loop Mem s now k = ok s' →
      Link.fail_due_arp_loop Mem (withMtu mtu s) now k = ok (withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
  intro m; induction m with
  | zero =>
    intro k s s' hk hm h
    have hge : ¬ (k < 8#usize) := fun hlt => by have : k.val < 8 := hlt; omega
    have h8 : Link.neighbours_len Mem s = ok 8#usize := by
      unfold Link.neighbours_len; simp only [array_as_ref_eq, Std.bind_ok]
      congr 1; exact UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.neighbours.property])
    rw [Link.fail_due_arp_loop.eq_1] at h ⊢
    rw [neighbours_len_withMtu, h8, Std.bind_ok, ite_eq_right hge]
    rw [h8, Std.bind_ok, ite_eq_right hge] at h
    rw [ok.injEq] at h; subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ m ih =>
    intro k s s' hk hm h
    have hk8 : k.val < 8 := by omega
    have hlt : k < 8#usize := hk8
    have h8 : Link.neighbours_len Mem s = ok 8#usize := by
      unfold Link.neighbours_len; simp only [array_as_ref_eq, Std.bind_ok]
      congr 1; exact UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.neighbours.property])
    rw [Link.fail_due_arp_loop.eq_1] at h ⊢
    rw [neighbours_len_withMtu, h8, Std.bind_ok, ite_eq_left hlt]
    rw [h8, Std.bind_ok, ite_eq_left hlt] at h
    have hnb_ref : Mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref (withMtu mtu s).neighbours = ok s.neighbours.to_slice := array_as_ref_eq _
    rw [hnb_ref, Std.bind_ok]
    simp only [array_as_ref_eq, Std.bind_ok] at h
    obtain ⟨n, hn, h⟩ := bind_ok_elim h; rw [hn, Std.bind_ok]
    obtain ⟨b, hb, h⟩ := bind_ok_elim h; rw [hb, Std.bind_ok]
    obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
    have hs1_comm :
        (if b = true then
          if n.sent = ARP_ATTEMPTS then do
            let b1 ← spaced n.asked now
            if b1 = true then do
              let i1 ← Link.up_capacity Mem (withMtu mtu s)
              let (b2, self2) ← Link.queue_up Mem (withMtu mtu s) (OwedUp.Unreachable4 n.address) i1
              if b2 = true then do
                let (s1, as_mut_back) ← Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut self2.neighbours
                let (n1, index_mut_back) ← Slice.index_mut_usize s1 k
                let i2 ← lift (core.num.U64.saturating_add now self2.unreachable_ms)
                let s2 := index_mut_back { n1 with kept := Kept.Empty, «until» := i2, want := Want.No }
                ok { self2 with neighbours := as_mut_back s2 }
              else ok self2
            else ok (withMtu mtu s)
          else ok (withMtu mtu s)
        else ok (withMtu mtu s)) = ok (withMtu mtu s1) ∧
        s1.device_mtu = s.device_mtu ∧ s1.nd = s.nd ∧ s1.due = s.due ∧
        s1.owed = s.owed ∧ s1.owed_start = s.owed_start ∧ s1.owed_len = s.owed_len := by
      split_ifs at hs1 ⊢
      · obtain ⟨b1, hb1, hs1⟩ := bind_ok_elim hs1; rw [hb1, Std.bind_ok]
        split_ifs at hs1 ⊢
        · rw [up_capacity_withMtu]
          obtain ⟨i1, hi1, hs1⟩ := bind_ok_elim hs1; rw [hi1, Std.bind_ok]
          obtain ⟨b2, s2, hqu, hs1⟩ := bind_pair_ok_elim hs1
          obtain ⟨hqu', hd2, hnd2, hdue2, ho2, hos2, hol2⟩ := queue_up_withMtu mtu s _ i1 b2 s2 hqu
          rw [hqu', Std.bind_ok]
          simp only [uncurry_apply_pair] at hs1 ⊢
          split_ifs at hs1 ⊢
          · simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at hs1 ⊢
            dsimp only [withMtu] at hs1 ⊢
            obtain ⟨⟨n1, bk⟩, hmut, hs1⟩ := bind_ok_elim hs1; rw [hmut, Std.bind_ok]
            simp only [uncurry_apply_pair] at hs1 ⊢
            obtain ⟨i2, hi2, hs1⟩ := bind_ok_elim hs1
            rw [hi2, Std.bind_ok]
            rw [ok.injEq] at hs1; subst hs1
            exact ⟨rfl, hd2, hnd2, hdue2, ho2, hos2, hol2⟩
          · rw [ok.injEq] at hs1; subst hs1
            exact ⟨rfl, hd2, hnd2, hdue2, ho2, hos2, hol2⟩
        · rw [ok.injEq] at hs1; subst hs1
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [ok.injEq] at hs1; subst hs1
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [ok.injEq] at hs1; subst hs1
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨k1, hk1, h⟩ := bind_ok_elim h
    have hk1_val : k1.val = k.val + 1 := by
      obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      rw [hr, ok.injEq] at hk1; subst hk1; simpa using hrv
    have hrec := ih k1 s1 s' (by omega) (by omega) h
    rw [hs1_comm.1, Std.bind_ok, hk1, Std.bind_ok]
    exact ⟨hrec.1, hrec.2.1.trans hs1_comm.2.1, hrec.2.2.1.trans hs1_comm.2.2.1,
      hrec.2.2.2.1.trans hs1_comm.2.2.2.1, hrec.2.2.2.2.1.trans hs1_comm.2.2.2.2.1,
      hrec.2.2.2.2.2.1.trans hs1_comm.2.2.2.2.2.1, hrec.2.2.2.2.2.2.trans hs1_comm.2.2.2.2.2.2⟩

theorem request_header_withMtu (mtu : U32) (s : ArrayLink) :
    ∀ o s', Link.request_header Mem s = ok (o, s') →
      Link.request_header Mem (withMtu mtu s) = ok (o, withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
  intro o s' h
  cases (LinkEffect.request_header_effect Mem s o s').mp h with
  | early hlt =>
    exact ⟨(LinkEffect.request_header_effect Mem (withMtu mtu s) none (withMtu mtu s)).mpr (.early hlt),
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  | @scanned s_mid _ _ hge hfail hscan =>
    unfold Link.fail_due_arp at hfail
    obtain ⟨hfail', hd1, hnd1, hdue1, ho1, hos1, hol1⟩ :=
      fail_due_arp_withMtu mtu s.now 8 0#usize s s_mid (by decide) rfl hfail
    cases hscan with
    | ready hw hl hne =>
      exact ⟨(LinkEffect.request_header_effect Mem (withMtu mtu s) _ (withMtu mtu _)).mpr
          (.scanned hge hfail' (.ready hw hl hne)),
        hd1, hnd1, hdue1, ho1, hos1, hol1⟩
    | idle hw hl heq hna hfp =>
      exact ⟨(LinkEffect.request_header_effect Mem (withMtu mtu s) none (withMtu mtu _)).mpr
          (.scanned hge hfail' (.idle hw hl heq (by rw [next_arp_withMtu]; exact hna) (by rw [free_place_withMtu]; exact hfp))),
        hd1, hnd1, hdue1, ho1, hos1, hol1⟩

theorem write_request_withMtu (mtu : U32) (s : ArrayLink) (out : Slice U8) :
    ∀ s' out', Link.write_request Mem s out = ok (s', out') →
      Link.write_request Mem (withMtu mtu s) out = ok (withMtu mtu s', out') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
  intro s' out' h
  unfold Link.write_request at h ⊢
  rw [wanted_withMtu, neighbours_len_withMtu]
  dsimp only [withMtu]
  obtain ⟨idx, hidx, h⟩ := bind_ok_elim h; rw [hidx, Std.bind_ok]
  obtain ⟨nlen, hnlen, h⟩ := bind_ok_elim h; rw [hnlen, Std.bind_ok]
  split_ifs at h ⊢
  · rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [array_as_mut_eq, array_as_ref_eq, Std.bind_ok, uncurry_apply_pair] at h ⊢
    obtain ⟨n, hn, h⟩ := bind_ok_elim h; rw [hn, Std.bind_ok]
    obtain ⟨⟨n1, bk⟩, hmut, h⟩ := bind_ok_elim h; rw [hmut, Std.bind_ok]
    simp only [uncurry_apply_pair] at h ⊢
    obtain ⟨sent1, hsent1, h⟩ := bind_ok_elim h; rw [hsent1, Std.bind_ok]
    obtain ⟨sender, hsender, h⟩ := bind_ok_elim h; rw [hsender, Std.bind_ok]
    let t := arrayMutBack s.neighbours (bk { n1 with sent := sent1, asked := When.At s.now })
    let req : ArpOut := { operation := 1#u16, target_link := Array.repeat 6#usize 0#u8, target := n.address, sender := sender }
    obtain ⟨out1, hout1, h⟩ := bind_ok_elim h
    have hout1' : Link.write_arp Mem { s with device_mtu := mtu, nd := { s.nd with link_mtu := mtu }, neighbours := t } req out = ok out1 := by
      exact (write_arp_withMtu mtu { s with neighbours := t } req out).trans hout1
    rw [hout1', Std.bind_ok]
    obtain ⟨due1, hdue1, h⟩ := bind_ok_elim h
    have hdue1' : Link.next_arp Mem { s with device_mtu := mtu, nd := { s.nd with link_mtu := mtu }, neighbours := t } = ok due1 := by
      exact (next_arp_withMtu mtu { s with neighbours := t }).trans hdue1
    rw [hdue1', Std.bind_ok]
    rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem remember_neighbour_withMtu (mtu : U32) (s : ArrayLink) (slot : Usize) :
    ∀ s', Link.remember_neighbour Mem s slot = ok s' →
      Link.remember_neighbour Mem (withMtu mtu s) slot = ok (withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧ s'.now = s.now ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len := by
  intro s' h
  unfold Link.remember_neighbour at h ⊢
  simp only [withMtu, array_as_ref_eq, Std.bind_ok] at h ⊢
  obtain ⟨nb, hnb, h⟩ := bind_ok_elim h
  rw [hnb, Std.bind_ok]
  rw [ok.injEq] at h; subst h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem forget_neighbour_hint_withMtu (mtu : U32) (s : ArrayLink) (slot : Usize) :
    ∀ s', Link.forget_neighbour_hint Mem s slot = ok s' →
      Link.forget_neighbour_hint Mem (withMtu mtu s) slot = ok (withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧ s'.now = s.now ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len := by
  intro s' h
  unfold Link.forget_neighbour_hint at h ⊢
  by_cases hslot : s.neighbour_hint.at = slot
  · have hslot' : (withMtu mtu s).neighbour_hint.at = slot := hslot
    rw [ite_eq_left hslot] at h
    rw [ite_eq_left hslot']
    rw [ok.injEq] at h; subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hslot' : ¬ (withMtu mtu s).neighbour_hint.at = slot := hslot
    rw [ite_eq_right hslot] at h
    rw [ite_eq_right hslot']
    rw [ok.injEq] at h; subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem learn_withMtu (mtu : U32) (s : ArrayLink) (addr : U32) (link : Std.Array U8 6#usize)
    (now : U64) (ins : Insert) (ann : Announced) :
    ∀ b s', Link.learn Mem s addr link now ins ann = ok (b, s') →
      Link.learn Mem (withMtu mtu s) addr link now ins ann = ok (b, withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧ s'.now = s.now ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len := by
  intro b s' h
  unfold Link.learn at h ⊢
  rw [arp_group4_withMtu]
  obtain ⟨bg, hbg, h⟩ := bind_ok_elim h; rw [hbg, Std.bind_ok]
  by_cases hbg_t : bg = true
  · rw [ite_eq_left hbg_t] at h ⊢
    rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right hbg_t] at h ⊢
    have hunt_eq : (withMtu mtu s).keep_ms = s.keep_ms := rfl
    rw [hunt_eq]
    obtain ⟨unt, hunt, h⟩ := bind_ok_elim h; rw [hunt, Std.bind_ok]
    rw [neighbours_len_withMtu]
    obtain ⟨cnt, hcnt, h⟩ := bind_ok_elim h; rw [hcnt, Std.bind_ok]
    rw [place_of_withMtu]
    obtain ⟨at0, hat0, h⟩ := bind_ok_elim h; rw [hat0, Std.bind_ok]
    rw [held_withMtu]
    obtain ⟨b1, hb1, h⟩ := bind_ok_elim h; rw [hb1, Std.bind_ok]
    by_cases hb1_t : b1 = true
    · rw [ite_eq_left hb1_t] at h ⊢
      simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h ⊢
      dsimp only [withMtu] at h ⊢
      obtain ⟨⟨n0, bk⟩, hmut, h⟩ := bind_ok_elim h; rw [hmut, Std.bind_ok]
      simp only [uncurry_apply_pair] at h ⊢
      obtain ⟨b2, hb2, h⟩ := bind_ok_elim h; rw [hb2, Std.bind_ok]
      obtain ⟨b3, hb3, h⟩ := bind_ok_elim h; rw [hb3, Std.bind_ok]
      obtain ⟨i0, hi0, h⟩ := bind_ok_elim h; rw [hi0, Std.bind_ok]
      split_ifs at h ⊢
      · rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨s1, hrem, h⟩ := bind_ok_elim h
        obtain ⟨hrem', hd, hnd, hdue, hnow, ho, hos, hol, hou, hous, houl⟩ :=
          remember_neighbour_withMtu mtu _ at0 s1 hrem
        dsimp only [withMtu] at hrem'
        rw [hrem', Std.bind_ok]
        rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, hd, hnd, hdue, hnow, ho, hos, hol, hou, hous, houl⟩
    · rw [ite_eq_right hb1_t] at h ⊢
      obtain ⟨b2, hb2, h⟩ := bind_ok_elim h; rw [hb2, Std.bind_ok]
      by_cases hb2_t : b2 = true
      · rw [ite_eq_left hb2_t] at h ⊢
        rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [ite_eq_right hb2_t] at h ⊢
        obtain ⟨⟨asked, origin⟩, hao, h⟩ := bind_ok_elim h
        have hao' : (if at0 < cnt then do
            let s0 ← Mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref (withMtu mtu s).neighbours
            let before ← Slice.index_usize s0 at0
            ok (before.asked, before.origin)
          else ok (When.Never, Origin.Peer)) = ok (asked, origin) := hao
        rw [hao', Std.bind_ok]
        simp only [uncurry_apply_pair] at h ⊢
        rw [show (if at0 = cnt then Link.place_for Mem (withMtu mtu s) now Origin.Peer else ok at0) =
            (if at0 = cnt then Link.place_for Mem s now Origin.Peer else ok at0) by rw [place_for_withMtu]]
        obtain ⟨at1, hat1, h⟩ := bind_ok_elim h; rw [hat1, Std.bind_ok]
        by_cases hat1_eq : at1 = cnt
        · rw [ite_eq_left hat1_eq] at h ⊢
          rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rw [ite_eq_right hat1_eq] at h ⊢
          obtain ⟨i0, hi0, h⟩ := bind_ok_elim h; rw [hi0, Std.bind_ok]
          obtain ⟨i1, hi1, h⟩ := bind_ok_elim h
          have hi1' : (if i0 > (withMtu mtu s).neighbours_used then ok i0 else ok (withMtu mtu s).neighbours_used) = ok i1 := hi1
          rw [hi1', Std.bind_ok]
          simp only [withMtu, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h ⊢
          obtain ⟨s1, hs1, h⟩ := bind_ok_elim h; rw [hs1, Std.bind_ok]
          obtain ⟨s2, hrem, h⟩ := bind_ok_elim h
          obtain ⟨hrem', hd, hnd, hdue, hnow, ho, hos, hol, hou, hous, houl⟩ :=
            remember_neighbour_withMtu mtu _ at1 s2 hrem
          dsimp only [withMtu] at hrem'
          rw [hrem', Std.bind_ok]
          rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          exact ⟨rfl, hd, hnd, hdue, hnow, ho, hos, hol, hou, hous, houl⟩

theorem owe_withMtu (mtu : U32) (s : ArrayLink) (item : Owed) :
    ∀ b s', Link.owe Mem s item = ok (b, s') →
      Link.owe Mem (withMtu mtu s) item = ok (b, withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧ s'.now = s.now ∧
      s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len := by
  intro b s' h
  unfold Link.owe at h ⊢
  dsimp only [withMtu]
  simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h ⊢
  by_cases hlt : s.owed_len < s.owed.to_slice.len
  · simp only [hlt, ↓reduceIte] at h ⊢
    obtain ⟨at0, hat0, h⟩ := bind_ok_elim h; rw [hat0, Std.bind_ok]
    obtain ⟨at1, hat1, h⟩ := bind_ok_elim h; rw [hat1, Std.bind_ok]
    obtain ⟨sl, hsl, h⟩ := bind_ok_elim h; rw [hsl, Std.bind_ok]
    obtain ⟨nlen, hnlen, h⟩ := bind_ok_elim h; rw [hnlen, Std.bind_ok]
    rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hlt, ↓reduceIte] at h ⊢
    rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem arp_withMtu (mtu : U32) (s : ArrayLink) (now : U64) (p : Slice U8) :
    ∀ s', Link.arp Mem s now p = ok s' →
      Link.arp Mem (withMtu mtu s) now p = ok (withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧ s'.now = s.now ∧
      s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len ∧
      ((∀ out, Owed.Nd out ∉ ringElems s.owed.val s.owed_start.val s.owed_len.val 8) →
        s.owed_start.val < 8 → s.owed_len.val ≤ 8 →
        ∀ out, Owed.Nd out ∉ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) := by
  intro s' h
  cases (LinkEffect.arp_effect Mem s now p s').mp h with
  | undecoded hdec =>
    exact ⟨(LinkEffect.arp_effect Mem (withMtu mtu s) now p _).mpr (.undecoded hdec),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hno _ _ => hno⟩
  | refused hdec hhw hpr href =>
    exact ⟨(LinkEffect.arp_effect Mem (withMtu mtu s) now p _).mpr (.refused hdec hhw hpr href),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hno _ _ => hno⟩
  | unaddressed hdec hhw hpr hacc h0 =>
    exact ⟨(LinkEffect.arp_effect Mem (withMtu mtu s) now p _).mpr (.unaddressed hdec hhw hpr hacc h0),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hno _ _ => hno⟩
  | badSender hdr hbad =>
    exact ⟨(LinkEffect.arp_effect Mem (withMtu mtu s) now p _).mpr (.badSender { hdr with } hbad),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hno _ _ => hno⟩
  | groupSender hdr hok hspa htpa hg =>
    exact ⟨(LinkEffect.arp_effect Mem (withMtu mtu s) now p _).mpr
        (.groupSender { hdr with } hok hspa htpa (by rw [arp_group4_withMtu]; exact hg)),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hno _ _ => hno⟩
  | groupTarget hdr hok hspa htpa hgs hgt =>
    exact ⟨(LinkEffect.arp_effect Mem (withMtu mtu s) now p _).mpr
        (.groupTarget { hdr with } hok hspa htpa
          (by rw [arp_group4_withMtu]; exact hgs) (by rw [arp_group4_withMtu]; exact hgt)),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hno _ _ => hno⟩
  | elsewhere hdr hok hspa htpa hgs hgt hlearn hours =>
    obtain ⟨hl', hd1, hnd1, hdue1, hnow1, ho1, hos1, hol1, hou1, hous1, houl1⟩ :=
      learn_withMtu mtu s _ _ now .No _ _ _ hlearn
    exact ⟨(LinkEffect.arp_effect Mem (withMtu mtu s) now p _).mpr
        (.elsewhere { hdr with } hok hspa htpa
          (by rw [arp_group4_withMtu]; exact hgs) (by rw [arp_group4_withMtu]; exact hgt) hl' hours),
      hd1, hnd1, hdue1, hnow1, hou1, hous1, houl1, fun hno _ _ => by rw [ho1, hos1, hol1]; exact hno⟩
  | @toUs d hardware protocol senderLink sender target merged s1 s2 s3_out hdr hok hspa htpa hgs hgt hlearn hours hadd hans =>
    obtain ⟨hl', hd1, hnd1, hdue1, hnow1, ho1, hos1, hol1, hou1, hous1, houl1⟩ :=
      learn_withMtu mtu s sender senderLink now .No (LinkEffect.arpAnnounced sender target) merged s1 hlearn
    have hadd' : LinkEffect.ArpAdd Mem (withMtu mtu s1) now sender senderLink
          (LinkEffect.arpAnnounced sender target) merged (withMtu mtu s2) ∧
        s2.device_mtu = s1.device_mtu ∧ s2.nd = s1.nd ∧ s2.due = s1.due ∧ s2.now = s1.now ∧
        s2.owed = s1.owed ∧ s2.owed_start = s1.owed_start ∧ s2.owed_len = s1.owed_len ∧
        s2.owed_up = s1.owed_up ∧ s2.owed_up_start = s1.owed_up_start ∧ s2.owed_up_len = s1.owed_up_len := by
      cases hadd with
      | merged => exact ⟨.merged, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | added hlearn2 =>
        obtain ⟨hl2', hd2, hnd2, hdue2, hnow2, ho2, hos2, hol2, hou2, hous2, houl2⟩ :=
          learn_withMtu mtu s1 sender senderLink now .Yes (LinkEffect.arpAnnounced sender target) _ s2 hlearn2
        exact ⟨.added hl2', hd2, hnd2, hdue2, hnow2, ho2, hos2, hol2, hou2, hous2, houl2⟩
    obtain ⟨hadd_r, hd2, hnd2, hdue2, hnow2, ho2, hos2, hol2, hou2, hous2, houl2⟩ := hadd'
    cases hans with
    | request hop howe =>
      obtain ⟨howe', hd3, hnd3, hdue3, hnow3, hou3, hous3, houl3⟩ := owe_withMtu mtu s2 _ _ _ howe
      refine ⟨(LinkEffect.arp_effect Mem (withMtu mtu s) now p (withMtu mtu _)).mpr
          (.toUs { hdr with } hok hspa htpa
            (by rw [arp_group4_withMtu]; exact hgs) (by rw [arp_group4_withMtu]; exact hgt)
            hl' hours hadd_r (.request hop howe')),
        hd3.trans (hd2.trans hd1), hnd3.trans (hnd2.trans hnd1),
        hdue3.trans (hdue2.trans hdue1), hnow3.trans (hnow2.trans hnow1),
        hou3.trans (hou2.trans hou1), hous3.trans (hous2.trans hous1), houl3.trans (houl2.trans houl1), ?_⟩
      intro hno hst hlen out hout
      have hst2 : s2.owed_start.val < 8 := by rw [hos2, hos1]; exact hst
      have hlen2 : s2.owed_len.val ≤ 8 := by rw [hol2, hol1]; exact hlen
      by_cases hfull : s2.owed_len.val < 8
      · obtain ⟨s_out, post⟩ := owe_spec s2 (LinkEffect.arpReply senderLink sender target) hst2 hfull
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok.injEq.mp (post.run.symm.trans howe))
        rw [post.ring, List.mem_append, List.mem_singleton] at hout
        rcases hout with h1 | h2
        · rw [ho2, hos2, hol2, ho1, hos1, hol1] at h1
          exact hno out h1
        · cases h2
      · unfold Link.owe at howe
        simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at howe
        have hplen : s2.owed.to_slice.len.val = 8 := by simp [Slice.len, Array.val_to_slice, s2.owed.property]
        have hnotlt : ¬ (s2.owed_len < s2.owed.to_slice.len) := fun hc => by
          have : s2.owed_len.val < s2.owed.to_slice.len.val := hc; omega
        rw [ite_eq_right hnotlt, ok.injEq, Prod.mk.injEq] at howe
        rcases howe with ⟨-, rfl⟩
        have hmb : (arrayMutBack s2.owed s2.owed.to_slice).val = s2.owed.val :=
          (arrayMutBack_val s2.owed s2.owed.to_slice (by simp [Array.val_to_slice, s2.owed.property])).trans
            (Array.val_to_slice s2.owed)
        dsimp only at hout
        rw [hmb, ho2, hos2, hol2, ho1, hos1, hol1] at hout
        exact hno out hout
    | other hop hne =>
      exact ⟨(LinkEffect.arp_effect Mem (withMtu mtu s) now p (withMtu mtu _)).mpr
          (.toUs { hdr with } hok hspa htpa
            (by rw [arp_group4_withMtu]; exact hgs) (by rw [arp_group4_withMtu]; exact hgt)
            hl' hours hadd_r (.other hop hne)),
        hd2.trans hd1, hnd2.trans hnd1, hdue2.trans hdue1, hnow2.trans hnow1,
        hou2.trans hou1, hous2.trans hous1, houl2.trans houl1,
        fun hno _ _ => by rw [ho2, hos2, hol2, ho1, hos1, hol1]; exact hno⟩

private theorem resolve4Credit_withMtu (mtu : U32) {s : ArrayLink} {pend : Bool}
    (h : LinkEffect.Resolve4Credit Mem s pend) :
    LinkEffect.Resolve4Credit Mem (withMtu mtu s) pend := by
  cases h with
  | pending => exact .pending
  | credit hc => exact .credit hc

theorem resolve4_withMtu (mtu : U32) (s : ArrayLink) (now : U64) (addr : U32) :
    ∀ s', Link.resolve4 Mem s now addr = ok s' →
      Link.resolve4 Mem (withMtu mtu s) now addr = ok (withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
  intro s' h
  cases (LinkEffect.resolve4_effect Mem s now addr s').mp h with
  | group hg =>
    exact ⟨(LinkEffect.resolve4_effect Mem (withMtu mtu s) now addr _).mpr
        (.group (by rw [arp_group4_withMtu]; exact hg)),
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  | failed hg hf =>
    exact ⟨(LinkEffect.resolve4_effect Mem (withMtu mtu s) now addr _).mpr
        (.failed (by rw [arp_group4_withMtu]; exact hg) hf),
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  | unaddressed hg hf h0 =>
    exact ⟨(LinkEffect.resolve4_effect Mem (withMtu mtu s) now addr _).mpr
        (.unaddressed (by rw [arp_group4_withMtu]; exact hg) hf h0),
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  | held hg hf hpos hlen hpl hne hheld =>
    exact ⟨(LinkEffect.resolve4_effect Mem (withMtu mtu s) now addr _).mpr
        (.held (by rw [arp_group4_withMtu]; exact hg) hf hpos hlen hpl hne hheld),
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  | full hg hf hpos hlen hpl heq hnone hfr hna hask =>
    obtain ⟨hask', hd', hnd', hdue', ho', hos', hol'⟩ := ask_at_withMtu mtu _ _ _ hask
    exact ⟨(LinkEffect.resolve4_effect Mem (withMtu mtu s) now addr _).mpr
        (.full (by rw [arp_group4_withMtu]; exact hg) hf hpos hlen hpl heq
          (by rw [place_for_withMtu]; exact hnone)
          (by rw [freed_at_withMtu]; exact hfr)
          (by rw [next_arp_withMtu]; exact hna) hask'),
      hd', hnd', hdue', ho', hos', hol'⟩
  | @taken count at_ p _ hg hf hpos hlen hpl hspot htail =>
    have hspot' : LinkEffect.Resolve4Spot Mem (withMtu mtu s) now at_ count p := by
      cases hspot with
      | fresh hl hoff hroom => exact .fresh hl (by rw [place_for_withMtu]; exact hoff) hroom
      | own hhas hnh => exact .own hhas hnh
    cases htail with
    | write href hread hcred hnext hforg hmut hwr hready hask =>
      obtain ⟨hforg', hd1, hnd1, hdue1, -, ho1, hos1, hol1, -, -, -⟩ :=
        forget_neighbour_hint_withMtu mtu _ _ _ hforg
      obtain ⟨hask', hd2, hnd2, hdue2, ho2, hos2, hol2⟩ := ask_at_withMtu mtu _ _ _ hask
      exact ⟨(LinkEffect.resolve4_effect Mem (withMtu mtu s) now addr (withMtu mtu _)).mpr
          (.taken (by rw [arp_group4_withMtu]; exact hg) hf hpos hlen hpl hspot'
            (.write href hread (resolve4Credit_withMtu mtu hcred) hnext hforg' hmut hwr hready hask')),
        hd2.trans hd1, hnd2.trans hnd1, hdue2.trans hdue1, ho2.trans ho1, hos2.trans hos1, hol2.trans hol1⟩
    | noCredit href hread hset hnc =>
      exact ⟨(LinkEffect.resolve4_effect Mem (withMtu mtu s) now addr _).mpr
          (.taken (by rw [arp_group4_withMtu]; exact hg) hf hpos hlen hpl hspot'
            (.noCredit href hread hset hnc)),
        rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem address4_withMtu (mtu : U32) (s : ArrayLink) (rq : fictionet_interface_packets.Address4Request) :
    ∀ s', Link.address4 Mem s rq = ok s' →
      Link.address4 Mem (withMtu mtu s) rq = ok (withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
  intro s' h
  cases rq with
  | Install a =>
    unfold Link.address4 at h ⊢
    dsimp only at h ⊢
    rw [ours_withMtu]
    dsimp only [withMtu]
    obtain ⟨b, hb, h⟩ := bind_ok_elim h; rw [hb, Std.bind_ok]
    by_cases hb_t : b = true
    · rw [ite_eq_left hb_t] at h ⊢
      rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [ite_eq_right hb_t] at h ⊢
      simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h ⊢
      by_cases hlt : s.addresses_len < s.addresses.to_slice.len
      · simp only [hlt, ↓reduceIte] at h ⊢
        obtain ⟨pl, hpl, h⟩ := bind_ok_elim h; rw [hpl, Std.bind_ok]
        obtain ⟨nl, hnl, h⟩ := bind_ok_elim h; rw [hnl, Std.bind_ok]
        obtain ⟨due1, hdue1, h⟩ := bind_ok_elim h
        have hdue1' : Link.next_arp Mem { s with device_mtu := mtu, nd := { s.nd with link_mtu := mtu }, addresses := arrayMutBack s.addresses pl, addresses_len := nl } = ok due1 :=
          (next_arp_withMtu mtu { s with addresses := arrayMutBack s.addresses pl, addresses_len := nl }).trans hdue1
        rw [hdue1', Std.bind_ok]
        rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [hlt, ↓reduceIte] at h ⊢
        rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | Withdraw a =>
    unfold Link.address4 Link.withdraw4 at h ⊢
    dsimp only at h ⊢
    rw [place4_withMtu]
    dsimp only [withMtu]
    obtain ⟨at', hat', h⟩ := bind_ok_elim h; rw [hat', Std.bind_ok]
    by_cases hat_eq : at' = s.addresses_len
    · simp only [hat_eq, ↓reduceIte] at h ⊢
      rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hat_eq, ↓reduceIte] at h ⊢
      simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h ⊢
      obtain ⟨pl, hpl, h⟩ := bind_ok_elim h; rw [hpl, Std.bind_ok]
      obtain ⟨nl, hnl, h⟩ := bind_ok_elim h; rw [hnl, Std.bind_ok]
      obtain ⟨pl2, hpl2, h⟩ := bind_ok_elim h; rw [hpl2, Std.bind_ok]
      obtain ⟨due1, hdue1, h⟩ := bind_ok_elim h
      have hdue1' : Link.next_arp Mem { s with device_mtu := mtu, nd := { s.nd with link_mtu := mtu }, addresses := arrayMutBack s.addresses pl2, addresses_len := nl } = ok due1 :=
        (next_arp_withMtu mtu { s with addresses := arrayMutBack s.addresses pl2, addresses_len := nl }).trans hdue1
      rw [hdue1', Std.bind_ok]
      rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 5: `pull`, `prepare`, `emit`, `unsent` commutation under `DisabledV6EthInv` -/

theorem pull_shadow_comm {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : DisabledV6EthInv c s q) (now : U64) :
    ∀ p s', linkTakes.pull s now = ok (p, s') →
      linkTakes.pull (shadowLink s) now = ok (p, shadowLink s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
  intro p s' h
  change Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = _ at h
  dsimp only [linkTakes]
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at h ⊢
  by_cases hfast : ((s.owed_up_len = 0#usize) && (now < s.due)) = true
  · have hfast_sh : (((shadowLink s).owed_up_len = 0#usize) && (now < (shadowLink s).due)) = true := hfast
    simp only [hfast, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    simp only [hfast_sh, ↓reduceIte]
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hfast_f : ((s.owed_up_len = 0#usize) && (now < s.due)) = false :=
      Bool.eq_false_iff.mpr hfast
    have hfast_sh_f : (((shadowLink s).owed_up_len = 0#usize) && (now < (shadowLink s).due)) = false := hfast_f
    simp only [hfast_f, Bool.false_eq_true, ↓reduceIte] at h
    simp only [hfast_sh_f, Bool.false_eq_true, ↓reduceIte]
    unfold Link.pull_owed at h ⊢
    rw [advance_spec s now, Std.bind_ok] at h
    rw [advance_spec (shadowLink s) now, Std.bind_ok]
    let now1 : U64 := if callNow now > s.now then callNow now else s.now
    let s1 : ArrayLink := { s with now := now1 }
    have hsh_s1 : { shadowLink s with now := if callNow now > (shadowLink s).now then callNow now else (shadowLink s).now } = shadowLink s1 := rfl
    rw [hsh_s1]
    have hlt_max : now1.val < U64.max := by
      have hval := advance_now_val s now
      have h1 := inv.now_lt_max
      have h2 : min now.val (U64.max - 1) < U64.max := by have := u64_max_nat; omega
      change now1.val = _ at hval; omega
    have hnot_due : ¬ (now1 >= s.due) := by
      rw [inv.nd_empty.due_max]
      intro hge
      have hge' : (core.num.U64.MAX).val ≤ now1.val := hge
      rw [u64_max_val] at hge'; omega
    have hnot_due' : ¬ (s1.now >= s1.due) := hnot_due
    have hnot_due_sh : ¬ ((shadowLink s1).now >= (shadowLink s1).due) := hnot_due
    rw [ite_eq_right hnot_due', Std.bind_ok] at h
    rw [ite_eq_right hnot_due_sh, Std.bind_ok]
    obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
    have hs3_comm :
        (if (shadowLink s1).now >= (shadowLink s1).arp_due then Link.fail_due_arp Mem (shadowLink s1) (shadowLink s1).now
         else ok (shadowLink s1)) = ok (shadowLink s3) ∧
        s3.device_mtu = s.device_mtu ∧ s3.nd = s.nd ∧ s3.due = s.due ∧
        s3.owed = s.owed ∧ s3.owed_start = s.owed_start ∧ s3.owed_len = s.owed_len := by
      by_cases hdue : now1 >= s.arp_due
      · rw [ite_eq_left hdue] at hs3
        have hdue' : (shadowLink s1).now >= (shadowLink s1).arp_due := hdue
        rw [ite_eq_left hdue']
        unfold Link.fail_due_arp at hs3 ⊢
        exact fail_due_arp_withMtu 1500#u32 now1 8 0#usize s1 s3 (by decide) rfl hs3
      · rw [ite_eq_right hdue] at hs3
        have hdue' : ¬ ((shadowLink s1).now >= (shadowLink s1).arp_due) := hdue
        rw [ite_eq_right hdue']
        rw [ok.injEq] at hs3; subst hs3
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hs3_comm.1, Std.bind_ok]
    by_cases h0 : s3.owed_up_len = 0#usize
    · have h0_sh : (shadowLink s3).owed_up_len = 0#usize := h0
      simp only [h0, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
      simp only [h0_sh, ↓reduceIte]
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, hs3_comm.2.1, hs3_comm.2.2.1, hs3_comm.2.2.2.1,
        hs3_comm.2.2.2.2.1, hs3_comm.2.2.2.2.2.1, hs3_comm.2.2.2.2.2.2⟩
    · have h0_sh : (shadowLink s3).owed_up_len ≠ 0#usize := h0
      simp only [h0, ↓reduceIte] at h
      simp only [h0_sh, ↓reduceIte]
      simp only [array_as_ref_eq, Std.bind_ok] at h ⊢
      obtain ⟨item, hitem, h⟩ := bind_ok_elim h
      rw [show Slice.index_usize (shadowLink s3).owed_up.to_slice (shadowLink s3).owed_up_start = ok item from hitem, Std.bind_ok]
      rw [up_capacity_withMtu]
      obtain ⟨cap, hcap, h⟩ := bind_ok_elim h; rw [hcap, Std.bind_ok]
      obtain ⟨i1, hi1, h⟩ := bind_ok_elim h
      rw [show after (shadowLink s3).owed_up_start cap = ok i1 from hi1, Std.bind_ok]
      obtain ⟨i2, hi2, h⟩ := bind_ok_elim h
      rw [show (shadowLink s3).owed_up_len - 1#usize = ok i2 from hi2, Std.bind_ok]
      cases item with
      | Address rep =>
        rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, hs3_comm.2.1, hs3_comm.2.2.1, hs3_comm.2.2.2.1,
          hs3_comm.2.2.2.2.1, hs3_comm.2.2.2.2.2.1, hs3_comm.2.2.2.2.2.2⟩
      | Parameters par =>
        rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, hs3_comm.2.1, hs3_comm.2.2.1, hs3_comm.2.2.2.1,
          hs3_comm.2.2.2.2.1, hs3_comm.2.2.2.2.2.1, hs3_comm.2.2.2.2.2.2⟩
      | Unreachable hop =>
        simp only [lift, Std.bind_ok] at h ⊢
        obtain ⟨sl, hsl, h⟩ := bind_ok_elim h; rw [hsl, Std.bind_ok]
        rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, hs3_comm.2.1, hs3_comm.2.2.1, hs3_comm.2.2.2.1,
          hs3_comm.2.2.2.2.1, hs3_comm.2.2.2.2.2.1, hs3_comm.2.2.2.2.2.2⟩
      | Unreachable4 hop =>
        simp only [lift, Std.bind_ok] at h ⊢
        obtain ⟨sl, hsl, h⟩ := bind_ok_elim h; rw [hsl, Std.bind_ok]
        rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, hs3_comm.2.1, hs3_comm.2.2.1, hs3_comm.2.2.2.1,
          hs3_comm.2.2.2.2.1, hs3_comm.2.2.2.2.2.1, hs3_comm.2.2.2.2.2.2⟩

theorem prepare_shadow_comm {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : DisabledV6EthInv c s q) (now : U64) :
    ∀ o s', linkLayer.prepare s now = ok (o, s') →
      linkLayer.prepare (shadowLink s) now = ok (o, shadowLink s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
  intro o s' h
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now = _ at h
  dsimp only [linkLayer]
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  obtain ⟨s1, hs1_def⟩ : ∃ s1 : ArrayLink, s1 = { s with now := now1 } := ⟨_, rfl⟩
  have hlt_max : now1.val < U64.max := by
    have hval := advance_now_val s now
    have h1 := inv.now_lt_max
    have h2 : min now.val (U64.max - 1) < U64.max := by have := u64_max_nat; omega
    change now1.val = _ at hval; omega
  have hnot_due : ¬ (s1.now >= s1.due) := by
    rw [hs1_def]; change ¬ (now1 >= s.due)
    rw [inv.nd_empty.due_max]
    intro hge
    have hge' : (core.num.U64.MAX).val ≤ now1.val := hge
    rw [u64_max_val] at hge'; omega
  have hpr : LinkEffect.PreparePrune Mem s1 s1.now s1 := by
    by_cases hpos : s1.owed_len > 0#usize
    · exact .owed hpos (prune_owed_noop hnot_due (by rw [hs1_def]; exact inv.shadow.owed_start_lt)
        (by rw [hs1_def]; exact inv.shadow.owed_len_le) (by rw [hs1_def]; exact inv.nd_empty.owed_no_nd))
    · exact .empty hpos
  have hpr_sh : LinkEffect.PreparePrune Mem (shadowLink s1) (shadowLink s1).now (shadowLink s1) := by
    by_cases hpos : s1.owed_len > 0#usize
    · exact .owed hpos (prune_owed_noop hnot_due (by rw [hs1_def]; exact inv.shadow.owed_start_lt)
        (by rw [hs1_def]; exact inv.shadow.owed_len_le) (by rw [hs1_def]; exact inv.nd_empty.owed_no_nd))
    · exact .empty hpos
  have hsettle : LinkEffect.PrepareSettle Mem s now s1 s1 s1 :=
    { advance := by rw [hs1_def]; exact advance_spec s now, timers := .early hnot_due, prune := hpr }
  have hsettle_sh : LinkEffect.PrepareSettle Mem (shadowLink s) now (shadowLink s1) (shadowLink s1) (shadowLink s1) :=
    { advance := by rw [hs1_def]; exact advance_spec (shadowLink s) now, timers := .early hnot_due, prune := hpr_sh }
  have hrun := (LinkEffect.prepare_effect Mem s now o s').mp h
  clear h
  by_cases hheld : LinkEffect.deferredAt s1.deferred s1.now = true
  · obtain ⟨rfl, held⟩ := hrun.held_of hsettle hheld
    rw [held.eq_of_not_due hnot_due]
    exact ⟨(LinkEffect.prepare_effect Mem (shadowLink s) now none (shadowLink s1)).mpr
        (.held hsettle_sh hheld (by
          by_cases hz : (shadowLink s1).owed_len = 0#usize
          · exact .idle hz hnot_due
          · exact .owed hz)),
      by rw [hs1_def], by rw [hs1_def], by rw [hs1_def], by rw [hs1_def], by rw [hs1_def], by rw [hs1_def]⟩
  have hdef : LinkEffect.deferredAt s1.deferred s1.now = false := by simpa using hheld
  by_cases h0 : s1.owed_len = 0#usize
  · have hreq_br := hrun.idle_of hsettle hdef h0 hnot_due
    clear hrun
    cases hreq_br with
    | quiet hlt =>
      exact ⟨(LinkEffect.prepare_effect Mem (shadowLink s) now none (shadowLink s')).mpr
          (.idle hsettle_sh hdef h0 hnot_due (.quiet hlt)),
        by rw [hs1_def], by rw [hs1_def], by rw [hs1_def],
        by rw [hs1_def], by rw [hs1_def], by rw [hs1_def]⟩
    | request hmed hreq =>
      obtain ⟨hreq', hd', hnd', hdue', ho', hos', hol'⟩ :=
        request_header_withMtu 1500#u32 s1 o s' hreq
      exact ⟨(LinkEffect.prepare_effect Mem (shadowLink s) now o (shadowLink s')).mpr
          (.idle hsettle_sh hdef h0 hnot_due (.request hmed hreq')),
        by rw [hd', hs1_def], by rw [hnd', hs1_def], by rw [hdue', hs1_def],
        by rw [ho', hs1_def], by rw [hos', hs1_def], by rw [hol', hs1_def]⟩
  · have start_lt : s1.owed_start.val < 8 := by rw [hs1_def]; exact inv.shadow.owed_start_lt
    obtain ⟨item, hitem, -⟩ := Library.ok_of_spec
      (Slice.index_usize_spec s1.owed.to_slice s1.owed_start
        (by simpa [Slice.length, Array.val_to_slice, s1.owed.property] using start_lt))
    obtain ⟨n_len, post_len⟩ := LinkLayerNdWire.owed_len_of_spec item
    obtain ⟨ho_eq, hs'_eq⟩ := hrun.owed_of hsettle hdef h0 (mem_owed_ref s1.owed) hitem post_len.run
    rw [← ho_eq, ← hs'_eq]
    exact ⟨(LinkEffect.prepare_effect Mem (shadowLink s) now _ (shadowLink s1)).mpr
        (.owed hsettle_sh hdef h0 (mem_owed_ref s1.owed) hitem post_len.run),
      by rw [hs1_def], by rw [hs1_def], by rw [hs1_def], by rw [hs1_def], by rw [hs1_def], by rw [hs1_def]⟩

theorem emit_shadow_comm_raw {s : ArrayLink}
    (hst : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8)
    (hown0 : s.nd.own_len = 0#usize)
    (hce : ∀ nb ∈ s.nd.cache.val, nb.address = 0#u128)
    (hsol : s.nd.solicit_at = core.num.U64.MAX)
    (hno_nd : ∀ out, Owed.Nd out ∉ ringElems s.owed.val s.owed_start.val s.owed_len.val 8)
    (now : U64) (out : Slice U8) :
    ∀ s' out', linkLayer.emit s now out = ok (s', out') →
      linkLayer.emit (shadowLink s) now out = ok (shadowLink s', out') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due := by
  intro s' out' h
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s now out = _ at h
  dsimp only [linkLayer]
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at h ⊢
  rw [advance_spec s now, Std.bind_ok] at h
  rw [advance_spec (shadowLink s) now, Std.bind_ok]
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hsh_s1 : { shadowLink s with now := if callNow now > (shadowLink s).now then callNow now else (shadowLink s).now } = shadowLink s1 := rfl
  rw [hsh_s1]
  by_cases h0 : s.owed_len = 0#usize
  · have h0_1 : s1.owed_len = 0#usize := h0
    have h0_sh : (shadowLink s1).owed_len = 0#usize := h0
    rw [ite_eq_left h0_1] at h
    rw [ite_eq_left h0_sh]
    have hnd_false : ∀ (st : ArrayLink), st.nd.own_len = 0#usize →
        (∀ nb ∈ st.nd.cache.val, nb.address = 0#u128) →
        st.nd.solicit_at = core.num.U64.MAX →
        discovery.Link.write_nd_ready Mem st st.now out = ok (false, st, out) := by
      intro st hown0' hce' hsol'
      obtain ⟨hdad, hns, hrs, -⟩ := nd_ready_idle_raw (now := st.now) hown0' hce' hsol'
      unfold discovery.Link.write_nd_ready
      rw [hdad, Std.bind_ok, ite_eq_right (by rw [hown0']; decide), hns, Std.bind_ok]
      have hcl : nd.Nd.cache_len Mem st.nd = ok 8#usize := by
        unfold nd.Nd.cache_len; simp only [array_as_ref_eq, Std.bind_ok]
        congr 1; exact UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, st.nd.cache.property])
      rw [hcl, Std.bind_ok, ite_eq_right (by decide), hrs, Std.bind_ok]
      rfl
    rw [hnd_false s1 hown0 hce hsol, Std.bind_ok] at h
    rw [hnd_false (shadowLink s1) hown0 hce hsol, Std.bind_ok]
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨hwr', hd', hnd', hdue', -⟩ := write_request_withMtu 1500#u32 s1 out s' out' h
    exact ⟨hwr', hd', hnd', hdue'⟩
  · have h0_1 : ¬ (s1.owed_len = 0#usize) := h0
    have h0_sh : ¬ ((shadowLink s1).owed_len = 0#usize) := h0
    rw [ite_eq_right h0_1] at h
    rw [ite_eq_right h0_sh]
    obtain ⟨owed, s2, hpop, h⟩ := bind_pair_ok_elim h
    obtain ⟨hpop', hd2, hnd2, hdue2⟩ := pop_owed_withMtu 1500#u32 s1 0#usize owed s2 hpop
    rw [hpop', Std.bind_ok]
    simp only [uncurry_apply_pair] at h ⊢
    have hpos : 0 < s1.owed_len.val := by
      have : s1.owed_len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e); omega
    obtain ⟨item0, s2_0, post_pop⟩ := pop_owed_spec s1 0#usize hst hlen hpos
    cases owed with
    | Nd out_nd =>
      exfalso
      have hmem : Owed.Nd out_nd ∈ ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8 := by
        obtain ⟨rfl, -⟩ := Prod.mk.inj (ok.injEq.mp (post_pop.run.symm.trans hpop))
        rw [post_pop.split]; simp
      exact hno_nd out_nd hmem
    | Arp arp =>
      dsimp only at h ⊢
      obtain ⟨out1, hwa, h⟩ := bind_ok_elim h
      rw [show Link.write_arp Mem (shadowLink s2) arp out = ok out1 from hwa, Std.bind_ok]
      rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, hd2, hnd2, hdue2⟩

theorem emit_shadow_comm {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : DisabledV6EthInv c s q) (now : U64) (out : Slice U8) :
    ∀ s' out', linkLayer.emit s now out = ok (s', out') →
      linkLayer.emit (shadowLink s) now out = ok (shadowLink s', out') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due :=
  emit_shadow_comm_raw (s := s) inv.shadow.owed_start_lt inv.shadow.owed_len_le inv.nd_empty.own_len_zero
    inv.nd_empty.cache_empty inv.nd_empty.solicit_at_max inv.nd_empty.owed_no_nd now out

theorem unsent_shadow_comm {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : DisabledV6EthInv c s q) (now : U64)
    (why : fictionet_interface_datagrams.SendRefusal) :
    ∀ s', linkLayer.unsent s now why = ok s' →
      linkLayer.unsent (shadowLink s) now why = ok (shadowLink s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due := by
  intro s' h
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s now why = _ at h
  dsimp only [linkLayer]
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent at h ⊢
  rw [advance_spec s now, Std.bind_ok] at h
  rw [advance_spec (shadowLink s) now, Std.bind_ok]
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hsh_s1 : { shadowLink s with now := if callNow now > (shadowLink s).now then callNow now else (shadowLink s).now } = shadowLink s1 := rfl
  rw [hsh_s1]
  by_cases h0 : s.owed_len = 0#usize
  · have h0_1 : s1.owed_len = 0#usize := h0
    have h0_sh : (shadowLink s1).owed_len = 0#usize := h0
    rw [ite_eq_left h0_1] at h
    rw [ite_eq_left h0_sh]
    have hne1 : NdEmpty s1 q := { inv.nd_empty with }
    have hne1_sh : NdEmpty (shadowLink s1) q :=
      { due_max := inv.nd_empty.due_max, own_len_zero := inv.nd_empty.own_len_zero,
        cache_empty := inv.nd_empty.cache_empty, routers_empty := inv.nd_empty.routers_empty,
        enabled_no := inv.nd_empty.enabled_no, solicit_at_max := inv.nd_empty.solicit_at_max,
        owed_no_nd := inv.nd_empty.owed_no_nd, q_own_nil := inv.nd_empty.q_own_nil,
        q_dups_nil := inv.nd_empty.q_dups_nil, q_cache_none := inv.nd_empty.q_cache_none,
        q_routers_none := inv.nd_empty.q_routers_none, q_owedNa_nil := inv.nd_empty.q_owedNa_nil,
        q_owedNs_nil := inv.nd_empty.q_owedNs_nil, q_enabled_none := inv.nd_empty.q_enabled_none,
        q_rs_nil := inv.nd_empty.q_rs_nil }
    have hdad : discovery.Link.ready_dad Mem s1 s1.now = ok 0#usize := ready_dad_zero hne1
    have hdad_sh : discovery.Link.ready_dad Mem (shadowLink s1) (shadowLink s1).now = ok 0#usize := ready_dad_zero hne1_sh
    rw [hdad, Std.bind_ok] at h
    rw [hdad_sh, Std.bind_ok]
    have hndad : ¬ (0#usize < s1.nd.own_len) := by rw [inv.nd_empty.own_len_zero]; decide
    have hndad_sh : ¬ (0#usize < (shadowLink s1).nd.own_len) := hndad
    rw [ite_eq_right hndad] at h
    rw [ite_eq_right hndad_sh]
    unfold Link.drop_unsent at h ⊢
    rw [ite_eq_left h0_1] at h
    rw [ite_eq_left h0_sh]
    have hnd0 : discovery.Link.nd_ready_len Mem s1 s1.now = ok 0#usize := nd_ready_len_zero hne1
    have hnd0_sh : discovery.Link.nd_ready_len Mem (shadowLink s1) (shadowLink s1).now = ok 0#usize := nd_ready_len_zero hne1_sh
    rw [hnd0, Std.bind_ok] at h
    rw [hnd0_sh, Std.bind_ok]
    simp only [show ¬ (0#usize > 0#usize) by decide, ↓reduceIte] at h ⊢
    obtain ⟨o_rh, s2, hrh, h⟩ := bind_pair_ok_elim h
    obtain ⟨hrh', hd2, hnd2, hdue2, ho2, hos2, hol2⟩ :=
      request_header_withMtu 1500#u32 s1 o_rh s2 hrh
    rw [hrh', Std.bind_ok]
    simp only [uncurry_apply_pair] at h ⊢
    cases o_rh with
    | none =>
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h ⊢
      subst h; exact ⟨rfl, hd2, hnd2, hdue2⟩
    | some hd =>
      simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, lift, Std.bind_ok] at h ⊢
      by_cases hle_buf : MIN_FRAME ≤ (Array.repeat 96#usize 0#u8).to_slice.len
      · simp only [hle_buf, ↓reduceIte] at h ⊢
        obtain ⟨⟨scr, bk⟩, hscr, h⟩ := bind_ok_elim h
        rw [hscr, Std.bind_ok]; simp only [uncurry_apply_pair] at h ⊢
        obtain ⟨s3, out3, hemit, h⟩ := bind_pair_ok_elim h
        simp only [ok.injEq] at h; subst h
        obtain ⟨hemit', hd3, hnd3, hdue3⟩ :=
          emit_shadow_comm_raw (s := s2)
            (by rw [hos2]; exact inv.shadow.owed_start_lt)
            (by rw [hol2]; exact inv.shadow.owed_len_le)
            (by rw [hnd2]; exact inv.nd_empty.own_len_zero)
            (by rw [hnd2]; exact inv.nd_empty.cache_empty)
            (by rw [hnd2]; exact inv.nd_empty.solicit_at_max)
            (by rw [ho2, hos2, hol2]; exact inv.nd_empty.owed_no_nd)
            s1.now scr s3 out3 hemit
        have hemit'' : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem (shadowLink s2) (shadowLink s1).now scr = ok (shadowLink s3, out3) := hemit'
        rw [hemit'', Std.bind_ok]
        exact ⟨rfl, hd3.trans hd2, hnd3.trans hnd2, hdue3.trans hdue2⟩
      · simp only [hle_buf, ↓reduceIte, ok.injEq] at h ⊢; subst h; exact ⟨rfl, hd2, hnd2, hdue2⟩
  · have h0_1 : ¬ (s1.owed_len = 0#usize) := h0
    have h0_sh : ¬ ((shadowLink s1).owed_len = 0#usize) := h0
    rw [ite_eq_right h0_1] at h
    rw [ite_eq_right h0_sh]
    unfold Link.drop_unsent at h ⊢
    rw [ite_eq_right h0_1] at h
    rw [ite_eq_right h0_sh]
    simp only [array_as_ref_eq, Std.bind_ok, lift] at h ⊢
    obtain ⟨it, hit, h⟩ := bind_ok_elim h
    rw [show (shadowLink s1).owed.to_slice.index_usize (shadowLink s1).owed_start = ok it from hit, Std.bind_ok]
    obtain ⟨len, hlen, h⟩ := bind_ok_elim h; rw [hlen, Std.bind_ok]
    by_cases hle_buf : len ≤ (Array.repeat 96#usize 0#u8).to_slice.len
    · simp only [hle_buf, ↓reduceIte] at h ⊢
      obtain ⟨⟨scr, bk⟩, hscr, h⟩ := bind_ok_elim h
      rw [hscr, Std.bind_ok]; simp only [uncurry_apply_pair] at h ⊢
      obtain ⟨s2, out2, hemit, h⟩ := bind_pair_ok_elim h
      simp only [ok.injEq] at h; subst h
      obtain ⟨hemit', hd2, hnd2, hdue2⟩ :=
        emit_shadow_comm_raw (s := s1)
          inv.shadow.owed_start_lt inv.shadow.owed_len_le inv.nd_empty.own_len_zero
          inv.nd_empty.cache_empty inv.nd_empty.solicit_at_max inv.nd_empty.owed_no_nd
          s1.now scr s2 out2 hemit
      have hemit'' : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem (shadowLink s1) (shadowLink s1).now scr = ok (shadowLink s2, out2) := hemit'
      rw [hemit'', Std.bind_ok]
      exact ⟨rfl, hd2, hnd2, hdue2⟩
    · simp only [hle_buf, ↓reduceIte, ok.injEq] at h ⊢; subst h
      exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Section 6: `MeetsRfc` obligations for `DisabledV6EthRel` -/

/-- The disabled invariant with the deferral mark set or cleared: only the
shadow's `deferred_le` reads it. -/
theorem DisabledV6EthInv.mark {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : DisabledV6EthInv c s q) (d : When)
    (sh : StateInv (shadowCfg c) (shadowLink { s with deferred := d }) (shadowState q)) :
    DisabledV6EthInv c { s with deferred := d } q where
  device_mtu_eq := inv.device_mtu_eq
  station_device_mtu_eq := inv.station_device_mtu_eq
  device_mtu_lt := inv.device_mtu_lt
  s_link_mtu := inv.s_link_mtu
  q_link_mtu := inv.q_link_mtu
  q_ipv6_disabled := inv.q_ipv6_disabled
  q_missed_false := inv.q_missed_false
  now_lt_max := inv.now_lt_max
  nd_empty := { inv.nd_empty with }
  shadow := sh
  cap := inv.cap
  fresh := inv.fresh

/-- Helper: rebuild `DisabledV6EthInv` after an ARP-only transition from `(s, q)` to `(s', q')`. -/
private theorem mk_disabled_inv {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q q' : _root_.Link.Calls.State}
    (inv : DisabledV6EthInv c s q)
    (hd : s'.device_mtu = s.device_mtu) (hnd : s'.nd = s.nd) (hdue : s'.due = s.due)
    (hnow_lt : s'.now.val < U64.max)
    (hno_nd : ∀ out, Owed.Nd out ∉ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)
    (hq_mtu : q'.nd.vars.linkMtu = s.device_mtu.val)
    (hq_dis : q'.nd.ipv6Disabled = true) (hq_miss : q'.nd.missedDeadline = false)
    (hq_own : q'.nd.own = []) (hq_dups : q'.dups = [])
    (hq_cache : ∀ a, q'.nd.cache a = none) (hq_routers : ∀ a, q'.nd.routers a = none)
    (hq_ona : q'.nd.owedNa = []) (hq_ons : q'.nd.owedNs = [])
    (hq_en : q'.nd.enabled = none) (hq_rs : q'.nd.rs = [])
    (hsh : StateInv (shadowCfg c) (shadowLink s') (shadowState q'))
    (hcap : ResolutionCapacity (shadowLink s'))
    (hfresh : ∀ ea ∈ q'.arp.table, q'.arp.clock < ea.2 + c.station.timeout) :
    DisabledV6EthInv c s' q' :=
  { device_mtu_eq := by rw [hd]; exact inv.device_mtu_eq
    station_device_mtu_eq := by rw [hd]; exact inv.station_device_mtu_eq
    device_mtu_lt := by rw [hd]; exact inv.device_mtu_lt
    s_link_mtu := by rw [hd, hnd]; exact inv.s_link_mtu
    q_link_mtu := by rw [hd]; exact hq_mtu
    q_ipv6_disabled := hq_dis
    q_missed_false := hq_miss
    now_lt_max := hnow_lt
    nd_empty :=
      { due_max := by rw [hdue]; exact inv.nd_empty.due_max
        own_len_zero := by rw [hnd]; exact inv.nd_empty.own_len_zero
        cache_empty := by rw [hnd]; exact inv.nd_empty.cache_empty
        routers_empty := by rw [hnd]; exact inv.nd_empty.routers_empty
        enabled_no := by rw [hnd]; exact inv.nd_empty.enabled_no
        solicit_at_max := by rw [hnd]; exact inv.nd_empty.solicit_at_max
        owed_no_nd := hno_nd
        q_own_nil := hq_own
        q_dups_nil := hq_dups
        q_cache_none := hq_cache
        q_routers_none := hq_routers
        q_owedNa_nil := hq_ona
        q_owedNs_nil := hq_ons
        q_enabled_none := hq_en
        q_rs_nil := hq_rs }
    shadow := hsh
    cap := hcap
    fresh := hfresh }

private theorem disabled_kept_extend {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {l es : List _root_.Link.Calls.Ev}
    {h xs : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)}
    (hrun : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c) (_root_.Link.Calls.Step c) l q)
    (hes : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hkept : Machines.Calls.Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading l h)
    (hb : es.flatMap (_root_.Link.Calls.rfc c).below = Machines.Calls.tookBelow _root_.Link.Calls.linkReading h xs)
    (ha : es.flatMap (_root_.Link.Calls.rfc c).above = Machines.Calls.tookAbove _root_.Link.Calls.linkReading h xs)
    (hu : List.Forall₂ _root_.Link.Calls.linkReading.up (Machines.Calls.ups xs) (es.flatMap (_root_.Link.Calls.rfc c).up))
    (hd : List.Forall₂ _root_.Link.Calls.linkReading.down (Machines.Calls.downs xs) (es.flatMap (_root_.Link.Calls.rfc c).down)) :
    Machines.Calls.Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading (l ++ es) (h ++ xs) := by
  rw [← linkReading_eq_core] at hkept hb ha hu hd ⊢
  exact kept_extend hrun hes hkept hb ha hu hd

private theorem disabled_refused {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {l : List _root_.Link.Calls.Ev} {h} (now : U64) (why : fictionet_interface_packets.Taken)
    (hrel : DisabledV6EthRel c s l h) :
    ∃ s'' es', linkTakes.refused s now why = ok s'' ∧
      DisabledV6EthRel c s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es' ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es'
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
  obtain ⟨q, hrun, hkept, inv⟩ := hrel
  have hst : _root_.Link.Calls.Step c q (.station .taken) q :=
    LinkStep.station_iff.mpr ⟨q.arp, q.nd.missedDeadline,
      { station := rfl, missed := rfl, next := by cases q; rfl, ip_not_nd := fun _ _ _ hc => (by cases hc), medium := Or.inl rfl }⟩
  have hrun' := runs_append hrun (runs_single hst)
  have hkept' := disabled_kept_extend hrun (runs_single hst) hkept
    (xs := [.above (.refusal why)])
    (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
    (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
  exact ⟨s, [.station .taken], rfl, ⟨q, hrun', hkept', inv⟩,
    fun e he => by simp at he; subst he; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
    disabled_onTime hrun' inv _ _⟩

private theorem arpFailureScan_ring {now : U64} {idx : Nat} {s final : ArrayLink} {failed : List U32}
    (scan : ArpFailureScan now idx s final failed) :
    ringElems final.owed_up.val final.owed_up_start.val final.owed_up_len.val 32 =
      ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32 ++
        failed.map OwedUp.Unreachable4 := by
  induction scan with
  | done _ => simp
  | skip _ _ _ ih => exact ih
  | expire step _ ih =>
    rw [ih, step.queue, List.append_assoc]; rfl

/-- `MeetsRfc.pull` for `DisabledV6EthRel`. -/
theorem disabled_pull {c : _root_.Link.Calls.Config} {s l h} (now : U64)
    (hrel : DisabledV6EthRel c s l h) :
    ∃ p s' es, linkTakes.pull s now = ok (p, s') ∧
      DisabledV6EthRel c s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
      ∀ x, p = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
        DisabledV6EthRel c s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
          ((_root_.Link.Calls.rfc c).clock (l ++ es) now) ((_root_.Link.Calls.rfc c).clock (l ++ es) now) := by
  obtain ⟨q, hrun, hkept, inv⟩ := hrel
  by_cases hfast : ((s.owed_up_len = 0#usize) && (now < s.due)) = true
  · refine ⟨.Nothing, s, [], ?_, ⟨q, by simpa using hrun, by simpa [Machines.Calls.pulled] using hkept, inv⟩,
      by simp [Machines.Rfc.At], disabled_onTime (es := []) (by simpa using hrun) inv _ _,
      fun _ hc => by cases hc⟩
    change Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = _
    unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
    simp only [hfast, ↓reduceIte]
  · have hfast_f : ((s.owed_up_len = 0#usize) && (now < s.due)) = false := Bool.eq_false_iff.mpr hfast
    obtain ⟨es_t, q1, hadv, hnow1_val, hle, hlt_max, hrun_t, hsil_t, hclk1, hnd1, hdups1, inv1⟩ :=
      disabled_tick inv now
    let now1 : U64 := if callNow now > s.now then callNow now else s.now
    let s1 : ArrayLink := { s with now := now1 }
    have hclk_eq := disabled_clock_eq_max hrun inv now
    have hnot_due : ¬ (now1 >= s1.due) := by
      change ¬ (now1 >= s.due)
      rw [inv.nd_empty.due_max]
      intro hge
      have hge' : (core.num.U64.MAX).val ≤ now1.val := hge
      have hlt' : now1.val < U64.max := hlt_max
      rw [u64_max_val] at hge'; omega
    -- Step 2: optional `fail_due_arp` scan
    obtain ⟨s2, es_a, q2, hscan_real, hrun_a, hsil_a, hd2, hnd2, hdue2, hnow2, ho2, hos2, hol2, inv2⟩ :
        ∃ s2 es_a q2,
          (if now1 >= s1.arp_due then Link.fail_due_arp Mem s1 now1 else ok s1) = ok s2 ∧
          Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) es_a q2 ∧
          (∀ e ∈ es_a, (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
            (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
            ((_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some now1.val)) ∧
          s2.device_mtu = s1.device_mtu ∧ s2.nd = s1.nd ∧ s2.due = s1.due ∧ s2.now = now1 ∧
          s2.owed = s1.owed ∧ s2.owed_start = s1.owed_start ∧ s2.owed_len = s1.owed_len ∧
          DisabledV6EthInv c s2 q2 := by
      by_cases harp : now1 >= s1.arp_due
      · obtain ⟨s2, failed, hread, trace⟩ := fail_due_arp_read s1 now1 inv1.shadow.owed_up_start_lt inv1.shadow.owed_up_len_le
        obtain ⟨hread_sh, hd2, hnd2, hdue2, ho2, hos2, hol2⟩ :=
          fail_due_arp_withMtu 1500#u32 now1 8 0#usize s1 s2 (by decide) rfl hread
        obtain ⟨s2_sh, failed_sh, hread_sh2, trace_sh⟩ :=
          fail_due_arp_read (shadowLink s1) now1 inv1.shadow.owed_up_start_lt inv1.shadow.owed_up_len_le
        have hs2_sh_eq : s2_sh = shadowLink s2 := ok.injEq.mp (hread_sh2.symm.trans hread_sh)
        subst hs2_sh_eq
        obtain ⟨es_sh, q_sh2, post_a⟩ := arp_failure_scan_runs trace_sh inv1.shadow rfl
        have hring_sh := arpFailureScan_ring trace_sh
        have hou_v4 : ∀ u ∈ q_sh2.nd.owedUp.drop q1.nd.owedUp.length, ∃ nh, u = .unreachable nh ∧ nh.length = 4 := by
          intro u hu
          have hq1_ou : q1.nd.owedUp = (ringElems (shadowLink s1).owed_up.val (shadowLink s1).owed_up_start.val (shadowLink s1).owed_up_len.val 32).map readOwedUp :=
            inv1.shadow.owed_up_eq
          rw [post_a.inv.owed_up_eq, hring_sh, List.map_append, hq1_ou, List.drop_left] at hu
          rw [List.mem_map] at hu
          obtain ⟨item, hmem_i, rfl⟩ := hu
          rw [List.mem_map] at hmem_i
          obtain ⟨addr, -, rfl⟩ := hmem_i
          exact ⟨bytes4 addr, rfl, by simp [bytes4]⟩
        obtain ⟨es_a, hrun_a, hba, haa, hua, hda, hta⟩ :=
          project_arp_runs (c := c) inv1.shadow.bareIp_false inv1.q_ipv6_disabled inv1.q_missed_false
            (List.flatMap_eq_nil_iff.mpr fun e he => (post_a.silent e he).above_nil)
            (List.flatMap_eq_nil_iff.mpr fun e he => (post_a.silent e he).up_nil)
            (fun e he => Or.inl (post_a.silent e he).below_nil)
            (fun e he => Or.inl (post_a.silent e he).down_nil)
            hou_v4 post_a.runs
        let q2 : _root_.Link.Calls.State := { q_sh2 with nd := { q1.nd with owedUp := q_sh2.nd.owedUp } }
        have hnow2 : s2.now = now1 := by
          have := congrArg (·.now) post_a.frame; exact this
        have hsh2 : StateInv (shadowCfg c) (shadowLink s2) (shadowState q2) := by
          have hsh_eq : shadowState q2 = { q_sh2 with nd := { (shadowState q1).nd with owedUp := q_sh2.nd.owedUp } } := rfl
          rw [hsh_eq]
          exact stateInv_replace_nd inv1.shadow post_a.inv
            (by dsimp [shadowLink, withMtu]; rw [hnd2])
            (by dsimp [shadowLink, withMtu]; exact hnow2)
            (by dsimp [shadowLink, withMtu]; rw [ho2, hos2, hol2]; exact inv1.nd_empty.owed_no_nd)
            inv1.nd_empty.q_owedNa_nil
            (LinkLayerProgress.runs_keeps_deferrals post_a.runs
              (LinkLayerProgress.no_deferred_of_below_nil fun e he => (post_a.silent e he).below_nil))
        have hcap2 : ResolutionCapacity (shadowLink s2) :=
          trace_sh.preserves_capacity inv1.cap
        have hdups2 : q2.dups = [] := by
          cases hd : q_sh2.dups with
          | nil => rfl
          | cons x _ =>
            exfalso
            obtain ⟨o, ho, -⟩ := (post_a.inv.dups_mem x.1).mp ⟨x.2, by rw [hd]; exact List.mem_cons_self⟩
            have htake : (shadowLink s2).nd.own.val.take (shadowLink s2).nd.own_len.val = [] := by
              change s2.nd.own.val.take s2.nd.own_len.val = []
              rw [hnd2, inv1.nd_empty.own_len_zero]; rfl
            rw [htake] at ho; cases ho
        -- Flush any newly expired ARP entries (none exist since clock didn't move, so fresh follows from `post_a.inv`)
        obtain ⟨es_f, q2', hrun_f, hsil_f, hclk_f, hfresh_f, hsh2', hnd_f, hdups_f⟩ :=
          disabled_flush_arp hsh2 inv1.q_ipv6_disabled inv1.q_missed_false (by rw [hd2]; exact inv1.q_link_mtu)
            { inv1.nd_empty with
              due_max := by rw [hdue2]; exact inv1.nd_empty.due_max
              own_len_zero := by rw [hnd2]; exact inv1.nd_empty.own_len_zero
              cache_empty := by rw [hnd2]; exact inv1.nd_empty.cache_empty
              routers_empty := by rw [hnd2]; exact inv1.nd_empty.routers_empty
              enabled_no := by rw [hnd2]; exact inv1.nd_empty.enabled_no
              solicit_at_max := by rw [hnd2]; exact inv1.nd_empty.solicit_at_max
              owed_no_nd := by rw [ho2, hos2, hol2]; exact inv1.nd_empty.owed_no_nd
              q_dups_nil := hdups2 }
        have inv2 : DisabledV6EthInv c s2 q2' :=
          mk_disabled_inv inv1 hd2 hnd2 hdue2 (by rw [hnow2]; exact hlt_max)
            (by rw [ho2, hos2, hol2]; exact inv1.nd_empty.owed_no_nd)
            (by rw [hnd_f]; exact inv1.q_link_mtu)
            (by rw [hnd_f]; exact inv1.q_ipv6_disabled)
            (by rw [hnd_f]; exact inv1.q_missed_false)
            (by rw [hnd_f]; exact inv1.nd_empty.q_own_nil)
            (by rw [hdups_f]; exact hdups2)
            (by rw [hnd_f]; exact inv1.nd_empty.q_cache_none)
            (by rw [hnd_f]; exact inv1.nd_empty.q_routers_none)
            (by rw [hnd_f]; exact inv1.nd_empty.q_owedNa_nil)
            (by rw [hnd_f]; exact inv1.nd_empty.q_owedNs_nil)
            (by rw [hnd_f]; exact inv1.nd_empty.q_enabled_none)
            (by rw [hnd_f]; exact inv1.nd_empty.q_rs_nil)
            hsh2' hcap2 hfresh_f
        refine ⟨s2, es_a ++ es_f, q2', by rw [ite_eq_left harp]; exact hread, runs_append hrun_a hrun_f,
          fun e he => ?_, hd2, hnd2, hdue2, hnow2, ho2, hos2, hol2, inv2⟩
        rcases List.mem_append.mp he with h1 | h2
        · obtain ⟨e0, he0, hte0⟩ := hta e h1
          exact ⟨List.flatMap_eq_nil_iff.mp (hba.trans (List.flatMap_eq_nil_iff.mpr fun x hx => (post_a.silent x hx).below_nil)) e h1,
            List.flatMap_eq_nil_iff.mp haa e h1,
            List.flatMap_eq_nil_iff.mp hua e h1,
            List.flatMap_eq_nil_iff.mp (hda.trans (List.flatMap_eq_nil_iff.mpr fun x hx => (post_a.silent x hx).down_nil)) e h1,
            by rw [hte0]; exact (post_a.silent e0 he0).time_eq⟩
        · have hs := hsil_f e h2
          have hclk2 : q2.arp.clock = now1.val := by
            have hce2 : q2.arp.clock = s2.now.val := hsh2.clock_eq
            rw [hnow2] at hce2; exact hce2
          exact ⟨hs.below_nil, hs.above_nil, hs.up_nil, hs.down_nil, Or.inr (by rw [← hclk2]; exact hs.time_eq)⟩
      · exact ⟨s1, [], q1, ite_eq_right harp, .nil rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, inv1⟩
    let es_pre := es_t ++ es_a
    have hrun_pre := runs_append hrun_t hrun_a
    have hsil_pre : ∀ e ∈ es_pre, (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
        (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
        ((_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some now1.val) := by
      intro e he
      rcases List.mem_append.mp he with h1 | h2
      · exact hsil_t e h1
      · exact hsil_a e h2
    have hb_pre : es_pre.flatMap (_root_.Link.Calls.rfc c).below = [] :=
      List.flatMap_eq_nil_iff.mpr fun e he => (hsil_pre e he).1
    have ha_pre : es_pre.flatMap (_root_.Link.Calls.rfc c).above = [] :=
      List.flatMap_eq_nil_iff.mpr fun e he => (hsil_pre e he).2.1
    have hu_pre : es_pre.flatMap (_root_.Link.Calls.rfc c).up = [] :=
      List.flatMap_eq_nil_iff.mpr fun e he => (hsil_pre e he).2.2.1
    have hd_pre : es_pre.flatMap (_root_.Link.Calls.rfc c).down = [] :=
      List.flatMap_eq_nil_iff.mpr fun e he => (hsil_pre e he).2.2.2.1
    have hpo_step : linkTakes.pull s now =
        ((if s2.owed_up_len = 0#usize then ok (.Nothing, s2)
         else do
           let item ← Slice.index_usize s2.owed_up.to_slice s2.owed_up_start
           let cap ← Link.up_capacity Mem s2
           let i ← after s2.owed_up_start cap
           let i1 ← s2.owed_up_len - 1#usize
           match item with
           | OwedUp.Address report => ok (.Up (.Address report), { s2 with owed_up_start := i, owed_up_len := i1 })
           | OwedUp.Parameters params => ok (.Up (.Parameters params), { s2 with owed_up_start := i, owed_up_len := i1 })
           | OwedUp.Unreachable hop => do
             let a ← lift (core.num.U128.to_be_bytes hop)
             let sl ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET ()
             ok (.Up (.Unreachable { next_hop := .V6 a, packet := sl }), { s2 with owed_up_start := i, owed_up_len := i1 })
           | OwedUp.Unreachable4 hop => do
             let a ← lift (core.num.U32.to_be_bytes hop)
             let sl ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET ()
             ok (.Up (.Unreachable { next_hop := .V4 a, packet := sl }), { s2 with owed_up_start := i, owed_up_len := i1 }))
          : Result (fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8)) × ArrayLink)) := by
      change Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = _
      unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      simp only [hfast_f, Bool.false_eq_true, ↓reduceIte]
      unfold Link.pull_owed
      rw [hadv, Std.bind_ok]
      have hnd' : ¬ (s1.now >= s1.due) := hnot_due
      rw [ite_eq_right hnd', Std.bind_ok]
      change (do let self3 ← (if now1 ≥ s1.arp_due then Link.fail_due_arp Mem s1 now1 else ok s1); _) = _
      rw [hscan_real, bind_tc_ok]
      split
      · rfl
      · simp only [array_as_ref_eq, Std.bind_ok]; rfl
    by_cases h0 : s2.owed_up_len = 0#usize
    · have hpull : linkTakes.pull s now = ok (.Nothing, s2) := by
        rw [hpo_step, ite_eq_left h0]
      have hrun2 := runs_append hrun hrun_pre
      have hkept2 := disabled_kept_extend hrun hrun_pre hkept (xs := Machines.Calls.pulled .Nothing)
        (by rw [hb_pre]; rfl)
        (by rw [ha_pre]; rfl)
        (by rw [hu_pre]; exact List.Forall₂.nil)
        (by rw [hd_pre]; exact List.Forall₂.nil)
      refine ⟨.Nothing, s2, es_pre, hpull, ⟨q2, hrun2, hkept2, inv2⟩,
        fun e he t' ht' => by
          rw [hclk_eq, ← hnow1_val]
          rcases (hsil_pre e he).2.2.2.2 with hnone | hsome
          · rw [hnone] at ht'; cases ht'
          · rw [hsome] at ht'; exact Option.some.inj ht'.symm,
        disabled_onTime hrun2 inv2 _ _, fun _ hc => by cases hc⟩
    · have hpos : 0 < s2.owed_up_len.val := by
        have : s2.owed_up_len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e); omega
      have hst_lt : s2.owed_up_start.val < 32 := inv2.shadow.owed_up_start_lt
      have hcap_32 : (32#usize).val = 32 := rfl
      obtain ⟨item, hitem, hitem_v⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s2.owed_up.to_slice s2.owed_up_start
          (by simp [Slice.length, Array.val_to_slice, s2.owed_up.property]; scalar_tac))
      simp only [Array.val_to_slice] at hitem_v
      obtain ⟨nxt, hnxt, hnxt_v⟩ := after_spec s2.owed_up_start 32#usize (by omega) (by scalar_tac)
      obtain ⟨len1, hlen1, hlen1_v⟩ := LinkStationSend.ok_of_spec
        (Usize.sub_spec (x := s2.owed_up_len) (y := 1#usize) (by scalar_tac))
      let s3 : ArrayLink := { s2 with owed_up_start := nxt, owed_up_len := len1 }
      have hring_pop :
          ringElems s2.owed_up.val s2.owed_up_start.val s2.owed_up_len.val 32 =
            item :: ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val 32 := by
        have hl_eq : s2.owed_up_len.val = len1.val + 1 := by scalar_tac
        have hst_mod : s2.owed_up_start.val % 32 = s2.owed_up_start.val := Nat.mod_eq_of_lt hst_lt
        have hnxt_eq : nxt.val = (s2.owed_up_start.val + 1) % 32 := by rw [hnxt_v, hcap_32]
        rw [hl_eq, ringElems_pop s2.owed_up.val s2.owed_up_start.val len1.val 32 (by omega)]
        simp only [s3, hnxt_eq, hst_mod]
        congr 1
        rw [LinkStationSend.getD_eq _ _ _ (by rw [s2.owed_up.property]; exact hst_lt)]
        exact hitem_v.symm
      have hq2_up : q2.nd.owedUp = readOwedUp item ::
          (ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val 32).map readOwedUp := by
        have h_ou : q2.nd.owedUp = (ringElems s2.owed_up.val s2.owed_up_start.val s2.owed_up_len.val 32).map readOwedUp :=
          inv2.shadow.owed_up_eq
        rw [h_ou, hring_pop, List.map_cons]
      let q3 : _root_.Link.Calls.State :=
        { q2 with nd := { q2.nd with owedUp :=
            (ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val 32).map readOwedUp } }
      have hstep3 : _root_.Link.Calls.Step c q2 (.up (readOwedUp item)) q3 :=
        ⟨[], _, hq2_up, rfl⟩
      have hsh3 : StateInv (shadowCfg c) (shadowLink s3) (shadowState q3) :=
        (LinkStateFrame.inv_frame inv2.shadow [.owedUpStart, .owedUpLen] [.ndOwedUp]
          (by frame_same)
          (by frame_same)
          (by
            state_frame_rest
            case owedUpStartLt =>
              simp [s3, shadowLink, withMtu, hnxt_v, hcap_32]; exact Nat.mod_lt _ (by decide)
            case owedUpLenLe =>
              have hle2 : s2.owed_up_len.val ≤ 32 := inv2.shadow.owed_up_len_le
              change len1.val ≤ 32; omega
            case owedUpEq => rfl))
      have hcap3 : ResolutionCapacity (shadowLink s3) :=
        inv2.cap.frame rfl rfl (by change len1.val ≤ s2.owed_up_len.val; omega)
      have inv3 : DisabledV6EthInv c s3 q3 :=
        mk_disabled_inv inv2 rfl rfl rfl (by change s2.now.val < U64.max; rw [hnow2]; exact hlt_max)
          inv2.nd_empty.owed_no_nd inv2.q_link_mtu inv2.q_ipv6_disabled inv2.q_missed_false
          inv2.nd_empty.q_own_nil inv2.nd_empty.q_dups_nil inv2.nd_empty.q_cache_none
          inv2.nd_empty.q_routers_none inv2.nd_empty.q_owedNa_nil inv2.nd_empty.q_owedNs_nil
          inv2.nd_empty.q_enabled_none inv2.nd_empty.q_rs_nil hsh3 hcap3 inv2.fresh
      have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
          (es_pre ++ [.up (readOwedUp item)]) q3 :=
        .snoc hrun_pre hstep3
      have hrun3 := runs_append hrun hrun_es
      have hat3 : (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now)
          (es_pre ++ [.up (readOwedUp item)]) := by
        intro e he t' ht'
        rw [hclk_eq, ← hnow1_val]
        rcases List.mem_append.mp he with h1 | h2
        · rcases (hsil_pre e h1).2.2.2.2 with hnone | hsome
          · rw [hnone] at ht'; cases ht'
          · rw [hsome] at ht'; exact Option.some.inj ht'.symm
        · simp at h2; subst h2; cases ht'
      have finish_up : ∀ (x : fictionet_interface_packets.ToIp (Slice U8)),
          linkTakes.pull s now = ok (.Up x, s3) →
          _root_.Link.Calls.linkReading.up (.record x) (readOwedUp item) →
          ∃ p s' es, linkTakes.pull s now = ok (p, s') ∧
            DisabledV6EthRel c s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
            ∀ x0, p = .Up x0 → ∀ why, True → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
              DisabledV6EthRel c s'' (l ++ es ++ es') (h ++ [.up (.record x0), .above (.refusal why)]) ∧
              (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
              Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
                ((_root_.Link.Calls.rfc c).clock (l ++ es) now) ((_root_.Link.Calls.rfc c).clock (l ++ es) now) := by
        intro x hpull hrel_up
        have hkept3 := disabled_kept_extend hrun hrun_es hkept (xs := Machines.Calls.pulled (.Up x))
          (by rw [List.flatMap_append, hb_pre]; rfl)
          (by rw [List.flatMap_append, ha_pre]; rfl)
          (by
            rw [List.flatMap_append, hu_pre, List.nil_append]
            exact List.Forall₂.cons hrel_up .nil)
          (by rw [List.flatMap_append, hd_pre]; exact List.Forall₂.nil)
        exact ⟨.Up x, s3, es_pre ++ [.up (readOwedUp item)], hpull, ⟨q3, hrun3, hkept3, inv3⟩,
          hat3, disabled_onTime hrun3 inv3 _ _,
          fun x0 hx0 why _ => by
            cases hx0
            simpa [Machines.Calls.pulled, List.append_assoc] using
              disabled_refused now why ⟨q3, hrun3, hkept3, inv3⟩⟩
      cases hitem_case : item with
      | Address rep =>
        apply finish_up (.Address rep)
        · rw [hpo_step, ite_eq_right h0]
          simp only [hitem, up_capacity_spec, hnxt, hlen1, hitem_case, Std.bind_ok]; rfl
        · rw [hitem_case]; rfl
      | Parameters par =>
        apply finish_up (.Parameters par)
        · rw [hpo_step, ite_eq_right h0]
          simp only [hitem, up_capacity_spec, hnxt, hlen1, hitem_case, Std.bind_ok]; rfl
        · rw [hitem_case]; rfl
      | Unreachable hop =>
        obtain ⟨sl, hsl⟩ : ∃ sl : Slice U8,
            core.array.Array.index
              (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
              EMPTY_PACKET () = ok sl :=
          ⟨EMPTY_PACKET.to_slice, rfl⟩
        apply finish_up (.Unreachable { next_hop := .V6 (core.num.U128.to_be_bytes hop), packet := sl })
        · rw [hpo_step, ite_eq_right h0]
          simp only [hitem, up_capacity_spec, hnxt, hlen1, hitem_case, Std.bind_ok, lift, hsl]; rfl
        · rw [hitem_case, readOwedUp]
          change _root_.Link.Calls.Up.unreachable (bytes16 hop) =
            _root_.Link.Calls.Up.unreachable (_root_.Link.Calls.linkAddressOf (.V6 (core.num.U128.to_be_bytes hop)))
          congr 1
          simp only [_root_.Link.Calls.linkAddressOf, bytes16, CodecMeaning.u128_to_be_bytes]
      | Unreachable4 hop =>
        obtain ⟨sl, hsl⟩ : ∃ sl : Slice U8,
            core.array.Array.index
              (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
              EMPTY_PACKET () = ok sl :=
          ⟨EMPTY_PACKET.to_slice, rfl⟩
        apply finish_up (.Unreachable { next_hop := .V4 (core.num.U32.to_be_bytes hop), packet := sl })
        · rw [hpo_step, ite_eq_right h0]
          simp only [hitem, up_capacity_spec, hnxt, hlen1, hitem_case, Std.bind_ok, lift, hsl]; rfl
        · rw [hitem_case, readOwedUp]
          change _root_.Link.Calls.Up.unreachable (bytes4 hop) =
            _root_.Link.Calls.Up.unreachable (_root_.Link.Calls.linkAddressOf (.V4 (core.num.U32.to_be_bytes hop)))
          congr 1
          exact (to_be_bytes4_eq hop).symm

/-- `MeetsRfc.want` for `DisabledV6EthRel`. -/
theorem disabled_want {c : _root_.Link.Calls.Config} {s l h} (now : U64)
    (rq : fictionet_interface_packets.Frame U32) (hrel : DisabledV6EthRel c s l h) :
    ∃ s' es, linkLayer.want s now rq = ok s' ∧
      DisabledV6EthRel c s' (l ++ es) h ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
  obtain ⟨q, hrun, hkept, inv⟩ := hrel
  obtain ⟨es_t, q1, hadv, hnow1_val, hle, hlt_max, hrun_t, hsil_t, hclk1, hnd1, hdups1, inv1⟩ :=
    disabled_tick inv now
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hclk_eq := disabled_clock_eq_max hrun inv now
  have hrun1 := runs_append hrun hrun_t
  have ht_b : es_t.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).1
  have ht_a : es_t.flatMap (_root_.Link.Calls.rfc c).above = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.1
  have ht_u : es_t.flatMap (_root_.Link.Calls.rfc c).up = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.1
  have ht_d : es_t.flatMap (_root_.Link.Calls.rfc c).down = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.2.1
  have hkept1 : Machines.Calls.Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading (l ++ es_t) h := by
    simpa using disabled_kept_extend hrun hrun_t hkept (xs := [])
      (by rw [ht_b]; rfl) (by rw [ht_a]; rfl) (by rw [ht_u]; exact List.Forall₂.nil) (by rw [ht_d]; exact List.Forall₂.nil)
  have hat1 : (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es_t := fun e he t' ht' => by
    rw [hclk_eq, ← hnow1_val]
    rcases (hsil_t e he).2.2.2.2 with hnone | hsome
    · rw [hnone] at ht'; cases ht'
    · rw [hsome] at ht'; exact Option.some.inj ht'.symm
  have hm_eth : s.medium = .Ethernet := inv.shadow.medium
  have hs_eth : { s with medium := Medium.Ethernet } = s := by
    cases s; simp only at hm_eth ⊢; rw [hm_eth]
  cases hhop : rq.next_hop with
  | V6 a =>
    have hwant : linkLayer.want s now rq = ok s1 := by
      change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s now rq = _
      unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      rw [hm_eth]
      simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hs_eth, hadv, Std.bind_ok, hhop, lift]
      unfold discovery.Link.resolve6
      obtain ⟨hmcast, -⟩ := LinkLayerNdCore.is_multicast_spec (core.num.U128.from_be_bytes a)
      rw [inv1.ipv6_disabled_true, Std.bind_ok, hmcast, Std.bind_ok]
      simp only [Bool.true_or, ↓reduceIte]; rfl
    exact ⟨s1, es_t, hwant, ⟨q1, hrun1, hkept1, inv1⟩, hat1, disabled_onTime hrun1 inv1 _ _⟩
  | V4 a =>
    let addr := core.num.U32.from_be_bytes a
    obtain ⟨s2_sh, post_r4⟩ := resolve4_spec inv1.shadow addr
    let s2 : ArrayLink := withMtu s.device_mtu s2_sh
    obtain ⟨hr4_real, hd2, hnd2, hdue2, ho2, hos2, hol2⟩ :=
      resolve4_withMtu s.device_mtu (shadowLink s1) s1.now addr s2_sh post_r4.run
    have hs1_eq : withMtu s.device_mtu (shadowLink s1) = s1 := withMtu_self inv1.s_link_mtu
    rw [hs1_eq] at hr4_real
    have hwant : linkLayer.want s now rq = ok s2 := by
      change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s now rq = _
      unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      rw [hm_eth]
      simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hs_eth, hadv, Std.bind_ok, hhop, lift]
      exact hr4_real
    have hsh_s2 : shadowLink s2 = s2_sh := by
      dsimp only [s2]; rw [shadowLink_withMtu]; dsimp only [shadowLink]
      have hdm : s2_sh.device_mtu = 1500#u32 := hd2
      rw [← hdm]; exact withMtu_self (by rw [hdm, hnd2]; rfl)
    have hnow2 : s2.now = s1.now := congrArg (·.now) post_r4.frame
    have hs2_nd : s2.nd = s1.nd := by
      have h1 : s2.nd = { s2_sh.nd with link_mtu := s.device_mtu } := rfl
      have h2 : (shadowLink s1).nd = { s.nd with link_mtu := 1500#u32 } := rfl
      rw [h1, hnd2, h2]
      have hlm : s.nd.link_mtu = s.device_mtu := inv.s_link_mtu
      dsimp only [s1]
      generalize s.nd = nd0 at hlm ⊢
      cases nd0; simp only at hlm ⊢; subst hlm; rfl
    have inv2 : DisabledV6EthInv c s2 q1 :=
      mk_disabled_inv inv1 rfl hs2_nd
        hdue2 (by rw [hnow2]; exact hlt_max)
        (by dsimp only [s2, withMtu]; rw [ho2, hos2, hol2]; exact inv1.nd_empty.owed_no_nd)
        inv1.q_link_mtu inv1.q_ipv6_disabled inv1.q_missed_false
        inv1.nd_empty.q_own_nil inv1.nd_empty.q_dups_nil inv1.nd_empty.q_cache_none
        inv1.nd_empty.q_routers_none inv1.nd_empty.q_owedNa_nil inv1.nd_empty.q_owedNs_nil
        inv1.nd_empty.q_enabled_none inv1.nd_empty.q_rs_nil
        (by rw [hsh_s2]; exact post_r4.inv)
        (by rw [hsh_s2]; exact LinkLayerResCap.resolve4_preserves_resolution_capacity inv1.cap post_r4.run)
        inv1.fresh
    exact ⟨s2, es_t, hwant, ⟨q1, hrun1, hkept1, inv2⟩, hat1, disabled_onTime hrun1 inv2 _ _⟩

/-- `MeetsRfc.call` for `DisabledV6EthRel`. -/
theorem disabled_call {c : _root_.Link.Calls.Config} {s l h} (now : U64)
    (call : fictionet_interface_packets.LinkCall) (hrel : DisabledV6EthRel c s l h) :
    ∃ x s' es, linkApi.call s now call = ok (x, s') ∧
      DisabledV6EthRel c s' (l ++ es) (h ++ [.above (.call call), .up (.answer x)]) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
  obtain ⟨q, hrun, hkept, inv⟩ := hrel
  obtain ⟨es_t, q1, hadv, hnow1_val, hle, hlt_max, hrun_t, hsil_t, hclk1, hnd1, hdups1, inv1⟩ :=
    disabled_tick inv now
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hclk_eq := disabled_clock_eq_max hrun inv now
  have hq1_at : q1.at now1.val = q1 := by
    cases q1 with | mk arp _ _ _ _ => cases arp; simp only at hclk1; subst hclk1; rfl
  have ht_b : es_t.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).1
  have ht_a : es_t.flatMap (_root_.Link.Calls.rfc c).above = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.1
  have ht_u : es_t.flatMap (_root_.Link.Calls.rfc c).up = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.1
  have ht_d : es_t.flatMap (_root_.Link.Calls.rfc c).down = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.2.1
  cases call with
  | Address4 rq =>
    obtain ⟨s2_sh, q2_sh, post_a4⟩ := address4_spec inv1.shadow rq
    let s2 : ArrayLink := withMtu s.device_mtu s2_sh
    obtain ⟨ha4_real, hd2, hnd2, hdue2, ho2, hos2, hol2⟩ :=
      address4_withMtu s.device_mtu (shadowLink s1) rq s2_sh post_a4.run
    have hs1_eq : withMtu s.device_mtu (shadowLink s1) = s1 := withMtu_self inv1.s_link_mtu
    rw [hs1_eq] at ha4_real
    have hsh_s2 : shadowLink s2 = s2_sh := by
      dsimp only [s2]; rw [shadowLink_withMtu]; dsimp only [shadowLink]
      have hdm : s2_sh.device_mtu = 1500#u32 := hd2
      rw [← hdm]; exact withMtu_self (by rw [hdm, hnd2]; rfl)
    obtain ⟨hstep2, hdis2, hmiss2, hmtu2, hown2, hdups2, hcache2, hrouters2, hona2, hons2, hen2, hrs2⟩ :=
      unshadow_address4 inv1 post_a4.step
    let q2 := unshadowState s.device_mtu.val q2_sh
    have hsh_q2 : shadowState q2 = q2_sh := shadowState_unshadowState hdis2 hmiss2 hmtu2
    have hnow2 : s2.now = s1.now := by
      have h1 := post_a4.inv.clock_eq
      have hst_a4 := post_a4.step
      have h2 : q2_sh.arp = q1.arp := by
        cases rq with
        | Install a => simp [_root_.Link.Calls.Step, readAddress4Request] at hst_a4; rw [hst_a4]; split <;> rfl
        | Withdraw a => simp [_root_.Link.Calls.Step, readAddress4Request] at hst_a4; rw [hst_a4]; rfl
      have h3 : s2_sh.now.val = s1.now.val := by rw [← h1, h2, hclk1]
      exact UScalar.eq_of_val_eq h3
    have hfresh2 : ∀ ea ∈ q2.arp.table, q2.arp.clock < ea.2 + c.station.timeout := by
      have hst_a4 := post_a4.step
      have h2 : q2.arp = q1.arp := by
        cases rq with
        | Install a => simp [_root_.Link.Calls.Step, readAddress4Request] at hst_a4; dsimp only [q2, unshadowState]; rw [hst_a4]; split <;> rfl
        | Withdraw a => simp [_root_.Link.Calls.Step, readAddress4Request] at hst_a4; dsimp only [q2, unshadowState]; rw [hst_a4]; rfl
      rw [h2]; exact inv1.fresh
    have hcap2 : ResolutionCapacity (shadowLink s2) := by
      rw [hsh_s2]
      have hnb_eq : s2_sh.neighbours = (shadowLink s1).neighbours ∧
          s2_sh.nd = (shadowLink s1).nd ∧ s2_sh.owed_up_len = (shadowLink s1).owed_up_len := by
        cases rq with
        | Install a =>
          have ha := post_a4.run; unfold Link.address4 at ha; dsimp only at ha
          obtain ⟨b, -, ha⟩ := bind_ok_elim ha
          by_cases hb : b = true
          · rw [ite_eq_left hb, ok.injEq] at ha; subst ha; exact ⟨rfl, rfl, rfl⟩
          · rw [ite_eq_right hb] at ha
            simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at ha
            by_cases hlt : (shadowLink s1).addresses_len < (shadowLink s1).addresses.to_slice.len
            · rw [ite_eq_left hlt] at ha
              obtain ⟨_, -, ha⟩ := bind_ok_elim ha; obtain ⟨_, -, ha⟩ := bind_ok_elim ha
              obtain ⟨_, -, ha⟩ := bind_ok_elim ha; rw [ok.injEq] at ha; subst ha; exact ⟨rfl, rfl, rfl⟩
            · rw [ite_eq_right hlt, ok.injEq] at ha; subst ha; exact ⟨rfl, rfl, rfl⟩
        | Withdraw a =>
          have ha := post_a4.run; unfold Link.address4 Link.withdraw4 at ha; dsimp only at ha
          obtain ⟨at', -, ha⟩ := bind_ok_elim ha
          by_cases hat : at' = (shadowLink s1).addresses_len
          · rw [ite_eq_left hat, ok.injEq] at ha; subst ha; exact ⟨rfl, rfl, rfl⟩
          · rw [ite_eq_right hat] at ha
            simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at ha
            obtain ⟨_, -, ha⟩ := bind_ok_elim ha; obtain ⟨_, -, ha⟩ := bind_ok_elim ha
            obtain ⟨_, -, ha⟩ := bind_ok_elim ha; obtain ⟨_, -, ha⟩ := bind_ok_elim ha
            rw [ok.injEq] at ha; subst ha; exact ⟨rfl, rfl, rfl⟩
      exact inv1.cap.frame hnb_eq.1 (congrArg (·.cache) hnb_eq.2.1) (by rw [hnb_eq.2.2])
    have hs2_nd : s2.nd = s1.nd := by
      have h1 : s2.nd = { s2_sh.nd with link_mtu := s.device_mtu } := rfl
      have h2 : (shadowLink s1).nd = { s.nd with link_mtu := 1500#u32 } := rfl
      rw [h1, hnd2, h2]
      have hlm : s.nd.link_mtu = s.device_mtu := inv.s_link_mtu
      dsimp only [s1]
      generalize s.nd = nd0 at hlm ⊢
      cases nd0; simp only at hlm ⊢; subst hlm; rfl
    have inv2 : DisabledV6EthInv c s2 q2 :=
      mk_disabled_inv inv1 rfl hs2_nd
        hdue2 (by rw [hnow2]; exact hlt_max)
        (by dsimp only [s2, withMtu]; rw [ho2, hos2, hol2]; exact inv1.nd_empty.owed_no_nd)
        rfl rfl rfl hown2 hdups2 hcache2 hrouters2 hona2 hons2 hen2 hrs2
        (by rw [hsh_s2, hsh_q2]; exact post_a4.inv) hcap2 hfresh2
    have hcall : linkApi.call s now (.Address4 rq) = ok (.Done, s2) := by
      change Link.call Mem s now (.Address4 rq) = _
      unfold Link.call; rw [hadv, Std.bind_ok]
      change (do let s2' ← Link.address4 Mem s1 rq; ok (fictionet_interface_packets.LinkAnswer.Done, s2')) = _
      rw [ha4_real, bind_tc_ok]
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
        (es_t ++ [.address4 (readAddress4Request rq)]) q2 := .snoc hrun_t hstep2
    have hrun2 := runs_append hrun hrun_es
    have hkept2 := disabled_kept_extend hrun hrun_es hkept
      (xs := [.above (.call (.Address4 rq)), .up (.answer fictionet_interface_packets.LinkAnswer.Done)])
      (by rw [List.flatMap_append, ht_b]; rfl)
      (by
        rw [List.flatMap_append, ht_a, List.nil_append]
        cases rq <;> rfl)
      (by
        rw [List.flatMap_append, ht_u, List.nil_append]
        exact List.Forall₂.cons rfl .nil)
      (by rw [List.flatMap_append, ht_d]; exact List.Forall₂.nil)
    exact ⟨.Done, s2, es_t ++ [.address4 (readAddress4Request rq)], hcall, ⟨q2, hrun2, hkept2, inv2⟩,
      (fun e he t' ht' => by
        rw [hclk_eq, ← hnow1_val]
        rcases List.mem_append.mp he with h1 | h2
        · rcases (hsil_t e h1).2.2.2.2 with hnone | hsome
          · rw [hnone] at ht'; cases ht'
          · rw [hsome] at ht'; exact Option.some.inj ht'.symm
        · simp at h2; subst h2; cases ht'),
      disabled_onTime hrun2 inv2 _ _⟩
  | Address rq =>
    have hreq_run : discovery.Link.request Mem s1 s1.now rq = ok s1 := by
      unfold discovery.Link.request
      cases rq with
      | Install addr anyc pref val =>
        dsimp only
        by_cases hlife : (core.option.Option.is_some pref || core.option.Option.is_some val) = true
        · simp only [hlife, ↓reduceIte]
        · have hlf : (core.option.Option.is_some pref || core.option.Option.is_some val) = false :=
            Bool.eq_false_iff.mpr hlife
          simp only [hlf, Bool.false_eq_true, ↓reduceIte]
          unfold discovery.Link.install
          obtain ⟨hmc, -⟩ := LinkLayerNdCore.is_multicast_spec addr
          rw [inv1.ipv6_disabled_true, Std.bind_ok, hmc, Std.bind_ok]
          simp only [Bool.true_or, ↓reduceIte]
      | Withdraw addr =>
        dsimp only
        unfold discovery.Link.withdraw
        -- `drop_owed_na` is a no-op since `owed_no_nd`, and `withdraw_own` is a no-op since `own_len = 0`
        have hdrop : discovery.Link.drop_owed_na Mem s1 addr = ok s1 := by
          have hloop : ∀ (m : Nat) (k : Usize), k.val ≤ s1.owed_len.val → s1.owed_len.val - k.val = m →
              discovery.Link.drop_owed_na_loop Mem s1 addr 8#usize k =
              ok (s1.medium, s1.receive_limit, s1.device_mtu, s1.address, s1.addresses, s1.addresses_len,
                s1.ipv4_broadcasts, s1.broadcasts_capacity, s1.broadcasts_len, s1.neighbours,
                s1.neighbours_used, s1.neighbour_hint, s1.keep_ms, s1.unreachable_ms, s1.nd, s1.owed,
                s1.owed_start, s1.owed_len, s1.owed_up, s1.owed_up_start, s1.owed_up_len,
                s1.upward_notices, s1.now, s1.due, s1.arp_due, s1.deferred, s1.last_deferral, s1.prior_deferral) := by
            intro m; induction m with
            | zero =>
              intro k hk hm
              have hge : ¬ (k < s1.owed_len) := fun hlt => by have : k.val < s1.owed_len.val := hlt; omega
              rw [discovery.Link.drop_owed_na_loop.eq_1, ite_eq_right hge]
            | succ m ih =>
              intro k hk hm
              have hklt : k.val < s1.owed_len.val := by omega
              have hlt : k < s1.owed_len := hklt
              have hlen_le : s1.owed_len.val ≤ 8 := inv1.shadow.owed_len_le
              have hk8 : k.val < 8 := by omega
              obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s1.owed_start k 8#usize inv1.shadow.owed_start_lt hk8 (by decide)
              have hidx8 : idx.val < 8 := by have h8v : (8#usize).val = 8 := rfl; rw [h8v] at hidxv; omega
              obtain ⟨item, hitem, -⟩ := LinkStationSend.ok_of_spec
                (Slice.index_usize_spec s1.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, s1.owed.property]; exact hidx8))
              have hmem : item ∈ ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8 := by
                have hlt8 : (s1.owed_start.val + k.val) % 8 < s1.owed.val.length := by rw [owed_len_8]; exact Nat.mod_lt _ (by decide)
                have hidx_eq : idx.val = (s1.owed_start.val + k.val) % 8 := by simpa using hidxv
                have hget : (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8)[k.val]? = some item := by
                  simp only [ringElems, List.getElem?_map, List.getElem?_range hklt, Option.map_some, List.getD_eq_getElem _ _ hlt8]
                  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, hidx_eq, List.getElem?_eq_getElem hlt8] at hitem
                  rw [ok.injEq] at hitem; rw [hitem]
                exact List.mem_of_getElem? hget
              cases hitem_c : item with
              | Nd out => rw [hitem_c] at hmem; exact absurd hmem (inv1.nd_empty.owed_no_nd out)
              | Arp a =>
                obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
                have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
                rw [discovery.Link.drop_owed_na_loop.eq_1, ite_eq_left hlt, hidx, Std.bind_ok]
                simp only [array_as_ref_eq, Std.bind_ok]
                rw [hitem, Std.bind_ok, hitem_c]
                simp only [Bool.false_eq_true, ↓reduceIte, hk1, Std.bind_ok]
                exact ih k1 (by omega) (by omega)
          have h8 : s1.owed.to_slice.len = 8#usize :=
            UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s1.owed.property])
          unfold discovery.Link.drop_owed_na
          simp only [array_as_ref_eq, Std.bind_ok, h8]
          rw [hloop s1.owed_len.val 0#usize (Nat.zero_le _) (by simp), Std.bind_ok]
          simp only [uncurry_apply_pair]
        have hwo : discovery.Link.withdraw_own Mem s1 addr = ok s1 := by
          unfold discovery.Link.withdraw_own
          obtain ⟨pl, post_pl⟩ := LinkLayerNdCore.own_place_spec s1.nd addr (by rw [inv1.nd_empty.own_len_zero]; decide)
          have hpl_eq : pl = s1.nd.own_len := by
            have hle : pl.val ≤ s1.nd.own_len.val := post_pl.le
            have h0v : s1.nd.own_len.val = 0 := by rw [inv1.nd_empty.own_len_zero]; rfl
            exact UScalar.eq_of_val_eq (by omega)
          rw [post_pl.run, Std.bind_ok, ite_eq_left hpl_eq]
        rw [hdrop, Std.bind_ok, hwo]
    have hst_req : _root_.Link.Calls.Step c q1 (.request now1.val (readAddressRequest rq) q1.nd.own []) q1 := by
      refine ⟨by rw [hclk1], false, missedAt_false_of_not_overdue inv1.q_missed_false (inv1.not_overdue_real now1.val), ?_⟩
      cases rq with
      | Install addr anyc pref val =>
        left
        refine ⟨Or.inl inv1.q_ipv6_disabled, rfl, rfl, ?_⟩
        rw [hq1_at]; cases q1 with | mk _ _ _ nd0 _ => cases nd0; have hm := inv1.q_missed_false; simp only at hm; subst hm; rfl
      | Withdraw addr =>
        right
        refine ⟨by simp [readAddressRequest, _root_.Link.Nd.Host.AddressRequestAllowed, _root_.Link.Nd.Host.without, inv1.nd_empty.q_own_nil]; exact Or.inl ⟨ip6Of addr, LinkLayerState.ip6Of_toList addr⟩,
          trivial, none, (fun _ h => by cases h), (fun _ => rfl), ?_⟩
        rw [hq1_at]
        cases q1 with | mk _ _ dups nd0 _ =>
          cases nd0
          have hm := inv1.q_missed_false; have hd := inv1.nd_empty.q_dups_nil
          have hna := inv1.nd_empty.q_owedNa_nil
          simp only [readAddressRequest] at hm hd hna ⊢
          subst hm hd hna
          simp [_root_.Link.Calls.filterAssignedNa]
    have hcall : linkApi.call s now (.Address rq) = ok (.Done, s1) := by
      change Link.call Mem s now (.Address rq) = _
      unfold Link.call; rw [hadv, Std.bind_ok]
      change (do let s2' ← discovery.Link.request Mem s1 s1.now rq; ok (fictionet_interface_packets.LinkAnswer.Done, s2')) = _
      rw [hreq_run, bind_tc_ok]
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
        (es_t ++ [.request now1.val (readAddressRequest rq) q1.nd.own []]) q1 := .snoc hrun_t hst_req
    have hrun2 := runs_append hrun hrun_es
    have hkept2 := disabled_kept_extend hrun hrun_es hkept
      (xs := [.above (.call (.Address rq)), .up (.answer fictionet_interface_packets.LinkAnswer.Done)])
      (by rw [List.flatMap_append, ht_b]; rfl)
      (by
        rw [List.flatMap_append, ht_a, List.nil_append]
        cases rq <;> rfl)
      (by
        rw [List.flatMap_append, ht_u, List.nil_append]
        exact List.Forall₂.cons rfl .nil)
      (by rw [List.flatMap_append, ht_d]; exact List.Forall₂.nil)
    exact ⟨.Done, s1, es_t ++ [.request now1.val (readAddressRequest rq) q1.nd.own []], hcall,
      ⟨q1, hrun2, hkept2, inv1⟩,
      fun e he t' ht' => by
        rw [hclk_eq, ← hnow1_val]
        rcases List.mem_append.mp he with h1 | h2
        · rcases (hsil_t e h1).2.2.2.2 with hnone | hsome
          · rw [hnone] at ht'; cases ht'
          · rw [hsome] at ht'; exact Option.some.inj ht'.symm
        · simp at h2; subst h2
          exact Option.some.inj ht'.symm,
      disabled_onTime hrun2 inv1 _ _⟩
  | Confirm cf =>
    have hcf_run : discovery.Link.confirm6 Mem s1 s1.now cf = ok s1 := by
      unfold discovery.Link.confirm6
      rw [inv1.ipv6_disabled_true, Std.bind_ok]; simp only [↓reduceIte]
    have hcall : linkApi.call s now (.Confirm cf) = ok (.Done, s1) := by
      change Link.call Mem s now (.Confirm cf) = _
      unfold Link.call; rw [hadv, Std.bind_ok]
      change (do let s2' ← discovery.Link.confirm6 Mem s1 s1.now cf; ok (fictionet_interface_packets.LinkAnswer.Done, s2')) = _
      rw [hcf_run, bind_tc_ok]
    let a_cf := ip6Of cf.neighbor
    let q2 : _root_.Link.Calls.State :=
      { q1 with nd := { q1.nd with failedUntil := fun x => if x = a_cf then none else q1.nd.failedUntil x } }
    have hst_cf : _root_.Link.Calls.Step c q1 (.confirm now1.val ⟨bytes16 cf.neighbor⟩) q2 := by
      refine ⟨by rw [hclk1], false, missedAt_false_of_not_overdue inv1.q_missed_false (inv1.not_overdue_real now1.val), ?_⟩
      left
      refine ⟨a_cf, LinkLayerState.ip6Of_toList cf.neighbor, ?_⟩
      rw [hq1_at]
      have hca := inv1.nd_empty.q_cache_none
      have hm := inv1.q_missed_false
      have hna := inv1.nd_empty.q_owedNa_nil
      have hns := inv1.nd_empty.q_owedNs_nil
      dsimp only [q2]
      cases q1 with | mk arp addrs4 dups nd0 failed4 =>
        cases nd0
        simp only [_root_.Link.Nd.Host.nudStep, _root_.Link.Nd.Host.Confirm.event,
          _root_.Link.Calls.NdState.act,
          _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry] at hca hm hna hns ⊢
        have hca_a := hca a_cf
        subst hm hns
        simp [hca_a]
        exact funext fun x => by
          by_cases hx : x = a_cf
          · rw [ite_eq_left hx]; exact hca x
          · rw [ite_eq_right hx]
    have hsh_q2 : StateInv (shadowCfg c) (shadowLink s1) (shadowState q2) :=
      LinkStateFrame.inv_frame inv1.shadow [] [.ndFailedUntil]
        (by frame_same)
        (by frame_same)
        (by
          state_frame_rest
          case ndCooldown =>
            intro addr hnz dl hlt
            dsimp only [shadowState, q2]
            by_cases heq : ip6Of addr = a_cf
            · rw [ite_eq_left heq]
              constructor
              · intro hc; cases hc
              · rintro ⟨row, hmem, haddr, -, -⟩
                exact absurd (haddr.symm.trans (inv1.nd_empty.cache_empty row hmem)) hnz
            · rw [ite_eq_right heq]
              exact inv1.shadow.nd_cooldown addr hnz dl hlt)
    have inv2 : DisabledV6EthInv c s1 q2 :=
      mk_disabled_inv inv1 rfl rfl rfl hlt_max inv1.nd_empty.owed_no_nd
        inv1.q_link_mtu inv1.q_ipv6_disabled inv1.q_missed_false
        inv1.nd_empty.q_own_nil inv1.nd_empty.q_dups_nil inv1.nd_empty.q_cache_none
        inv1.nd_empty.q_routers_none inv1.nd_empty.q_owedNa_nil inv1.nd_empty.q_owedNs_nil
        inv1.nd_empty.q_enabled_none inv1.nd_empty.q_rs_nil hsh_q2 inv1.cap inv1.fresh
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
        (es_t ++ [.confirm now1.val ⟨bytes16 cf.neighbor⟩]) q2 := .snoc hrun_t hst_cf
    have hrun2 := runs_append hrun hrun_es
    have hkept2 := disabled_kept_extend hrun hrun_es hkept
      (xs := [.above (.call (.Confirm cf)), .up (.answer fictionet_interface_packets.LinkAnswer.Done)])
      (by rw [List.flatMap_append, ht_b]; rfl)
      (by rw [List.flatMap_append, ht_a]; rfl)
      (by rw [List.flatMap_append, ht_u, List.nil_append]; exact List.Forall₂.cons rfl .nil)
      (by rw [List.flatMap_append, ht_d]; exact List.Forall₂.nil)
    exact ⟨.Done, s1, es_t ++ [.confirm now1.val ⟨bytes16 cf.neighbor⟩], hcall,
      ⟨q2, hrun2, hkept2, inv2⟩,
      (fun e he t' ht' => by
        rw [hclk_eq, ← hnow1_val]
        rcases List.mem_append.mp he with h1 | h2
        · rcases (hsil_t e h1).2.2.2.2 with hnone | hsome
          · rw [hnone] at ht'; cases ht'
          · rw [hsome] at ht'; exact Option.some.inj ht'.symm
        · simp at h2; subst h2
          exact Option.some.inj ht'.symm),
      disabled_onTime hrun2 inv2 _ _⟩
  | Report addr =>
    have hrep_run : discovery.Link.report Mem s1 addr = ok none := by
      unfold discovery.Link.report
      obtain ⟨pl, post_pl⟩ := LinkLayerNdCore.own_place_spec s1.nd addr (by rw [inv1.nd_empty.own_len_zero]; decide)
      have hpl_eq : pl = s1.nd.own_len := by
        have hle : pl.val ≤ s1.nd.own_len.val := post_pl.le
        have h0v : s1.nd.own_len.val = 0 := by rw [inv1.nd_empty.own_len_zero]; rfl
        exact UScalar.eq_of_val_eq (by omega)
      rw [post_pl.run, Std.bind_ok, ite_eq_left hpl_eq]
    have hcall : linkApi.call s now (.Report addr) = ok (.Unreported, s1) := by
      change Link.call Mem s now (.Report addr) = _
      unfold Link.call; dsimp only; rw [hadv, Std.bind_ok, hrep_run, Std.bind_ok]
    have hst_rep : _root_.Link.Calls.Step c q1 (.queryReport (bytes16 addr) none) q1 := by
      refine ⟨?_, rfl⟩
      simp [_root_.Link.Calls.State.reportOf, inv1.nd_empty.q_own_nil, inv1.nd_empty.q_dups_nil]
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
        (es_t ++ [.queryReport (bytes16 addr) none]) q1 := .snoc hrun_t hst_rep
    have hrun2 := runs_append hrun hrun_es
    have hkept2 := disabled_kept_extend hrun hrun_es hkept
      (xs := [.above (.call (.Report addr)), .up (.answer fictionet_interface_packets.LinkAnswer.Unreported)])
      (by rw [List.flatMap_append, ht_b]; rfl)
      (by rw [List.flatMap_append, ht_a]; rfl)
      (by rw [List.flatMap_append, ht_u, List.nil_append]; exact List.Forall₂.cons rfl .nil)
      (by rw [List.flatMap_append, ht_d]; exact List.Forall₂.nil)
    exact ⟨.Unreported, s1, es_t ++ [.queryReport (bytes16 addr) none], hcall,
      ⟨q1, hrun2, hkept2, inv1⟩,
      (fun e he t' ht' => by
        rw [hclk_eq, ← hnow1_val]
        rcases List.mem_append.mp he with h1 | h2
        · rcases (hsil_t e h1).2.2.2.2 with hnone | hsome
          · rw [hnone] at ht'; cases ht'
          · rw [hsome] at ht'; exact Option.some.inj ht'.symm
        · simp at h2; subst h2; cases ht'),
      disabled_onTime hrun2 inv1 _ _⟩
  | Parameters =>
    let p : fictionet_interface_packets.LinkParameters :=
      { link_mtu := s1.nd.link_mtu, cur_hop_limit := s1.nd.cur_hop_limit }
    have hcall : linkApi.call s now .Parameters = ok (.Parameters p, s1) := by
      change Link.call Mem s now .Parameters = _
      unfold Link.call; dsimp only; rw [hadv, Std.bind_ok]
      unfold discovery.Link.parameters; simp only [Std.bind_ok]; rfl
    have hp_eq : readParameters p = q1.nd.vars.parameters := by
      have hhop : q1.nd.vars.curHopLimit = s1.nd.cur_hop_limit.val :=
        congrArg _root_.Link.Nd.Host.Variables.curHopLimit inv1.shadow.vars_eq
      have hlm : s1.nd.link_mtu = s1.device_mtu := inv1.s_link_mtu
      have hqm : q1.nd.vars.linkMtu = s1.device_mtu.val := inv1.q_link_mtu
      simp only [readParameters, p, _root_.Link.Nd.Host.Variables.parameters, hhop, hlm, hqm]
    have hst_p : _root_.Link.Calls.Step c q1 (.queryParameters (readParameters p)) q1 :=
      ⟨hp_eq, rfl⟩
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
        (es_t ++ [.queryParameters (readParameters p)]) q1 := .snoc hrun_t hst_p
    have hrun2 := runs_append hrun hrun_es
    have hkept2 := disabled_kept_extend hrun hrun_es hkept
      (xs := [.above (.call .Parameters), .up (.answer (.Parameters p))])
      (by rw [List.flatMap_append, ht_b]; rfl)
      (by rw [List.flatMap_append, ht_a]; rfl)
      (by rw [List.flatMap_append, ht_u, List.nil_append]; exact List.Forall₂.cons rfl .nil)
      (by rw [List.flatMap_append, ht_d]; exact List.Forall₂.nil)
    exact ⟨.Parameters p, s1, es_t ++ [.queryParameters (readParameters p)], hcall,
      ⟨q1, hrun2, hkept2, inv1⟩,
      (fun e he t' ht' => by
        rw [hclk_eq, ← hnow1_val]
        rcases List.mem_append.mp he with h1 | h2
        · rcases (hsil_t e h1).2.2.2.2 with hnone | hsome
          · rw [hnone] at ht'; cases ht'
          · rw [hsome] at ht'; exact Option.some.inj ht'.symm
        · simp at h2; subst h2; cases ht'),
      disabled_onTime hrun2 inv1 _ _⟩

private theorem destination_slot_v4_withMtu (mtu : U32) (s : ArrayLink) (a : Std.Array U8 4#usize) :
    Link.destination_slot Mem (withMtu mtu s) (.V4 a) = Link.destination_slot Mem s (.V4 a) := rfl

private theorem destination_v4_withMtu (mtu : U32) (s : ArrayLink) (a : Std.Array U8 4#usize) :
    Link.destination Mem (withMtu mtu s) (.V4 a) = Link.destination Mem s (.V4 a) := rfl

private theorem destination_for_send_v4_withMtu (mtu : U32) (s : ArrayLink) (a : Std.Array U8 4#usize) :
    ∀ o s_sh, Link.destination_for_send Mem (withMtu mtu s) (.V4 a) = ok (o, s_sh) →
      Link.destination_for_send Mem s (.V4 a) = ok (o, { s with neighbour_hint := s_sh.neighbour_hint }) := by
  intro o s_sh h
  unfold Link.destination_for_send at h ⊢
  rw [destination_slot_v4_withMtu] at h
  obtain ⟨dst, slot, hslot, h⟩ := bind_pair_ok_elim h
  rw [hslot, Std.bind_ok]
  simp only [uncurry_apply_pair] at h ⊢
  by_cases hne : (slot != core.num.Usize.MAX) = true
  · rw [ite_eq_left hne] at h ⊢
    obtain ⟨s1_sh, hrem_sh, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    unfold Link.remember_neighbour at hrem_sh ⊢
    simp only [withMtu, array_as_ref_eq, Std.bind_ok] at hrem_sh ⊢
    obtain ⟨nb, hnb, hrem_sh⟩ := bind_ok_elim hrem_sh
    rw [hnb, Std.bind_ok]
    rw [ok.injEq] at hrem_sh; subst hrem_sh
    rw [Std.bind_ok]
  · rw [ite_eq_right hne] at h ⊢
    rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl

/-- `MeetsRfc.header` for `DisabledV6EthRel`. -/
theorem disabled_header {c : _root_.Link.Calls.Config} {s l h}
    (rq : fictionet_interface_packets.Frame U32) (hrel : DisabledV6EthRel c s l h) :
    ∃ o, linkLayer.header s rq = ok o ∧
      (∀ hd, o = .Now hd → hd.len.val ≤ max 60 (14 + c.station.deviceMtu) ∧ hd.least.val ≤ max 60 (14 + c.station.deviceMtu) ∧
        (∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length →
          out.length - hd.len.val = rq.bytes.val →
          ∃ s' out' es, linkLayer.wrap s now rq out = ok (s', out') ∧
            out'.length = out.length ∧
            out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            (Machines.Calls.pad hd.least.val out'.val).length ≤ max 60 (14 + c.station.deviceMtu) ∧
            DisabledV6EthRel c s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) ∧
        ∀ (now : U64) (f : fictionet_interface_datagrams.SendRefusal),
          ∃ es, DisabledV6EthRel c s (l ++ es)
              (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never f)]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) ∧
      (o = .Later → ∀ (now : U64) s', linkLayer.want s now rq = ok s' →
        ((∃ s₀, linkLayer.prepare s₀ now = ok (none, s)) ∨ linkLayer.header s' rq = ok .Later) →
        Machines.Calls.Busy linkTakes s' now ∧
        ∀ s'', linkLayer.prepare s' now = ok (none, s'') →
          ∃ w, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max) ∧
      (∀ f, o = .Never f → ∀ now : U64, ∃ es,
        DisabledV6EthRel c s (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) := by
  obtain ⟨q, hrun, hkept, inv⟩ := hrel
  have h14 : HEADER.val = 14 := by simp [HEADER]
  have h60 : MIN_FRAME.val = 60 := by simp [MIN_FRAME]
  have hnever_emit : ∀ (f : fictionet_interface_datagrams.SendRefusal)
      (href : _root_.Link.Calls.SendRefusable c q (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f))
      (now : U64),
      ∃ es, DisabledV6EthRel c s (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
    intro f href now
    let ev := _root_.Link.Calls.Ev.sendRefused (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)
    have hst : _root_.Link.Calls.Step c q ev q := ⟨href, rfl⟩
    have hrun' := runs_append hrun (runs_single hst)
    have hkept' := disabled_kept_extend hrun (runs_single hst) hkept
      (xs := [.above (.request rq), .up (.never f)])
      (by rfl)
      (by cases rq.next_hop <;> rfl)
      (by exact List.Forall₂.cons (by cases f <;> rfl) .nil)
      (by exact List.Forall₂.nil)
    exact ⟨[ev], ⟨q, hrun', hkept', inv⟩,
      (fun e he t' ht' => by simp at he; subst he; cases ht'),
      disabled_onTime hrun' inv _ _⟩
  cases hhop : rq.next_hop with
  | V6 a =>
    have hdis : LinkEffect.v6DisabledHop s rq.next_hop :=
      ⟨⟨a, hhop⟩, by change s.device_mtu.val < nd.MIN_LINK_MTU.val; simp [nd.MIN_LINK_MTU]; exact inv.device_mtu_lt⟩
    have ho : linkLayer.header s rq = ok (.Never .LocalNetwork) :=
      (LinkEffect.header_effect Mem s rq _).mpr (.disabledV6 hdis)
    refine ⟨.Never .LocalNetwork, ho, (fun _ hc => by cases hc), (fun hc => by cases hc), fun f hf now => ?_⟩
    cases hf
    exact hnever_emit .LocalNetwork (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [readAddress, hhop, a.property], inv.q_ipv6_disabled⟩))) now
  | V4 a =>
    have hnot_dis : ¬ LinkEffect.v6DisabledHop s rq.next_hop := by
      rintro ⟨⟨_, h'⟩, -⟩; rw [hhop] at h'; cases h'
    by_cases hbig : rq.bytes > s.device_mtu
    · have ho : linkLayer.header s rq = ok (.Never .TooLarge) :=
        (LinkEffect.header_effect Mem s rq _).mpr (.tooLarge hnot_dis (by rw [hhop]; exact hbig))
      refine ⟨.Never .TooLarge, ho, (fun _ hc => by cases hc), (fun hc => by cases hc), fun f hf now => ?_⟩
      cases hf
      have hgt : c.deviceMtu < rq.bytes.val := by rw [inv.device_mtu_eq]; exact hbig
      exact hnever_emit .TooLarge (Or.inl ⟨rfl, Or.inl ⟨by simp [readAddress, hhop, a.property], hgt⟩⟩) now
    · -- `rq.bytes ≤ s.device_mtu < 1280 ≤ 1500`: `header` matches `shadowLink s` identically!
      have hle_mtu : rq.bytes.val ≤ s.device_mtu.val := Nat.not_lt.mp hbig
      have hnot_big_sh : ¬ rq.bytes > LinkEffect.sendMtu (shadowLink s) rq.next_hop := by
        rw [hhop]; intro hgt; have : 1500 < rq.bytes.val := hgt; have := inv.device_mtu_lt; omega
      obtain ⟨o, post_h4⟩ := header_v4_spec inv.shadow rq a hhop
      have ho_sh := post_h4.run
      have ho_real : linkLayer.header s rq = ok o := by
        change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem s rq = ok o
        cases (LinkEffect.header_effect Mem (shadowLink s) rq o).mp ho_sh with
        | disabledV6 dis => obtain ⟨⟨_, h'⟩, -⟩ := dis; rw [hhop] at h'; cases h'
        | tooLarge _ big => exact absurd big hnot_big_sh
        | bare _ _ hip => rw [inv.shadow.medium] at hip; cases hip
        | v6 _ _ _ hop' _ => rw [hhop] at hop'; cases hop'
        | v4 _ eth hop' send =>
          rw [hhop] at hop'; cases hop'
          have hdest_eq : ∀ res, Link.destination Mem (shadowLink s) (.V4 a) = ok res → Link.destination Mem s (.V4 a) = ok res :=
            fun _ h => by rw [← destination_v4_withMtu 1500#u32 s a]; exact h
          exact (LinkEffect.header_effect Mem s rq o).mpr (.v4 (by rw [hhop]; exact hbig) eth hhop
            (by cases send with
              | resolved d f => exact .resolved (hdest_eq _ d) f
              | failed d f => exact .failed (hdest_eq _ d) f
              | unaddressed d f u => exact .unaddressed (hdest_eq _ d) f u
              | waiting d f u => exact .waiting (hdest_eq _ d) f u))
      refine ⟨o, ho_real, ?_, ?_, ?_⟩
      · intro hd heq; subst heq
        obtain ⟨rfl, hwrap_sh⟩ := post_h4.now_case _ rfl
        refine ⟨by dsimp only; rw [h14]; omega, by dsimp only; rw [h60]; omega, ?_, ?_⟩
        · intro now out hout_ge hout_eq
          obtain ⟨s'_sh, out', q_step, hwr_sh, hs'_sh_eq, inv'_sh, hlen', hdrop, hstep_sh, hq_eq⟩ :=
            hwrap_sh now out hout_ge hout_eq
          rw [hq_eq] at hstep_sh inv'_sh
          let s' : ArrayLink := { s with neighbour_hint := s'_sh.neighbour_hint }
          have hs'_sh : shadowLink s' = s'_sh := by rw [hs'_sh_eq]; rfl
          have hwr : linkLayer.wrap s now rq out = ok (s', out') := by
            change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem (shadowLink s) now rq out = _ at hwr_sh
            change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem s now rq out = _
            have hm_eth : s.medium = .Ethernet := inv.shadow.medium
            have hs_eth : { s with medium := Medium.Ethernet } = s := by cases s; simp only at hm_eth ⊢; rw [hm_eth]
            have hsh_eth : { shadowLink s with medium := Medium.Ethernet } = shadowLink s := by
              change withMtu 1500#u32 { s with medium := Medium.Ethernet } = withMtu 1500#u32 s; rw [hs_eth]
            unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap at hwr_sh ⊢
            rw [show (shadowLink s).medium = .Ethernet from hm_eth] at hwr_sh
            rw [hm_eth]
            simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hs_eth, hsh_eth, hhop, Std.bind_ok] at hwr_sh ⊢
            obtain ⟨odst, s1_sh, hdst, hwr_sh⟩ := bind_pair_ok_elim hwr_sh
            have hdst_real : Link.destination_for_send Mem s (.V4 a) =
                ok (odst, { s with neighbour_hint := s1_sh.neighbour_hint }) :=
              destination_for_send_v4_withMtu 1500#u32 s a odst s1_sh hdst
            rw [hdst_real, Std.bind_ok]
            simp only [uncurry_apply_pair] at hwr_sh ⊢
            cases odst with
            | none =>
              rw [ok.injEq, Prod.mk.injEq] at hwr_sh; rcases hwr_sh with ⟨rfl, rfl⟩; rfl
            | some dst =>
              have h1m_eth : s1_sh.medium = .Ethernet := by
                unfold Link.destination_for_send at hdst
                obtain ⟨_, slot, -, hdst⟩ := bind_pair_ok_elim hdst
                split_ifs at hdst
                · obtain ⟨s2, hrem, hdst⟩ := bind_ok_elim hdst
                  rw [ok.injEq, Prod.mk.injEq] at hdst; rw [← hdst.2]
                  unfold Link.remember_neighbour at hrem
                  obtain ⟨_, -, hrem⟩ := bind_ok_elim hrem
                  obtain ⟨_, -, hrem⟩ := bind_ok_elim hrem
                  rw [ok.injEq] at hrem; rw [← hrem]; exact hm_eth
                · rw [ok.injEq, Prod.mk.injEq] at hdst; rw [← hdst.2]; exact hm_eth
              have hs1_sh_eth : { s1_sh with medium := Medium.Ethernet } = s1_sh := by
                cases s1_sh; simp only at h1m_eth ⊢; rw [h1m_eth]
              have hs1_eth : { { s with neighbour_hint := s1_sh.neighbour_hint } with medium := Medium.Ethernet } =
                  { s with neighbour_hint := s1_sh.neighbour_hint } := by
                cases s; simp only at hm_eth ⊢; rw [hm_eth]
              unfold Link.wrap_resolved at hwr_sh ⊢
              rw [h1m_eth] at hwr_sh
              dsimp only at hwr_sh ⊢
              rw [hm_eth]
              obtain ⟨now1, hnow1, hwr_sh⟩ := bind_ok_elim hwr_sh; rw [hnow1, Std.bind_ok]
              simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hs1_eth, hs1_sh_eth, hhop, Std.bind_ok] at hwr_sh ⊢
              obtain ⟨et, het, hwr_sh⟩ := bind_ok_elim hwr_sh; rw [het, Std.bind_ok]
              obtain ⟨out1, hout1, hwr_sh⟩ := bind_ok_elim hwr_sh
              have haddr_eq : s1_sh.address = s.address := by
                unfold Link.destination_for_send at hdst
                obtain ⟨_, slot, -, hdst⟩ := bind_pair_ok_elim hdst
                split_ifs at hdst
                · obtain ⟨s2, hrem, hdst⟩ := bind_ok_elim hdst
                  rw [ok.injEq, Prod.mk.injEq] at hdst; rw [← hdst.2]
                  unfold Link.remember_neighbour at hrem
                  obtain ⟨_, -, hrem⟩ := bind_ok_elim hrem
                  obtain ⟨_, -, hrem⟩ := bind_ok_elim hrem
                  rw [ok.injEq] at hrem; rw [← hrem]; rfl
                · rw [ok.injEq, Prod.mk.injEq] at hdst; rw [← hdst.2]; rfl
              rw [haddr_eq] at hout1
              rw [hout1, Std.bind_ok]
              rw [ok.injEq, Prod.mk.injEq] at hwr_sh; rcases hwr_sh with ⟨rfl, rfl⟩; rfl
          have inv' : DisabledV6EthInv c s' q :=
            mk_disabled_inv inv rfl rfl rfl inv.now_lt_max inv.nd_empty.owed_no_nd
              inv.q_link_mtu inv.q_ipv6_disabled inv.q_missed_false
              inv.nd_empty.q_own_nil inv.nd_empty.q_dups_nil inv.nd_empty.q_cache_none
              inv.nd_empty.q_routers_none inv.nd_empty.q_owedNa_nil inv.nd_empty.q_owedNs_nil
              inv.nd_empty.q_enabled_none inv.nd_empty.q_rs_nil
              (by rw [hs'_sh]; exact inv'_sh) inv.cap inv.fresh
          have hpad_len : (Machines.Calls.pad MIN_FRAME.val out'.val).length ≤ max 60 (14 + c.station.deviceMtu) := by
            rw [Machines.Calls.pad_length, h60, inv.station_device_mtu_eq]
            change max 60 out'.length ≤ max 60 (14 + s.device_mtu.val)
            rw [hlen']; rw [h14] at hout_ge hout_eq; omega
          let ev := _root_.Link.Calls.Ev.station (.send
            ⟨a.val.map _root_.Link.ofWire, (out.val.drop 14).map _root_.Link.ofWire, rq.tos.val⟩
            ((out'.val.map _root_.Link.ofWire) ++ List.replicate (60 - out.length) 0))
          have hstep : _root_.Link.Calls.Step c q ev q := by
            obtain ⟨_, _, hs_sh, -⟩ := LinkStep.station_iff.mp hstep_sh
            obtain ⟨hhrd, dst, src, hsrc, hres, -, ⟨hgrp, hllc, htyp, hnt, hvid, hpad⟩, hzp⟩ := hs_sh.1
            have hbytes_le : ((out.val.drop 14).map _root_.Link.ofWire).length ≤ c.station.deviceMtu := by
              rw [List.length_map, List.length_drop, inv.station_device_mtu_eq]
              change out.length - 14 ≤ s.device_mtu.val
              rw [h14] at hout_eq; omega
            refine LinkStep.station_iff.mpr ⟨q.arp, q.nd.missedDeadline,
              { station := ⟨⟨hhrd, dst, src, hsrc, hres, hbytes_le, ⟨hgrp, hllc, ?_, hnt, hvid, hpad⟩, hzp⟩, rfl⟩,
                missed := rfl, next := by cases q; rfl,
                ip_not_nd := (fun _ _ _ hc => by cases hc), medium := Or.inr inv.shadow.bareIp_false }⟩
            intro et d hbody
            obtain ⟨hmin, hlt, -⟩ := htyp et d hbody
            cases hbody; exact ⟨hmin, hlt, hbytes_le⟩
          have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [ev] q := runs_single hstep
          have hrun' := runs_append hrun hrun_es
          have hpad_eq : (Machines.Calls.pad MIN_FRAME.val out'.val).map _root_.Link.ofWire =
              (out'.val.map _root_.Link.ofWire) ++ List.replicate (60 - out.length) 0 := by
            rw [pad_map_ofWire, h60]; have : out'.val.length = out.length := hlen'; rw [this]
          have hkept' := disabled_kept_extend hrun hrun_es hkept
            (xs := [.above (.unit rq (out.val.drop HEADER.val)), .down (.unit () (Machines.Calls.pad MIN_FRAME.val out'.val))])
            (by rfl)
            (by simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, _root_.Link.Calls.linkAddressOf, hhop, h14])
            (by exact List.Forall₂.nil)
            (by exact List.Forall₂.cons (by simp [_root_.Link.Calls.linkReading, hpad_eq]) .nil)
          exact ⟨s', out', [ev], hwr, hlen', by rw [h14]; exact hdrop, hpad_len,
            ⟨q, hrun', hkept', inv'⟩,
            (fun e he t' ht' => by simp at he; subst he; cases ht'),
            disabled_onTime hrun' inv' _ _⟩
        · intro now f
          let ev := _root_.Link.Calls.Ev.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)
          have hst : _root_.Link.Calls.Step c q ev q := rfl
          have hrun' := runs_append hrun (runs_single hst)
          have hkept' := disabled_kept_extend hrun (runs_single hst) hkept
            (xs := [.above (.request rq), .down (.request ()), .unsent f, .up (.never f)])
            (by rfl)
            (by cases rq.next_hop <;> rfl)
            (by exact List.Forall₂.cons (by cases f <;> rfl) .nil)
            (by exact List.Forall₂.cons rfl .nil)
          exact ⟨[ev], ⟨q, hrun', hkept', inv⟩,
            (fun e he t' ht' => by simp at he; subst he; cases ht'),
            disabled_onTime hrun' inv _ _⟩
      · intro hlat now s' hwant hguard
        subst hlat
        obtain ⟨sourceGroup, sourceFailure⟩ := LinkLayerTop.later_v4_guards inv.shadow rq a hhop ho_sh
        obtain ⟨hcond, hne_max, hne_14, hnot⟩ := post_h4.later_case rfl
        let now1 : U64 := if callNow now > s.now then callNow now else s.now
        let s1 : ArrayLink := { s with now := now1 }
        have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
        have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
        have hlt_max : now1.val < U64.max := by
          have h1 := inv.now_lt_max
          have h2 : min now.val (U64.max - 1) < U64.max := by have := u64_max_nat; omega
          omega
        have hm_eth : s.medium = .Ethernet := inv.shadow.medium
        have hs_eth : { s with medium := Medium.Ethernet } = s := by cases s; simp only at hm_eth ⊢; rw [hm_eth]
        let target := core.num.U32.from_be_bytes a
        have hres4 : Link.resolve4 Mem s1 s1.now target = ok s' := by
          change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s now rq = _ at hwant
          unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at hwant
          rw [hm_eth] at hwant
          simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, advance_spec, Std.bind_ok, hhop, lift] at hwant
          have hs1_eth : { s1 with medium := Medium.Ethernet } = s1 := by
            cases s; simp only [s1] at hm_eth ⊢; rw [hm_eth]
          change Link.resolve4 Mem { s1 with medium := Medium.Ethernet } s1.now target = ok s' at hwant
          rw [hs1_eth] at hwant
          exact hwant
        have inv1_sh : StateInv (shadowCfg c) (shadowLink s1) (shadowState (q.at now1.val)) := inv.shadow.tick now1 hle
        have unicast : Link.arp_group4 Mem (shadowLink s1) target = ok false := by
          have first := arp_group4_matches_station (shadowLink s) (shadowCfg c).station inv.shadow.station_broadcasts target
          have second := arp_group4_matches_station (shadowLink s1) (shadowCfg c).station inv1_sh.station_broadcasts target
          exact second.trans (first.symm.trans sourceGroup)
        have fresh4 : Link.failed4 Mem (shadowLink s1) (shadowLink s1).now target = ok false := by
          obtain ⟨before, original, reflected⟩ := failed4_read_at (shadowLink s) (shadowLink s).now target
          rw [sourceFailure, ok.injEq] at original
          obtain ⟨read, result, witnessed⟩ := failed4_read_at (shadowLink s1) (shadowLink s1).now target
          cases read with
          | false => exact result
          | true =>
            obtain ⟨row, member, empty, address, live⟩ := witnessed.mp rfl
            have earlier := reflected.mpr ⟨row, member, empty, address, Nat.lt_of_le_of_lt hle live⟩
            rw [← original] at earlier; cases earlier
        have hcond1 : (shadowLink s1).addresses_len.val > 0 := hcond
        have hnot1 : ∀ n ∈ (shadowLink s1).neighbours.val, n.address = target →
            ¬ (n.kept = .Resolved ∧ (shadowLink s1).now.val < n.until.val) := fun n hn ha ⟨hr, hlt⟩ =>
          hnot n hn ha ⟨hr, Nat.lt_of_le_of_lt hle hlt⟩
        obtain ⟨s'_sh, post_r4⟩ := resolve4_spec inv1_sh target
        obtain ⟨hr4_sh, hd', hnd', hdue', ho', hos', hol'⟩ := resolve4_withMtu 1500#u32 s1 s1.now target s' hres4
        have hs'_sh_eq : s'_sh = shadowLink s' := ok.injEq.mp (post_r4.run.symm.trans hr4_sh)
        subst hs'_sh_eq
        have progress := post_r4.scheduled hcond1 unicast fresh4 hnot1
        have hwake_of_arp : ∀ (st : ArrayLink),
            (st.arp_due.val < U64.max ∨ 0 < st.owed_up_len.val) → ∃ w, linkLayer.wake st = ok w ∧ w.val ≠ U64.max := by
          intro st hlt
          apply LinkEffect.wake_ne_max_of_plain Mem st
          unfold LinkEffect.plainWake
          split
          · have := u64_max_nat; intro h0; change (0 : Nat) = _ at h0; omega
          · rename_i noOutput
            have noUpper : ¬ 0 < st.owed_up_len.val := fun positive => by
              apply noOutput
              have count : st.owed_up_len > 0#usize := positive
              rw [decide_eq_true count, Bool.or_true]
            have deadline : st.arp_due.val < U64.max := hlt.resolve_right noUpper
            split <;> rename_i hc
            · omega
            · have : st.due.val ≤ st.arp_due.val := by have : ¬ (st.arp_due.val < st.due.val) := fun h => hc h; omega
              omega
        have wakeNow : s'.arp_due.val < U64.max ∨ 0 < s'.owed_up_len.val :=
          progress.elim Or.inr (fun scheduled => Or.inl scheduled.1)
        refine ⟨Or.inl (hwake_of_arp s' wakeNow), ?_⟩
        intro s'' hprep
        have hs'_now : s'.now = now1 := congrArg (·.now) post_r4.frame
        have hnow_le_s' : min now.val (U64.max - 1) ≤ s'.now.val := by rw [hs'_now, hnow1_val]; exact le_max_right _ _
        rw [prepare_eq_at_now s' now hnow_le_s'] at hprep
        change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s' s'.now = _ at hprep
        have hnot_gt : ¬ (callNow s'.now > s'.now) := not_callNow_gt (Nat.min_le_left _ _)
        have hadv' : Link.advance Mem s' s'.now = ok s' := by rw [advance_spec]; simp only [hnot_gt, ↓reduceIte]
        have hnot_due' : ¬ (s'.now >= s'.due) := by
          rw [hs'_now, hdue', inv.nd_empty.due_max]
          intro hge
          have hge' : (core.num.U64.MAX).val ≤ now1.val := hge
          rw [u64_max_val] at hge'; omega
        have hno_nd' : ∀ out, Owed.Nd out ∉ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 := by
          rw [ho', hos', hol']; exact inv.nd_empty.owed_no_nd
        have hpr' : LinkEffect.PreparePrune Mem s' s'.now s' := by
          by_cases hpos_o : s'.owed_len > 0#usize
          · exact .owed hpos_o (prune_owed_noop hnot_due' post_r4.inv.owed_start_lt post_r4.inv.owed_len_le hno_nd')
          · exact .empty hpos_o
        have hsettle' : LinkEffect.PrepareSettle Mem s' s'.now s' s' s' :=
          { advance := hadv', timers := .early hnot_due', prune := hpr' }
        have hrun_p := (LinkEffect.prepare_effect Mem s' s'.now none s'').mp hprep
        by_cases hheld' : LinkEffect.deferredAt s'.deferred s'.now = true
        · obtain ⟨-, held⟩ := hrun_p.held_of hsettle' hheld'
          rw [held.eq_of_not_due hnot_due']
          exact hwake_of_arp s' wakeNow
        have hdef' : LinkEffect.deferredAt s'.deferred s'.now = false := by simpa using hheld'
        have h0_o := hrun_p.owed_len_of_none hsettle' hdef'
        cases hrun_p.idle_of hsettle' hdef' h0_o hnot_due' with
        | quiet _ =>
          exact hwake_of_arp s' wakeNow
        | request hge_arp hreq =>
          obtain ⟨hreq_sh, -, -, -, -, -, -⟩ := request_header_withMtu 1500#u32 s' none s'' hreq
          have hup_le := request_header_upward_length_le post_r4.inv hreq_sh
          have hup_le' : s'.owed_up_len.val ≤ s''.owed_up_len.val := hup_le
          rcases progress with hup_pos | ⟨harp_lt, hpost⟩
          · have hup_pos' : 0 < s'.owed_up_len.val := hup_pos
            exact hwake_of_arp s'' (Or.inr (by omega))
          · have hge_a : s'.arp_due.val ≤ s'.now.val := by
              have : ¬ (s'.now.val < s'.arp_due.val) := fun h => hge_arp h
              omega
            have hcond3 : (shadowLink s').addresses_len.val > 0 ∧
                ((∃ n ∈ (shadowLink s').neighbours.val, n.kept = .Unresolved ∧ n.want = .Yes) ∨
                  ((shadowLink s').now.val ≥ U64.max - 1 ∧
                    Link.free_place Mem (shadowLink s') (shadowLink s').now = ok 8#usize)) := by
              obtain ⟨hpos, hunres | ⟨capacity, hfp8, hlt_m1⟩⟩ := hpost
              · exact ⟨hpos, Or.inl hunres⟩
              · refine ⟨hpos, Or.inr ⟨?_, ?_⟩⟩
                · change s'.now.val ≥ U64.max - 1
                  by_contra hlt_n
                  have h1 : (shadowLink s').now.val < U64.max - 1 := by change s'.now.val < U64.max - 1; omega
                  have h2 : s'.now.val < s'.arp_due.val := hlt_m1 h1
                  omega
                · obtain ⟨index, read, bound, reusable, _⟩ := free_place_spec (shadowLink s') (shadowLink s').now
                  have atEnd : index.val = 8 := by
                    by_contra smaller
                    obtain ⟨row, found, eligible⟩ := reusable (by omega)
                    have member := List.mem_of_getElem? found
                    have hnow_eq : (shadowLink s').now = (shadowLink s1).now := congrArg (·.now) post_r4.frame
                    rw [hnow_eq] at eligible
                    rcases eligible with freshSlot | old
                    · exact (capacity row member).1 freshSlot
                    · exact (capacity row member).2 old
                  have eight : index = 8#usize := UScalar.eq_of_val_eq atEnd
                  rwa [eight] at read
            have hbusy_r := request_header_busy_of_resolve4 post_r4.inv harp_lt hreq_sh hcond3
            exact hwake_of_arp s'' hbusy_r
      · intro f hf now
        subst hf
        have hdest_v4_cases : ∃ hnone : Link.destination Mem (shadowLink s) (.V4 a) = ok none,
            (∃ row ∈ (shadowLink s).neighbours.val, row.kept = .Empty ∧
              row.address = core.num.U32.from_be_bytes a ∧ (shadowLink s).now.val < row.until.val) ∨
            (shadowLink s).addresses_len = 0#usize := by
          cases (LinkEffect.header_effect Mem (shadowLink s) rq (.Never f)).mp ho_sh with
          | disabledV6 dis => have hdis := dis.2; simp [shadowLink, withMtu, nd.MIN_LINK_MTU] at hdis
          | tooLarge _ big => exact absurd big hnot_big_sh
          | v6 _ _ _ hop' _ => rw [hhop] at hop'; cases hop'
          | v4 _ _ hop' send =>
            rw [hhop] at hop'; cases hop'
            cases send with
            | failed hnone hfail =>
              obtain ⟨b_f, hread_f, hrefl_f⟩ := resolution_failed4_read (shadowLink s) a
              rw [hfail, ok.injEq] at hread_f; subst b_f
              exact ⟨hnone, Or.inl (hrefl_f.mp rfl)⟩
            | unaddressed hnone _ hzero =>
              exact ⟨hnone, Or.inr hzero⟩
        have hf_eq : f = .LocalNetwork := by
          cases (LinkEffect.header_effect Mem (shadowLink s) rq (.Never f)).mp ho_sh with
          | disabledV6 dis => have hdis := dis.2; simp [shadowLink, withMtu, nd.MIN_LINK_MTU] at hdis
          | tooLarge _ big => exact absurd big hnot_big_sh
          | v6 _ _ _ hop' _ => rw [hhop] at hop'; cases hop'
          | v4 _ _ hop' send =>
            rw [hhop] at hop'; cases hop'
            cases send with
            | failed _ _ => rfl
            | unaddressed _ _ _ => rfl
        subst hf_eq
        obtain ⟨hnone, heligible⟩ := hdest_v4_cases
        obtain ⟨hne_bc, hne_mc, hnot_held⟩ :=
          destination_v4_none_spec (shadowLink s) a inv.shadow.nb_nodup
            inv.shadow.nb_used_bound inv.shadow.nb_hint_valid hnone
        obtain ⟨esU, q1_sh, post_u⟩ :=
          inv.shadow.forget_unkept (core.num.U32.from_be_bytes a)
            (fun m hm hmr hmu haddr => hnot_held m hm haddr ⟨hmr, hmu⟩) inv.fresh
        have hnd_u : q1_sh.nd = (shadowState q).nd := post_u.nd_eq
        have hou_u : q1_sh.nd.owedUp = q.nd.owedUp := by rw [hnd_u]; rfl
        obtain ⟨esU', hrun_u, hb_u, ha_u, hu_u, hd_u, ht_u⟩ :=
          project_arp_runs (c := c) inv.shadow.bareIp_false inv.q_ipv6_disabled inv.q_missed_false
            (List.flatMap_eq_nil_iff.mpr fun e he => (post_u.quiet e he).above_nil)
            (List.flatMap_eq_nil_iff.mpr fun e he => (post_u.quiet e he).up_nil)
            (fun e he => Or.inl (post_u.quiet e he).below_nil)
            (fun e he => Or.inl (post_u.quiet e he).down_nil)
            (by rw [hou_u, List.drop_length]; simp)
            post_u.runs
        let q1 : _root_.Link.Calls.State := { q1_sh with nd := { q.nd with owedUp := q1_sh.nd.owedUp } }
        have hq1_nd : q1.nd = q.nd := by dsimp only [q1]; rw [hou_u]
        have hq1_sh : shadowState q1 = q1_sh := by
          cases q1_sh with | mk arp addrs4 dups nd0 failed4 =>
            dsimp only [shadowState, q1] at hnd_u ⊢
            congr 1; rw [hnd_u]
        have hdups1 : q1.dups = [] := by
          dsimp only [q1]
          cases hd : q1_sh.dups with
          | nil => rfl
          | cons p _ =>
            exfalso
            obtain ⟨o, ho, -⟩ := (post_u.inv.dups_mem p.1).mp ⟨p.2, by rw [hd]; exact List.mem_cons_self⟩
            simp [shadowLink, withMtu, inv.nd_empty.own_len_zero] at ho
        have inv1 : DisabledV6EthInv c s q1 :=
          mk_disabled_inv inv rfl rfl rfl inv.now_lt_max inv.nd_empty.owed_no_nd
            (by rw [hq1_nd]; exact inv.q_link_mtu)
            (by rw [hq1_nd]; exact inv.q_ipv6_disabled)
            (by rw [hq1_nd]; exact inv.q_missed_false)
            (by rw [hq1_nd]; exact inv.nd_empty.q_own_nil) hdups1
            (by rw [hq1_nd]; exact inv.nd_empty.q_cache_none)
            (by rw [hq1_nd]; exact inv.nd_empty.q_routers_none)
            (by rw [hq1_nd]; exact inv.nd_empty.q_owedNa_nil)
            (by rw [hq1_nd]; exact inv.nd_empty.q_owedNs_nil)
            (by rw [hq1_nd]; exact inv.nd_empty.q_enabled_none)
            (by rw [hq1_nd]; exact inv.nd_empty.q_rs_nil)
            (by rw [hq1_sh]; exact post_u.inv) inv.cap post_u.fresh
        have hbytes_a := bytes4_from_be_bytes a
        have hno_tbl : ¬ ∃ ea ∈ q1.arp.table, ea.1.pro = _root_.Link.Eth.etherTypeIPv4 ∧
            ea.1.spa = a.val.map _root_.Link.ofWire := by
          rintro ⟨ea, hea, -, hspa⟩
          exact post_u.spa_ne ea hea (by rw [hspa, hbytes_a])
        have hpermitted : q1.addrs4 = [] ∨ q1.ArpCoolingDown (a.val.map _root_.Link.ofWire) := by
          rcases heligible with hlive | hzero
          · right
            rw [← hbytes_a]
            exact (post_u.inv.arp_coolingDown_iff _).mpr hlive
          · left
            change q1_sh.addrs4 = []
            simp [post_u.inv.addrs4_eq, hzero]
        have href : _root_.Link.Calls.SendRefusable c q1 (readAddress rq.next_hop) rq.bytes.val .localNetwork := by
          rw [hhop]
          exact Or.inr (Or.inl ⟨rfl, by simp [readAddress, a.property], hne_bc, hne_mc, hno_tbl, hpermitted⟩)
        let ev := _root_.Link.Calls.Ev.sendRefused (readAddress rq.next_hop) rq.bytes.val .localNetwork
        have hst : _root_.Link.Calls.Step c q1 ev q1 := ⟨href, rfl⟩
        have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) (esU' ++ [ev]) q1 :=
          .snoc hrun_u hst
        have hrun' := runs_append hrun hrun_es
        have hb_u_nil : esU'.flatMap (_root_.Link.Calls.rfc c).below = [] := by
          rw [hb_u]; exact List.flatMap_eq_nil_iff.mpr fun e he => (post_u.quiet e he).below_nil
        have hd_u_nil : esU'.flatMap (_root_.Link.Calls.rfc c).down = [] := by
          rw [hd_u]; exact List.flatMap_eq_nil_iff.mpr fun e he => (post_u.quiet e he).down_nil
        have hkept' := disabled_kept_extend hrun hrun_es hkept
          (xs := [.above (.request rq), .up (.never .LocalNetwork)])
          (by rw [List.flatMap_append, hb_u_nil]; rfl)
          (by rw [List.flatMap_append, ha_u]; simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, readAddress, _root_.Link.Calls.linkAddressOf, hhop])
          (by rw [List.flatMap_append, hu_u]; exact List.Forall₂.cons rfl .nil)
          (by rw [List.flatMap_append, hd_u_nil]; exact List.Forall₂.nil)
        exact ⟨esU' ++ [ev], ⟨q1, hrun', hkept', inv1⟩,
          (fun e he t' ht' => by
            rcases List.mem_append.mp he with h1 | h2
            · obtain ⟨e0, he0, hte0⟩ := ht_u e h1
              rw [hte0, (post_u.quiet e0 he0).time_eq] at ht'; cases ht'
            · simp at h2; subst h2; cases ht'),
          disabled_onTime hrun' inv1 _ _⟩

/-- `MeetsRfc.arrive` for `DisabledV6EthRel`. -/
theorem disabled_arrive {c : _root_.Link.Calls.Config} {s l h} (now : U64)
    (below : fictionet_interface_frames.Wire (Slice U8)) (hrel : DisabledV6EthRel c s l h) :
    ∃ a s', linkTakes.arrive s now below = ok (a, s') ∧
      Machines.Calls.Hands (fun _ _ => True) below a ∧
      ((∃ es, (a ≠ .Held → DisabledV6EthRel c s' (l ++ es) (h ++ .below below :: Machines.Calls.answer a)) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
        (a = .Held → Machines.Calls.HeldThen linkTakes (_root_.Link.Calls.rfc c)
          (fun _ _ => True) (DisabledV6EthRel c) s' (l ++ es) (h ++ [.below below]) now) ∧
        ∀ x, a = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
          DisabledV6EthRel c s'' (l ++ es ++ es') (h ++ .below below :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
            ((_root_.Link.Calls.rfc c).clock (l ++ es) now) ((_root_.Link.Calls.rfc c).clock (l ++ es) now)) ∨
       (a = .Done ∧ (Machines.Calls.OwesPrepare linkTakes s now ∨ Machines.Calls.HeldBack linkTakes s now) ∧
        (_root_.Link.Calls.rfc c).controlOnly l (_root_.Link.Calls.linkReading.below (Machines.Calls.downs h) (.record below)) ∧
        ∃ es, DisabledV6EthRel c s' (l ++ es) (h ++ [.offered below]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now))) := by
  obtain ⟨q, hrun, hkept, inv⟩ := hrel
  obtain ⟨es_t, q1, hadv, hnow1_val, hle, hlt_max, hrun_t, hsil_t, hclk1, hnd1, hdups1, inv1⟩ :=
    disabled_tick inv now
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hclk_eq := disabled_clock_eq_max hrun inv now
  have hlim : ¬ Slice.len below.bytes > s.receive_limit := by
    have hrl : s.receive_limit = core.num.Usize.MAX := inv.shadow.receive_limit_eq
    rw [hrl]; exact LinkEffect.slice_len_not_gt_max below.bytes
  have hm_eth : s.medium = .Ethernet := inv.shadow.medium
  have hs_eth : { s with medium := .Ethernet } = s := by cases s; simp only at hm_eth; subst hm_eth; rfl
  let raw := below.bytes.val.map _root_.Link.ofWire
  -- Helper for finishing a 1-step arrival outcome that keeps `s1` and `q1` unchanged
  have hfinish_same : ∀ (a : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_frames.Device)
      (ev : _root_.Link.Calls.Ev),
      linkTakes.arrive s now below = ok (a, s1) →
      (a = .Done ∨ ∃ x, a = .Up x) →
      _root_.Link.Calls.Step c q1 ev q1 →
      (_root_.Link.Calls.rfc c).below ev = [.frame raw] →
      (_root_.Link.Calls.rfc c).above ev = [] →
      List.Forall₂ _root_.Link.Calls.linkReading.up (match a with | .Up x => [Machines.Calls.Told.record x] | _ => []) ((_root_.Link.Calls.rfc c).up ev) →
      (_root_.Link.Calls.rfc c).down ev = [] →
      ((_root_.Link.Calls.rfc c).time ev = none ∨ (_root_.Link.Calls.rfc c).time ev = some now1.val) →
      ∃ a' s', linkTakes.arrive s now below = ok (a', s') ∧
        Machines.Calls.Hands (fun _ _ => True) below a' ∧
        ((∃ es, (a' ≠ .Held → DisabledV6EthRel c s' (l ++ es) (h ++ .below below :: Machines.Calls.answer a')) ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
            ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
          (a' = .Held → Machines.Calls.HeldThen linkTakes (_root_.Link.Calls.rfc c)
            (fun _ _ => True) (DisabledV6EthRel c) s' (l ++ es) (h ++ [.below below]) now) ∧
          ∀ x, a' = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
            DisabledV6EthRel c s'' (l ++ es ++ es') (h ++ .below below :: Machines.Calls.answer a' ++ [.above (.refusal why)]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
              ((_root_.Link.Calls.rfc c).clock (l ++ es) now) ((_root_.Link.Calls.rfc c).clock (l ++ es) now)) ∨
         (a' = .Done ∧ (Machines.Calls.OwesPrepare linkTakes s now ∨ Machines.Calls.HeldBack linkTakes s now) ∧
          (_root_.Link.Calls.rfc c).controlOnly l (_root_.Link.Calls.linkReading.below (Machines.Calls.downs h) (.record below)) ∧
          ∃ es, DisabledV6EthRel c s' (l ++ es) (h ++ [.offered below]) ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
            ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now))) := by
    intro a ev harr ha_cases hst hbe hae hue hde hte
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) (es_t ++ [ev]) q1 := .snoc hrun_t hst
    have hrun2 := runs_append hrun hrun_es
    have ht_b : es_t.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).1
    have ht_a : es_t.flatMap (_root_.Link.Calls.rfc c).above = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.1
    have ht_u : es_t.flatMap (_root_.Link.Calls.rfc c).up = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.1
    have ht_d : es_t.flatMap (_root_.Link.Calls.rfc c).down = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.2.1
    have hkept2 := disabled_kept_extend hrun hrun_es hkept
      (xs := .below below :: Machines.Calls.answer a)
      (by
        rw [List.flatMap_append, ht_b, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hbe]
        rcases ha_cases with rfl | ⟨x, rfl⟩ <;> rfl)
      (by
        rw [List.flatMap_append, ht_a, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hae]
        rcases ha_cases with rfl | ⟨x, rfl⟩ <;> rfl)
      (by
        rw [List.flatMap_append, ht_u, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rcases ha_cases with rfl | ⟨x, rfl⟩ <;> exact hue)
      (by
        rw [List.flatMap_append, ht_d, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hde]
        rcases ha_cases with rfl | ⟨x, rfl⟩ <;> exact List.Forall₂.nil)
    refine ⟨a, s1, harr, by cases a <;> trivial, Or.inl ⟨es_t ++ [ev], (fun _ => ⟨q1, hrun2, hkept2, inv1⟩),
      (fun e he t' ht' => by
        rw [hclk_eq, ← hnow1_val]
        rcases List.mem_append.mp he with h1 | h2
        · rcases (hsil_t e h1).2.2.2.2 with hnone | hsome
          · rw [hnone] at ht'; cases ht'
          · rw [hsome] at ht'; exact Option.some.inj ht'.symm
        · simp at h2; subst h2
          rcases hte with hnone | hsome
          · rw [hnone] at ht'; cases ht'
          · rw [hsome] at ht'; exact Option.some.inj ht'.symm),
      disabled_onTime hrun2 inv1 _ _,
      (fun hheld => by rcases ha_cases with h' | ⟨_, h'⟩ <;> rw [h'] at hheld <;> cases hheld),
      (fun x ha_up why _ => by
        subst ha_up
        exact disabled_refused now why ⟨q1, hrun2, hkept2, inv1⟩)⟩⟩
  have harrive_unfold :
      linkTakes.arrive s now below =
      (do
        let r ← fictionet_proto_link.ethernet.decode below.bytes
        match r with
        | .Ok frame =>
          if core.option.Option.is_some frame.tag
          then ok (.Done, s1)
          else do
            let cast ← cast_of frame.destination
            let b1 ← match cast with
              | .Unicast => ok true
              | .Multicast => ok false
              | .Broadcast => ok false
            let b2 ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
              frame.destination s1.address
            if b1 && b2
            then ok (.Done, s1)
            else
              match frame.payload with
              | .Typed kind span =>
                let sub ← core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice U8) below.bytes
                  { start := span.start, «end» := span.end }
                Link.client Mem s1 frame.source kind cast sub
              | .Llc _ => ok (.Done, s1)
        | .Err _ => ok (.Done, s1)) := by
    change Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive Mem s now below = _
    have hadv_c : Link.advance Mem { s with medium := .Ethernet } (callNow now) = ok s1 := by
      rw [hs_eth, advance_spec, callNow_callNow]
    exact LinkEffect.arrive_eth_eq Mem s now (callNow now) below s1 (LinkLayerState.call_time_eq now) hm_eth hadv_c hlim
  obtain ⟨decOut, hdec, hdec_rfc⟩ := LinkRfc.eth_receives_rfc below.bytes
  cases decOut with
  | Err err =>
    have harr : linkTakes.arrive s now below = ok (.Done, s1) := by
      rw [harrive_unfold, hdec, Std.bind_ok]
    dsimp only at hdec_rfc
    let err' : _root_.Link.Eth.Error :=
      match err with
      | .TooShort => .tooShort
      | .TooLong => .tooLong
      | .UndefinedLengthType => .undefinedLengthType
      | .LengthMismatch => .lengthMismatch
      | .ReservedVid => .reservedVid
    have hrec_err : _root_.Link.Eth.Receives raw (.error err') := by cases err <;> exact hdec_rfc
    have hst : _root_.Link.Calls.Step c q1 (.station (.bad raw err')) q1 :=
      LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
        { station := ⟨hrec_err, rfl⟩, missed := rfl, next := by cases q1; rfl,
          ip_not_nd := (fun _ _ _ hc => by cases hc), medium := Or.inr inv1.shadow.bareIp_false }⟩
    exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl)
  | Ok frame =>
    dsimp only at hdec_rfc
    let f : _root_.Link.Eth.Frame :=
      { dst := macOf frame.destination
        src := macOf frame.source
        tag := frame.tag.map fun v => _root_.Link.Eth.tciOf (v.val / 256) (v.val % 256)
        payload := match frame.payload with
          | .Typed n sp => .typed n.val
              (((below.bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map _root_.Link.ofWire)
          | .Llc sp => .llc
              (((below.bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map _root_.Link.ofWire) }
    have hf_rec : _root_.Link.Eth.Receives raw (.ok f) := hdec_rfc
    have hdone_drop :
        linkTakes.arrive s now below = ok (.Done, s1) →
        _root_.Link.Eth.HandsUp c.station.recog f none →
        (∀ x, _root_.Link.Arp.ofFrame f = some x → ¬ c.station.recog.Recognizes f.dst) →
        ∃ a' s', linkTakes.arrive s now below = ok (a', s') ∧
          Machines.Calls.Hands (fun _ _ => True) below a' ∧
          ((∃ es, (a' ≠ .Held → DisabledV6EthRel c s' (l ++ es) (h ++ .below below :: Machines.Calls.answer a')) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
            (a' = .Held → Machines.Calls.HeldThen linkTakes (_root_.Link.Calls.rfc c)
              (fun _ _ => True) (DisabledV6EthRel c) s' (l ++ es) (h ++ [.below below]) now) ∧
            ∀ x, a' = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
              DisabledV6EthRel c s'' (l ++ es ++ es') (h ++ .below below :: Machines.Calls.answer a' ++ [.above (.refusal why)]) ∧
              (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
              Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
                ((_root_.Link.Calls.rfc c).clock (l ++ es) now) ((_root_.Link.Calls.rfc c).clock (l ++ es) now)) ∨
           (a' = .Done ∧ (Machines.Calls.OwesPrepare linkTakes s now ∨ Machines.Calls.HeldBack linkTakes s now) ∧
            (_root_.Link.Calls.rfc c).controlOnly l (_root_.Link.Calls.linkReading.below (Machines.Calls.downs h) (.record below)) ∧
            ∃ es, DisabledV6EthRel c s' (l ++ es) (h ++ [.offered below]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now))) := by
      intro harr hhands_none harp_not_rec
      by_cases hv6 : ∃ data, f.payload = .typed etherTypeIPv6 data
      · have hst : _root_.Link.Calls.Step c q1 (.ipv6DisabledDrop raw f) q1 :=
          ⟨inv1.shadow.bareIp_false, inv1.q_ipv6_disabled, hf_rec, hv6, rfl⟩
        exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl)
      · cases hof : _root_.Link.Arp.ofFrame f with
        | some x =>
          have hst : _root_.Link.Calls.Step c q1 (.station (.arpIgnored raw f)) q1 :=
            LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
              { station := ⟨hf_rec, ⟨x, hof⟩, Or.inl (harp_not_rec x hof), rfl⟩,
                missed := rfl, next := by cases q1; rfl,
                ip_not_nd := (fun _ _ _ hc => by cases hc), medium := Or.inr inv1.shadow.bareIp_false }⟩
          exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl)
        | none =>
          have hst : _root_.Link.Calls.Step c q1 (.station (.ip raw f none)) q1 :=
            LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
              { station := ⟨hf_rec, hof, hhands_none, rfl⟩,
                missed := rfl, next := by cases q1; rfl,
                ip_not_nd := (fun _ _ _ heq => by
                  cases heq
                  exact ⟨fun ⟨_, ip, icmp, _, _, d, hfd, _⟩ => hv6 ⟨d, hfd⟩, Or.inr hv6⟩),
                medium := Or.inr inv1.shadow.bareIp_false }⟩
          exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl)
    by_cases htag_some : frame.tag.isSome = true
    · have harr : linkTakes.arrive s now below = ok (.Done, s1) := by
        rw [harrive_unfold, hdec, Std.bind_ok]
        simp only [core.option.Option.is_some, htag_some, ↓reduceIte]
      have hftag_ne : f.tag ≠ none := by intro h; simp [f] at h; simp [h] at htag_some
      exact hdone_drop harr (by unfold _root_.Link.Eth.HandsUp; simp [hftag_ne])
        (fun x hof => by simp [_root_.Link.Arp.ofFrame, hftag_ne] at hof)
    · have hftag0 : f.tag = none := by cases h : frame.tag <;> simp_all [f]
      obtain ⟨cast, cast_of_post⟩ := LinkLayerEthArrive.cast_of_spec frame.destination
      have hcast_ok := cast_of_post.run
      have hcast_eq := cast_of_post.read_cast
      have huni_iff := cast_of_post.unicast_iff
      have hb1 : ∀ x : fictionet_interface_packets.LinkCast, (match x with
          | .Unicast => ok true
          | .Multicast => ok false
          | .Broadcast => ok false) = ok (!LinkLayerEthArrive.isGroupCast x) := fun x => by
        cases x <;> rfl
      by_cases hother : ((!LinkLayerEthArrive.isGroupCast cast) && decide (frame.destination.val ≠ s1.address.val)) = true
      · have harr : linkTakes.arrive s now below = ok (.Done, s1) := by
          rw [harrive_unfold, hdec, Std.bind_ok]
          simp only [core.option.Option.is_some, htag_some, Bool.false_eq_true, ↓reduceIte]
          rw [hcast_ok, Std.bind_ok, hb1 cast, Std.bind_ok, LinkStationSend.array_ne, Std.bind_ok]
          simp only [hother, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hother
        have hcast_u : cast = .Unicast := by
          cases hcg : cast <;> simp [hcg, LinkLayerEthArrive.isGroupCast] at hother ⊢
        have hnot_grp : _root_.Link.Eth.isGroup (macOf frame.destination) = false := huni_iff.mp hcast_u
        have hnot_rec : ¬ c.station.recog.Recognizes f.dst := by
          intro hrec
          have hr := (LinkLayerEthArrive.recognizes_iff_of_stateInv inv1.shadow frame.destination).mp hrec
          rcases hr with hg | heq
          · rw [hnot_grp] at hg; cases hg
          · exact hother.2 heq
        exact hdone_drop harr (LinkLayerEthArrive.handsUp_unrecognized hnot_rec) (fun _ _ => hnot_rec)
      · have hother_f : ((!LinkLayerEthArrive.isGroupCast cast) && decide (frame.destination.val ≠ s1.address.val)) = false :=
          Bool.eq_false_iff.mpr hother
        have hrecog : c.station.recog.Recognizes f.dst := by
          apply (LinkLayerEthArrive.recognizes_iff_of_stateInv inv1.shadow frame.destination).mpr
          cases hg : _root_.Link.Eth.isGroup (macOf frame.destination) with
          | true => exact Or.inl rfl
          | false =>
            right
            by_contra hne
            apply hother
            simp only [huni_iff.mpr hg, LinkLayerEthArrive.isGroupCast, Bool.not_false, Bool.true_and, decide_eq_true_eq]
            exact hne
        cases hpl : frame.payload with
        | Llc sp =>
          have harr : linkTakes.arrive s now below = ok (.Done, s1) := by
            rw [harrive_unfold, hdec, Std.bind_ok]
            simp only [core.option.Option.is_some, htag_some, Bool.false_eq_true, ↓reduceIte]
            rw [hcast_ok, Std.bind_ok, hb1 cast, Std.bind_ok, LinkStationSend.array_ne, Std.bind_ok, hother_f]
            simp only [Bool.false_eq_true, ↓reduceIte, hpl]
          have hf_llc : f.payload = .llc
              (((below.bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map _root_.Link.ofWire) := by
            simp [f, hpl]
          cases harpf : _root_.Link.Arp.ofFrame f with
          | none =>
            have hst : _root_.Link.Calls.Step c q1 (.station (.ip raw f none)) q1 :=
              LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
                { station := ⟨hf_rec, harpf, LinkLayerEthArrive.handsUp_llc_none hf_llc, rfl⟩,
                  missed := rfl, next := by cases q1; rfl,
                  ip_not_nd := (fun _ _ _ heq => by
                    cases heq
                    exact ⟨fun ⟨_, hnd⟩ => LinkLayerEthArrive.not_carriesNd_of_llc hf_llc hnd,
                      Or.inr (fun ⟨_, hd⟩ => by rw [hf_llc] at hd; cases hd)⟩),
                  medium := Or.inr inv1.shadow.bareIp_false }⟩
            exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl)
          | some x =>
            have hst : _root_.Link.Calls.Step c q1 (.station (.arpIgnored raw f)) q1 :=
              LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
                { station := ⟨hf_rec, ⟨x, harpf⟩, Or.inr (Or.inl ⟨_, hf_llc⟩), rfl⟩,
                  missed := rfl, next := by cases q1; rfl,
                  ip_not_nd := (fun _ _ _ hc => by cases hc), medium := Or.inr inv1.shadow.bareIp_false }⟩
            exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl)
        | Typed kind span =>
          obtain ⟨hb1_le, hb2_le⟩ := LinkLayerEthArrive.eth_decode_typed_bounds below.bytes hdec hpl
          obtain ⟨sub, hsub_ok, hsub_val⟩ := LinkLayerEthArrive.eth_slice_range_spec below.bytes span.start span.end hb1_le hb2_le
          have hf_pay' : f.payload = .typed kind.val (sub.val.map _root_.Link.ofWire) := by
            simp [f, hpl, hsub_val]
          have harr_client : linkTakes.arrive s now below = Link.client Mem s1 frame.source kind cast sub := by
            rw [harrive_unfold, hdec, Std.bind_ok]
            simp only [core.option.Option.is_some, htag_some, Bool.false_eq_true, ↓reduceIte]
            rw [hcast_ok, Std.bind_ok, hb1 cast, Std.bind_ok, LinkStationSend.array_ne, Std.bind_ok, hother_f]
            simp only [Bool.false_eq_true, ↓reduceIte, hpl]
            rw [hsub_ok, Std.bind_ok]
          obtain ⟨own, hown_ok, hown_iff⟩ := LinkLayerEthArrive.sent_here_spec s1 frame.source kind cast
          by_cases hown_t : own = true
          · have hsent := hown_iff.mp hown_t
            have harr : linkTakes.arrive s now below = ok (.Done, s1) := by
              rw [harr_client]; unfold Link.client; rw [hown_ok, Std.bind_ok, hown_t]; simp only [↓reduceIte]
            have hf_v4 : f.payload = .typed _root_.Link.Eth.etherTypeIPv4 (sub.val.map _root_.Link.ofWire) := by
              rw [hf_pay', hsent.2.1, LinkLayerEthArrive.ipv4_val]
            have hownf : _root_.Link.Eth.OwnMulticast c.station.recog f :=
              (LinkLayerEthArrive.ownMulticast_iff inv1.shadow rfl rfl hcast_eq hf_pay').mpr hsent
            have hst : _root_.Link.Calls.Step c q1 (.station (.ip raw f none)) q1 :=
              LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
                { station := ⟨hf_rec, LinkLayerEthArrive.arp_ofFrame_typed_ne_arp hf_v4 (by decide),
                    LinkLayerEthArrive.handsUp_own hownf, rfl⟩,
                  missed := rfl, next := by cases q1; rfl,
                  ip_not_nd := (fun _ _ _ heq => by
                    cases heq
                    exact ⟨fun ⟨_, hnd⟩ => LinkLayerEthArrive.not_carriesNd_of_typed_ne_ipv6 hf_v4 (by decide) hnd,
                      Or.inr (fun ⟨_, hd⟩ => by rw [hf_v4] at hd; cases hd)⟩),
                  medium := Or.inr inv1.shadow.bareIp_false }⟩
            exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl)
          · have hown_f : own = false := Bool.eq_false_iff.mpr hown_t
            have hnot_own : ¬ _root_.Link.Eth.OwnMulticast c.station.recog f := by
              intro ho
              have ht := (LinkLayerEthArrive.ownMulticast_iff inv1.shadow rfl rfl hcast_eq hf_pay').mp ho
              exact hown_t (hown_iff.mpr ht)
            obtain ⟨o_in, input_of_post⟩ := LinkLayerEthArrive.input_of_spec kind cast sub
            have ho_in := input_of_post.run
            have ho4 := input_of_post.ipv4
            have ho6 := input_of_post.ipv6
            have ho_none := input_of_post.other
            by_cases hk4 : kind = IPV4
            · have hne6 : kind ≠ IPV6 := fun h => by
                have := hk4.symm.trans h; simp [IPV4, IPV6] at this
              have harr : linkTakes.arrive s now below = ok (.Up (.Packet (.Ipv4 sub cast)), s1) := by
                rw [harr_client]; unfold Link.client
                rw [hown_ok, Std.bind_ok, hown_f, ho_in, Std.bind_ok, ho4 hk4]
                simp only [Bool.false_eq_true, hne6, ↓reduceIte]
              have hf_v4 : f.payload = .typed _root_.Link.Eth.etherTypeIPv4 (sub.val.map _root_.Link.ofWire) := by
                rw [hf_pay', hk4, LinkLayerEthArrive.ipv4_val]
              have hst : _root_.Link.Calls.Step c q1
                  (.station (.ip raw f (some (LinkLayerState.readIpInput (.Ipv4 sub cast))))) q1 :=
                LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
                  { station := ⟨hf_rec, LinkLayerEthArrive.arp_ofFrame_typed_ne_arp hf_v4 (by decide),
                      LinkLayerEthArrive.handsUp_typed_ipv4 hrecog hftag0 hnot_own hf_v4 hcast_eq, rfl⟩,
                    missed := rfl, next := by cases q1; rfl,
                    ip_not_nd := (fun _ _ _ heq => by
                      cases heq
                      exact ⟨fun ⟨_, hnd⟩ => LinkLayerEthArrive.not_carriesNd_of_typed_ne_ipv6 hf_v4 (by decide) hnd,
                        Or.inr (fun ⟨_, hd⟩ => by rw [hf_v4] at hd; cases hd)⟩),
                    medium := Or.inr inv1.shadow.bareIp_false }⟩
              exact hfinish_same (.Up (.Packet (.Ipv4 sub cast))) _ harr (Or.inr ⟨_, rfl⟩) hst rfl rfl
                (.cons (by cases cast <;> rfl) .nil) rfl (Or.inl rfl)
            · by_cases hk6 : kind = IPV6
              · have harr : linkTakes.arrive s now below = ok (.Done, s1) := by
                  rw [harr_client]; unfold Link.client
                  rw [hown_ok, Std.bind_ok, hown_f, ho_in, Std.bind_ok, ho6 hk6]
                  simp only [Bool.false_eq_true, hk6, ↓reduceIte]
                  rw [inv1.ipv6_disabled_true, Std.bind_ok]
                  simp only [↓reduceIte]
                have hv6 : ∃ d, f.payload = .typed etherTypeIPv6 d :=
                  ⟨sub.val.map _root_.Link.ofWire, by rw [hf_pay', hk6, LinkLayerEthArrive.ipv6_val]⟩
                have hst : _root_.Link.Calls.Step c q1 (.ipv6DisabledDrop raw f) q1 :=
                  ⟨inv1.shadow.bareIp_false, inv1.q_ipv6_disabled, hf_rec, hv6, rfl⟩
                exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl)
              · by_cases hka : kind = ARP
                · have hf_pay_arp : f.payload = .typed etherTypeArp (sub.val.map _root_.Link.ofWire) := by
                    rw [hf_pay', hka, LinkLayerEthArrive.arp_val]
                  by_cases hfull : s1.owed_len.val = 8
                  · -- Pruning leaves the full ARP queue intact.
                    have hnot_due : ¬ (s1.now ≥ s1.due) := by
                      change ¬ (now1 ≥ s.due); rw [inv.nd_empty.due_max]
                      intro hge; have hge' : (core.num.U64.MAX).val ≤ now1.val := hge; rw [u64_max_val] at hge'
                      have hnow1_lt : now1.val < U64.max := hlt_max
                      omega
                    have hpos_o : s1.owed_len > 0#usize := by change (0 : Nat) < s1.owed_len.val; omega
                    have hpr : discovery.Link.prune_owed Mem s1 s1.now = ok s1 :=
                      prune_owed_noop hnot_due inv1.shadow.owed_start_lt inv1.shadow.owed_len_le inv1.nd_empty.owed_no_nd
                    have queueFull : s1.owed_len = 8#usize := UScalar.eq_of_val_eq hfull
                    have harr : linkTakes.arrive s now below = ok (.Done, s1) := by
                      rw [harr_client]; unfold Link.client
                      rw [hown_ok, Std.bind_ok, hown_f, ho_in, Std.bind_ok, ho_none hk4 hk6]
                      simp only [Bool.false_eq_true, hka, ↓reduceIte]
                      simp only [LinkEffect.arp_frame_eq, queueFull, ↓reduceIte,
                        ite_eq_right hnot_due, Std.bind_ok, hpr]
                    have howes : Machines.Calls.OwesPrepare linkTakes s now ∨
                        Machines.Calls.HeldBack linkTakes s now := by
                      have startBelowCapacity : s1.owed_start.val < 8 := inv1.shadow.owed_start_lt
                      obtain ⟨item, hitem, -⟩ := Library.ok_of_spec
                        (Slice.index_usize_spec s1.owed.to_slice s1.owed_start
                          (by simpa [Slice.length, Array.val_to_slice, s1.owed.property] using startBelowCapacity))
                      obtain ⟨n_len, post_len⟩ := LinkLayerNdWire.owed_len_of_spec item
                      have hsettle : LinkEffect.PrepareSettle Mem s now s1 s1 s1 :=
                        { advance := hadv, timers := .early hnot_due, prune := .owed hpos_o hpr }
                      have notEmpty : s1.owed_len ≠ 0#usize := by
                        rw [queueFull]; decide
                      by_cases hheld : LinkEffect.deferredAt s1.deferred s1.now = true
                      · -- The owed queue is full and its front frame was deferred at the
                        -- link's time: `prepare` answers none, and after `unblocked` it offers
                        -- that frame.
                        exact Or.inr (LinkLayerNdBridge.heldBack_of_settle hsettle (by omega) startBelowCapacity)
                      have hdef : LinkEffect.deferredAt s1.deferred s1.now = false := by simpa using hheld
                      refine Or.inl ⟨{ len := n_len, requested := (), least := 0#usize }, s1, ?_⟩
                      exact (LinkEffect.prepare_effect Mem s now _ s1).mpr
                        (.owed hsettle hdef notEmpty (mem_owed_ref s1.owed) hitem post_len.run)
                    have hctrl : (_root_.Link.Calls.rfc c).controlOnly l
                        (_root_.Link.Calls.linkReading.below (Machines.Calls.downs h) (.record below)) :=
                      Or.inl ⟨f, hf_rec, by simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hftag0, hf_pay_arp]⟩
                    have hrun1 := runs_append hrun hrun_t
                    have hkept1 := disabled_kept_extend hrun hrun_t hkept (xs := [.offered below])
                      (by rw [List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).1]; rfl)
                      (by rw [List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.1]; rfl)
                      (by rw [List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.1]; exact .nil)
                      (by rw [List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.2.1]; exact .nil)
                    exact ⟨.Done, s1, harr, trivial, Or.inr ⟨rfl, howes, hctrl, es_t, ⟨q1, hrun1, hkept1, inv1⟩,
                      (fun e he t' ht' => by
                        rw [hclk_eq, ← hnow1_val]
                        rcases (hsil_t e he).2.2.2.2 with hnone | hsome
                        · rw [hnone] at ht'; cases ht'
                        · rw [hsome] at ht'; exact Option.some.inj ht'.symm),
                      disabled_onTime hrun1 inv1 _ _⟩⟩
                  · -- `s1.owed_len < 8`: run `arp_spec` on `inv1.shadow` and project back to `c`!
                    have howed_lt : s1.owed_len.val < 8 := by have hle8 : s1.owed_len.val ≤ 8 := inv1.shadow.owed_len_le; omega
                    obtain ⟨s2_sh, es_arp, q2_sh, post_arp⟩ :=
                      arp_spec inv1.shadow raw f sub hf_rec hrecog hftag0 hf_pay_arp howed_lt
                    let s2 : ArrayLink := withMtu s.device_mtu s2_sh
                    obtain ⟨harp_real, hd2, hnd2, hdue2, hnow2, hou2, hous2, houl2, hno_nd2⟩ :=
                      arp_withMtu s.device_mtu (shadowLink s1) s1.now sub s2_sh post_arp.run
                    have hs1_eq_arp : withMtu s.device_mtu (shadowLink s1) = s1 := withMtu_self inv1.s_link_mtu
                    rw [hs1_eq_arp] at harp_real
                    have hsh_s2 : shadowLink s2 = s2_sh := by
                      dsimp only [s2]; rw [shadowLink_withMtu]; have hdm : s2_sh.device_mtu = 1500#u32 := hd2
                      dsimp only [shadowLink]; rw [← hdm]; exact withMtu_self (by rw [hdm, hnd2]; rfl)
                    have hou_eq2 : q2_sh.nd.owedUp = q1.nd.owedUp := by
                      change q2_sh.nd.owedUp = (shadowState q1).nd.owedUp
                      rw [post_arp.inv.owed_up_eq, inv1.shadow.owed_up_eq]
                      rw [hou2, hous2, houl2]
                    obtain ⟨es_arp', hrun_arp, hb_arp', ha_arp', hu_arp', hd_arp', ht_arp'⟩ :=
                      project_arp_runs (c := c) inv1.shadow.bareIp_false inv1.q_ipv6_disabled inv1.q_missed_false
                        post_arp.above_out post_arp.up_out
                        (fun e he => by
                          by_cases hbe : (_root_.Link.Calls.rfc (shadowCfg c)).below e = []
                          · exact Or.inl hbe
                          · right
                            have hmem_e : ∀ b0 ∈ (_root_.Link.Calls.rfc (shadowCfg c)).below e, b0 = .frame raw := by
                              intro b0 hb0
                              have h1 : b0 ∈ es_arp.flatMap (_root_.Link.Calls.rfc (shadowCfg c)).below :=
                                List.mem_flatMap.mpr ⟨e, he, hb0⟩
                              rw [post_arp.below_out, List.mem_singleton] at h1; exact h1
                            have hlen_le1 : ((_root_.Link.Calls.rfc (shadowCfg c)).below e).length ≤ 1 := by
                              cases e <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps]
                              rename_i se; cases se <;> simp
                            cases hbl : (_root_.Link.Calls.rfc (shadowCfg c)).below e with
                            | nil => exact absurd hbl hbe
                            | cons b0 rest =>
                              have hrest : rest = [] := by
                                rw [hbl] at hlen_le1; cases rest with | nil => rfl | cons _ _ => simp at hlen_le1
                              subst hrest
                              have hb0 := hmem_e b0 (by rw [hbl]; exact List.mem_cons_self)
                              subst hb0
                              exact ⟨raw, f, rfl, hf_rec, by simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hftag0, hf_pay_arp]⟩)
                        (fun e he => Or.inl (List.flatMap_eq_nil_iff.mp post_arp.down_out e he))
                        (by rw [hou_eq2, List.drop_length]; simp)
                        post_arp.runs
                    let q2 : _root_.Link.Calls.State := { q2_sh with nd := { q1.nd with owedUp := q2_sh.nd.owedUp } }
                    have hne2 : NdEmpty s2 q2 :=
                      { due_max := by dsimp only [s2, withMtu]; rw [hdue2]; exact inv1.nd_empty.due_max
                        own_len_zero := by dsimp only [s2, withMtu]; rw [hnd2]; exact inv1.nd_empty.own_len_zero
                        cache_empty := by dsimp only [s2, withMtu]; rw [hnd2]; exact inv1.nd_empty.cache_empty
                        routers_empty := by dsimp only [s2, withMtu]; rw [hnd2]; exact inv1.nd_empty.routers_empty
                        enabled_no := by dsimp only [s2, withMtu]; rw [hnd2]; exact inv1.nd_empty.enabled_no
                        solicit_at_max := by dsimp only [s2, withMtu]; rw [hnd2]; exact inv1.nd_empty.solicit_at_max
                        owed_no_nd := hno_nd2 inv1.nd_empty.owed_no_nd inv1.shadow.owed_start_lt inv1.shadow.owed_len_le
                        q_own_nil := inv1.nd_empty.q_own_nil,
                        q_dups_nil := by
                          cases hd : q2_sh.dups with
                          | nil => rfl
                          | cons x _ =>
                            exfalso
                            obtain ⟨o, ho, -⟩ := (post_arp.inv.dups_mem x.1).mp ⟨x.2, by rw [hd]; exact List.mem_cons_self⟩
                            have h0 : s2_sh.nd.own_len.val = 0 := by rw [hnd2]; change s1.nd.own_len.val = 0; rw [inv1.nd_empty.own_len_zero]; rfl
                            simp [h0] at ho,
                        q_cache_none := inv1.nd_empty.q_cache_none,
                        q_routers_none := inv1.nd_empty.q_routers_none,
                        q_owedNa_nil := inv1.nd_empty.q_owedNa_nil,
                        q_owedNs_nil := inv1.nd_empty.q_owedNs_nil,
                        q_enabled_none := inv1.nd_empty.q_enabled_none,
                        q_rs_nil := inv1.nd_empty.q_rs_nil }
                    have hsh_inv2 : StateInv (shadowCfg c) (shadowLink s2) (shadowState q2) := by
                      have hq2_eq : shadowState q2 = { q2_sh with nd := { (shadowState q1).nd with owedUp := q2_sh.nd.owedUp } } := rfl
                      rw [hsh_s2, hq2_eq]
                      exact stateInv_replace_nd inv1.shadow post_arp.inv hnd2 hnow2
                        hne2.owed_no_nd inv1.nd_empty.q_owedNa_nil
                        (LinkLayerProgress.runs_keeps_deferrals post_arp.runs
                          (LinkLayerProgress.no_deferred_of_flatMap_below post_arp.below_out (by simp)))
                    obtain ⟨es_fl, q2_fl, hrun_fl, hsil_fl, hclk_fl, hfresh_fl, inv2_sh', hnd2_fl, hdups2_fl⟩ :=
                      disabled_flush_arp hsh_inv2 inv1.q_ipv6_disabled inv1.q_missed_false inv1.q_link_mtu hne2
                    have room : s1.owed_len ≠ 8#usize := fun eq => hfull (congrArg (·.val) eq)
                    have harp_frame_sh : Link.arp_frame Mem (shadowLink s1) sub = ok s2_sh := by
                      have roomShadow : (shadowLink s1).owed_len ≠ 8#usize := room
                      rw [LinkEffect.arp_frame_eq, ite_eq_right roomShadow, Std.bind_ok, ite_eq_right roomShadow]
                      exact post_arp.run
                    have hcap2 : ResolutionCapacity (shadowLink s2) := by
                      rw [hsh_s2]
                      have harr_sh : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
                          Mem (shadowLink s1) s1.now below = ok (.Done, s2_sh) := by
                        have hsh_eth : { shadowLink s1 with medium := .Ethernet } = shadowLink s1 := by
                          change withMtu 1500#u32 { s1 with medium := .Ethernet } = withMtu 1500#u32 s1
                          have hs1_eth : { s1 with medium := .Ethernet } = s1 := by
                            cases s; simp only [s1] at hm_eth ⊢; rw [hm_eth]
                          rw [hs1_eth]
                        have hadv_sh : Link.advance Mem { shadowLink s1 with medium := .Ethernet } (callNow s1.now) = ok (shadowLink s1) := by
                          have hgt : ¬ (callNow s1.now > (shadowLink s1).now) := not_callNow_gt (Nat.min_le_left _ _)
                          rw [hsh_eth, advance_spec, callNow_callNow, ite_eq_right hgt]
                        have hsh_addr : (shadowLink s1).address = s1.address := rfl
                        have hown_sh : Link.sent_here Mem (shadowLink s1) frame.source kind cast = ok false :=
                          hown_ok.trans (by rw [hown_f])
                        have harrive_sh_body :
                            Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
                              Mem (shadowLink s1) s1.now below =
                            (do
                              let r ← fictionet_proto_link.ethernet.decode below.bytes
                              match r with
                              | .Ok frame =>
                                if core.option.Option.is_some frame.tag
                                then ok (.Done, shadowLink s1)
                                else do
                                  let cast ← cast_of frame.destination
                                  let b1 ← match cast with
                                    | .Unicast => ok true
                                    | .Multicast => ok false
                                    | .Broadcast => ok false
                                  let b2 ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
                                    frame.destination (shadowLink s1).address
                                  if b1 && b2
                                  then ok (.Done, shadowLink s1)
                                  else
                                    match frame.payload with
                                    | .Typed kind span =>
                                      let sub ← core.slice.index.Slice.index
                                        (core.slice.index.SliceIndexRangeUsizeSlice U8) below.bytes
                                        { start := span.start, «end» := span.end }
                                      Link.client Mem (shadowLink s1) frame.source kind cast sub
                                    | .Llc _ => ok (.Done, shadowLink s1)
                              | .Err _ => ok (.Done, shadowLink s1)) :=
                          LinkEffect.arrive_eth_eq Mem (shadowLink s1) s1.now (callNow s1.now) below (shadowLink s1)
                            (LinkLayerState.call_time_eq s1.now) inv1.shadow.medium hadv_sh hlim
                        rw [harrive_sh_body, hdec, Std.bind_ok]
                        simp only [core.option.Option.is_some, htag_some, Bool.false_eq_true, ↓reduceIte]
                        rw [hcast_ok, Std.bind_ok, hb1 cast, Std.bind_ok, hsh_addr, LinkStationSend.array_ne, Std.bind_ok, hother_f]
                        simp only [Bool.false_eq_true, ↓reduceIte, hpl]
                        rw [hsub_ok, Std.bind_ok]
                        unfold Link.client
                        rw [hown_sh, Std.bind_ok, ho_in, Std.bind_ok, ho_none hk4 hk6]
                        simp only [Bool.false_eq_true, hka, ↓reduceIte]
                        rw [harp_frame_sh, Std.bind_ok]
                      exact LinkLayerResCap.arrive_preserves_resolution_capacity inv1.shadow inv1.cap harr_sh
                    have hs2_nd_arp : s2.nd = s1.nd := by
                      have h1 : s2.nd = { s2_sh.nd with link_mtu := s.device_mtu } := rfl
                      have h2 : (shadowLink s1).nd = { s.nd with link_mtu := 1500#u32 } := rfl
                      rw [h1, hnd2, h2]
                      have hlm : s.nd.link_mtu = s.device_mtu := inv.s_link_mtu
                      dsimp only [s1]; generalize s.nd = nd0 at hlm ⊢; cases nd0; simp only at hlm ⊢; subst hlm; rfl
                    have inv2 : DisabledV6EthInv c s2 q2_fl :=
                      mk_disabled_inv inv1 rfl hs2_nd_arp
                        hdue2 (by dsimp only [s2, withMtu]; rw [hnow2]; exact hlt_max) hne2.owed_no_nd
                        (by rw [hnd2_fl]; exact inv1.q_link_mtu)
                        (by rw [hnd2_fl]; exact inv1.q_ipv6_disabled)
                        (by rw [hnd2_fl]; exact inv1.q_missed_false)
                        (by rw [hnd2_fl]; exact hne2.q_own_nil) (by rw [hdups2_fl]; exact hne2.q_dups_nil)
                        (by rw [hnd2_fl]; exact hne2.q_cache_none) (by rw [hnd2_fl]; exact hne2.q_routers_none)
                        (by rw [hnd2_fl]; exact hne2.q_owedNa_nil) (by rw [hnd2_fl]; exact hne2.q_owedNs_nil)
                        (by rw [hnd2_fl]; exact hne2.q_enabled_none) (by rw [hnd2_fl]; exact hne2.q_rs_nil)
                        inv2_sh' hcap2 hfresh_fl
                    have harr : linkTakes.arrive s now below = ok (.Done, s2) := by
                      rw [harr_client]; unfold Link.client
                      rw [hown_ok, Std.bind_ok, hown_f, ho_in, Std.bind_ok, ho_none hk4 hk6]
                      simp only [Bool.false_eq_true, hka, ↓reduceIte]
                      rw [LinkEffect.arp_frame_eq, ite_eq_right room, Std.bind_ok, ite_eq_right room,
                        harp_real, Std.bind_ok]
                    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) (es_t ++ es_arp' ++ es_fl) q2_fl :=
                      runs_append (runs_append hrun_t hrun_arp) hrun_fl
                    have hrun2 := runs_append hrun hrun_es
                    have hkept2 := disabled_kept_extend hrun hrun_es hkept
                      (xs := .below below :: Machines.Calls.answer .Done)
                      (by
                        have ht_b : es_t.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).1
                        have hf_b : es_fl.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl e he).below_nil
                        simp [Machines.Calls.answer, Machines.Calls.tookBelow, ht_b, hf_b, hb_arp', _root_.Link.Calls.linkReading]
                        exact post_arp.below_out)
                      (by
                        have ht_a : es_t.flatMap (_root_.Link.Calls.rfc c).above = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.1
                        have hf_a : es_fl.flatMap (_root_.Link.Calls.rfc c).above = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl e he).above_nil
                        simp [Machines.Calls.answer, Machines.Calls.tookAbove, ht_a, hf_a, ha_arp'])
                      (by
                        have ht_u : es_t.flatMap (_root_.Link.Calls.rfc c).up = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.1
                        have hf_u : es_fl.flatMap (_root_.Link.Calls.rfc c).up = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl e he).up_nil
                        simp [Machines.Calls.answer, Machines.Calls.ups, ht_u, hf_u, hu_arp'])
                      (by
                        have ht_d : es_t.flatMap (_root_.Link.Calls.rfc c).down = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.2.1
                        have hf_d : es_fl.flatMap (_root_.Link.Calls.rfc c).down = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl e he).down_nil
                        simp [Machines.Calls.answer, Machines.Calls.downs, ht_d, hf_d, hd_arp', post_arp.down_out])
                    refine ⟨.Done, s2, harr, trivial, Or.inl ⟨es_t ++ es_arp' ++ es_fl, (fun _ => ⟨q2_fl, hrun2, hkept2, inv2⟩),
                      (fun e he t' ht' => by
                        rw [hclk_eq, ← hnow1_val]
                        rcases List.mem_append.mp he with h1 | h3
                        · rcases List.mem_append.mp h1 with h1a | h2
                          · rcases (hsil_t e h1a).2.2.2.2 with hnone | hsome
                            · rw [hnone] at ht'; cases ht'
                            · rw [hsome] at ht'; exact Option.some.inj ht'.symm
                          · obtain ⟨e0, he0, hte0⟩ := ht_arp' e h2
                            rw [hte0] at ht'
                            rcases post_arp.time_ok e0 he0 with hnone | hsome
                            · rw [hnone] at ht'; cases ht'
                            · rw [hsome] at ht'; exact Option.some.inj ht'.symm
                        · have ht_fl := (hsil_fl e h3).time_eq
                          rw [ht_fl] at ht'
                          have hclk2 : q2.arp.clock = now1.val := by
                            have hce := hsh_inv2.clock_eq
                            change q2.arp.clock = s2.now.val at hce
                            rw [hce]; dsimp only [s2, withMtu]; rw [hnow2]; rfl
                          rw [hclk2] at ht'; exact Option.some.inj ht'.symm),
                      disabled_onTime hrun2 inv2 _ _,
                      (fun hc => by cases hc), (fun _ hc => by cases hc)⟩⟩
                · -- Other EtherType (`kind ∉ {IPV4, IPV6, ARP}`)
                  have harr : linkTakes.arrive s now below = ok (.Done, s1) := by
                    rw [harr_client]; unfold Link.client
                    rw [hown_ok, Std.bind_ok, hown_f, ho_in, Std.bind_ok, ho_none hk4 hk6]
                    simp [hka]
                  have hne4_v : kind.val ≠ _root_.Link.Eth.etherTypeIPv4 := fun h =>
                    hk4 (UScalar.eq_of_val_eq (by rw [h, LinkLayerEthArrive.ipv4_val]))
                  have hne6_v : kind.val ≠ _root_.Link.Eth.etherTypeIPv6 := fun h =>
                    hk6 (UScalar.eq_of_val_eq (by rw [h, LinkLayerEthArrive.ipv6_val]))
                  have hnearp_v : kind.val ≠ _root_.Link.Eth.etherTypeArp := fun h =>
                    hka (UScalar.eq_of_val_eq (by rw [h, LinkLayerEthArrive.arp_val]))
                  have hst : _root_.Link.Calls.Step c q1 (.station (.ip raw f none)) q1 :=
                    LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
                      { station := ⟨hf_rec, LinkLayerEthArrive.arp_ofFrame_typed_ne_arp hf_pay' hnearp_v,
                          LinkLayerEthArrive.handsUp_typed_other hf_pay' hne4_v hne6_v, rfl⟩,
                        missed := rfl, next := by cases q1; rfl,
                        ip_not_nd := (fun _ _ _ heq => by
                          cases heq
                          exact ⟨fun ⟨_, hnd⟩ => LinkLayerEthArrive.not_carriesNd_of_typed_ne_ipv6 hf_pay' hne6_v hnd,
                            Or.inr (fun ⟨_, hd⟩ => hne6_v (by rw [hf_pay'] at hd; exact (Payload.typed.inj hd).1))⟩),
                        medium := Or.inr inv1.shadow.bareIp_false }⟩
                  exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl)

/-- An empty Neighbor Discovery state is overdue at no time. -/
theorem not_overdue_of_ndEmpty {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (hne : NdEmpty s q) (t : Nat) : ¬ q.nd.Overdue c t := by
  rintro ⟨-, h⟩
  rcases h with ⟨a, d, ht, -⟩ | ⟨a, en, hc, -⟩ | ⟨a, act, hm, -⟩ | ⟨x, hx, -⟩ | ⟨a, d, hr, -⟩
  · simp [_root_.Link.Calls.NdState.test, hne.q_own_nil] at ht
  · rw [hne.q_cache_none] at hc; cases hc
  · rw [hne.q_owedNs_nil] at hm; cases hm
  · rw [hne.q_owedNa_nil] at hx; cases hx
  · rw [hne.q_routers_none] at hr; cases hr

/-- The disabled invariant after the layer below answered "later": the
shadow's deferral fields move as the link's (`StateInv.markDeferred`); no
deadline is missed, the ND state being empty. -/
theorem DisabledV6EthInv.markDeferred {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : DisabledV6EthInv c s q) (src : Bool) :
    DisabledV6EthInv c (LinkEffect.markDeferred s)
      { q with nd := { q.nd.withDeferral s.now.val src with missedDeadline := false } } :=
  { inv with
    q_missed_false := rfl
    nd_empty := { inv.nd_empty with }
    shadow := inv.shadow.markDeferred src false
      (fun h => by
        rcases h with h | h
        · change q.nd.missedDeadline = true at h
          rw [inv.q_missed_false] at h; cases h
        · exact absurd h (not_overdue_of_ndEmpty (c := shadowCfg c) (s := shadowLink s)
            (q := shadowState q) { inv.nd_empty with } _))
      (fun out hout => by
        obtain ⟨o, ho, he⟩ := List.mem_filterMap.mp hout
        cases o with
        | Arp _ => cases he
        | Nd m => cases he; exact absurd ho (inv.nd_empty.owed_no_nd _))
    cap := inv.cap.frame rfl rfl (le_refl _) }

/-- The `deferred` call with IPv6 disabled logs the deferral (`DeferredThen`,
second branch). -/
theorem disabled_deferred {c : _root_.Link.Calls.Config} {s_p : ArrayLink}
    {l : List _root_.Link.Calls.Ev}
    {h : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)}
    {now : U64} (rq : fictionet_interface_frames.Device)
    (hle : min now.val (U64.max - 1) ≤ s_p.now.val) (hrel : DisabledV6EthRel c s_p l h) :
    ∃ s'' es', linkLayer.deferred s_p now = ok s'' ∧
      Machines.Calls.DeferredThen (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading
        (DisabledV6EthRel c) s'' l es' h rq now ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es' ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es'
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
  classical
  obtain ⟨q, hrun, hkept, inv⟩ := hrel
  have hnot : ¬ (callNow now > s_p.now) := by
    intro hgt; have hlt : s_p.now.val < (callNow now).val := hgt; rw [callNow_val] at hlt; omega
  have hadv : LinkEffect.advancedLink s_p now = s_p := by
    simp only [LinkEffect.advancedLink, LinkEffect.advancedNow, hnot, ↓reduceIte]
  have hclk : (_root_.Link.Calls.rfc c).clock l now = s_p.now.val := by
    rw [disabled_clock_eq_max hrun inv now]; omega
  have hqclk : q.arp.clock = s_p.now.val := inv.shadow.clock_eq
  let N := s_p.now.val
  let src : Bool := decide (∃ a, q.nd.assigned a = true)
  have hm : _root_.Link.Calls.missedAt c q.nd N false := by
    refine ⟨fun h => (by cases h), fun h => ?_⟩
    rcases h with h | h
    · rw [inv.q_missed_false] at h; cases h
    · have := h.1; rw [inv.q_ipv6_disabled] at this; cases this
  have hat : q.at N = q := by
    show ({ q with arp := { q.arp with clock := s_p.now.val } } : _root_.Link.Calls.State) = q
    rw [← hqclk]
  let q'' : _root_.Link.Calls.State :=
    { q with nd := { q.nd.withDeferral N src with missedDeadline := false } }
  have hstep : _root_.Link.Calls.Step c q (.deferred N) q'' :=
    ⟨le_of_eq hqclk, false, hm, src, by simp [src], by rw [hat]⟩
  have hkept' : Machines.Calls.Kept (_root_.Link.Calls.rfc c) LinkLayerState.linkReading l h := by
    rw [LinkLayerState.linkReading_eq_core]; exact hkept
  have hkept'' := LinkLayerTop.kept_extend hrun (LinkLayerTop.runs_single hstep) hkept'
    (xs := [.deferred (Machines.callTime now)])
    (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps,
      LinkLayerState.linkReading])
    (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
  rw [LinkLayerState.linkReading_eq_core] at hkept''
  have inv'' : DisabledV6EthInv c (LinkEffect.markDeferred s_p) q'' := inv.markDeferred src
  refine ⟨LinkEffect.markDeferred s_p, [.deferred N], ?_,
    ⟨⟨q'', runs_append hrun (LinkLayerTop.runs_single hstep), hkept'', inv''⟩,
      Or.inr ⟨.deferred N, rfl, ⟨N, rfl⟩, by rw [hclk]; rfl, ?_⟩⟩,
    LinkLayerTop.at_of_time_eq (fun e he => by
      simp only [List.mem_singleton] at he; subst he
      exact Or.inr (by rw [hclk]; rfl)),
    disabled_onTime (runs_append hrun (LinkLayerTop.runs_single hstep)) inv'' _ _⟩
  · change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred Mem s_p now = _
    rw [LinkEffect.deferred_eq, hadv]
  · intro e hw
    rw [← LinkLayerState.linkReading_eq_core]
    cases e <;> simp only [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hw <;>
      exact ⟨by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
          fun o ho => by
            simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ho
            subst ho
            exact LinkLayerTop.asks_frame rq _⟩

/-- `MeetsRfc.prepare` for `DisabledV6EthRel`. -/
theorem disabled_prepare {c : _root_.Link.Calls.Config} {s l h} (now : U64)
    (hrel : DisabledV6EthRel c s l h) :
    ∃ o s' es, linkLayer.prepare s now = ok (o, s') ∧
      DisabledV6EthRel c s' (l ++ es) h ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ max 60 (14 + c.station.deviceMtu) ∧ hd.len.val ≤ max 60 (14 + c.station.deviceMtu) ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', linkLayer.emit s' now out = ok (s'', out') ∧
            out'.length = hd.len.val ∧
            DisabledV6EthRel c s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
              ((_root_.Link.Calls.rfc c).clock (l ++ es) now) ((_root_.Link.Calls.rfc c).clock (l ++ es) now)) ∧
        (∀ f : fictionet_interface_datagrams.SendRefusal,
          ∃ s'' es', linkLayer.unsent s' now f = ok s'' ∧
            DisabledV6EthRel c s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
              ((_root_.Link.Calls.rfc c).clock (l ++ es) now) ((_root_.Link.Calls.rfc c).clock (l ++ es) now)) ∧
        (∃ s'' es', linkLayer.deferred s' now = ok s'' ∧
          Machines.Calls.DeferredThen (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading
            (DisabledV6EthRel c) s'' (l ++ es) es' h hd.requested now ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
            ((_root_.Link.Calls.rfc c).clock (l ++ es) now) ((_root_.Link.Calls.rfc c).clock (l ++ es) now))) ∧
      (o = none →
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now + 1) ((_root_.Link.Calls.rfc c).clock l now) ∧
        ((∃ s'', linkTakes.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, linkLayer.wake s' = ok w → (_root_.Link.Calls.rfc c).clock l now < w.val →
            ¬ (_root_.Link.Calls.rfc c).Due (l ++ es) ((_root_.Link.Calls.rfc c).clock l now)) ∧
          ∀ w : U64, linkLayer.wake s' = ok w → w.val = U64.max →
            (_root_.Link.Calls.rfc c).Recoverable (l ++ es) ((_root_.Link.Calls.rfc c).latest (l ++ es)) →
            (_root_.Link.Calls.rfc c).Finished (l ++ es))) := by
  obtain ⟨q, hrun, hkept, inv⟩ := hrel
  obtain ⟨es_t, q1, hadv, hnow1_val, hle, hlt_max, hrun_t, hsil_t, hclk1, hnd1, hdups1, inv1⟩ :=
    disabled_tick inv now
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hclk_eq := disabled_clock_eq_max hrun inv now
  have hnow_le_now1 : min now.val (U64.max - 1) ≤ now1.val := by rw [hnow1_val]; exact le_max_right _ _
  have hnot_due : ¬ (s1.now ≥ s1.due) := by
    change ¬ (now1 ≥ s.due); rw [inv.nd_empty.due_max]
    intro hge
    have hge' : (core.num.U64.MAX).val ≤ now1.val := hge
    have hlt' : now1.val < U64.max := hlt_max
    rw [u64_max_val] at hge'; omega
  have hpr : LinkEffect.PreparePrune Mem s1 s1.now s1 := by
    by_cases hpos : s1.owed_len > 0#usize
    · exact .owed hpos (prune_owed_noop hnot_due inv1.shadow.owed_start_lt inv1.shadow.owed_len_le inv1.nd_empty.owed_no_nd)
    · exact .empty hpos
  have hsettle : LinkEffect.PrepareSettle Mem s now s1 s1 s1 :=
    { advance := hadv, timers := .early hnot_due, prune := hpr }
  have h60 : MIN_FRAME.val = 60 := by simp [MIN_FRAME]
  by_cases hheld : LinkEffect.deferredAt s1.deferred s1.now = true
  · -- The layer below deferred a frame at the link's time: nothing is offered.
    have hprep : linkLayer.prepare s now = ok (none, s1) :=
      (LinkEffect.prepare_effect Mem s now _ s1).mpr (.held hsettle hheld (by
        by_cases hz : s1.owed_len = 0#usize
        · exact .idle hz hnot_due
        · exact .owed hz))
    have hrun1 := runs_append hrun hrun_t
    have hkept1 : Machines.Calls.Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading (l ++ es_t) h := by
      simpa using disabled_kept_extend hrun hrun_t hkept (xs := [])
        (by simp [Machines.Calls.tookBelow, List.flatMap_eq_nil_iff]; intro e he; exact (hsil_t e he).1)
        (by simp [Machines.Calls.tookAbove, List.flatMap_eq_nil_iff]; intro e he; exact (hsil_t e he).2.1)
        (by simp [Machines.Calls.ups, List.flatMap_eq_nil_iff]; intro e he; exact (hsil_t e he).2.2.1)
        (by simp [Machines.Calls.downs, List.flatMap_eq_nil_iff]; intro e he; exact (hsil_t e he).2.2.2.1)
    have hrel1 : DisabledV6EthRel c s1 (l ++ es_t) h := ⟨q1, hrun1, hkept1, inv1⟩
    have hat1 : (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es_t :=
      fun e he t' ht' => by
        rw [hclk_eq, ← hnow1_val]
        rcases (hsil_t e he).2.2.2.2 with hnone | hsome
        · rw [hnone] at ht'; cases ht'
        · rw [hsome] at ht'; exact Option.some.inj ht'.symm
    refine ⟨none, s1, es_t, hprep, hrel1, hat1, ?_, ?_⟩
    · intro _ hc; cases hc
    intro _
    refine ⟨disabled_onTime hrun1 inv1 _ _, fun _ => ⟨fun _ _ _ hd => hd, fun w hw hw_max _ => ?_⟩⟩
    have hw_eq := LinkEffect.wake_max_plain Mem hw hw_max
    unfold LinkEffect.plainWake at hw_eq
    have hup0 : s1.owed_up_len = 0#usize := by
      by_contra hne
      have hpos : s1.owed_up_len > 0#usize := by have : s1.owed_up_len.val ≠ 0 := fun e => hne (UScalar.eq_of_val_eq e); scalar_tac
      simp only [decide_eq_true hpos, Bool.or_true, ↓reduceIte] at hw_eq
      have := u64_max_nat; rw [hw_eq] at hw_max; simp at hw_max; omega
    have h0_1 : s1.owed_len = 0#usize := by
      by_contra hne
      have hpos : s1.owed_len > 0#usize := by have : s1.owed_len.val ≠ 0 := fun e => hne (UScalar.eq_of_val_eq e); scalar_tac
      simp only [decide_eq_true hpos, Bool.true_or, ↓reduceIte] at hw_eq
      have := u64_max_nat; rw [hw_eq] at hw_max; simp at hw_max; omega
    have hq_owed_nil : q1.arp.owed = [] := by
      have hrel_a := inv1.shadow.owed_arp_rel
      rw [show (shadowLink s1).owed_len = 0#usize from h0_1] at hrel_a
      simp [ringElems, owedArps] at hrel_a
      exact hrel_a
    have hq_up_nil : q1.nd.owedUp = [] := by
      change (shadowState q1).nd.owedUp = []
      rw [inv1.shadow.owed_up_eq, show (shadowLink s1).owed_up_len = 0#usize from hup0]
      simp [ringElems]
    exact ⟨q1, hrun1, ⟨⟨hq_owed_nil, inv1.fresh⟩, hq_up_nil, inv1.q_missed_false,
      fun hc => by rw [inv1.q_ipv6_disabled] at hc; cases hc⟩⟩
  have hdef : LinkEffect.deferredAt s1.deferred s1.now = false := by simpa using hheld
  have hdef_of : ∀ {s_p : ArrayLink} {es_p : List _root_.Link.Calls.Ev}
      (rq : fictionet_interface_frames.Device),
      min now.val (U64.max - 1) ≤ s_p.now.val →
      DisabledV6EthRel c s_p (l ++ es_p) h →
      ∃ s'' es', linkLayer.deferred s_p now = ok s'' ∧
        Machines.Calls.DeferredThen (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading
          (DisabledV6EthRel c) s'' (l ++ es_p) es' h rq now ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es_p) now) es' ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_p) es'
          ((_root_.Link.Calls.rfc c).clock (l ++ es_p) now) ((_root_.Link.Calls.rfc c).clock (l ++ es_p) now) :=
    fun rq hle hrel' => disabled_deferred rq hle hrel'
  by_cases h0 : s1.owed_len = 0#usize
  · -- No owed replies: check ARP `request_header` on `inv1.shadow`!
    obtain ⟨o, s2_sh, es_rh, q2_sh, post_rh⟩ := request_header_spec inv1.shadow
    let s2 : ArrayLink := withMtu s.device_mtu s2_sh
    obtain ⟨hrh_real, hd2, hnd2, hdue2, ho2, hos2, hol2⟩ :=
      request_header_withMtu s.device_mtu (shadowLink s1) o s2_sh post_rh.run
    have hs1_eq_rh : withMtu s.device_mtu (shadowLink s1) = s1 := withMtu_self inv1.s_link_mtu
    rw [hs1_eq_rh] at hrh_real
    have hsh_s2 : shadowLink s2 = s2_sh := by
      dsimp only [s2]; rw [shadowLink_withMtu]; have hdm : s2_sh.device_mtu = 1500#u32 := hd2
      dsimp only [shadowLink]; rw [← hdm]; exact withMtu_self (by rw [hdm, hnd2]; rfl)
    have hnow2 : s2.now = s1.now := congrArg (·.now) post_rh.frame
    -- `owed_up` only gains 4-byte `.unreachable` notices from `fail_due_arp`!
    have howedUp_v4 : ∀ u ∈ q2_sh.nd.owedUp.drop q1.nd.owedUp.length,
        ∃ nh, u = .unreachable nh ∧ nh.length = 4 := by
      cases (LinkEffect.request_header_effect Mem (shadowLink s1) o s2_sh).mp post_rh.run with
      | early _ =>
        have : q2_sh.nd.owedUp = q1.nd.owedUp :=
          post_rh.inv.owed_up_eq.trans inv1.shadow.owed_up_eq.symm
        rw [this, List.drop_length]; simp
      | @scanned s_sc _ _ _ hfail hscan =>
        obtain ⟨s_sc', failed, hfail_r, htrace⟩ :=
          fail_due_arp_read (shadowLink s1) (shadowLink s1).now inv1.shadow.owed_up_start_lt inv1.shadow.owed_up_len_le
        rw [hfail_r, ok.injEq] at hfail; subst s_sc'
        have hup_s2 : s2_sh.owed_up = s_sc.owed_up ∧ s2_sh.owed_up_start = s_sc.owed_up_start ∧
            s2_sh.owed_up_len = s_sc.owed_up_len := by
          rw [hscan.frame]; exact ⟨rfl, rfl, rfl⟩
        have hscan_pref : ∀ {idx : Nat} {sx sz : ArrayLink} {ts : List U32},
            ArpFailureScan s1.now idx sx sz ts →
            sx.owed_up_start.val < 32 → sx.owed_up_len.val ≤ 32 →
            ∃ ex, (ringElems sz.owed_up.val sz.owed_up_start.val sz.owed_up_len.val 32).map readOwedUp =
                (ringElems sx.owed_up.val sx.owed_up_start.val sx.owed_up_len.val 32).map readOwedUp ++ ex := by
          intro idx sx sz ts tr
          induction tr with
          | done _ => intro _ _; exact ⟨[], by simp⟩
          | skip _ _ _ ih2 => exact ih2
          | @expire _ sx' sy' sz' r' _ u' _ ih2 =>
            intro hst_x hlen_x
            have hst_y : sy'.owed_up_start.val < 32 := by rw [u'.fields]; exact hst_x
            have hlen_y : sy'.owed_up_len.val ≤ 32 := by have := u'.length; have := u'.room; omega
            obtain ⟨ex', hex'⟩ := ih2 hst_y hlen_y
            refine ⟨[.unreachable (bytes4 r'.address)] ++ ex', ?_⟩
            rw [hex', u'.queue, List.map_append, List.append_assoc]
            simp [readOwedUp]
        have htr_ring : ∀ {idx : Nat} {a b : ArrayLink} {fs : List U32},
            ArpFailureScan s1.now idx a b fs →
            a.owed_up_start.val < 32 → a.owed_up_len.val ≤ 32 →
            ∀ u ∈ ((ringElems b.owed_up.val b.owed_up_start.val b.owed_up_len.val 32).map readOwedUp).drop
              ((ringElems a.owed_up.val a.owed_up_start.val a.owed_up_len.val 32).map readOwedUp).length,
            ∃ nh, u = .unreachable nh ∧ nh.length = 4 := by
          intro idx a b fs tr
          induction tr with
          | done _ => intro _ _ u hu; rw [List.drop_length] at hu; cases hu
          | skip _ _ _ ih => exact ih
          | @expire i sa su sf row tail upd htail_tr ih =>
            intro hst_a hlen_a u hu
            have hring_u := upd.queue
            have hst_u : su.owed_up_start.val < 32 := by rw [upd.fields]; exact hst_a
            have hlen_u : su.owed_up_len.val ≤ 32 := by have := upd.length; have := upd.room; omega
            have hl_u_eq : (ringElems su.owed_up.val su.owed_up_start.val su.owed_up_len.val 32).map readOwedUp =
                (ringElems sa.owed_up.val sa.owed_up_start.val sa.owed_up_len.val 32).map readOwedUp ++
                  [.unreachable (bytes4 row.address)] := by
              rw [hring_u, List.map_append]; simp [readOwedUp]
            have hu_or : u ∈ ((ringElems sf.owed_up.val sf.owed_up_start.val sf.owed_up_len.val 32).map readOwedUp).drop
                  ((ringElems su.owed_up.val su.owed_up_start.val su.owed_up_len.val 32).map readOwedUp).length ∨
                u = .unreachable (bytes4 row.address) := by
              obtain ⟨ex, hex⟩ := hscan_pref htail_tr hst_u hlen_u
              rw [hex, hl_u_eq, List.append_assoc, List.drop_left] at hu
              rcases List.mem_cons.mp hu with rfl | hmem
              · exact Or.inr rfl
              · exact Or.inl (by rw [hex, List.drop_left]; exact hmem)
            rcases hu_or with htail | rfl
            · exact ih hst_u hlen_u u htail
            · exact ⟨bytes4 row.address, rfl, by simp [bytes4, Wire.beBytes]⟩
        change ∀ u ∈ List.drop (shadowState q1).nd.owedUp.length q2_sh.nd.owedUp, _
        rw [post_rh.inv.owed_up_eq, inv1.shadow.owed_up_eq, hup_s2.1, hup_s2.2.1, hup_s2.2.2]
        exact htr_ring htrace inv1.shadow.owed_up_start_lt inv1.shadow.owed_up_len_le
    obtain ⟨es_rh', hrun_rh, hb_rh', ha_rh', hu_rh', hd_rh', ht_rh'⟩ :=
      project_arp_runs (c := c) inv1.shadow.bareIp_false inv1.q_ipv6_disabled inv1.q_missed_false
        (List.flatMap_eq_nil_iff.mpr fun e he => (post_rh.silent e he).above_nil)
        (List.flatMap_eq_nil_iff.mpr fun e he => (post_rh.silent e he).up_nil)
        (fun e he => Or.inl (post_rh.silent e he).below_nil)
        (fun e he => Or.inl (post_rh.silent e he).down_nil)
        howedUp_v4 post_rh.runs
    let q2 : _root_.Link.Calls.State := { q2_sh with nd := { q1.nd with owedUp := q2_sh.nd.owedUp } }
    have hne2 : NdEmpty s2 q2 :=
      { due_max := by dsimp only [s2, withMtu]; rw [hdue2]; exact inv1.nd_empty.due_max
        own_len_zero := by dsimp only [s2, withMtu]; rw [hnd2]; exact inv1.nd_empty.own_len_zero
        cache_empty := by dsimp only [s2, withMtu]; rw [hnd2]; exact inv1.nd_empty.cache_empty
        routers_empty := by dsimp only [s2, withMtu]; rw [hnd2]; exact inv1.nd_empty.routers_empty
        enabled_no := by dsimp only [s2, withMtu]; rw [hnd2]; exact inv1.nd_empty.enabled_no
        solicit_at_max := by dsimp only [s2, withMtu]; rw [hnd2]; exact inv1.nd_empty.solicit_at_max
        owed_no_nd := by dsimp only [s2, withMtu]; rw [ho2, hos2, hol2]; exact inv1.nd_empty.owed_no_nd
        q_own_nil := inv1.nd_empty.q_own_nil,
        q_dups_nil := by
          cases hd : q2_sh.dups with
          | nil => rfl
          | cons x _ =>
            exfalso
            obtain ⟨o, ho, -⟩ := (post_rh.inv.dups_mem x.1).mp ⟨x.2, by rw [hd]; exact List.mem_cons_self⟩
            have h0 : s2_sh.nd.own_len.val = 0 := by rw [hnd2]; change s1.nd.own_len.val = 0; rw [inv1.nd_empty.own_len_zero]; rfl
            simp [h0] at ho,
        q_cache_none := inv1.nd_empty.q_cache_none,
        q_routers_none := inv1.nd_empty.q_routers_none,
        q_owedNa_nil := inv1.nd_empty.q_owedNa_nil,
        q_owedNs_nil := inv1.nd_empty.q_owedNs_nil,
        q_enabled_none := inv1.nd_empty.q_enabled_none,
        q_rs_nil := inv1.nd_empty.q_rs_nil }
    have hsh_inv2 : StateInv (shadowCfg c) (shadowLink s2) (shadowState q2) := by
      have hq2_eq : shadowState q2 = { q2_sh with nd := { (shadowState q1).nd with owedUp := q2_sh.nd.owedUp } } := rfl
      rw [hsh_s2, hq2_eq]
      exact stateInv_replace_nd inv1.shadow post_rh.inv hnd2 hnow2
        hne2.owed_no_nd inv1.nd_empty.q_owedNa_nil
        (LinkLayerProgress.runs_keeps_deferrals post_rh.runs
          (LinkLayerProgress.no_deferred_of_below_nil fun e he => (post_rh.silent e he).below_nil))
    obtain ⟨es_fl, q2_fl, hrun_fl, hsil_fl, hclk_fl, hfresh_fl, inv2_sh', hnd2_fl, hdups2_fl⟩ :=
      disabled_flush_arp hsh_inv2 inv1.q_ipv6_disabled inv1.q_missed_false inv1.q_link_mtu hne2
    have hcap2 : ResolutionCapacity (shadowLink s2) := by
      rw [hsh_s2]
      exact request_header_preserves_resolution_capacity inv1.shadow post_rh.run inv1.cap
    have hs2_nd_rh : s2.nd = s1.nd := by
      have h1 : s2.nd = { s2_sh.nd with link_mtu := s.device_mtu } := rfl
      have h2 : (shadowLink s1).nd = { s.nd with link_mtu := 1500#u32 } := rfl
      rw [h1, hnd2, h2]
      have hlm : s.nd.link_mtu = s.device_mtu := inv.s_link_mtu
      dsimp only [s1]; generalize s.nd = nd0 at hlm ⊢; cases nd0; simp only at hlm ⊢; subst hlm; rfl
    have inv2 : DisabledV6EthInv c s2 q2_fl :=
      mk_disabled_inv inv1 rfl hs2_nd_rh
        hdue2 (by rw [hnow2]; exact hlt_max) hne2.owed_no_nd
        (by rw [hnd2_fl]; exact inv1.q_link_mtu)
        (by rw [hnd2_fl]; exact inv1.q_ipv6_disabled)
        (by rw [hnd2_fl]; exact inv1.q_missed_false)
        (by rw [hnd2_fl]; exact hne2.q_own_nil) (by rw [hdups2_fl]; exact hne2.q_dups_nil)
        (by rw [hnd2_fl]; exact hne2.q_cache_none) (by rw [hnd2_fl]; exact hne2.q_routers_none)
        (by rw [hnd2_fl]; exact hne2.q_owedNa_nil) (by rw [hnd2_fl]; exact hne2.q_owedNs_nil)
        (by rw [hnd2_fl]; exact hne2.q_enabled_none) (by rw [hnd2_fl]; exact hne2.q_rs_nil)
        inv2_sh' hcap2 hfresh_fl
    have hprep : linkLayer.prepare s now = ok (o, s2) := by
      by_cases harp_lt : s1.now < s1.arp_due
      · have hrh_eff := (LinkEffect.request_header_effect Mem s1 o s2).mp hrh_real
        generalize s2 = s2' at hrh_eff
        cases hrh_eff with
        | early _ =>
          exact (LinkEffect.prepare_effect Mem s now none s1).mpr (.idle hsettle hdef h0 hnot_due (.quiet harp_lt))
        | scanned hge _ _ => exact absurd harp_lt hge
      · exact (LinkEffect.prepare_effect Mem s now o s2).mpr (.idle hsettle hdef h0 hnot_due (.request harp_lt hrh_real))
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) (es_t ++ es_rh' ++ es_fl) q2_fl :=
      runs_append (runs_append hrun_t hrun_rh) hrun_fl
    have hrun2 := runs_append hrun hrun_es
    have hkept2 : Machines.Calls.Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading (l ++ (es_t ++ es_rh' ++ es_fl)) h := by
      have ht_b : es_t.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).1
      have ht_a : es_t.flatMap (_root_.Link.Calls.rfc c).above = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.1
      have ht_u : es_t.flatMap (_root_.Link.Calls.rfc c).up = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.1
      have ht_d : es_t.flatMap (_root_.Link.Calls.rfc c).down = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.2.1
      have hf_b : es_fl.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl e he).below_nil
      have hf_a : es_fl.flatMap (_root_.Link.Calls.rfc c).above = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl e he).above_nil
      have hf_u : es_fl.flatMap (_root_.Link.Calls.rfc c).up = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl e he).up_nil
      have hf_d : es_fl.flatMap (_root_.Link.Calls.rfc c).down = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl e he).down_nil
      have hrh_b : es_rh.flatMap (_root_.Link.Calls.rfc (shadowCfg c)).below = [] :=
        List.flatMap_eq_nil_iff.mpr fun e he => (post_rh.silent e he).below_nil
      have hrh_d : es_rh.flatMap (_root_.Link.Calls.rfc (shadowCfg c)).down = [] :=
        List.flatMap_eq_nil_iff.mpr fun e he => (post_rh.silent e he).down_nil
      simpa using disabled_kept_extend hrun hrun_es hkept (xs := [])
        (by simp [Machines.Calls.tookBelow, ht_b, hf_b, hb_rh', hrh_b])
        (by simp [Machines.Calls.tookAbove, ht_a, hf_a, ha_rh'])
        (by simp [Machines.Calls.ups, ht_u, hf_u, hu_rh'])
        (by simp [Machines.Calls.downs, ht_d, hf_d, hd_rh', hrh_d])
    have hat2 : (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) (es_t ++ es_rh' ++ es_fl) := by
      intro e he t' ht'; rw [hclk_eq, ← hnow1_val]
      rcases List.mem_append.mp he with h1 | h3
      · rcases List.mem_append.mp h1 with h1a | h2
        · rcases (hsil_t e h1a).2.2.2.2 with hnone | hsome
          · rw [hnone] at ht'; cases ht'
          · rw [hsome] at ht'; exact Option.some.inj ht'.symm
        · obtain ⟨e0, he0, hte0⟩ := ht_rh' e h2
          rw [hte0] at ht'
          rcases (post_rh.silent e0 he0).time_eq with hnone | hsome
          · rw [hnone] at ht'; cases ht'
          · rw [hsome] at ht'; exact Option.some.inj ht'.symm
      · have ht_fl := (hsil_fl e h3).time_eq
        rw [ht_fl] at ht'
        have hclk2 : q2.arp.clock = now1.val := by
          have hce := hsh_inv2.clock_eq
          change q2.arp.clock = s2.now.val at hce
          rw [hce, hnow2]
        rw [hclk2] at ht'; exact Option.some.inj ht'.symm
    have hrel2 : DisabledV6EthRel c s2 (l ++ (es_t ++ es_rh' ++ es_fl)) h := ⟨q2_fl, hrun2, hkept2, inv2⟩
    refine ⟨o, s2, es_t ++ es_rh' ++ es_fl, hprep, hrel2, hat2, ?_, ?_⟩
    · intro hd ho_eq
      subst ho_eq
      obtain ⟨rfl, idx, hwanted, hidx_lt⟩ := post_rh.some_header _ rfl
      have hrecheck_sh := (request_header_some_post inv1.shadow post_rh.run).1
      have hs2_eq_self : withMtu s.device_mtu (shadowLink s2) = s2 := withMtu_self inv2.s_link_mtu
      have hrecheck_real : Link.request_header Mem s2 = ok (some ⟨MIN_FRAME, (), 0#usize⟩, s2) := by
        obtain ⟨hr, -⟩ := request_header_withMtu s.device_mtu (shadowLink s2) _ (shadowLink s2)
          (by rw [hsh_s2]; exact hrecheck_sh)
        rwa [hs2_eq_self] at hr
      have emptyQueue : s2.owed_len = 0#usize := by
        dsimp only [s2, withMtu]; rw [hol2]; exact h0
      have heldClock : min now.val (U64.max - 1) ≤ s2.now.val := by rw [hnow2]; exact hnow_le_now1
      have ownLength : s2.nd.own_len.val ≤ 4 := by rw [inv2.nd_empty.own_len_zero]; decide
      have output := arp_output_at ownLength now heldClock emptyQueue
        (nd_ready_len_zero inv2.nd_empty) hrecheck_real
      have projectRequest (out : Slice U8) (hout_len : out.length = MIN_FRAME.val) :
          ∃ s3 out' es q3 flushed qf,
            linkLayer.emit s2 now out = ok (s3, out') ∧
            out'.length = 60 ∧
            Machines.Rfc.Runs (fun x => x = q2_fl) (_root_.Link.Calls.Step c) es q3 ∧
            es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
            es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
            es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
            es.flatMap (_root_.Link.Calls.rfc c).down = [.frame (out'.val.map _root_.Link.ofWire)] ∧
            (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
              (_root_.Link.Calls.rfc c).time e = some s2.now.val) ∧
            Machines.Rfc.Runs (fun x => x = q3) (_root_.Link.Calls.Step c) flushed qf ∧
            (∀ e ∈ flushed, LinkSilentStamped c s2.now.val e) ∧
            DisabledV6EthInv c s3 qf := by
        obtain ⟨s3_sh, out', es_wr, q3_sh, post_wr⟩ :=
          write_request_spec inv2.shadow idx (by rw [hsh_s2]; exact hwanted) hidx_lt out (by rw [h60] at hout_len; exact hout_len)
        let s3 : ArrayLink := withMtu s.device_mtu s3_sh
        obtain ⟨hwr_real, hd3, hnd3, hdue3, ho3, hos3, hol3⟩ :=
          write_request_withMtu s.device_mtu (shadowLink s2) out s3_sh out' post_wr.run
        rw [hs2_eq_self] at hwr_real
        have hsh_s3 : shadowLink s3 = s3_sh := by
          dsimp only [s3]; rw [shadowLink_withMtu]; have hdm : s3_sh.device_mtu = 1500#u32 := hd3
          dsimp only [shadowLink]; rw [← hdm]; exact withMtu_self (by rw [hdm, hnd3]; rfl)
        have hemit_real : linkLayer.emit s2 now out = ok (s3, out') :=
          (output.1 out).trans hwr_real
        have hq3_nd : q3_sh.nd = (shadowState q2_fl).nd :=
          post_wr.nd_same inv2.q_missed_false (inv2.not_overdue_shadow s2.now.val)
        obtain ⟨es_wr', hrun_wr, hb_wr', ha_wr', hu_wr', hd_wr', ht_wr'⟩ :=
          project_arp_runs (c := c) inv2.shadow.bareIp_false inv2.q_ipv6_disabled inv2.q_missed_false
            post_wr.above_out post_wr.up_out
            (fun e he => Or.inl (List.flatMap_eq_nil_iff.mp post_wr.below_out e he))
            (fun e he => by
              by_cases hde : (_root_.Link.Calls.rfc (shadowCfg c)).down e = []
              · exact Or.inl hde
              · right
                have hmem_e : ∀ d0 ∈ (_root_.Link.Calls.rfc (shadowCfg c)).down e, d0 = .frame (out'.val.map _root_.Link.ofWire) := by
                  intro d0 hd0
                  have h1 : d0 ∈ es_wr.flatMap (_root_.Link.Calls.rfc (shadowCfg c)).down := List.mem_flatMap.mpr ⟨e, he, hd0⟩
                  rw [post_wr.down_frame, List.mem_singleton] at h1; exact h1
                have hlen_le1 : ((_root_.Link.Calls.rfc (shadowCfg c)).down e).length ≤ 1 := by
                  cases e <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps]
                  rename_i se; cases se <;> simp
                cases hdl : (_root_.Link.Calls.rfc (shadowCfg c)).down e with
                | nil => exact absurd hdl hde
                | cons d0 rest =>
                  have hrest : rest = [] := by rw [hdl] at hlen_le1; cases rest with | nil => rfl | cons _ _ => simp at hlen_le1
                  subst hrest
                  have hd0 := hmem_e d0 (by rw [hdl]; exact List.mem_cons_self)
                  subst hd0
                  exact ⟨out'.val.map _root_.Link.ofWire, rfl, by simp [post_wr.out_len]⟩)
            (by change ∀ u ∈ List.drop (shadowState q2_fl).nd.owedUp.length q3_sh.nd.owedUp, _; rw [hq3_nd, List.drop_length]; simp)
            post_wr.runs
        let q3 : _root_.Link.Calls.State := { q3_sh with nd := { q2_fl.nd with owedUp := q3_sh.nd.owedUp } }
        have hne3 : NdEmpty s3 q3 :=
          { due_max := by dsimp only [s3, withMtu]; rw [hdue3]; exact inv2.nd_empty.due_max
            own_len_zero := by dsimp only [s3, withMtu]; rw [hnd3]; exact inv2.nd_empty.own_len_zero
            cache_empty := by dsimp only [s3, withMtu]; rw [hnd3]; exact inv2.nd_empty.cache_empty
            routers_empty := by dsimp only [s3, withMtu]; rw [hnd3]; exact inv2.nd_empty.routers_empty
            enabled_no := by dsimp only [s3, withMtu]; rw [hnd3]; exact inv2.nd_empty.enabled_no
            solicit_at_max := by dsimp only [s3, withMtu]; rw [hnd3]; exact inv2.nd_empty.solicit_at_max
            owed_no_nd := by dsimp only [s3, withMtu]; rw [ho3, hos3, hol3]; exact inv2.nd_empty.owed_no_nd
            q_own_nil := inv2.nd_empty.q_own_nil,
            q_dups_nil := by
              cases hd : q3_sh.dups with
              | nil => rfl
              | cons x _ =>
                exfalso
                obtain ⟨o, ho, -⟩ := (post_wr.inv.dups_mem x.1).mp ⟨x.2, by rw [hd]; exact List.mem_cons_self⟩
                have h0 : s3_sh.nd.own_len.val = 0 := by rw [hnd3]; change s2.nd.own_len.val = 0; rw [inv2.nd_empty.own_len_zero]; rfl
                simp [h0] at ho,
            q_cache_none := inv2.nd_empty.q_cache_none, q_routers_none := inv2.nd_empty.q_routers_none,
            q_owedNa_nil := inv2.nd_empty.q_owedNa_nil, q_owedNs_nil := inv2.nd_empty.q_owedNs_nil,
            q_enabled_none := inv2.nd_empty.q_enabled_none, q_rs_nil := inv2.nd_empty.q_rs_nil }
        have hsh_inv3 : StateInv (shadowCfg c) (shadowLink s3) (shadowState q3) := by
          have hq3_eq : shadowState q3 = { q3_sh with nd := { (shadowState q2_fl).nd with owedUp := q3_sh.nd.owedUp } } := rfl
          rw [hsh_s3, hq3_eq]
          exact stateInv_replace_nd inv2.shadow post_wr.inv hnd3 post_wr.now_eq
            hne3.owed_no_nd inv2.nd_empty.q_owedNa_nil
            (LinkLayerProgress.runs_keeps_deferrals post_wr.runs
              (LinkLayerProgress.no_deferred_of_flatMap_below post_wr.below_out (by simp)))
        obtain ⟨es_fl3, q3_fl, hrun_fl3, hsil_fl3, hclk_fl3, hfresh_fl3, inv3_sh', hnd3_fl, hdups3_fl⟩ :=
          disabled_flush_arp hsh_inv3 inv2.q_ipv6_disabled inv2.q_missed_false inv2.q_link_mtu hne3
        have hcap3 : ResolutionCapacity (shadowLink s3) := by
          obtain ⟨shadowEmit, _⟩ := emit_shadow_comm inv2 now out s3 out' hemit_real
          exact LinkLayerResCap.emit_preserves_resolution_capacity inv2.cap shadowEmit
        have hs3_nd : s3.nd = s2.nd := by
          have h1 : s3.nd = { s3_sh.nd with link_mtu := s.device_mtu } := rfl
          have h2 : (shadowLink s2).nd = { s2.nd with link_mtu := 1500#u32 } := rfl
          rw [h1, hnd3, h2]
          have hlm : s2.nd.link_mtu = s.device_mtu := inv2.s_link_mtu
          generalize s2.nd = nd0 at hlm ⊢; cases nd0; simp only at hlm ⊢; subst hlm; rfl
        have inv3 : DisabledV6EthInv c s3 q3_fl :=
          mk_disabled_inv inv2 rfl hs3_nd
            hdue3 (by dsimp only [s3, withMtu]; rw [post_wr.now_eq]; exact inv2.now_lt_max) hne3.owed_no_nd
            (by rw [hnd3_fl]; exact inv2.q_link_mtu)
            (by rw [hnd3_fl]; exact inv2.q_ipv6_disabled)
            (by rw [hnd3_fl]; exact inv2.q_missed_false)
            (by rw [hnd3_fl]; exact hne3.q_own_nil) (by rw [hdups3_fl]; exact hne3.q_dups_nil)
            (by rw [hnd3_fl]; exact hne3.q_cache_none) (by rw [hnd3_fl]; exact hne3.q_routers_none)
            (by rw [hnd3_fl]; exact hne3.q_owedNa_nil) (by rw [hnd3_fl]; exact hne3.q_owedNs_nil)
            (by rw [hnd3_fl]; exact hne3.q_enabled_none) (by rw [hnd3_fl]; exact hne3.q_rs_nil)
            inv3_sh' hcap3 hfresh_fl3
        have clock : q3.arp.clock = s2.now.val := by
          have runClock := hsh_inv3.clock_eq
          change q3.arp.clock = s3.now.val at runClock
          rw [runClock]
          exact congrArg (·.val) post_wr.now_eq
        refine ⟨s3, out', es_wr', q3, es_fl3, q3_fl, hemit_real, post_wr.out_len, hrun_wr,
          hb_wr'.trans post_wr.below_out, ha_wr', hu_wr', hd_wr'.trans post_wr.down_frame,
          ?_, hrun_fl3, ?_, inv3⟩
        · intro e he
          obtain ⟨e0, he0, time⟩ := ht_wr' e he
          rw [time]
          exact post_wr.time_ok e0 he0
        · intro e he
          rw [← clock]
          exact hsil_fl3 e he
      have hemit_part : ∀ out : Slice U8, out.length = MIN_FRAME.val →
          ∃ s'' out' es', linkLayer.emit s2 now out = ok (s'', out') ∧
            out'.length = MIN_FRAME.val ∧
            DisabledV6EthRel c s'' (l ++ (es_t ++ es_rh' ++ es_fl) ++ es') (h ++ [.down (.unit () out'.val)]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ (es_t ++ es_rh' ++ es_fl)) now) es' ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ (es_t ++ es_rh' ++ es_fl)) es'
              ((_root_.Link.Calls.rfc c).clock (l ++ (es_t ++ es_rh' ++ es_fl)) now)
              ((_root_.Link.Calls.rfc c).clock (l ++ (es_t ++ es_rh' ++ es_fl)) now) := by
        intro out hout_len
        obtain ⟨s3, out', es_wr', q3, es_fl3, q3_fl, hemit_real, hlen, hrun_wr,
          hb_wr', ha_wr', hu_wr', hd_wr', htime, hrun_fl3, hsil_fl3, inv3⟩ :=
          projectRequest out hout_len
        have hrun_es3 := runs_append hrun_wr hrun_fl3
        have hrun3 := runs_append hrun2 hrun_es3
        have hkept3 := disabled_kept_extend hrun2 hrun_es3 hkept2
          (xs := [.down (.unit () out'.val)])
          (by have hf_b : es_fl3.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl3 e he).below_nil
              simp [Machines.Calls.tookBelow, hb_wr', hf_b])
          (by have hf_a : es_fl3.flatMap (_root_.Link.Calls.rfc c).above = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl3 e he).above_nil
              simp [Machines.Calls.tookAbove, ha_wr', hf_a])
          (by have hf_u : es_fl3.flatMap (_root_.Link.Calls.rfc c).up = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl3 e he).up_nil
              simp [Machines.Calls.ups, hu_wr', hf_u])
          (by have hf_d : es_fl3.flatMap (_root_.Link.Calls.rfc c).down = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl3 e he).down_nil
              simp [Machines.Calls.downs, hd_wr', hf_d, _root_.Link.Calls.linkReading])
        have hclk2 : (_root_.Link.Calls.rfc c).clock (l ++ (es_t ++ es_rh' ++ es_fl)) now = s2.now.val := by
          rw [disabled_clock_eq_max hrun2 inv2 now, Nat.max_eq_left (by rw [hnow2]; exact hnow_le_now1)]
        refine ⟨s3, out', es_wr' ++ es_fl3, hemit_real, by rw [h60]; exact hlen,
          ⟨q3_fl, hrun3, hkept3, inv3⟩,
          (fun e he t' ht' => by
            rw [hclk2]
            rcases List.mem_append.mp he with h1 | h2
            · rcases htime e h1 with hnone | hsome
              · rw [hnone] at ht'; cases ht'
              · rw [hsome] at ht'; exact Option.some.inj ht'.symm
            · rw [(hsil_fl3 e h2).time_eq] at ht'
              exact Option.some.inj ht'.symm),
          disabled_onTime hrun3 inv3 _ _⟩
      refine ⟨by rw [h60]; omega, by rw [h60]; omega, disabled_onTime hrun2 inv2 _ _, hemit_part, ?_,
        hdef_of _ (by rw [hnow2]; exact hnow_le_now1) hrel2⟩
      intro f
      obtain ⟨scr, bk, hscr, hscr_len⟩ := LinkLayerTop.scratch_slice_ok MIN_FRAME (by rw [h60]; decide)
      obtain ⟨s3, out', es_wr', q3, es_fl3, q3_fl, hemit_real, hlen, hrun_wr,
        hb_wr', ha_wr', hu_wr', hd_wr', htime, hrun_fl3, hsil_fl3, inv3⟩ :=
        projectRequest scr hscr_len
      have huns_real : linkLayer.unsent s2 now f = ok s3 := by
        rw [output.2 f scr bk hscr, hemit_real, Std.bind_ok]
        rfl
      -- Rewrite the single `down = [.frame _]` event in `es_wr'` to `.deviceRefusedOwn (readSendRefusal f) _`!
      have hclk2 : (_root_.Link.Calls.rfc c).clock (l ++ (es_t ++ es_rh' ++ es_fl)) now = s2.now.val := by
        rw [disabled_clock_eq_max hrun2 inv2 now, Nat.max_eq_left (by rw [hnow2]; exact hnow_le_now1)]
      have hruns_mem : ∀ {q_a q_b : _root_.Link.Calls.State} {es0 : List _root_.Link.Calls.Ev} {e0 : _root_.Link.Calls.Ev},
          Machines.Rfc.Runs (fun x => x = q_a) (_root_.Link.Calls.Step c) es0 q_b → e0 ∈ es0 →
          ∃ qa qb, _root_.Link.Calls.Step c qa e0 qb := by
        intro q_a q_b es0 e0 hr
        induction hr with
        | nil _ => intro hm; cases hm
        | snoc _ hst ih =>
          intro hm
          rcases List.mem_append.mp hm with h1 | h2
          · exact ih h1
          · rw [List.mem_singleton] at h2; subst h2; exact ⟨_, _, hst⟩
      obtain ⟨es_u, post_u⟩ :=
        LinkLayerTop.unsent_run_of_emit_run (c := c) (t := s2.now.val)
          hrun_wr hb_wr' ha_wr' hu_wr' hd_wr' htime
          (fun e he hdn => by
            intro t a opts ip icmp r w heq; subst heq
            have hmem : _root_.Link.Calls.Down.frame w ∈ es_wr'.flatMap (_root_.Link.Calls.rfc c).down :=
              List.mem_flatMap.mpr ⟨_, he, by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps]⟩
            rw [hd_wr', List.mem_singleton] at hmem; cases hmem
            obtain ⟨_, _, hst_d⟩ := hruns_mem hrun_wr he
            obtain ⟨_, _, step⟩ := LinkStep.dadNs_iff.mp hst_d
            have := nd_wire_len_gt_60 step.encodes; simp [hlen] at this)
          f
      have hrun_es_u := runs_append post_u.runs hrun_fl3
      have hrun3_u := runs_append hrun2 hrun_es_u
      have hkept3_u := disabled_kept_extend hrun2 hrun_es_u hkept2
        (xs := [.down (.request ()), .unsent f])
        (by have hf_b : es_fl3.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl3 e he).below_nil
            simp [Machines.Calls.tookBelow, post_u.below_eq, hf_b, _root_.Link.Calls.linkReading]; cases f <;> rfl)
        (by have hf_a : es_fl3.flatMap (_root_.Link.Calls.rfc c).above = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl3 e he).above_nil
            simp [Machines.Calls.tookAbove, post_u.above_nil, hf_a])
        (by have hf_u : es_fl3.flatMap (_root_.Link.Calls.rfc c).up = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl3 e he).up_nil
            simp [Machines.Calls.ups, post_u.up_nil, hf_u])
        (by have hf_d : es_fl3.flatMap (_root_.Link.Calls.rfc c).down = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl3 e he).down_nil
            simp [Machines.Calls.downs, post_u.down_eq, hf_d, _root_.Link.Calls.linkReading])
      exact ⟨s3, es_u ++ es_fl3, huns_real, ⟨q3_fl, hrun3_u, hkept3_u, inv3⟩,
        (fun e he t' ht' => by
          rw [hclk2]
          rcases List.mem_append.mp he with h1 | h2
          · rcases post_u.time_ok e h1 with hnone | hsome
            · rw [hnone] at ht'; cases ht'
            · rw [hsome] at ht'; exact Option.some.inj ht'.symm
          · rw [(hsil_fl3 e h2).time_eq] at ht'
            exact Option.some.inj ht'.symm),
        disabled_onTime hrun3_u inv3 _ _⟩
    · intro hnone
      subst hnone
      refine ⟨disabled_onTime hrun2 inv2 _ _, fun _ => ⟨fun _ _ _ hd => hd, fun w hw hw_max _ => ?_⟩⟩
      -- `wake s2 = U64.MAX` -> `owed_len = 0`, `owed_up_len = 0`, `arp_due = U64.MAX`, so `q2_fl` is `Done`!
      have hw_eq := LinkEffect.wake_max_plain Mem hw hw_max
      unfold LinkEffect.plainWake at hw_eq
      have hup0 : s2.owed_up_len = 0#usize := by
        by_contra hne
        have hpos : s2.owed_up_len > 0#usize := by have : s2.owed_up_len.val ≠ 0 := fun e => hne (UScalar.eq_of_val_eq e); scalar_tac
        simp only [decide_eq_true hpos, Bool.or_true, ↓reduceIte] at hw_eq
        have := u64_max_nat; rw [hw_eq] at hw_max; simp at hw_max; omega
      have h0_2 : s2.owed_len = 0#usize := by dsimp only [s2, withMtu]; rw [hol2]; exact h0
      have hq_owed_nil : q2_fl.arp.owed = [] := by
        have hrel_a := inv2.shadow.owed_arp_rel
        rw [show (shadowLink s2).owed_len = 0#usize from h0_2] at hrel_a
        simp [ringElems, owedArps] at hrel_a
        exact hrel_a
      have hq_up_nil : q2_fl.nd.owedUp = [] := by
        change (shadowState q2_fl).nd.owedUp = []
        rw [inv2.shadow.owed_up_eq, show (shadowLink s2).owed_up_len = 0#usize from hup0]
        simp [ringElems]
      exact ⟨q2_fl, hrun2, ⟨⟨hq_owed_nil, inv2.fresh⟩, hq_up_nil, inv2.q_missed_false,
        fun hc => by rw [inv2.q_ipv6_disabled] at hc; cases hc⟩⟩
  · -- `s1.owed_len > 0`: head item at offset 0 is `Owed.Arp`!
    have hpos : 0 < s1.owed_len.val := by have : s1.owed_len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e); omega
    have hne := h0
    let idx := s1.owed_start
    have idxBelowCapacity : idx.val < 8 := inv1.shadow.owed_start_lt
    obtain ⟨item, hitem, -⟩ := Library.ok_of_spec
      (Slice.index_usize_spec s1.owed.to_slice idx
        (by simpa [Slice.length, Array.val_to_slice, s1.owed.property] using idxBelowCapacity))
    have hidxv : idx.val = (s1.owed_start.val + 0) % 8 := by
      simp [idx, Nat.mod_eq_of_lt idxBelowCapacity]
    have hitem_mem := ring_at_mem (k := 0#usize) hpos hidxv hitem
    cases hitem_c : item with
    | Nd out_nd => rw [hitem_c] at hitem_mem; exact absurd hitem_mem (inv1.nd_empty.owed_no_nd out_nd)
    | Arp arp =>
      obtain ⟨n_len, post_len⟩ := LinkLayerNdWire.owed_len_of_spec (.Arp arp)
      have hn60 : n_len = MIN_FRAME := by
        have := post_len.arp_len arp rfl; exact UScalar.eq_of_val_eq (by rw [this, h60])
      subst hn60
      have hprep : linkLayer.prepare s now = ok (some ⟨MIN_FRAME, (), 0#usize⟩, s1) :=
        (LinkEffect.prepare_effect Mem s now _ s1).mpr
          (.owed hsettle hdef hne (mem_owed_ref s1.owed) (by rw [← hitem_c]; exact hitem) post_len.run)
      have hrun1 := runs_append hrun hrun_t
      have hkept1 : Machines.Calls.Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading (l ++ es_t) h := by
        simpa using disabled_kept_extend hrun hrun_t hkept (xs := [])
          (by simp [Machines.Calls.tookBelow, List.flatMap_eq_nil_iff]; intro e he; exact (hsil_t e he).1)
          (by simp [Machines.Calls.tookAbove, List.flatMap_eq_nil_iff]; intro e he; exact (hsil_t e he).2.1)
          (by simp [Machines.Calls.ups, List.flatMap_eq_nil_iff]; intro e he; exact (hsil_t e he).2.2.1)
          (by simp [Machines.Calls.downs, List.flatMap_eq_nil_iff]; intro e he; exact (hsil_t e he).2.2.2.1)
      have hrel1 : DisabledV6EthRel c s1 (l ++ es_t) h := ⟨q1, hrun1, hkept1, inv1⟩
      have hat1 : (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es_t :=
        fun e he t' ht' => by
          rw [hclk_eq, ← hnow1_val]
          rcases (hsil_t e he).2.2.2.2 with hnone | hsome
          · rw [hnone] at ht'; cases ht'
          · rw [hsome] at ht'; exact Option.some.inj ht'.symm
      -- Pop item 0 (`Owed.Arp arp`) from `s1`
      obtain ⟨item_p, s2, post_pop⟩ := pop_owed_spec s1 0#usize inv1.shadow.owed_start_lt inv1.shadow.owed_len_le hpos
      have hring_cons_p : ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8 =
          item_p :: ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8 := by
        have hsp := post_pop.split
        have hrg := post_pop.ring
        simp only [show (0#usize).val = 0 from rfl, List.take_zero, List.nil_append] at hsp hrg
        rw [hrg]; exact hsp
      have hitem_p_eq : item_p = .Arp arp := by
        have hlt8 : (s1.owed_start.val + 0) % 8 < s1.owed.val.length := by rw [owed_len_8]; exact Nat.mod_lt _ (by decide)
        have hidx_eq : idx.val = (s1.owed_start.val + 0) % 8 := by simpa using hidxv
        have hget : (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8)[0]? = some (.Arp arp) := by
          simp only [ringElems, List.getElem?_map, List.getElem?_range hpos, Option.map_some, List.getD_eq_getElem _ _ hlt8]
          simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, hidx_eq, List.getElem?_eq_getElem hlt8] at hitem
          rw [ok.injEq] at hitem; rw [hitem, hitem_c]
        rw [hring_cons_p] at hget; simp at hget; exact hget
      subst hitem_p_eq
      have hring_cons : ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8 =
          Owed.Arp arp :: ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8 := hring_cons_p
      have hno_nd2 : ∀ out, Owed.Nd out ∉ ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8 := by
        intro out hout; exact inv1.nd_empty.owed_no_nd out (by rw [hring_cons]; exact List.mem_cons_of_mem _ hout)
      have howed_arp_cons : owedArps (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) =
          arp :: owedArps (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8) := by
        rw [hring_cons]; rfl
      have hrel_arp : List.Forall₂ (ArpOwedRel (s1.address.val.map _root_.Link.ofWire))
          (owedArps (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8)) q1.arp.owed :=
        inv1.shadow.owed_arp_rel
      rw [howed_arp_cons] at hrel_arp
      cases hq_ow : q1.arp.owed with
      | nil => rw [hq_ow] at hrel_arp; cases hrel_arp
      | cons o_arp rest_arp =>
        rw [hq_ow] at hrel_arp
        cases hrel_arp with
        | cons hrel_o hrel_rest =>
          let q2 : _root_.Link.Calls.State := { q1 with arp := { q1.arp with owed := rest_arp } }
          have hs2_f := post_pop.frame
          have hsh2_f : shadowLink s2 = { shadowLink s1 with owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len } := by
            rw [hs2_f]; rfl
          have hsh_inv2 : StateInv (shadowCfg c) (shadowLink s2) (shadowState q2) := by
            rw [hsh2_f]
            have hnds2 : owedNds (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8) = [] := by
              unfold owedNds; rw [List.filterMap_eq_nil_iff]
              intro it hm; cases it with | Arp _ => rfl | Nd o => exact absurd hm (hno_nd2 o)
            exact
              (LinkStateFrame.inv_frame inv1.shadow [.owed, .owedStart, .owedLen] [.arpOwed]
                (by frame_same)
                (by frame_same)
                (by
                  state_frame_rest
                  case owedStartLt => exact post_pop.owed_start_lt
                  case owedLenLe =>
                    dsimp only; have h1 := post_pop.owed_len_dec
                    have h2 : s1.owed_len.val ≤ 8 := inv1.shadow.owed_len_le; omega
                  case owedArpRel => exact hrel_rest
                  case owedNdRel =>
                    exact ⟨[], [], by simp [q2, shadowState, inv1.nd_empty.q_owedNa_nil], by simp, by
                      change List.Forall₂ _ (owedNds (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8)) []
                      rw [hnds2]; exact .nil⟩
                  case deferredNowFresh =>
                    intro _ out hout
                    change out ∈ owedNds (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8) at hout
                    rw [hnds2] at hout; cases hout))
          have hcap2 : ResolutionCapacity (shadowLink s2) :=
            inv1.cap.frame (by rw [hsh2_f]) (by rw [hsh2_f]) (by rw [hsh2_f])
          have inv2 : DisabledV6EthInv c s2 q2 :=
            mk_disabled_inv inv1 (by rw [hs2_f]) (by rw [hs2_f]) (by rw [hs2_f])
              (by rw [hs2_f]; exact hlt_max) hno_nd2
              inv1.q_link_mtu inv1.q_ipv6_disabled inv1.q_missed_false
              inv1.nd_empty.q_own_nil inv1.nd_empty.q_dups_nil inv1.nd_empty.q_cache_none
              inv1.nd_empty.q_routers_none inv1.nd_empty.q_owedNa_nil inv1.nd_empty.q_owedNs_nil
              inv1.nd_empty.q_enabled_none inv1.nd_empty.q_rs_nil hsh_inv2 hcap2 inv1.fresh
          have hno_adv : Link.advance Mem s1 now = ok s1 := by
            rw [advance_spec, ite_eq_right (not_callNow_gt hnow_le_now1)]
          have hemit_any : ∀ (out : Slice U8), out.length = 60 →
              ∃ out' r, ArpReplyStepPost (shadowLink s1) arp o_arp out out' r ∧
                linkLayer.emit s1 now out = ok (s2, out') := by
            intro out hout60
            obtain ⟨out', r, post_rep⟩ := arp_reply_step inv1.shadow arp o_arp hrel_o out hout60
            refine ⟨out', r, post_rep, ?_⟩
            change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s1 now out = _
            unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
            rw [hno_adv, Std.bind_ok, ite_eq_right hne, post_pop.run, Std.bind_ok]
            simp only [uncurry_apply_pair]
            have hwr_eq : Link.write_arp Mem s2 arp out = Link.write_arp Mem (shadowLink s1) arp out := by
              rw [hs2_f]; rfl
            rw [hwr_eq, post_rep.run, Std.bind_ok]
          refine ⟨some ⟨MIN_FRAME, (), 0#usize⟩, s1, es_t, hprep, hrel1, hat1, ?_, fun hc => by cases hc⟩
          intro hd hhd; cases hhd
          refine ⟨by rw [h60]; omega, by rw [h60]; omega, disabled_onTime hrun1 inv1 _ _, ?_, ?_,
            hdef_of _ hnow_le_now1 hrel1⟩
          · -- `emit` on `Owed.Arp arp`
            intro out hout_len
            obtain ⟨out', r, post_rep, hemit_real⟩ := hemit_any out (by rw [h60] at hout_len; exact hout_len)
            have hst_rep : _root_.Link.Calls.Step c q1 (.station (.reply r (out'.val.map _root_.Link.ofWire))) q2 :=
              LinkStep.station_iff.mpr ⟨q2.arp, q1.nd.missedDeadline,
                { station := ⟨o_arp, rest_arp, hq_ow, post_rep.encodes, rfl⟩, missed := rfl, next := by cases q1; rfl,
                  ip_not_nd := (fun _ _ _ hc => by cases hc), medium := Or.inr inv1.shadow.bareIp_false }⟩
            have hrun2 := runs_append hrun1 (runs_single hst_rep)
            have hkept2 := disabled_kept_extend hrun1 (runs_single hst_rep) hkept1
              (xs := [.down (.unit () out'.val)])
              (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
              (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
              (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
              (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
            exact ⟨s2, out', [.station (.reply r (out'.val.map _root_.Link.ofWire))], hemit_real,
              by dsimp only; rw [h60]; exact post_rep.out_len, ⟨q2, hrun2, hkept2, inv2⟩,
              (fun e he t' ht' => by simp at he; subst he; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht'),
              disabled_onTime hrun2 inv2 _ _⟩
          · -- `unsent` on `Owed.Arp arp`
            intro f
            obtain ⟨s_scr, back_scr, hscr, hscr_len⟩ := LinkLayerTop.scratch_slice_ok MIN_FRAME (by rw [h60]; omega)
            obtain ⟨out', r, post_rep, hemit_scr⟩ := hemit_any s_scr (by rw [hscr_len, h60])
            have hemit_s1_now : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s1 s1.now s_scr = ok (s2, out') := by
              change linkLayer.emit s1 s1.now s_scr = ok (s2, out')
              rw [LinkLayerTop.emit_eq_at_now s1 now hnow_le_now1 s_scr]; exact hemit_scr
            have hle_scr : MIN_FRAME ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
              have hsz : (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val = 96 := by
                simp [Slice.len, Array.val_to_slice, Array.repeat_val]
              change MIN_FRAME.val ≤ (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val
              omega
            have huns_real : linkLayer.unsent s1 now f = ok s2 := by
              change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s1 now f = _
              unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent
              rw [hno_adv, Std.bind_ok, ite_eq_right hne]
              unfold Link.drop_unsent
              rw [ite_eq_right hne, mem_owed_ref, Std.bind_ok, hitem, Std.bind_ok, hitem_c, post_len.run, Std.bind_ok]
              simp only [lift, Std.bind_ok, ite_eq_left hle_scr, hscr, uncurry_apply_pair, hemit_s1_now]
            let ev := _root_.Link.Calls.Ev.deviceRefusedOwn (readSendRefusal f) (.reply r (out'.val.map _root_.Link.ofWire))
            have hst_drop : _root_.Link.Calls.Step c q1 ev q2 :=
              ⟨q2.arp, q1.nd.missedDeadline, ⟨o_arp, rest_arp, hq_ow, post_rep.encodes, rfl⟩, rfl, by cases q1; rfl, inv1.shadow.bareIp_false⟩
            have hrun2 := runs_append hrun1 (runs_single hst_drop)
            have hkept2 := disabled_kept_extend hrun1 (runs_single hst_drop) hkept1
              (xs := [.down (.request ()), .unsent f])
              (by simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading]; cases f <;> rfl)
              (by simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
              (by simp [Machines.Calls.ups, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
              (by simp [Machines.Calls.downs, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
            exact ⟨s2, [ev], huns_real, ⟨q2, hrun2, hkept2, inv2⟩,
              (fun e he t' ht' => by simp at he; subst he; simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.OwnRefused.time] at ht'),
              disabled_onTime hrun2 inv2 _ _⟩

/-- `MeetsRfc.progress` for `DisabledV6EthRel` (lifted directly from `deps` on `shadowLink s`). -/
theorem disabled_progress {c : _root_.Link.Calls.Config} (deps : TopDeps (shadowCfg c)) :
    ∃ (rank burst : ArrayLink → Nat),
      (∀ {s l h} (now : U64) s', DisabledV6EthRel c s l h → linkTakes.pull s now = ok (.Taken, s') → rank s' < rank s) ∧
      (∀ {s l h} (now : U64) s', DisabledV6EthRel c s l h → linkTakes.pull s now = ok (.Nothing, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s', DisabledV6EthRel c s l h → linkLayer.prepare s now = ok (none, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s' s'' (w : U64),
        DisabledV6EthRel c s l h → linkLayer.prepare s now = ok (none, s') →
        linkTakes.pull s' now = ok (.Nothing, s'') →
        linkLayer.wake s' = ok w → w.val ≠ U64.max →
        (_root_.Link.Calls.rfc c).clock l now < U64.max / 2 →
        (_root_.Link.Calls.rfc c).clock l now < w.val ∧
          ∃ o'' s3, linkLayer.prepare s' w = ok (o'', s3) ∧
            (o''.isSome = true ∨ (∃ x s4, linkTakes.pull s3 w = ok (.Up x, s4)) ∨
              (∃ w'' s4, linkLayer.wake s3 = ok w'' ∧ w''.val = U64.max ∧
                linkTakes.pull s3 w = ok (.Nothing, s4)) ∨
              rank s3 < rank s')) ∧
      (∀ {s l h} (now : U64) hd s' out s'' out',
        DisabledV6EthRel c s l h → linkLayer.prepare s now = ok (some hd, s') →
        out.length = hd.len.val → linkLayer.emit s' now out = ok (s'', out') →
        burst s'' < burst s) ∧
      (∀ {s l h} (now : U64) hd s' f s'',
        DisabledV6EthRel c s l h → linkLayer.prepare s now = ok (some hd, s') →
        linkLayer.unsent s' now f = ok s'' →
        burst s'' < burst s) := by
  refine ⟨fun s => deps.rank (shadowLink s),
    fun s => LinkLayerWakeProgress.linkBurst (shadowLink s) * 147573952589676412928 +
      LinkLayerWakeProgress.dadRetryRank (shadowLink s), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s l h now s' _ hpull
    exact absurd hpull (pull_ne_taken s now s')
  · intro s l h now s' hrel hpull
    obtain ⟨q, -, -, inv⟩ := hrel
    obtain ⟨hpull_sh, -⟩ := pull_shadow_comm inv now .Nothing s' hpull
    change Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem (shadowLink s) now = _ at hpull_sh
    unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at hpull_sh
    by_cases hfast : ((shadowLink s).owed_up_len = 0#usize) && (now < (shadowLink s).due)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hfast), ok.injEq, Prod.mk.injEq] at hpull_sh
      obtain ⟨-, heq⟩ := hpull_sh; dsimp only; rw [heq]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hfast)] at hpull_sh
      obtain ⟨p, s1, _, _, post⟩ := pull_owed_spec deps inv.shadow inv.solicit_inv now
      rw [post.run, ok.injEq, Prod.mk.injEq] at hpull_sh
      obtain ⟨rfl, rfl⟩ := hpull_sh
      exact post.rank_le rfl
  · intro s l h now s' hrel hprep
    obtain ⟨q, -, -, inv⟩ := hrel
    obtain ⟨hprep_sh, -⟩ := prepare_shadow_comm inv now none s' hprep
    -- Reuse Clause 3 on `(shadowCfg c, shadowLink s)` via `request_header` / `advance`!
    let now1 : U64 := if callNow now > s.now then callNow now else s.now
    obtain ⟨s1, hs1_def⟩ : ∃ s1 : ArrayLink, s1 = { s with now := now1 } := ⟨_, rfl⟩
    have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
    have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
    have hsh_s1 : shadowLink s1 = { shadowLink s with now := now1 } := by rw [hs1_def]; rfl
    have hrk1 : deps.rank (shadowLink s1) ≤ deps.rank (shadowLink s) := by
      rw [hsh_s1]; exact deps.rank_advance_le (shadowLink s) now1 hle
    have hlt_max : now1.val < U64.max := by
      have h1 := inv.now_lt_max
      have h2 : min now.val (U64.max - 1) < U64.max := by have := u64_max_nat; omega
      omega
    have hnot_due : ¬ (now1 ≥ s.due) := by
      rw [inv.nd_empty.due_max]
      intro hge; have hge' : (core.num.U64.MAX).val ≤ now1.val := hge; rw [u64_max_val] at hge'; omega
    have hnot_due1 : ¬ ((shadowLink s1).now ≥ (shadowLink s1).due) := by rw [hsh_s1]; exact hnot_due
    have hpr_sh : LinkEffect.PreparePrune Mem (shadowLink s1) (shadowLink s1).now (shadowLink s1) := by
      rw [hsh_s1]
      by_cases hpos : (shadowLink s).owed_len > 0#usize
      · exact .owed hpos (prune_owed_noop hnot_due inv.shadow.owed_start_lt inv.shadow.owed_len_le inv.nd_empty.owed_no_nd)
      · exact .empty hpos
    have hsettle_sh : LinkEffect.PrepareSettle Mem (shadowLink s) now (shadowLink s1) (shadowLink s1) (shadowLink s1) :=
      { advance := by rw [hsh_s1]; exact advance_spec (shadowLink s) now,
        timers := .early hnot_due1, prune := hpr_sh }
    have hrun := (LinkEffect.prepare_effect Mem (shadowLink s) now none (shadowLink s')).mp hprep_sh
    by_cases hheld : LinkEffect.deferredAt (shadowLink s1).deferred (shadowLink s1).now = true
    · obtain ⟨-, hs'⟩ := hrun.held_of hsettle_sh hheld
      dsimp only; rw [hs'.eq_of_not_due hnot_due1]; exact hrk1
    have hdef : LinkEffect.deferredAt (shadowLink s1).deferred (shadowLink s1).now = false := by
      simpa using hheld
    have h0 := hrun.owed_len_of_none hsettle_sh hdef
    have hidle := hrun.idle_of hsettle_sh hdef h0 hnot_due1
    generalize hs'_sh_eq : shadowLink s' = s'_sh at hidle
    cases hidle with
    | quiet => dsimp only; rw [hs'_sh_eq]; exact hrk1
    | request _ hreq =>
      rw [hsh_s1] at hreq
      dsimp only; rw [hs'_sh_eq]
      exact Nat.le_trans (deps.rank_request_header_none_le (inv.shadow.tick now1 hle) hreq) (by rw [← hsh_s1]; exact hrk1)
  · intro s l h now s' s'' w hrel hprep hpull hwake hw_ne hhalf
    obtain ⟨q, hrun, hkept, inv⟩ := hrel
    rw [disabled_clock_eq_max hrun inv now] at hhalf ⊢
    obtain ⟨hprep_sh, -⟩ := prepare_shadow_comm inv now none s' hprep
    obtain ⟨o_p, s'_p, es_p, hprep_p, ⟨q_p, hrun_p, hkept_p, inv_p⟩, -⟩ :=
      disabled_prepare now ⟨q, hrun, hkept, inv⟩
    rw [hprep, ok.injEq, Prod.mk.injEq] at hprep_p
    obtain ⟨-, rfl⟩ := hprep_p
    obtain ⟨hpull_sh, -⟩ := pull_shadow_comm inv_p now .Nothing s'' hpull
    have hwake_sh : linkLayer.wake (shadowLink s') = ok w := by rw [← wake_eq_shadow]; exact hwake
    obtain ⟨hlt_w, o'', s3_sh, hprep3_sh, hdisj⟩ :=
      deps.wake_step_progress now (shadowLink s') (shadowLink s'') w inv.shadow inv.solicit_inv
        hprep_sh hpull_sh hwake_sh hw_ne hhalf
    obtain ⟨o3, s3, es3, hprep3, ⟨q3, hrun3, hkept3, inv3⟩, -⟩ :=
      disabled_prepare w ⟨q_p, hrun_p, hkept_p, inv_p⟩
    obtain ⟨hprep3_sh', -⟩ := prepare_shadow_comm inv_p w o3 s3 hprep3
    rw [hprep3_sh, ok.injEq, Prod.mk.injEq] at hprep3_sh'
    obtain ⟨rfl, hs3_sh_eq⟩ := hprep3_sh'
    refine ⟨hlt_w, o'', s3, hprep3, ?_⟩
    rcases hdisj with hsome | ⟨x, s4_sh, hpull4_sh⟩ | ⟨w'', s4_sh, hw4_sh, hw4_max, hpull4_sh⟩ | hrk
    · exact Or.inl hsome
    · right; left
      obtain ⟨p4, s4, _, hpull4, -⟩ := disabled_pull w ⟨q3, hrun3, hkept3, inv3⟩
      obtain ⟨hpull4_sh', -⟩ := pull_shadow_comm inv3 w p4 s4 hpull4
      rw [← hs3_sh_eq, hpull4_sh, ok.injEq, Prod.mk.injEq] at hpull4_sh'
      obtain ⟨rfl, -⟩ := hpull4_sh'
      exact ⟨x, s4, hpull4⟩
    · right; right; left
      obtain ⟨p4, s4, _, hpull4, -⟩ := disabled_pull w ⟨q3, hrun3, hkept3, inv3⟩
      obtain ⟨hpull4_sh', -⟩ := pull_shadow_comm inv3 w p4 s4 hpull4
      rw [← hs3_sh_eq, hpull4_sh, ok.injEq, Prod.mk.injEq] at hpull4_sh'
      obtain ⟨rfl, -⟩ := hpull4_sh'
      exact ⟨w'', s4, by rw [wake_eq_shadow, ← hs3_sh_eq]; exact hw4_sh, hw4_max, hpull4⟩
    · right; right; right
      dsimp only; rw [← hs3_sh_eq]; exact hrk
  · intro s l h now hd s' out s'' out' hrel hprep hout hemit
    obtain ⟨q, hrun, hkept, inv⟩ := hrel
    obtain ⟨hprep_sh, hd', hnd', hdue', ho', hos', hol'⟩ := prepare_shadow_comm inv now (some hd) s' hprep
    -- Obtain `DisabledV6EthInv` on `s'` via `disabled_prepare`
    obtain ⟨o_p, s'_p, _, hprep_p, ⟨q_p, _, _, inv_p⟩, -⟩ := disabled_prepare now ⟨q, hrun, hkept, inv⟩
    rw [hprep, ok.injEq, Prod.mk.injEq] at hprep_p
    obtain ⟨-, rfl⟩ := hprep_p
    obtain ⟨hemit_sh, -⟩ := emit_shadow_comm inv_p now out s'' out' hemit
    have hlt := (prepare_some_burst_lt deps now hd inv.shadow inv.solicit_inv hprep_sh).1 out (shadowLink s'') out' hout hemit_sh
    have hb := LinkLayerWakeProgress.dadRetryRank_lt (shadowLink s'')
    rw [show (2 : Nat) ^ 67 = 147573952589676412928 by norm_num] at hb
    dsimp only; omega
  · intro s l h now hd s' f s'' hrel hprep huns
    obtain ⟨q, hrun, hkept, inv⟩ := hrel
    obtain ⟨hprep_sh, -⟩ := prepare_shadow_comm inv now (some hd) s' hprep
    obtain ⟨o_p, s'_p, _, hprep_p, ⟨q_p, _, _, inv_p⟩, -⟩ := disabled_prepare now ⟨q, hrun, hkept, inv⟩
    rw [hprep, ok.injEq, Prod.mk.injEq] at hprep_p
    obtain ⟨-, rfl⟩ := hprep_p
    obtain ⟨huns_sh, -⟩ := unsent_shadow_comm inv_p now f s'' huns
    have hb := LinkLayerWakeProgress.dadRetryRank_lt (shadowLink s'')
    rw [show (2 : Nat) ^ 67 = 147573952589676412928 by norm_num] at hb
    dsimp only
    rcases (prepare_some_burst_lt deps now hd inv.shadow inv.solicit_inv hprep_sh).2.1 f (shadowLink s'') huns_sh with hlt | ⟨hle, hrr, -⟩
    · omega
    · omega

/-! ## Section 7: `disabled_v6_eth_meets_rfc` and `new_ok_disabled_v6_eth_rel` -/

theorem disabled_v6_eth_meets_rfc (c : _root_.Link.Calls.Config)
    (deps : TopDeps (shadowCfg c)) :
    Machines.Calls.MeetsRfc linkTakes linkApi (_root_.Link.Calls.rfc c)
      _root_.Link.Calls.linkReading (max 60 (14 + c.station.deviceMtu))
      (fun _ _ => True) (fun _ _ => True) (DisabledV6EthRel c)
      _root_.Link.Calls.linkSized (fun _ n => n ≤ max 60 (14 + c.station.deviceMtu)) where
  kept := fun ⟨_, _, hkept, _⟩ => hkept
  arrive := fun now b hrel => by
    obtain ⟨a, s', h1, h2, h3⟩ := disabled_arrive now b hrel
    exact ⟨a, s', h1, h2, h3⟩
  call := fun now call _ hrel => disabled_call now call hrel
  pull := fun now hrel => disabled_pull now hrel
  header := fun rq hrel => disabled_header rq hrel
  want := fun now rq hrel => disabled_want now rq hrel
  prepare := fun now hrel => disabled_prepare now hrel
  unblocked := fun {s _ _} hrel => by
    obtain ⟨q, hrun, hkept, inv⟩ := hrel
    exact ⟨_, LinkEffect.unblocked_eq Mem s, q, hrun, hkept,
      inv.mark .Never (inv.shadow.mark .Never (fun _ hn => nomatch hn) (fun _ hn => nomatch hn))⟩
  wake := fun {s l h} ⟨q, hrun, _, inv⟩ => by
    obtain ⟨w, hw, -⟩ := LinkEffect.wake_effect Mem s
    exact ⟨w, hw, fun _ t hnot => absurd (disabled_recoverable_any hrun inv t) hnot⟩
  progress := disabled_progress deps

/-- `Link.new` on `Medium.Ethernet` with `deviceMtu < 1280` establishes `DisabledV6EthRel`. -/
theorem new_ok_disabled_v6_eth_rel (config : memory.Config) (arenas : ArrayArenas)
    (address : Std.Array U8 6#usize) (sources : Sources)
    (routerPlaces : Nat) (hrouters : max 2 routerPlaces = 2)
    (deviceMtu : U32) (s₀ : ArrayLink)
    (hnew : Link.new Mem config arenas .Ethernet address sources deviceMtu = ok (some s₀))
    (hlt : deviceMtu.val < 1280) :
    DisabledV6EthRel (_root_.Link.Calls.linkLayerConfig address sources.nd false
      nd.sample_from KEEP_MS config.unreachable_ms config.upward_notices
      nd.REACHABLE_TIME_MS routerPlaces deviceMtu) s₀ [] [] := by
  have hnew_run := (LinkEffect.link_new_effect Mem config arenas .Ethernet address sources deviceMtu (some s₀)).mp hnew
  have hnew_sh : Link.new Mem config arenas .Ethernet address sources 1500#u32 = ok (some (shadowLink s₀)) := by
    cases hnew_run with
    | created hlay hfit hpos _ _ hval hnd hnbMut hnbFill hupMut hupFill hf =>
      rw [← hf.ndEq] at hnd
      obtain ⟨w, hw⟩ := LinkEffect.nd_new_to_run Mem sources.nd sources.dad arenas.own arenas.neighbours6 arenas.routers6 arenas.destinations6 deviceMtu s₀.nd hnd
      have hnd_sh : nd.Nd.new Mem sources.nd sources.dad arenas.own arenas.neighbours6 arenas.routers6 arenas.destinations6 1500#u32 =
          ok { s₀.nd with link_mtu := 1500#u32 } :=
        LinkEffect.nd_new_of_run Mem sources.nd sources.dad arenas.own arenas.neighbours6 arenas.routers6 arenas.destinations6 1500#u32
          { s₀.nd with link_mtu := 1500#u32 }
          { hw with linkMtuEq := rfl }
      exact (LinkEffect.link_new_effect Mem config arenas .Ethernet address sources 1500#u32 (some (shadowLink s₀))).mpr
        (.created hlay hfit hpos (by decide) (by decide) hval hnd_sh hnbMut hnbFill hupMut hupFill
          { hf with
            deviceMtuEq := rfl
            ndEq := rfl })
  obtain ⟨individual, -, hsol_max, hrm_fn, q_sh₀, hrun_sh₀, -, inv_sh₀⟩ :=
    new_ok_refines_eth config arenas address sources 1500#u32 (by decide) (shadowLink s₀) hnew_sh
  obtain ⟨rm, st', hsam, -⟩ := LinkEffect.Nd.first_sample_spec sources.nd
  have hrm_eq : (shadowLink s₀).nd.reachable_ms = rm := hrm_fn rm st' hsam
  have hcfg_sh : linkCfg address individual (shadowLink s₀).nd.reachable_ms.val
      (shadowLink s₀).unreachable_ms.val (shadowLink s₀).upward_notices.val (1500#u32).val =
      shadowCfg (_root_.Link.Calls.linkLayerConfig address sources.nd false
        nd.sample_from KEEP_MS config.unreachable_ms config.upward_notices
        nd.REACHABLE_TIME_MS routerPlaces deviceMtu) := by
    rw [hrm_eq, ← LinkEffect.link_new_unreachable_ms _ config arenas _ address sources 1500#u32 (shadowLink s₀) hnew_sh,
      ← LinkEffect.link_new_upward_notices _ config arenas _ address sources 1500#u32 (shadowLink s₀) hnew_sh]
    exact linkCfg_eq_linkLayerConfig address sources.nd individual rm (shadowLink s₀).unreachable_ms
      (shadowLink s₀).upward_notices routerPlaces hrouters 1500#u32 st' hsam
  have hq0_sh : q_sh₀ = _root_.Link.Calls.State.initial (shadowCfg (_root_.Link.Calls.linkLayerConfig address sources.nd false
      nd.sample_from KEEP_MS config.unreachable_ms config.upward_notices nd.REACHABLE_TIME_MS routerPlaces deviceMtu)) := by
    rw [← hcfg_sh]
    generalize hl : ([] : List _root_.Link.Calls.Ev) = l₀ at hrun_sh₀
    cases hrun_sh₀ with
    | nil h => exact h
    | snoc _ _ => simp at hl
  rw [hcfg_sh, hq0_sh] at inv_sh₀
  have hdmtu : s₀.device_mtu = deviceMtu :=
    (LinkEffect.link_new_device_mtu Mem config arenas .Ethernet address sources deviceMtu s₀ hnew).1
  obtain ⟨hnd_mtu, hdue_max, hnow0, hown0, hen0, hol0, hcache0, hrouters0⟩ :
      s₀.nd.link_mtu = deviceMtu ∧ s₀.due = core.num.U64.MAX ∧ s₀.now = 0#u64 ∧
      s₀.nd.own_len = 0#usize ∧ s₀.nd.enabled = .No ∧ s₀.owed_len = 0#usize ∧
      (∀ nb ∈ s₀.nd.cache.val, nb.address = 0#u128) ∧
      (∀ r ∈ s₀.nd.routers.val, r.address = 0#u128) := by
    cases hnew_run with
    | created _ _ _ _ _ _ hnd _ _ _ _ hf =>
      obtain ⟨w, hw⟩ := LinkEffect.nd_new_to_run Mem sources.nd sources.dad arenas.own arenas.neighbours6 arenas.routers6 arenas.destinations6 deviceMtu _ hnd
      have hcv : s₀.nd.cache.val = List.replicate 8 nd.NO_NEIGHBOUR6 := by
        rw [hf.ndEq, hw.cacheEq]
        have hmut : w.cacheSlice = arenas.neighbours6.to_slice ∧ w.cacheBack = arrayMutBack arenas.neighbours6 := by
          have := hw.cacheMut; simp [array_as_mut_eq] at this; exact ⟨this.1.symm, this.2.symm⟩
        rw [hmut.2]
        obtain ⟨c1, hc1, -, hc1v⟩ := LinkStationSend.ok_of_spec
          (core.slice.Slice.fill.spec nd.Neighbour6.Insts.CoreCloneClone arenas.neighbours6.to_slice
            nd.NO_NEIGHBOUR6 (nb6_clone_eq _))
        have hfill_eq := hw.cacheFill
        rw [hmut.1, hc1, ok.injEq] at hfill_eq
        rw [← hfill_eq]
        simp only [Slice.length, Array.val_to_slice, arenas.neighbours6.property] at hc1v
        exact (arrayMutBack_val arenas.neighbours6 c1 (by rw [hc1v, List.length_replicate])).trans hc1v
      have hrv : s₀.nd.routers.val = List.replicate 2 nd.NO_ROUTER6 := by
        rw [hf.ndEq, hw.routersEq]
        have hmut : w.routersSlice = arenas.routers6.to_slice ∧ w.routersBack = arrayMutBack arenas.routers6 := by
          have := hw.routersMut; simp [array_as_mut_eq] at this; exact ⟨this.1.symm, this.2.symm⟩
        rw [hmut.2]
        obtain ⟨r1, hr1, -, hr1v⟩ := LinkStationSend.ok_of_spec
          (core.slice.Slice.fill.spec nd.Router6.Insts.CoreCloneClone arenas.routers6.to_slice
            nd.NO_ROUTER6 (router6_clone_eq _))
        have hfill_eq := hw.routersFill
        rw [hmut.1, hr1, ok.injEq] at hfill_eq
        rw [← hfill_eq]
        simp only [Slice.length, Array.val_to_slice, arenas.routers6.property] at hr1v
        exact (arrayMutBack_val arenas.routers6 r1 (by rw [hr1v, List.length_replicate])).trans hr1v
      refine ⟨by rw [hf.ndEq, hw.linkMtuEq], hf.dueEq, hf.nowEq, by rw [hf.ndEq, hw.ownLenEq],
        by rw [hf.ndEq, hw.enabledEq], hf.owedLenEq, ?_, ?_⟩
      · intro nb hnb; rw [hcv] at hnb; obtain ⟨-, rfl⟩ := List.mem_replicate.mp hnb; simp [nd.NO_NEIGHBOUR6]
      · intro r hr; rw [hrv] at hr; obtain ⟨-, rfl⟩ := List.mem_replicate.mp hr; simp [nd.NO_ROUTER6]
  let c := _root_.Link.Calls.linkLayerConfig address sources.nd false
      nd.sample_from KEEP_MS config.unreachable_ms config.upward_notices
      nd.REACHABLE_TIME_MS routerPlaces deviceMtu
  refine ⟨_root_.Link.Calls.State.initial c, .nil rfl, ⟨⟨_, .nil rfl⟩, rfl, rfl, .nil, .nil⟩, ?_⟩
  exact
    { device_mtu_eq := by simp [_root_.Link.Calls.linkLayerConfig, hdmtu]
      station_device_mtu_eq := by simp [_root_.Link.Calls.linkLayerConfig, hdmtu]
      device_mtu_lt := by rw [hdmtu]; exact hlt
      s_link_mtu := by rw [hdmtu, hnd_mtu]
      q_link_mtu := by simp [c, _root_.Link.Calls.State.initial, _root_.Link.Calls.linkLayerConfig, hdmtu]
      q_ipv6_disabled := by simp [c, _root_.Link.Calls.State.initial, _root_.Link.Calls.linkLayerConfig, _root_.Link.Nd.minLinkMtu, hlt]
      q_missed_false := rfl
      now_lt_max := by rw [hnow0]; have := u64_max_nat; change 0 < U64.max; omega
      nd_empty :=
        { due_max := hdue_max
          own_len_zero := hown0
          cache_empty := hcache0
          routers_empty := hrouters0
          enabled_no := hen0
          solicit_at_max := hsol_max
          owed_no_nd := by intro out hout; rw [hol0] at hout; simp [ringElems] at hout
          q_own_nil := rfl
          q_dups_nil := rfl
          q_cache_none := fun _ => rfl
          q_routers_none := fun _ => rfl
          q_owedNa_nil := rfl
          q_owedNs_nil := rfl
          q_enabled_none := rfl
          q_rs_nil := rfl }
      shadow := by
        have hst_eq : shadowState (_root_.Link.Calls.State.initial c) = _root_.Link.Calls.State.initial (shadowCfg c) := by
          simp [shadowState, shadowCfg, _root_.Link.Calls.State.initial, _root_.Link.Nd.minLinkMtu]
        rw [hst_eq]; exact inv_sh₀
      cap := new_resolution_capacity config arenas .Ethernet address sources 1500#u32 (shadowLink s₀) hnew_sh
      fresh := fun ea hea => by simp [_root_.Link.Calls.State.initial] at hea }

end LinkLayerDisabledV6Eth
