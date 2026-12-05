import IcmpWrite
import IpLayer.Lemmas.V6.Base.ForUs6Loop
import IpLayer.Lemmas.WireMut
import IpLayer.Lemmas.SpecFields.Ipv6Codec

/-! # Hosts that agree on everything the IP invariant reads (`HostSameCore`)

This file: `HostSameCore` and its lemmas (`hostSameCore_refl`, `hostSameCore_with_icmp`,
`hostSameCore_with_limit`, `hostSameCore_redirOf`, `ipInv_of_hostSameCore`), and
`limit_take_last_le`, the bound on the rate limit's `last` after `icmp.Limit.take`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

/-- IPv6 ICMP leaves the shared host configuration and path state unchanged. -/
structure HostSameCore
    (h1 h2 : Host M A4 A6 R4 R6 Sl Re Ms Mb) : Prop where
  config : h2.config = h1.config
  v4 : h2.v4 = h1.v4
  v4_len : h2.v4_len = h1.v4_len
  v6 : h2.v6 = h1.v6
  v6_len : h2.v6_len = h1.v6_len
  groups4 : h2.groups4 = h1.groups4
  groups4_len : h2.groups4_len = h1.groups4_len
  groups6 : h2.groups6 = h1.groups6
  groups6_len : h2.groups6_len = h1.groups6_len
  last4 : h2.last4 = h1.last4
  last6 : h2.last6 = h1.last6
  redirect4_set : h2.redirect4_set = h1.redirect4_set
  redirect4_src : h2.redirect4_src = h1.redirect4_src
  redirect4_dst : h2.redirect4_dst = h1.redirect4_dst
  redirect4_tos : h2.redirect4_tos = h1.redirect4_tos
  redirect4_gw : h2.redirect4_gw = h1.redirect4_gw
  pmtu4 : h2.pmtu4 = h1.pmtu4
  routes4_len : h2.routes4_len = h1.routes4_len
  routes6_len : h2.routes6_len = h1.routes6_len
  payload_max : h2.payload_max = h1.payload_max
  now : h2.now = h1.now
  limit4 : h2.limit4 = h1.limit4
  want_wake : h2.want_wake = h1.want_wake
  pmtu6 : h2.pmtu6 = h1.pmtu6
  link_mtu6_acquiring4 : (h2.link_mtu6 = h1.link_mtu6 ∧ h2.acquiring4 = h1.acquiring4)
  icmp_count : h2.icmp.count = h1.icmp.count

theorem HostSameCore.now_eq
    {before after : Host M A4 A6 R4 R6 Sl Re Ms Mb}
    (preserved : HostSameCore before after) : after.now = before.now :=
  preserved.now

theorem hostSameCore_refl
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb) : HostSameCore h h :=
  { config := rfl
    v4 := rfl
    v4_len := rfl
    v6 := rfl
    v6_len := rfl
    groups4 := rfl
    groups4_len := rfl
    groups6 := rfl
    groups6_len := rfl
    last4 := rfl
    last6 := rfl
    redirect4_set := rfl
    redirect4_src := rfl
    redirect4_dst := rfl
    redirect4_tos := rfl
    redirect4_gw := rfl
    pmtu4 := rfl
    routes4_len := rfl
    routes6_len := rfl
    payload_max := rfl
    now := rfl
    limit4 := rfl
    want_wake := rfl
    pmtu6 := rfl
    link_mtu6_acquiring4 := ⟨rfl, rfl⟩
    icmp_count := rfl }

theorem hostSameCore_with_icmp
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb) (icmp' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb)
    (hcnt : icmp'.count = h.icmp.count) :
    HostSameCore h { h with icmp := icmp' } :=
  { hostSameCore_refl h with icmp_count := hcnt }

theorem hostSameCore_with_limit
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb) (lim : icmp.Limit) :
    HostSameCore h { h with limit := lim } :=
  { hostSameCore_refl h with }

theorem hostSameCore_redirOf
    {h1 h2 : Host M A4 A6 R4 R6 Sl Re Ms Mb} (hs : HostSameCore h1 h2) :
    redirOf h2 = redirOf h1 := by
  unfold redirOf
  rw [hs.redirect4_set, hs.redirect4_src, hs.redirect4_dst, hs.redirect4_tos, hs.redirect4_gw]

theorem ipInv_of_hostSameCore
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q q' : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb)
    (hcore : HostSameCore s.host h')
    (hq_reasm : q'.reasm = q.reasm) (hq_paths : q'.paths = q.paths)
    (hq_sent4 : q'.sent4 = q.sent4)
    (howes : Owes mem h'.icmp q'.owed)
    (hcnt : h'.icmp.count = s.host.icmp.count)
    (hsz : h'.icmp.size = s.host.icmp.size)
    (howedOk : ∀ f ∈ q'.owed, OwedFrameOk c e4 e6 g4 g6 (redirOf h') f)
    (hlim : LimitInv h'.limit q'.errors6)
    (hlimNow : h'.limit.last.val ≤ h'.now.val)
    (hq_held : q'.held = q.held := by rfl)
    (hq_slots : q'.slots = q.slots := by rfl) (hq_ring : q'.ring = q.ring := by rfl)
    (hq_pmtu4 : q'.pmtu4 = q.pmtu4 := by rfl)
    (hq_acquiring4 : q'.acquiring4 = q.acquiring4 := by rfl)
    (hq_linkMtu6 : q'.linkMtu6 = q.linkMtu6 := by rfl) :
    IpInv mem c e4 e6 g4 g6 { s with host := h' } q' := by
  have hredir := hostSameCore_redirOf hcore
  have hnow := hcore.now_eq
  obtain ⟨hlinkMtu, hacquiring4⟩ := hcore.link_mtu6_acquiring4
  exact
    { memLaws := hinv.memLaws
      cfgEq := hcore.config.trans hinv.cfgEq
      cfgOk := hinv.cfgOk
      pmax := by
        refine { payload4 := ?_, payload6 := ?_, mtu6_eq := ?_,
                 mtu6_floor := ?_, mtu6_le := ?_ }
        · simpa only [hcore.payload_max, Whole.State.cfg6, HostConfig.withLinkMtu6, hq_linkMtu6,
            IpLayerPmtu.hostMtu6, hlinkMtu, hcore.config] using hinv.pmax.payload4
        · simpa only [hcore.payload_max, Whole.State.cfg6, HostConfig.withLinkMtu6, hq_linkMtu6,
            IpLayerPmtu.hostMtu6, hlinkMtu, hcore.config] using hinv.pmax.payload6
        · simpa only [hcore.payload_max, Whole.State.cfg6, HostConfig.withLinkMtu6, hq_linkMtu6,
            IpLayerPmtu.hostMtu6, hlinkMtu, hcore.config] using hinv.pmax.mtu6_eq
        · simpa only [hcore.payload_max, Whole.State.cfg6, HostConfig.withLinkMtu6, hq_linkMtu6,
            IpLayerPmtu.hostMtu6, hlinkMtu, hcore.config] using hinv.pmax.mtu6_floor
        · simpa only [hcore.payload_max, Whole.State.cfg6, HostConfig.withLinkMtu6, hq_linkMtu6,
            IpLayerPmtu.hostMtu6, hlinkMtu, hcore.config] using hinv.pmax.mtu6_le
      addr4 := by rw [hcore.v4, hcore.v4_len]; exact hinv.addr4
      addr6 := by rw [hcore.v6, hcore.v6_len]; exact hinv.addr6
      groups4 := by rw [hcore.groups4, hcore.groups4_len]; exact hinv.groups4
      groups6 := by rw [hcore.groups6, hcore.groups6_len]; exact hinv.groups6
      last4 := by rw [hcore.last4, hcore.redirect4_set]; exact hinv.last4
      last4Redir := by rw [hcore.last4, hcore.redirect4_set]; exact hinv.last4Redir
      last6 := by rw [hcore.last6]; exact hinv.last6
      reasm := by rw [hq_reasm]; exact hinv.reasm
      reasmV4Ok := by rw [hq_reasm]; exact hinv.reasmV4Ok
      owed := howes
      icmpCountHalf := by rw [hcnt]; exact hinv.icmpCountHalf
      icmpSize := by rw [hsz]; exact hinv.icmpSize
      owedOk := howedOk
      limit := hlim
      limit4 := by rw [hcore.limit4]; exact hinv.limit4
      limitNow := ⟨hlimNow, by rw [hnow]; exact hinv.limitNow.2⟩
      paths := by rw [hq_paths, hredir]; exact hinv.paths
      sent4Atomic := by rw [hq_sent4]; exact hinv.sent4Atomic
      heldNone := by rw [hq_held]; exact hinv.heldNone
      holdNone := hinv.holdNone
      frozen := hinv.frozen_of hq_slots hq_ring rfl hcnt rfl
      sound := fun k r hm => hinv.sound k r (by rw [← hq_reasm]; exact hm)
      v4Live := fun s0 d0 p0 i0 r hm => hinv.v4Live s0 d0 p0 i0 r (by rw [← hq_reasm]; exact hm)
      defaults := ⟨hinv.defaults.1, by rw [hcore.routes4_len]; exact hinv.defaults.2.1, by rw [hcore.routes6_len]; exact hinv.defaults.2.2⟩
      pmtu := by rw [hq_paths, hcore.pmtu6]; exact hinv.pmtu
      pmtu4 := by rw [hq_pmtu4, hcore.pmtu4]; exact hinv.pmtu4
      acquiring4 := by rw [hq_acquiring4, hacquiring4]; exact hinv.acquiring4 }

/-- `icmp.Limit.take` sets `last'` to either `now` or `lim.last`, so `last'.val ≤ max lim.last.val now.val`. -/
theorem limit_take_last_le (lim lim' : icmp.Limit) (now : U64) (b : Bool)
    (h : icmp.Limit.take lim now = ok (b, lim')) :
    lim'.last.val ≤ max lim.last.val now.val := by
  unfold icmp.Limit.take at h
  have hnt : ∃ nt, now / 100#u64 = ok nt := by
    have hs : now / 100#u64 ⦃ _ => True ⦄ := by step
    obtain ⟨nt, hnt, _⟩ := ok_of_spec hs; exact ⟨nt, hnt⟩
  have hlt : ∃ lt, lim.last / 100#u64 = ok lt := by
    have hs : lim.last / 100#u64 ⦃ _ => True ⦄ := by step
    obtain ⟨lt, hlt, _⟩ := ok_of_spec hs; exact ⟨lt, hlt⟩
  obtain ⟨nt, hnt⟩ := hnt; obtain ⟨lt, hlt⟩ := hlt
  rw [hnt, bind_ok, hlt, bind_ok] at h
  by_cases hgt : nt > lt
  · simp only [hgt, ↓reduceIte] at h
    cases hel : nt - lt with
    | ret el =>
      rw [hel, bind_ok] at h
      cases hrm : icmp.BURST - lim.tokens with
      | ret rm =>
        rw [hrm, bind_ok] at h
        by_cases hge : el >= rm
        · simp only [hge, ↓reduceIte, bind_ok] at h
          change (if icmp.BURST = 0#u64 then _ else _) = ok (b, lim') at h
          split at h
          · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact le_max_right _ _
          · cases hsub : icmp.BURST - 1#u64 with
            | ret v => rw [hsub, bind_ok, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact le_max_right _ _
            | vis _ _ => rw [hsub] at h; simp at h
            | div => rw [hsub] at h; simp at h
        · simp only [hge, ↓reduceIte] at h
          cases hsum : lim.tokens + el with
          | ret sm =>
            rw [hsum, bind_ok, bind_ok] at h
            change (if sm = 0#u64 then _ else _) = ok (b, lim') at h
            split at h
            · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact le_max_right _ _
            · cases hsub : sm - 1#u64 with
              | ret v => rw [hsub, bind_ok, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact le_max_right _ _
              | vis _ _ => rw [hsub] at h; simp at h
              | div => rw [hsub] at h; simp at h
          | vis _ _ => rw [hsum] at h; simp at h
          | div => rw [hsum] at h; simp at h
      | vis _ _ => rw [hrm] at h; simp at h
      | div => rw [hrm] at h; simp at h
    | vis _ _ => rw [hel] at h; simp at h
    | div => rw [hel] at h; simp at h
  · simp only [hgt, ↓reduceIte, bind_ok] at h
    change (if lim.tokens = 0#u64 then _ else _) = ok (b, lim') at h
    split at h
    · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact le_max_left _ _
    · cases hsub : lim.tokens - 1#u64 with
      | ret v => rw [hsub, bind_ok, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact le_max_left _ _
      | vis _ _ => rw [hsub] at h; simp at h
      | div => rw [hsub] at h; simp at h

end IpLayerV6
