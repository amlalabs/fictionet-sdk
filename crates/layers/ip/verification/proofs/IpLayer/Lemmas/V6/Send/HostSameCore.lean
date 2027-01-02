import IcmpWrite
import IpLayer.Lemmas.V6.Base.ForUs6Loop
import IpLayer.Lemmas.WireMut
import IpLayer.Lemmas.SpecFields.Ipv6Codec
import IpLayer.Inv.IpInv.FrameTactic

/-! # Hosts that agree on everything the IP invariant reads (`HostSameCore`)

This file: `HostSameCore` and its lemmas (`hostSameCore_refl`, `hostSameCore_with_icmp`,
`hostSameCore_with_limit`, `hostSameCore_redirOf`, `ipInv_of_hostSameCore`), and
`limit_take_last_le`, the bound on the rate limit's `last` after `icmp.Limit.take`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- IPv6 ICMP leaves the shared host configuration and path state unchanged. Of its queue it
changes the messages. -/
structure HostSameCore
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h1 h2 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  config : h2.config = h1.config
  v4 : h2.v4 = h1.v4
  v4_len : h2.v4_len = h1.v4_len
  v6 : h2.v6 = h1.v6
  v6_len : h2.v6_len = h1.v6_len
  groups4 : h2.groups4 = h1.groups4
  groups4_len : h2.groups4_len = h1.groups4_len
  groups6 : h2.groups6 = h1.groups6
  groups6_len : h2.groups6_len = h1.groups6_len
  reports : h2.reports = h1.reports := by rfl
  last4 : h2.last4 = h1.last4
  last6 : h2.last6 = h1.last6
  redirect4_set : h2.redirect4_set = h1.redirect4_set
  redirect4_src : h2.redirect4_src = h1.redirect4_src
  redirect4_dst : h2.redirect4_dst = h1.redirect4_dst
  redirect4_tos : h2.redirect4_tos = h1.redirect4_tos
  redirect4_gw : h2.redirect4_gw = h1.redirect4_gw
  redirect4_router : h2.redirect4_router = h1.redirect4_router
  ident4 : h2.ident4 = h1.ident4
  ident6 : h2.ident6 = h1.ident6 := by rfl
  pmtu4 : h2.pmtu4 = h1.pmtu4
  path_mtu_entries : h2.path_mtu_entries = h1.path_mtu_entries
  has_pmtu4 : h2.has_pmtu4 = h1.has_pmtu4
  has_pmtu6 : h2.has_pmtu6 = h1.has_pmtu6
  routes4_len : h2.routes4_len = h1.routes4_len
  routes6_len : h2.routes6_len = h1.routes6_len
  default4 : h2.default4 = h1.default4 := by rfl
  default6 : h2.default6 = h1.default6 := by rfl
  payload_max : h2.payload_max = h1.payload_max
  now : h2.now = h1.now
  limit4 : h2.limit4 = h1.limit4
  want_wake : h2.want_wake = h1.want_wake
  six : h2.six = h1.six := by rfl
  address_limits : h2.address_limits = h1.address_limits := by rfl
  pmtu6 : h2.pmtu6 = h1.pmtu6
  link_mtu6_acquiring4 : (h2.link_mtu6 = h1.link_mtu6 ∧ h2.acquiring4 = h1.acquiring4)
  sameQueue : SameQueue mem [] h1.icmp h2.icmp

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem HostSameCore.now_eq
    {before after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (preserved : HostSameCore mem before after) : after.now = before.now :=
  preserved.now

theorem hostSameCore_refl
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : HostSameCore mem h h :=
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
    redirect4_router := rfl
    ident4 := rfl
    pmtu4 := rfl
    path_mtu_entries := rfl
    has_pmtu4 := rfl
    has_pmtu6 := rfl
    routes4_len := rfl
    routes6_len := rfl
    payload_max := rfl
    now := rfl
    limit4 := rfl
    want_wake := rfl
    pmtu6 := rfl
    link_mtu6_acquiring4 := ⟨rfl, rfl⟩
    sameQueue := .rfl }

theorem hostSameCore_with_icmp
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (icmp' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (same : SameQueue mem [] h.icmp icmp') :
    HostSameCore mem h { h with icmp := icmp' } :=
  { hostSameCore_refl (mem := mem) h with sameQueue := same }

theorem hostSameCore_with_limit
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (lim : icmp.Limit) :
    HostSameCore mem h { h with limit := lim } :=
  { hostSameCore_refl (mem := mem) h with }

theorem hostSameCore_redirOf
    {h1 h2 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (hs : HostSameCore mem h1 h2) :
    redirOf h2 = redirOf h1 := by
  unfold redirOf
  rw [hs.redirect4_set, hs.redirect4_src, hs.redirect4_dst, hs.redirect4_tos, hs.redirect4_gw]

theorem ipInv_of_hostSameCore
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q' : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hcore : HostSameCore mem s.host h')
    (hq_reasm : q'.reasm = q.reasm) (hq_paths : q'.paths = q.paths)
    (hq_sent4 : q'.sent4 = q.sent4)
    (howes : Owes mem h'.icmp q'.owed)
    (howedOk : OwedOk c e4 e6 g4 g6 (redirOf h') q'.owed)
    (hlim : LimitInv h'.limit q'.errors6)
    (hlimNow : h'.limit.last.val ≤ h'.now.val)
    (places : q'.taken ≤ q'.slots)
    (hq_held : q'.held = q.held := by rfl)
    (hq_slots : q'.slots = q.slots := by rfl) (hq_ring : q'.ring = q.ring := by rfl)
    (hq_pmtu4 : q'.pmtu4 = q.pmtu4 := by rfl)
    (hq_acquiring4 : q'.acquiring4 = q.acquiring4 := by rfl)
    (hq_linkMtu6 : q'.linkMtu6 = q.linkMtu6 := by rfl)
    (hq_pmtu6Slots : q'.pmtu6Slots = q.pmtu6Slots := by rfl)
    (hq_data4 : q'.reassembly_data4 = q.reassembly_data4 := by rfl)
    (hq_aged : q'.aged = q.aged := by rfl) (hq_six : q'.six = q.six := by rfl)
    (hq_loopback : q'.loopback = q.loopback := by rfl)
    (hq_gateway4 : q'.gateway4 = q.gateway4 := by rfl)
    (hq_timeout4 : q'.timeout4 = q.timeout4 := by rfl)
    (hq_anyIp : q'.anyIp = q.anyIp := by rfl) (hq_sent6Frag : q'.sent6Frag = q.sent6Frag := by rfl)
    (hq_refused : q'.refused = q.refused := by rfl) :
    IpInv mem c e4 e6 g4 g6 { s with host := h' } q' := by
  have hredir := hostSameCore_redirOf hcore
  have hnow := hcore.now_eq
  obtain ⟨hlinkMtu, hacquiring4⟩ := hcore.link_mtu6_acquiring4
  exact
    IpInvFrame.inv_frame hinv [.limit, .icmp, .last4Until, .last6Until,
          .routes4, .routes6] [.owed, .errors6, .sent6]
        (by ip_frame_same [hcore.config, hcore.v4, hcore.v4_len, hcore.v6, hcore.v6_len,
              hcore.last4, hcore.last6, hcore.limit4, hcore.sameQueue.count_eq, hcore.sameQueue.most_eq, hcore.payload_max,
              hcore.routes4_len, hcore.routes6_len, hcore.default4, hcore.default6, hcore.now,
              hcore.want_wake, hcore.redirect4_src,
              hcore.redirect4_dst, hcore.redirect4_tos, hcore.redirect4_set, hcore.redirect4_gw, hcore.redirect4_router,
              hcore.groups4_len, hcore.groups6_len, hcore.groups4, hcore.groups6, hcore.reports, hcore.pmtu6,
              hlinkMtu, hacquiring4, hcore.ident4, hcore.ident6, hcore.pmtu4, hcore.path_mtu_entries, hcore.has_pmtu4,
              hcore.has_pmtu6, hcore.six, hcore.address_limits])
        (by ip_frame_same [hq_paths, hq_sent4, hq_reasm, hq_slots, hq_ring, hq_held, hq_acquiring4,
              hq_pmtu4, hq_linkMtu6, hq_pmtu6Slots, hq_data4, hq_aged, hq_six, hq_loopback, hq_gateway4,
              hq_timeout4, hq_anyIp, hq_sent6Frag, hq_refused])
        (by
          ip_frame_rest
          case owed => exact howes
          case icmpRoom => exact hq_refused ▸ hinv.icmpRoom.same hcore.sameQueue
          case owedOk => exact howedOk
          case limit => exact hlim
          case limitLeNow => exact hlimNow
          case waits => exact places)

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
