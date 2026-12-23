import StackProofs.Top.Glue.PollEntryLinkConfigDirect
import LinkLayer.Step.DisabledV6Eth

/-! # Evolving IPv6-disabled Ethernet Link configuration relation and direct route steps

Defines `DisabledV6EthConfigRel`, the evolving Link refinement relation over
`linkConfigRfc` for Ethernet links with `device_mtu < 1280` (IPv6 disabled),
strictly separated from the IPv6-capable `LinkConfigRel`.

Proves:
1. Complete disabled-IPv6 medium, MTU, coherence, and clock readback, mutual
   exclusion with IPv6-capable `LinkConfigRel`, and static conflict corollaries
   on `DisabledV6EthRel` / `DisabledV6EthInv`.
2. Direct `Link.address4`, live-cache `Link.set_ipv4_broadcasts` (preserving
   `filterBroadcastArp` on arbitrary `neighbours_used ≤ 8` via
   `set_ipv4_broadcasts_withMtu`), and unconditional no-op
   `discovery.Link.request` for all clocks `reqNow : U64`.
3. Unguarded `LinkRoutesStep applyLinkRoutesCall (DisabledV6EthConfigRel c₀)`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerDisabledV6Eth LinkDriven LinkEffect

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

/-! ## Section 1: Evolving relation, lift, normal extension, readback, and separation -/

/-- Witnessed body of `DisabledV6EthConfigRel` for an IPv6-disabled Ethernet link
(`device_mtu < 1280`) at evolving RFC state `cs`. -/
structure DisabledV6EthConfigRelBody (c₀ : _root_.Link.Calls.Config)
    (s : StackDriven.LinkState) (l : List LinkConfigEv) (h : LinkCrossed)
    (cs : LinkConfigState) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs
  kept : Machines.Calls.Kept (linkConfigRfc c₀) _root_.Link.Calls.linkReading l h
  inv : DisabledV6EthInv (effectiveConfig c₀ cs) s cs.state

/-- Evolving Link relation over `linkConfigRfc c₀` for IPv6-disabled Ethernet
(`device_mtu < 1280`), separated from IPv6-capable `LinkConfigRel`. -/
def DisabledV6EthConfigRel (c₀ : _root_.Link.Calls.Config)
    (s : StackDriven.LinkState) (l : List LinkConfigEv) (h : LinkCrossed) : Prop :=
  ∃ cs : LinkConfigState, DisabledV6EthConfigRelBody c₀ s l h cs

/-- Lift any static `DisabledV6EthRel c₀` state into `DisabledV6EthConfigRel c₀`. -/
theorem DisabledV6EthConfigRel.of_disabledV6EthRel {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List _root_.Link.Calls.Ev} {h : LinkCrossed}
    (rel : DisabledV6EthRel c₀ s l h) :
    DisabledV6EthConfigRel c₀ s (l.map LinkConfigEv.normal) h := by
  obtain ⟨q, hrun, hkept, hinv⟩ := rel
  have heff : effectiveConfig c₀ ⟨c₀.station.ipv4Broadcasts, .ofConfig c₀, q⟩ = c₀ := effectiveConfig_start c₀ q
  rw [← linkReading_eq_core] at hkept
  have hkept' := linkConfigKept_of_normal hkept
  rw [linkReading_eq_core] at hkept'
  exact ⟨⟨c₀.station.ipv4Broadcasts, .ofConfig c₀, q⟩,
    { runs := linkConfigRuns_of_normal hrun
      kept := hkept'
      inv := by rwa [heff] }⟩

/-- Extend a `DisabledV6EthConfigRelBody` by a normal `_root_.Link.Calls.Step` run
at the current effective broadcasts `effectiveConfig c₀ cs`. -/
theorem DisabledV6EthConfigRelBody.extend_normal {c₀ : _root_.Link.Calls.Config}
    {s s' : StackDriven.LinkState} {l : List LinkConfigEv} {es : List _root_.Link.Calls.Ev}
    {h xs : LinkCrossed} {cs : LinkConfigState} {q' : _root_.Link.Calls.State}
    (body : DisabledV6EthConfigRelBody c₀ s l h cs)
    (hes : Machines.Rfc.Runs (fun x => x = cs.state)
      (_root_.Link.Calls.Step (effectiveConfig c₀ cs)) es q')
    (hb : es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).below =
      Machines.Calls.tookBelow _root_.Link.Calls.linkReading h xs)
    (ha : es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).above =
      Machines.Calls.tookAbove _root_.Link.Calls.linkReading h xs)
    (hu : List.Forall₂ _root_.Link.Calls.linkReading.up (Machines.Calls.ups xs)
      (es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).up))
    (hd : List.Forall₂ _root_.Link.Calls.linkReading.down (Machines.Calls.downs xs)
      (es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).down))
    (hinv' : DisabledV6EthInv (effectiveConfig c₀ cs) s' q') :
    DisabledV6EthConfigRelBody c₀ s' (l ++ es.map LinkConfigEv.normal) (h ++ xs)
      { cs with state := q' } := by
  have hk := body.kept
  rw [← linkReading_eq_core] at hk hb ha hu hd
  have hk' := linkConfigKept_extend_normal body.runs hes hk hb ha hu hd
  rw [linkReading_eq_core] at hk'
  exact
    { runs := linkConfigRuns_append_normal body.runs hes
      kept := hk'
      inv := hinv' }

/-- Complete disabled-IPv6 Ethernet readback preserved by `DisabledV6EthConfigRel c₀`. -/
theorem disabledV6EthConfigRel_readback {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : DisabledV6EthConfigRel c₀ s l h) :
    s.medium = .Ethernet ∧
    s.device_mtu.val < 1280 ∧
    c₀.deviceMtu = s.device_mtu.val ∧
    c₀.station.deviceMtu = s.device_mtu.val ∧
    s.nd.link_mtu = s.device_mtu ∧
    Link.ipv6_disabled StackEffect.Tx.linkMem s = ok true ∧
    LinkLayerArp.LinkCoherent s ∧
    0 < s.nd.retrans_ms.val ∧
    s.now.val = (linkConfigRfc c₀).latest l ∧
    ∃ cs, DisabledV6EthConfigRelBody c₀ s l h cs ∧
      cs.state.nd.ipv6Disabled = true ∧ NdEmpty s cs.state := by
  obtain ⟨cs, body⟩ := rel
  have inv := body.inv
  have hclk : cs.state.arp.clock = s.now.val := inv.shadow.clock_eq
  have hlat : s.now.val = (linkConfigRfc c₀).latest l := by
    rw [← hclk]; exact linkConfigRuns_clock_eq_latest body.runs
  have hcoh : LinkLayerArp.LinkCoherent s :=
    LinkLayerArp.LinkCoherent.of_unchanged
      (LinkLayerArp.LinkCoherent.of_stateInv inv.shadow) ⟨rfl, rfl, rfl⟩
  exact ⟨inv.shadow.medium, inv.device_mtu_lt, inv.device_mtu_eq,
    inv.station_device_mtu_eq, inv.s_link_mtu, inv.ipv6_disabled_true,
    hcoh, inv.shadow.retrans_bounds.1, hlat,
    cs, body, inv.q_ipv6_disabled, inv.nd_empty⟩

/-- Every `DisabledV6EthConfigRel c₀` state is Ethernet and `LinkCoherent`. -/
theorem disabledV6EthConfigRel_linkCoherent {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : DisabledV6EthConfigRel c₀ s l h) :
    s.medium = .Ethernet ∧ LinkLayerArp.LinkCoherent s := by
  have hr := disabledV6EthConfigRel_readback rel
  exact ⟨hr.1, hr.2.2.2.2.2.2.1⟩

/-- Strict separation from IPv6-capable `LinkConfigRel`: no link state can satisfy
both relations simultaneously (`device_mtu < 1280` vs `1280 ≤ device_mtu`). -/
theorem disabledV6EthConfigRel_disjoint_linkConfigRel
    {c₁ c₂ : _root_.Link.Calls.Config} {s : StackDriven.LinkState}
    {l₁ l₂ : List LinkConfigEv} {h₁ h₂ : LinkCrossed}
    (hDis : DisabledV6EthConfigRel c₁ s l₁ h₁)
    (hCap : LinkConfigRel c₂ s l₂ h₂) : False := by
  obtain ⟨_, bDis⟩ := hDis
  obtain ⟨_, bCap⟩ := hCap
  have hlt : s.device_mtu.val < 1280 := bDis.inv.device_mtu_lt
  have hge : 1280 ≤ s.device_mtu.val := bCap.inv.device_mtu_bounds.1
  omega

/-- Static `DisabledV6EthRel` cannot absorb a direct `address4` change at unchanged
Link-to-IP history `h`. -/
theorem disabledV6EthRel_excludes_direct_address4 {c : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l es : List _root_.Link.Calls.Ev} {h : LinkCrossed}
    {q q' : _root_.Link.Calls.State}
    (hkept : Machines.Calls.Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading l h)
    (hes : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hchg : q'.addrs4 ≠ q.addrs4) :
    ¬ DisabledV6EthRel c s (l ++ es) h := by
  intro ⟨_, _, hkept', _⟩
  rw [← linkReading_eq_core] at hkept hkept'
  exact static_rfc_excludes_direct_address4 hkept hes hchg hkept'

/-- Static `DisabledV6EthInv` at a fixed config cannot hold across a live IPv4
directed-broadcast flip on `s` and `s'`. -/
theorem disabledV6EthInv_excludes_broadcast_change {c : _root_.Link.Calls.Config}
    {s s' : StackDriven.LinkState} {q q' : _root_.Link.Calls.State} {addr : U32}
    (hinv : DisabledV6EthInv c s q) (hinv' : DisabledV6EthInv c s' q')
    (hbefore : Link.broadcast4 StackEffect.Tx.linkMem s addr = ok false)
    (hafter : Link.broadcast4 StackEffect.Tx.linkMem s' addr = ok true) : False := by
  have hAgree1 : ArpBroadcastsAgree s (shadowCfg c).station := hinv.shadow.station_broadcasts
  have hAgree2 : ArpBroadcastsAgree s' (shadowCfg c).station := hinv'.shadow.station_broadcasts
  have hb1 := broadcast4_iff_station_isIpv4Broadcast hAgree1 addr
  have hb2 := broadcast4_iff_station_isIpv4Broadcast hAgree2 addr
  rw [hbefore, ok.injEq] at hb1
  rw [hafter, ok.injEq] at hb2
  have : false = true := hb1.trans hb2.symm
  cases this

/-! ## Section 2: `withMtu` commutation and `nd` preservation for `Link.set_ipv4_broadcasts` -/

private theorem broadcast4_withMtu (mtu : U32) (s : ArrayLink) (addr : U32) :
    Link.broadcast4 Mem (withMtu mtu s) addr = Link.broadcast4 Mem s addr := rfl

private theorem trim_neighbours_withMtu (mtu : U32) {s s' : ArrayLink}
    (htrim : Link.trim_neighbours Mem s = ok s') :
    Link.trim_neighbours Mem (withMtu mtu s) = ok (withMtu mtu s') := by
  cases (trim_neighbours_effect Mem s s').mp htrim with
  | ok hasRef hloop =>
    exact (trim_neighbours_effect Mem (withMtu mtu s) (withMtu mtu _)).mpr (.ok hasRef hloop)

private theorem set_ipv4_broadcasts_loop_withMtu (mtu : U32)
    {cur final : ArrayLink} {at_ : Usize}
    (r : SetIpv4BroadcastsLoopRun Mem cur at_ final) :
    SetIpv4BroadcastsLoopRun Mem (withMtu mtu cur) at_ (withMtu mtu final) := by
  induction r with
  | done hge => exact .done hge
  | @clear cur mid final at_ atNext s sMut back entry row put hlt hRef hIdx hBcast hForget hMut hUpd hAdd _ ih =>
    have hForg' : Link.forget_neighbour_hint Mem (withMtu mtu cur) at_ = ok (withMtu mtu mid) :=
      (forget_neighbour_hint_withMtu mtu cur at_ mid hForget).1
    exact .clear hlt hRef hIdx (by rw [broadcast4_withMtu]; exact hBcast) hForg' hMut hUpd hAdd ih
  | keep hlt hRef hIdx hBcast hAdd _ ih =>
    exact .keep hlt hRef hIdx (by rw [broadcast4_withMtu]; exact hBcast) hAdd ih

/-- Native `Link.set_ipv4_broadcasts` commutes with `withMtu` (it never reads
`device_mtu` or `nd.link_mtu`). -/
theorem set_ipv4_broadcasts_withMtu (mtu : U32) {s s' : ArrayLink} {bs : Slice U32}
    (run : Link.set_ipv4_broadcasts Mem s bs = ok s') :
    Link.set_ipv4_broadcasts Mem (withMtu mtu s) bs = ok (withMtu mtu s') := by
  obtain ⟨w, hw⟩ := set_ipv4_broadcasts_to_run Mem s bs s' run
  refine set_ipv4_broadcasts_of_run Mem (withMtu mtu s) bs (withMtu mtu s')
    (w :=
      { places := w.places
        placesBack := w.placesBack
        places1 := w.places1
        broadcastsLen := w.broadcastsLen
        afterLoop := withMtu mtu w.afterLoop
        afterTrim := withMtu mtu w.afterTrim
        arpDue := w.arpDue })
    { bcastMut := hw.bcastMut
      copyRun := hw.copyRun
      loopRun := set_ipv4_broadcasts_loop_withMtu mtu hw.loopRun
      trimCall := trim_neighbours_withMtu mtu hw.trimCall
      nextArpCall := (next_arp_withMtu mtu w.afterTrim).trans hw.nextArpCall
      outEq := by rw [hw.outEq]; rfl }

/-! ## Section 3: Direct `address4`, `set_ipv4_broadcasts`, `request6`, and unguarded `LinkRoutesStep` -/

private theorem disabledV6EthConfigKept_append_silent {c₀ : _root_.Link.Calls.Config}
    {l : List LinkConfigEv} {h : LinkCrossed} {cs cs' : LinkConfigState} {ev : LinkConfigEv}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (hkept : Machines.Calls.Kept (linkConfigRfc c₀) _root_.Link.Calls.linkReading l h)
    (hstep : LinkConfigStep c₀ cs ev cs')
    (hb : (linkConfigRfc c₀).below ev = []) (ha : (linkConfigRfc c₀).above ev = [])
    (hu : (linkConfigRfc c₀).up ev = []) (hd : (linkConfigRfc c₀).down ev = []) :
    Machines.Calls.Kept (linkConfigRfc c₀) _root_.Link.Calls.linkReading (l ++ [ev]) h :=
  { allowed := ⟨cs', .snoc hrun hstep⟩
    below := by simp [List.flatMap_append, hb, hkept.below]
    above := by simp [List.flatMap_append, ha, hkept.above]
    up := by simpa [Machines.Rfc.madeUp, List.flatMap_append, hu] using hkept.up
    down := by simpa [Machines.Rfc.madeDown, List.flatMap_append, hd] using hkept.down }

/-- Unconditional direct `Link.address4` step under `DisabledV6EthConfigRel c₀`,
leaving Link-to-IP history `h` and `s.now` unchanged. -/
theorem DisabledV6EthConfigRel.address4_step {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : DisabledV6EthConfigRel c₀ s l h) (rq : fictionet_interface_packets.Address4Request) :
    ∃ s', Link.address4 StackEffect.Tx.linkMem s rq = ok s' ∧
      DisabledV6EthConfigRel c₀ s' (l ++ [.directAddress4 (readAddress4Request rq)]) h := by
  obtain ⟨cs, body⟩ := rel
  have inv := body.inv
  obtain ⟨s2_sh, q2_sh, post⟩ := address4_spec_with_frame inv.shadow rq
  let s2 : ArrayLink := withMtu s.device_mtu s2_sh
  obtain ⟨ha4_real, hd2, hnd2, hdue2, ho2, hos2, hol2⟩ :=
    address4_withMtu s.device_mtu (shadowLink s) rq s2_sh post.run
  rw [withMtu_withMtu, withMtu_self inv.s_link_mtu] at ha4_real
  have hsh_s2 : shadowLink s2 = s2_sh := by
    dsimp only [s2]; rw [shadowLink_withMtu]; dsimp only [shadowLink]
    have hdm : s2_sh.device_mtu = 1500#u32 := hd2
    rw [← hdm]; exact withMtu_self (by rw [hdm, hnd2]; rfl)
  obtain ⟨hstep2, hdis2, hmiss2, hmtu2, hown2, hdups2, hcache2, hrouters2, hona2, hons2, hen2, hrs2⟩ :=
    unshadow_address4 inv post.step
  let q2 := unshadowState s.device_mtu.val q2_sh
  have hsh_q2 : shadowState q2 = q2_sh := shadowState_unshadowState hdis2 hmiss2 hmtu2
  have hnow2 : s2.now = s.now := by
    change s2_sh.now = s.now
    have hf : s2_sh.now = (shadowLink s).now := by rw [post.frame]
    exact hf
  have hq2Arp : q2.arp = cs.state.arp := by
    have hst := post.step
    cases rq with
    | Install a => simp [_root_.Link.Calls.Step, readAddress4Request] at hst; dsimp only [q2, unshadowState]; rw [hst]; split <;> rfl
    | Withdraw a => simp [_root_.Link.Calls.Step, readAddress4Request] at hst; dsimp only [q2, unshadowState]; rw [hst]; rfl
  have hfresh2 : ∀ ea ∈ q2.arp.table, q2.arp.clock < ea.2 + (effectiveConfig c₀ cs).station.timeout := by
    rw [hq2Arp]; exact inv.fresh
  have hcap2 : ResolutionCapacity (shadowLink s2) := by
    rw [hsh_s2]
    exact inv.cap.frame (by rw [post.frame]) (by rw [post.frame]) (by rw [post.frame])
  have hs2_nd : s2.nd = s.nd := by
    have h1 : s2.nd = { s2_sh.nd with link_mtu := s.device_mtu } := rfl
    have h2 : (shadowLink s).nd = { s.nd with link_mtu := 1500#u32 } := rfl
    rw [h1, hnd2, h2]
    have hlm := inv.s_link_mtu
    generalize s.nd = nd0 at hlm ⊢
    cases nd0; simp only at hlm ⊢; subst hlm; rfl
  have inv2 : DisabledV6EthInv (effectiveConfig c₀ cs) s2 q2 :=
    mk_disabled_inv inv rfl hs2_nd hdue2 (by rw [hnow2]; exact inv.now_lt_max)
      (by dsimp only [s2, withMtu]; rw [ho2, hos2, hol2]; exact inv.nd_empty.owed_no_nd)
      rfl rfl rfl hown2 hdups2 hcache2 hrouters2 hona2 hons2 hen2 hrs2
      (by rw [hsh_s2, hsh_q2]; exact post.inv) hcap2 hfresh2
  let cs' : LinkConfigState := { cs with state := q2 }
  have hstep' : LinkConfigStep c₀ cs (.directAddress4 (readAddress4Request rq)) cs' := ⟨hstep2, rfl, rfl⟩
  exact ⟨s2, ha4_real, cs',
    { runs := .snoc body.runs hstep'
      kept := disabledV6EthConfigKept_append_silent body.runs body.kept hstep' rfl rfl rfl rfl
      inv := inv2 }⟩

/-- A step that keeps what `DisabledV6EthInv` reads outside the shadow link keeps it, given
the shadow's invariant and room. -/
theorem disabledV6EthInv_frame {c c' : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q q' : _root_.Link.Calls.State} (inv : DisabledV6EthInv c s q)
    (cfg : c'.deviceMtu = c.deviceMtu) (station : c'.station.deviceMtu = c.station.deviceMtu)
    (timeout : c'.station.timeout = c.station.timeout) (hdm : s'.device_mtu = s.device_mtu)
    (hnd : s'.nd = s.nd) (hnow : s'.now = s.now) (hdue : s'.due = s.due) (ho : s'.owed = s.owed)
    (hos : s'.owed_start = s.owed_start) (hol : s'.owed_len = s.owed_len) (qnd : q'.nd = q.nd)
    (dups : q'.dups = q.dups) (table : q'.arp.table = q.arp.table) (clock : q'.arp.clock = q.arp.clock)
    (shadow : StateInv (shadowCfg c') (shadowLink s') (shadowState q'))
    (cap : ResolutionCapacity (shadowLink s')) : DisabledV6EthInv c' s' q' :=
  { device_mtu_eq := by rw [cfg, hdm]; exact inv.device_mtu_eq
    station_device_mtu_eq := by rw [station, hdm]; exact inv.station_device_mtu_eq
    device_mtu_lt := by rw [hdm]; exact inv.device_mtu_lt
    s_link_mtu := by rw [hdm, hnd]; exact inv.s_link_mtu
    q_link_mtu := by rw [qnd, hdm]; exact inv.q_link_mtu
    q_ipv6_disabled := by rw [qnd]; exact inv.q_ipv6_disabled
    q_missed_false := by rw [qnd]; exact inv.q_missed_false
    now_lt_max := by rw [hnow]; exact inv.now_lt_max
    nd_empty :=
      { due_max := by rw [hdue]; exact inv.nd_empty.due_max
        own_len_zero := by rw [hnd]; exact inv.nd_empty.own_len_zero
        cache_empty := by rw [hnd]; exact inv.nd_empty.cache_empty
        routers_empty := by rw [hnd]; exact inv.nd_empty.routers_empty
        router_told_zero := by rw [hnd]; exact inv.nd_empty.router_told_zero
        router_next_zero := by rw [hnd]; exact inv.nd_empty.router_next_zero
        enabled_no := by rw [hnd]; exact inv.nd_empty.enabled_no
        solicit_at_max := by rw [hnd]; exact inv.nd_empty.solicit_at_max
        owed_no_nd := by rw [ho, hos, hol]; exact inv.nd_empty.owed_no_nd
        q_own_nil := by rw [qnd]; exact inv.nd_empty.q_own_nil
        q_dups_nil := by rw [dups]; exact inv.nd_empty.q_dups_nil
        q_cache_none := by rw [qnd]; exact inv.nd_empty.q_cache_none
        q_routers_none := by rw [qnd]; exact inv.nd_empty.q_routers_none
        q_owedNa_nil := by rw [qnd]; exact inv.nd_empty.q_owedNa_nil
        q_owedNs_nil := by rw [qnd]; exact inv.nd_empty.q_owedNs_nil
        q_enabled_none := by rw [qnd]; exact inv.nd_empty.q_enabled_none
        q_rs_nil := by rw [qnd]; exact inv.nd_empty.q_rs_nil }
    shadow := shadow
    cap := cap
    fresh := by rw [table, clock, timeout]; exact inv.fresh }

/-- Unconditional live-cache `Link.set_ipv4_broadcasts` step under
`DisabledV6EthConfigRel c₀` (supporting any ARP table), made while the Link's own
clock may still be at an earlier `clock`, updating effective broadcasts and filtering broadcast-matching ARP state via
`filterBroadcastArp`, leaving Link-to-IP history `h` and `s.now` unchanged. Without `spaced` it is
false (`PollEntryLinkClockUnspaced`). -/
theorem DisabledV6EthConfigRel.set_ipv4_broadcasts_step_at {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed} {clock : U64}
    (rel : DisabledV6EthConfigRel c₀ s l h) (early : clock.val ≤ s.now.val)
    (spaced : clock.val < s.now.val → EmptySpaced { s with now := clock }) (bs : Slice U32) :
    ∃ s', Link.set_ipv4_broadcasts StackEffect.Tx.linkMem { s with now := clock } bs = ok s' ∧
      DisabledV6EthConfigRel c₀ { s' with now := s.now }
        (l ++ [.directSetIpv4Broadcasts ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4)]) h := by
  obtain ⟨cs, body⟩ := rel
  have inv := body.inv
  obtain ⟨s0, hrun⟩ := LinkLayerTop.set_ipv4_broadcasts_returns { s with now := clock } bs inv.shadow.nb_used_bound.1
  let newBs := (bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4
  obtain ⟨hKeeps, _, _⟩ := link_set_ipv4_broadcasts_keeps_parts hrun
  let s' : StackDriven.LinkState := { s0 with now := s.now }
  have hnow : s'.now = s.now := rfl
  have hrun_sh : Link.set_ipv4_broadcasts StackEffect.Tx.linkMem { shadowLink s with now := clock } bs =
      ok (shadowLink s0) :=
    set_ipv4_broadcasts_withMtu 1500#u32 hrun
  obtain ⟨hShInv', hShCap'⟩ := stateInv_set_ipv4_broadcasts_at inv.shadow early spaced hrun_sh
  let cs' : LinkConfigState :=
    { cs with broadcasts := newBs, state := filterBroadcastArp (withBroadcasts c₀ newBs) cs.state }
  have hCfgShEq : withBroadcasts (shadowCfg (effectiveConfig c₀ cs)) newBs =
      shadowCfg (effectiveConfig c₀ cs') := rfl
  have hQShEq : filterBroadcastArp (withBroadcasts (shadowCfg (effectiveConfig c₀ cs)) newBs)
      (shadowState cs.state) = shadowState cs'.state := rfl
  have hShInv'' : StateInv (shadowCfg (effectiveConfig c₀ cs')) (shadowLink s') (shadowState cs'.state) := by
    rw [← hCfgShEq, ← hQShEq]
    exact hShInv'
  have hdm : s'.device_mtu = s.device_mtu := hKeeps .deviceMtu (by decide)
  have hnd : s'.nd = s.nd :=
    congrArg (·.nd) (LinkLayerTop.set_ipv4_broadcasts_frame hrun)
  have hdue : s'.due = s.due := hKeeps .due (by decide)
  have ho : s'.owed = s.owed := hKeeps .owed (by decide)
  have hos : s'.owed_start = s.owed_start := hKeeps .owedStart (by decide)
  have hol : s'.owed_len = s.owed_len := hKeeps .owedLen (by decide)
  have hstep' : LinkConfigStep c₀ cs (.directSetIpv4Broadcasts newBs) cs' := rfl
  have hinv' : DisabledV6EthInv (effectiveConfig c₀ cs') s' cs'.state :=
    disabledV6EthInv_frame inv rfl rfl rfl hdm hnd hnow hdue ho hos hol rfl rfl rfl rfl hShInv'' (hShCap' inv.cap)
  exact ⟨s0, hrun, cs',
    { runs := .snoc body.runs hstep'
      kept := disabledV6EthConfigKept_append_silent body.runs body.kept hstep' rfl rfl rfl rfl
      inv := hinv' }⟩

theorem DisabledV6EthConfigRel.emptySpaced {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed} (rel : DisabledV6EthConfigRel c₀ s l h) :
    EmptySpaced s :=
  let ⟨_, body⟩ := rel
  emptySpaced_at_of_stateInv (s := shadowLink s) (clock := s.now) body.inv.shadow (Nat.le_refl _) fun behind => absurd behind (Nat.lt_irrefl _)

/-- The same at the Link's own clock. -/
theorem DisabledV6EthConfigRel.set_ipv4_broadcasts_step {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : DisabledV6EthConfigRel c₀ s l h) (bs : Slice U32) :
    ∃ s', Link.set_ipv4_broadcasts StackEffect.Tx.linkMem s bs = ok s' ∧
      DisabledV6EthConfigRel c₀ s'
        (l ++ [.directSetIpv4Broadcasts ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4)]) h := by
  obtain ⟨s', hrun, after⟩ := rel.set_ipv4_broadcasts_step_at (clock := s.now) (Nat.le_refl _)
    (fun behind => absurd behind (Nat.lt_irrefl _)) bs
  have hrun : Link.set_ipv4_broadcasts StackEffect.Tx.linkMem s bs = ok s' := hrun
  have whole : ({ s' with now := s.now } : StackDriven.LinkState) = s' := by
    rw [← (link_set_ipv4_broadcasts_keeps_parts hrun).2.1]
  exact ⟨s', hrun, whole ▸ after⟩

/-- On any `DisabledV6EthInv` state, native `discovery.Link.request` is an
unconditional no-op for every clock `reqNow : U64` (including future clocks and
`U64.MAX`) and every `AddressRequest` (`Install` and `Withdraw`). -/
theorem disabledV6EthInv_request6_noop {c : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {q : _root_.Link.Calls.State}
    (inv : DisabledV6EthInv c s q) (reqNow : U64)
    (rq : fictionet_interface_packets.AddressRequest) :
    discovery.Link.request StackEffect.Tx.linkMem s reqNow rq = ok s := by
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
      rw [inv.ipv6_disabled_true, Std.bind_ok, hmc, Std.bind_ok]
      simp only [Bool.true_or, ↓reduceIte]
  | Withdraw addr =>
    dsimp only
    unfold discovery.Link.withdraw
    have hdrop : discovery.Link.drop_owed_na StackEffect.Tx.linkMem s addr = ok s := by
      have hloop : ∀ (m : Nat) (k : Usize), k.val ≤ s.owed_len.val → s.owed_len.val - k.val = m →
          discovery.Link.drop_owed_na_loop StackEffect.Tx.linkMem s addr 8#usize k =
          ok (s.medium, s.receive_limit, s.device_mtu, s.address, s.addresses, s.addresses_len,
            s.ipv4_broadcasts, s.broadcasts_capacity, s.broadcasts_len, s.neighbours,
            s.neighbours_used, s.neighbour_hint, s.keep_ms, s.unreachable_ms, s.resolution_serial,
            s.nd, s.owed, s.owed_start, s.owed_len, s.owed_up, s.owed_up_start, s.owed_up_len,
            s.upward_notices, s.now, s.due, s.arp_due, s.deferred, s.last_deferral, s.prior_deferral) := by
        intro m; induction m with
        | zero =>
          intro k hk hm
          have hge : ¬ (k < s.owed_len) := fun hlt => by have : k.val < s.owed_len.val := hlt; omega
          rw [discovery.Link.drop_owed_na_loop.eq_1, ite_eq_right hge]
        | succ m ih =>
          intro k hk hm
          have hklt : k.val < s.owed_len.val := by omega
          have hlt : k < s.owed_len := hklt
          have hlen_le : s.owed_len.val ≤ 8 := inv.shadow.owed_len_le
          have hk8 : k.val < 8 := by omega
          obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize inv.shadow.owed_start_lt hk8 (by decide)
          have hidx8 : idx.val < 8 := by have h8v : (8#usize).val = 8 := rfl; rw [h8v] at hidxv; omega
          obtain ⟨item, hitem, -⟩ := LinkStationSend.ok_of_spec
            (Slice.index_usize_spec s.owed.to_slice idx
              (by simp [Slice.length, Array.val_to_slice, s.owed.property]; exact hidx8))
          have hmem : item ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 := by
            have hlt8 : (s.owed_start.val + k.val) % 8 < s.owed.val.length := by
              rw [owed_len_8]; exact Nat.mod_lt _ (by decide)
            have hidx_eq : idx.val = (s.owed_start.val + k.val) % 8 := by simpa using hidxv
            have hget : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]? = some item := by
              simp only [ringElems, List.getElem?_map, List.getElem?_range hklt, Option.map_some,
                List.getD_eq_getElem _ _ hlt8]
              simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, hidx_eq,
                List.getElem?_eq_getElem hlt8] at hitem
              rw [ok.injEq] at hitem; rw [hitem]
            exact List.mem_of_getElem? hget
          cases hitem_c : item with
          | Nd out => rw [hitem_c] at hmem; exact absurd hmem (inv.nd_empty.owed_no_nd out)
          | Arp a =>
            obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
            have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
            rw [discovery.Link.drop_owed_na_loop.eq_1, ite_eq_left hlt, hidx, Std.bind_ok]
            simp only [array_as_ref_eq, Std.bind_ok]
            rw [hitem, Std.bind_ok, hitem_c]
            simp only [Bool.false_eq_true, ↓reduceIte, hk1, Std.bind_ok]
            exact ih k1 (by omega) (by omega)
      have h8 : s.owed.to_slice.len = 8#usize :=
        UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.owed.property])
      unfold discovery.Link.drop_owed_na
      simp only [array_as_ref_eq, Std.bind_ok, h8]
      rw [hloop s.owed_len.val 0#usize (Nat.zero_le _) (by simp), Std.bind_ok]
      simp only [uncurry_apply_pair]
    have hwo : discovery.Link.withdraw_own StackEffect.Tx.linkMem s addr = ok s := by
      unfold discovery.Link.withdraw_own
      obtain ⟨pl, post_pl⟩ := LinkLayerNdCore.own_place_spec s.nd addr
        (by rw [inv.nd_empty.own_len_zero]; decide)
      have hpl_eq : pl = s.nd.own_len := by
        have hle : pl.val ≤ s.nd.own_len.val := post_pl.le
        have h0v : s.nd.own_len.val = 0 := by rw [inv.nd_empty.own_len_zero]; rfl
        exact UScalar.eq_of_val_eq (by omega)
      rw [post_pl.run, Std.bind_ok, ite_eq_left hpl_eq]
    rw [hdrop, Std.bind_ok, hwo]

/-- Unconditional direct `discovery.Link.request` step under `DisabledV6EthConfigRel c₀`
for ANY clock `reqNow : U64` (zero clock alignment premise): returns `ok s` verbatim
and records `.directRequest6 s.now.val (readAddressRequest rq) [] []` silently. -/
theorem DisabledV6EthConfigRel.request6_step {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : DisabledV6EthConfigRel c₀ s l h) (reqNow : U64)
    (rq : fictionet_interface_packets.AddressRequest) :
    discovery.Link.request StackEffect.Tx.linkMem s reqNow rq = ok s ∧
      DisabledV6EthConfigRel c₀ s
        (l ++ [.directRequest6 s.now.val (readAddressRequest rq) [] []]) h := by
  obtain ⟨cs, body⟩ := rel
  have inv := body.inv
  have hnoop := disabledV6EthInv_request6_noop inv reqNow rq
  have hclk : cs.state.arp.clock = s.now.val := inv.shadow.clock_eq
  have hqAt : cs.state.at s.now.val = cs.state := by
    cases hq : cs.state with | mk arp _ _ _ _ =>
      cases arp; simp only [hq] at hclk; subst hclk; rfl
  have hst_req : _root_.Link.Calls.Step (effectiveConfig c₀ cs) cs.state
      (.request s.now.val (readAddressRequest rq) [] []) cs.state := by
    refine ⟨by rw [hclk], false,
      missedAt_false_of_not_overdue inv.q_missed_false (inv.not_overdue_real s.now.val), ?_⟩
    cases rq with
    | Install addr anyc pref val =>
      left
      refine ⟨Or.inl inv.q_ipv6_disabled, inv.nd_empty.q_own_nil.symm, rfl, ?_⟩
      rw [hqAt]; cases hq : cs.state with | mk _ _ _ nd0 _ =>
        cases nd0; have hm := inv.q_missed_false; simp only [hq] at hm; subst hm; rfl
    | Withdraw addr =>
      right
      refine ⟨by
          simp [readAddressRequest, _root_.Link.Nd.Host.AddressRequestAllowed,
            _root_.Link.Nd.Host.without, inv.nd_empty.q_own_nil]
          exact Or.inl ⟨ip6Of addr, LinkLayerState.ip6Of_toList addr⟩,
        trivial, none, (fun _ h => by cases h), (fun _ => rfl), ?_⟩
      rw [hqAt]
      cases hq : cs.state with | mk _ _ dups nd0 _ =>
        cases nd0
        have hm := inv.q_missed_false
        have hd := inv.nd_empty.q_dups_nil
        have hna := inv.nd_empty.q_owedNa_nil
        have hown := inv.nd_empty.q_own_nil
        simp only [hq, readAddressRequest] at hm hd hna hown ⊢
        subst hm hd hna hown
        simp [_root_.Link.Calls.filterAssignedNa]
  have hstep' : LinkConfigStep c₀ cs (.directRequest6 s.now.val (readAddressRequest rq) [] []) cs :=
    ⟨hst_req, rfl, rfl⟩
  exact ⟨hnoop, cs,
    { runs := .snoc body.runs hstep'
      kept := disabledV6EthConfigKept_append_silent body.runs body.kept hstep' rfl rfl rfl rfl
      inv := inv }⟩

/-- **Unguarded** `LinkRoutesStep applyLinkRoutesCall (DisabledV6EthConfigRel c₀)`:
every direct Link configuration command (`address4`, `setIpv4Broadcasts`, and
`request6 reqNow rq` at any `reqNow : U64`) preserves `DisabledV6EthConfigRel c₀`
with zero clock-alignment guard and leaves Link-to-IP history `h₁` unchanged. -/
theorem disabledV6EthConfig_linkRoutesStep (c₀ : _root_.Link.Calls.Config) :
    LinkRoutesStep applyLinkRoutesCall (DisabledV6EthConfigRel c₀) := by
  intro link g₁ h₁ lc hrel
  cases lc with
  | address4 rq =>
    obtain ⟨link', hrun, hrel'⟩ := DisabledV6EthConfigRel.address4_step hrel rq
    exact ⟨link', [.directAddress4 (readAddress4Request rq)], hrun, hrel'⟩
  | setIpv4Broadcasts bs =>
    obtain ⟨link', hrun, hrel'⟩ := DisabledV6EthConfigRel.set_ipv4_broadcasts_step hrel bs
    exact ⟨link',
      [.directSetIpv4Broadcasts ((bs.val.take (min link.broadcasts_capacity.val 4)).map bytes4)],
      hrun, hrel'⟩
  | request6 reqNow rq =>
    obtain ⟨hrun, hrel'⟩ := DisabledV6EthConfigRel.request6_step hrel reqNow rq
    exact ⟨link, [.directRequest6 link.now.val (readAddressRequest rq) [] []], hrun, hrel'⟩

#print axioms DisabledV6EthConfigRel.of_disabledV6EthRel
#print axioms DisabledV6EthConfigRelBody.extend_normal
#print axioms disabledV6EthConfigRel_readback
#print axioms disabledV6EthConfigRel_linkCoherent
#print axioms disabledV6EthConfigRel_disjoint_linkConfigRel
#print axioms disabledV6EthRel_excludes_direct_address4
#print axioms disabledV6EthInv_excludes_broadcast_change
#print axioms set_ipv4_broadcasts_withMtu
#print axioms DisabledV6EthConfigRel.address4_step
#print axioms DisabledV6EthConfigRel.set_ipv4_broadcasts_step
#print axioms disabledV6EthInv_request6_noop
#print axioms DisabledV6EthConfigRel.request6_step
#print axioms disabledV6EthConfig_linkRoutesStep

end StackGlue.Poll
