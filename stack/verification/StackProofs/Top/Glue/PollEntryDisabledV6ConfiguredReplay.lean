import StackProofs.Top.Glue.PollEntryDisabledV6ConfiguredSpec
import StackProofs.Lemmas.TcpHandOff
import StackProofs.Lemmas.HeadlineResolution

/-! # Unconditional 5-stage `Stack.configure` replay, recoverability, handoff, and resolution for IPv6-disabled Ethernet

Builds on `PollEntryDisabledV6ConfiguredSpec` to prove:
1. Unconditional replay of all 5 Link stages of native `Stack.configure`
   (`configure_loop0`, `configure_loop1`, `set_ipv4_broadcasts`,
   `configure_loop2`, `configure_loop3`) into `DisabledV6EthConfigRel c₀` with
   zero clock-alignment premise, plus nested four-layer `ChainInv` hooks.
2. Clock alignment (`disabledV6EthConfig_clock_eq_max`), unconditional
   recoverability (`disabledV6EthConfig_recoverable_any`,
   `disabledV6EthConfig_onTime`), `MeetsRfc.unblocked`, and `MeetsRfc.wake`.
3. IPv6-free handoff (`disabledV6EthConfigRel_hands_v6_ok` for
   `ParametricJoinedBundle.hand₁`) and Link-IP `JoinResolution`
   (`disabledV6EthConfigRel_resolving_v6`, `disabledV6EthConfig_ip_resolution`
   for `ParametricJoinedBundle.resi`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerDisabledV6Eth LinkDriven LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: Unconditional 5-stage `Stack.configure` replay and 4-layer hooks -/

theorem configure_loop0_preserves_disabledV6EthConfigRel {c₀ : _root_.Link.Calls.Config}
    {link : StackDriven.LinkState} {t : _} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop0 link = ok t)
    (hrel : DisabledV6EthConfigRel c₀ link g₁ h₁) :
    ∃ es₁, DisabledV6EthConfigRel c₀ (unpackLoop0 t) (g₁ ++ es₁) h₁ ∧
      (unpackLoop0 t).now = link.now := by
  have hMain : ∀ link t, Stack.configure_loop0 link = ok t →
      ∀ g₁, DisabledV6EthConfigRel c₀ link g₁ h₁ →
        ∃ es₁, DisabledV6EthConfigRel c₀ (unpackLoop0 t) (g₁ ++ es₁) h₁ ∧ (unpackLoop0 t).now = link.now := by
    refine Stack.configure_loop0.fixpoint_induct
      (motive := fun f => ∀ link t, f link = ok t →
        ∀ g₁, DisabledV6EthConfigRel c₀ link g₁ h₁ →
          ∃ es₁, DisabledV6EthConfigRel c₀ (unpackLoop0 t) (g₁ ++ es₁) h₁ ∧ (unpackLoop0 t).now = link.now)
      (Loop.answers_admissible1 fun link t =>
        ∀ g₁, DisabledV6EthConfigRel c₀ link g₁ h₁ →
          ∃ es₁, DisabledV6EthConfigRel c₀ (unpackLoop0 t) (g₁ ++ es₁) h₁ ∧ (unpackLoop0 t).now = link.now)
      ?_
    intro rec ih link t h g₁ hrel
    dsimp only at h
    by_cases hpos : link.addresses_len > 0#usize
    · simp only [hpos, ↓reduceIte] at h
      obtain ⟨held, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨link1, ha4, h⟩ := Library.bind_ok_inv h
      obtain ⟨link1', hrun1, hrel1⟩ := DisabledV6EthConfigRel.address4_step hrel (.Withdraw held)
      cases Library.ok_inj (ha4.symm.trans hrun1)
      have hnow1 : link1.now = link.now := (link_address4_native_frame ha4).2.1
      obtain ⟨es2, hrel2, hnow2⟩ := ih link1 t h _ hrel1
      refine ⟨[.directAddress4 (readAddress4Request (.Withdraw held))] ++ es2, ?_, hnow2.trans hnow1⟩
      simpa [List.append_assoc] using hrel2
    · simp only [hpos, ↓reduceIte, ok.injEq] at h
      subst h
      have hEq : unpackLoop0 (link.medium, link.receive_limit, link.device_mtu, link.address,
          link.addresses, link.addresses_len, link.ipv4_broadcasts, link.broadcasts_capacity,
          link.broadcasts_len, link.neighbours, link.neighbours_used, link.neighbour_hint,
          link.keep_ms, link.unreachable_ms, link.resolution_serial, link.nd, link.owed,
          link.owed_start, link.owed_len, link.owed_up, link.owed_up_start, link.owed_up_len,
          link.upward_notices, link.now, link.due, link.arp_due, link.deferred,
          link.last_deferral, link.prior_deferral) = link := by cases link; rfl
      exact ⟨[], by rw [hEq]; simpa using hrel, by rw [hEq]⟩
  exact hMain link t run g₁ hrel

theorem configure_loop1_preserves_disabledV6EthConfigRel {R MB : Usize} {c₀ : _root_.Link.Calls.Config}
    {addrs4 : Array Cidr4 8#usize} {len4 : Usize}
    {host host' : StackHost R MB} {link link' : StackDriven.LinkState}
    {bcasts bcasts' : Array U32 4#usize} {cnt cnt' i : Usize}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop1 addrs4 len4 host link bcasts cnt i =
      ok (host', link', bcasts', cnt'))
    (hrel : DisabledV6EthConfigRel c₀ link g₁ h₁) :
    ∃ es₁, DisabledV6EthConfigRel c₀ link' (g₁ ++ es₁) h₁ ∧ link'.now = link.now := by
  have hMain : ∀ (host : StackHost R MB) (link : StackDriven.LinkState) bcasts cnt i
      (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize),
      Stack.configure_loop1 addrs4 len4 host link bcasts cnt i = ok r →
      ∀ g₁, DisabledV6EthConfigRel c₀ link g₁ h₁ →
        ∃ es₁, DisabledV6EthConfigRel c₀ r.2.1 (g₁ ++ es₁) h₁ ∧ r.2.1.now = link.now := by
    refine Stack.configure_loop1.fixpoint_induct addrs4 len4
      (motive := fun f => ∀ (host : StackHost R MB) (link : StackDriven.LinkState) bcasts cnt i
        (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize),
        f host link bcasts cnt i = ok r →
        ∀ g₁, DisabledV6EthConfigRel c₀ link g₁ h₁ →
          ∃ es₁, DisabledV6EthConfigRel c₀ r.2.1 (g₁ ++ es₁) h₁ ∧ r.2.1.now = link.now)
      (Loop.answers_admissible5 fun (_ : StackHost R MB) (link : StackDriven.LinkState) _ _ _
        (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize) =>
        ∀ g₁, DisabledV6EthConfigRel c₀ link g₁ h₁ →
          ∃ es₁, DisabledV6EthConfigRel c₀ r.2.1 (g₁ ++ es₁) h₁ ∧ r.2.1.now = link.now)
      ?_
    intro rec ih host link bcasts cnt i r h g₁ hrel
    dsimp only at h
    by_cases hlt : i < len4
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨cidr, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨added, host1⟩, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨host2, bcasts1, cnt1, cidr1⟩, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨link1, ha4, h⟩ := Library.bind_ok_inv h
      obtain ⟨i1, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨link1', hrun1, hrel1⟩ := DisabledV6EthConfigRel.address4_step hrel (.Install cidr1.address)
      cases Library.ok_inj (ha4.symm.trans hrun1)
      have hnow1 : link1.now = link.now := (link_address4_native_frame ha4).2.1
      obtain ⟨es2, hrel2, hnow2⟩ := ih host2 link1 bcasts1 cnt1 i1 r h _ hrel1
      refine ⟨[.directAddress4 (readAddress4Request (.Install cidr1.address))] ++ es2, ?_, hnow2.trans hnow1⟩
      simpa [List.append_assoc] using hrel2
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h
      exact ⟨[], by simpa using hrel, rfl⟩
  exact hMain host link bcasts cnt i (host', link', bcasts', cnt') run g₁ hrel

/-- Unconditional replay of `Stack.configure_loop2` into `DisabledV6EthConfigRel c₀`
with zero clock premise (every IPv6 install is a no-op on disabled-IPv6 Ethernet). -/
theorem configure_loop2_preserves_disabledV6EthConfigRel {c₀ : _root_.Link.Calls.Config}
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize}
    {link link' : StackDriven.LinkState} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop2 addrs6 now len6 link j = ok link')
    (hrel : DisabledV6EthConfigRel c₀ link g₁ h₁) :
    ∃ es₁, DisabledV6EthConfigRel c₀ link' (g₁ ++ es₁) h₁ ∧ link' = link := by
  have hMain : ∀ (link : StackDriven.LinkState) (j : Usize) (link' : StackDriven.LinkState),
      Stack.configure_loop2 addrs6 now len6 link j = ok link' →
      ∀ g₁, DisabledV6EthConfigRel c₀ link g₁ h₁ →
        ∃ es₁, DisabledV6EthConfigRel c₀ link' (g₁ ++ es₁) h₁ ∧ link' = link := by
    refine Stack.configure_loop2.fixpoint_induct addrs6 now len6
      (motive := fun f => ∀ (link : StackDriven.LinkState) (j : Usize) (link' : StackDriven.LinkState),
        f link j = ok link' →
        ∀ g₁, DisabledV6EthConfigRel c₀ link g₁ h₁ →
          ∃ es₁, DisabledV6EthConfigRel c₀ link' (g₁ ++ es₁) h₁ ∧ link' = link)
      (Loop.answers_admissible2 fun (link : StackDriven.LinkState) (_ : Usize) (link' : StackDriven.LinkState) =>
        ∀ g₁, DisabledV6EthConfigRel c₀ link g₁ h₁ →
          ∃ es₁, DisabledV6EthConfigRel c₀ link' (g₁ ++ es₁) h₁ ∧ link' = link)
      ?_
    intro rec ih link j link' h g₁ hrel
    dsimp only at h
    by_cases hlt : j < len6
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨cidr, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨link1, hreq, h⟩ := Library.bind_ok_inv h
      obtain ⟨j1, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨hrun1, hrel1⟩ :=
        DisabledV6EthConfigRel.request6_step hrel now (.Install cidr.address false none none)
      cases Library.ok_inj (hreq.symm.trans hrun1)
      obtain ⟨es2, hrel2, hEq2⟩ := ih link j1 link' h _ hrel1
      refine ⟨[.directRequest6 link.now.val (readAddressRequest (.Install cidr.address false none none))
          [] []] ++ es2, ?_, hEq2⟩
      simpa [List.append_assoc] using hrel2
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h
      exact ⟨[], by simpa using hrel, rfl⟩
  exact hMain link j link' run g₁ hrel

/-- Unconditional replay of `Stack.configure_loop3` into `DisabledV6EthConfigRel c₀`
(`own_len = 0` terminates immediately on the first check). -/
theorem configure_loop3_preserves_disabledV6EthConfigRel {c₀ : _root_.Link.Calls.Config}
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize}
    {link : StackDriven.LinkState} {t : _} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop3 addrs6 now len6 link j = ok t)
    (hrel : DisabledV6EthConfigRel c₀ link g₁ h₁) :
    unpackLoop3 t = link ∧ DisabledV6EthConfigRel c₀ (unpackLoop3 t) g₁ h₁ := by
  obtain ⟨_, body⟩ := hrel
  have hown0 : link.nd.own_len = 0#usize := body.inv.nd_empty.own_len_zero
  have hnotlt : ¬ (j < link.nd.own_len) := by
    rw [hown0]; intro hlt; have : j.val < 0 := hlt; omega
  rw [Stack.configure_loop3.eq_1] at run
  simp only [hnotlt, ↓reduceIte, ok.injEq] at run
  subst run
  have hEq : unpackLoop3 (link.medium, link.receive_limit, link.device_mtu, link.address,
      link.addresses, link.addresses_len, link.ipv4_broadcasts, link.broadcasts_capacity,
      link.broadcasts_len, link.neighbours, link.neighbours_used, link.neighbour_hint,
      link.keep_ms, link.unreachable_ms, link.resolution_serial, link.nd.own, link.nd.own_len,
      link.nd.cache, link.nd.routers, link.nd.base_reachable_ms, link.nd.reachable_ms,
      link.nd.retrans_ms, link.nd.cur_hop_limit, link.nd.link_mtu, link.nd.dad_transmits,
      link.nd.solicitations, link.nd.solicit_at, link.nd.random, link.nd.nonces,
      link.nd.generation, link.nd.router_told, link.nd.router_next, link.nd.dests,
      link.nd.enabled, link.nd.enabled_at, link.nd.rs_delay, link.nd.last_rs,
      link.nd.ns_unheld, link.nd.dest_next, link.owed, link.owed_start, link.owed_len,
      link.owed_up, link.owed_up_start, link.owed_up_len, link.upward_notices, link.now,
      link.due, link.arp_due, link.deferred, link.last_deferral, link.prior_deferral) = link := by
    cases link with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd _ _ _ _ _ _ _ _ _ _ _ _ _ => cases nd; rfl
  exact ⟨hEq, by rw [hEq]; exact ⟨_, body⟩⟩

/-- **Unconditional** 5-stage Link replay of native `Stack.configure` into
`DisabledV6EthConfigRel c₀`: requires zero clock-alignment premise, preserves
Link-to-IP history `h₁`, `link.now`, Ethernet medium, and `device_mtu < 1280`. -/
theorem stack_configure_link_preserves_disabledV6EthConfigRel {R MB : Usize}
    {c₀ : _root_.Link.Calls.Config}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : Routing}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (hcfg : Stack.configure self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (hrel : DisabledV6EthConfigRel c₀ self.link g₁ h₁) :
    ∃ es₁, DisabledV6EthConfigRel c₀ out.link (g₁ ++ es₁) h₁ ∧
      out.link.now = self.link.now ∧ out.link.medium = .Ethernet ∧
      out.link.device_mtu = self.link.device_mtu ∧ out.link.device_mtu.val < 1280 := by
  obtain ⟨⟨steps⟩, -, -, -, -⟩ := stack_configure_factor hcfg
  rcases steps with ⟨_, _, _, _, link0, _, link1, _, _, bcastSlice, link2, link3, link4, _, _, _, _,
    _, _, _, _, _, hLoop0Step, hLoop1, _, hBcast, hLoop2, hLoop3Step, _, _, _, _, _, hLinkEq, _⟩
  rcases hLoop0Step with ⟨t0, hLoop0, hLink0Eq⟩
  rcases hLoop3Step with ⟨t3, hLoop3, hLink4Eq⟩
  obtain ⟨es0, hrel0, hnow0⟩ := configure_loop0_preserves_disabledV6EthConfigRel hLoop0 hrel
  rw [← hLink0Eq] at hrel0 hnow0
  obtain ⟨es1, hrel1, hnow1⟩ := configure_loop1_preserves_disabledV6EthConfigRel hLoop1 hrel0
  obtain ⟨link2', hBcast', hrel2⟩ := DisabledV6EthConfigRel.set_ipv4_broadcasts_step hrel1 bcastSlice
  cases Library.ok_inj (hBcast.symm.trans hBcast')
  have hnow2 : link2.now = link1.now := (link_set_ipv4_broadcasts_keeps_parts hBcast).2.1
  obtain ⟨es3, hrel3, hEq3⟩ := configure_loop2_preserves_disabledV6EthConfigRel hLoop2 hrel2
  obtain ⟨hEq4, hrel4⟩ := configure_loop3_preserves_disabledV6EthConfigRel hLoop3 hrel3
  rw [← hLink4Eq] at hEq4 hrel4
  have hOutRel : DisabledV6EthConfigRel c₀ out.link
      (g₁ ++ (es0 ++ es1 ++
        [.directSetIpv4Broadcasts ((bcastSlice.val.take (min link1.broadcasts_capacity.val 4)).map bytes4)] ++
        es3)) h₁ := by
    rw [hLinkEq]; simpa [List.append_assoc] using hrel4
  have hrb0 := disabledV6EthConfigRel_readback hrel
  have hrb := disabledV6EthConfigRel_readback hOutRel
  refine ⟨es0 ++ es1 ++
      [.directSetIpv4Broadcasts ((bcastSlice.val.take (min link1.broadcasts_capacity.val 4)).map bytes4)] ++
      es3, hOutRel, ?_, hrb.1,
      UScalar.eq_of_val_eq (by rw [← hrb.2.2.1, hrb0.2.2.1]), hrb.2.1⟩
  rw [hLinkEq, hEq4, hEq3, hnow2, hnow1, hnow0]

section ChainHooks

variable {L₂ U Ab' Ab'' Rq₂ Rq₃ Ur₂ Ur₃ Q₂ A₂ Q₃ A₃ KL₂ KNet KU : Type}
  {up : layer.Takes L₂ (fictionet_interface_packets.ToIp (Slice U8)) Ab'
    fictionet_interface_packets.Taken Ur₂ Rq₂ (fictionet_interface_packets.Frame U32)
    fictionet_interface_datagrams.SendRefusal KL₂}
  {netTakes : layer.Takes
    (layer.Chain StackDriven.LinkState L₂ Rq₂ (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal)
    (fictionet_interface_frames.Wire (Slice U8)) Ab' fictionet_interface_frames.Device
    Ur₂ Rq₂ fictionet_interface_frames.Device fictionet_interface_datagrams.SendRefusal KNet}
  {transTakes : layer.Takes U Ab' Ab'' Ur₂ Ur₃ Rq₃ Rq₂
    fictionet_interface_datagrams.SendRefusal KU}
  {I₂ : L₂ → List (Ev (fictionet_interface_packets.ToIp (Slice U8)) Ab' Rq₂ Ur₂
    (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken Q₂ A₂
    fictionet_interface_datagrams.SendRefusal) → Prop}
  {upperInv : U → List (Ev Ab' Ab'' Rq₃ Ur₃ Rq₂ Ur₂ Q₃ A₃
    fictionet_interface_datagrams.SendRefusal) → Prop}
  {ci : Q₂ → Bool} {ai : A₂ → Bool}

/-- Lift any unguarded `LinkRoutesCall` across the full nested four-layer `ChainInv`
under `DisabledV6EthConfigRel c₀`, leaving `H_outer` unchanged. -/
theorem chain_outer_disabledV6_linkRoutes_step {c₀ : _root_.Link.Calls.Config}
    {state : layer.Chain
      (layer.Chain StackDriven.LinkState L₂ Rq₂ (fictionet_interface_packets.Frame U32)
        fictionet_interface_datagrams.SendRefusal)
      U Rq₃ Rq₂ fictionet_interface_datagrams.SendRefusal}
    {link' : StackDriven.LinkState} {lc : LinkRoutesCall}
    {H_outer : List (Ev (fictionet_interface_frames.Wire (Slice U8)) Ab'' Rq₃ Ur₃
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q₃ A₃
      fictionet_interface_datagrams.SendRefusal)}
    (inv : ChainInv netTakes transTakes
      (Unlessoned ci ai (ChainInv StackDriven.Prepare.linkTakes up
        (fun s h => ∃ g, DisabledV6EthConfigRel c₀ s g h) I₂))
      upperInv state H_outer)
    (hrun : applyLinkRoutesCall state.lower.lower lc = ok link') :
    ChainInv netTakes transTakes
      (Unlessoned ci ai (ChainInv StackDriven.Prepare.linkTakes up
        (fun s h => ∃ g, DisabledV6EthConfigRel c₀ s g h) I₂))
      upperInv { state with lower := { state.lower with lower := link' } } H_outer := by
  refine chain_outer_link_routes_step inv ?_
  rintro h₁ ⟨g₁, hrel⟩
  obtain ⟨link'', es₁, hrun', hrel'⟩ :=
    disabledV6EthConfig_linkRoutesStep c₀ state.lower.lower g₁ h₁ lc hrel
  cases Library.ok_inj (hrun.symm.trans hrun')
  exact ⟨g₁ ++ es₁, hrel'⟩

/-- Lift the full 5-stage Link half of native `Stack.configure` across the nested
four-layer `ChainInv` under `DisabledV6EthConfigRel c₀` (zero clock premise). -/
theorem chain_outer_stack_configure_disabledV6_link_step {R MB : Usize} {c₀ : _root_.Link.Calls.Config}
    {state : layer.Chain
      (layer.Chain StackDriven.LinkState L₂ Rq₂ (fictionet_interface_packets.Frame U32)
        fictionet_interface_datagrams.SendRefusal)
      U Rq₃ Rq₂ fictionet_interface_datagrams.SendRefusal}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : Routing}
    {H_outer : List (Ev (fictionet_interface_frames.Wire (Slice U8)) Ab'' Rq₃ Ur₃
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q₃ A₃
      fictionet_interface_datagrams.SendRefusal)}
    (hLinkEq : state.lower.lower = self.link)
    (inv : ChainInv netTakes transTakes
      (Unlessoned ci ai (ChainInv StackDriven.Prepare.linkTakes up
        (fun s h => ∃ g, DisabledV6EthConfigRel c₀ s g h) I₂))
      upperInv state H_outer)
    (hcfg : Stack.configure self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out)) :
    ChainInv netTakes transTakes
      (Unlessoned ci ai (ChainInv StackDriven.Prepare.linkTakes up
        (fun s h => ∃ g, DisabledV6EthConfigRel c₀ s g h) I₂))
      upperInv { state with lower := { state.lower with lower := out.link } } H_outer := by
  refine chain_outer_link_routes_step inv ?_
  rintro h₁ ⟨g₁, hrel⟩
  rw [hLinkEq] at hrel
  obtain ⟨es₁, hrel', -, -, -, -⟩ := stack_configure_link_preserves_disabledV6EthConfigRel hcfg hrel
  exact ⟨g₁ ++ es₁, hrel'⟩

end ChainHooks

/-! ## Section 2: Recoverability, `unblocked`, `wake`, IPv6-free handoff, and `JoinResolution` -/

theorem disabledV6EthConfig_clock_eq_max {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {cs : LinkConfigState}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (inv : DisabledV6EthInv (effectiveConfig c₀ cs) s cs.state) (now : U64) :
    (linkConfigRfc c₀).clock l now = max s.now.val (min now.val (U64.max - 1)) := by
  have hclk : cs.state.arp.clock = s.now.val := inv.shadow.clock_eq
  simp only [Machines.Rfc.clock, Machines.callTime, ← linkConfigRuns_clock_eq_latest hrun, hclk]
  omega

private theorem drain_owedUp_steps_cfg {c : _root_.Link.Calls.Config} :
    ∀ (us : List _root_.Link.Calls.Up) (q : _root_.Link.Calls.State),
      q.nd.owedUp = us → (∀ a, q.nd.routers a = none) → q.nd.routerTold = none →
      ∃ q', Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) (us.map (fun u => .up u none)) q' ∧
        q' = { q with nd := { q.nd with owedUp := [] } } := by
  intro us
  induction us with
  | nil =>
    intro q hq _ _
    exact ⟨q, .nil rfl, by cases q with | mk _ _ _ nd0 _ => cases nd0; simp only at hq; subst hq; rfl⟩
  | cons u rest ih =>
    intro q hq empty told
    let q1 : _root_.Link.Calls.State := { q with nd := { q.nd with owedUp := rest } }
    have hst : _root_.Link.Calls.Step c q (.up u none) q1 := disabled_up_step empty told hq
    obtain ⟨q', hr', hq'⟩ := ih q1 rfl empty told
    refine ⟨q', ?_, by rw [hq']⟩
    simpa [List.singleton_append] using runs_append (runs_single hst) hr'

/-- Every state under `DisabledV6EthConfigRelBody` is `Recoverable` at any time `t`:
draining ARP replies and upward reports uses only untimed own events and reaches `Done`. -/
theorem disabledV6EthConfig_recoverable_any {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {cs : LinkConfigState}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (inv : DisabledV6EthInv (effectiveConfig c₀ cs) s cs.state) (t : Nat) :
    (linkConfigRfc c₀).Recoverable l t := by
  have henc := LinkLayerProgress.arp_owed_encodable_of_stateInv inv.shadow
  obtain ⟨ext1, hown1, htime1, hrun1⟩ :=
    LinkLayerProgress.drain_arp_owed (c := effectiveConfig c₀ cs)
      inv.shadow.bareIp_false cs.state.arp.owed.length cs.state rfl henc
  let q1 : _root_.Link.Calls.State := { cs.state with arp := { cs.state.arp with owed := [] } }
  obtain ⟨q2, hrun2, hq2⟩ := drain_owedUp_steps_cfg (c := effectiveConfig c₀ cs)
    q1.nd.owedUp q1 rfl inv.nd_empty.q_routers_none inv.router_told_none
  let ext : List _root_.Link.Calls.Ev := ext1 ++ q1.nd.owedUp.map (fun u => .up u none)
  refine ⟨ext.map LinkConfigEv.normal, ?_, ?_, ⟨cs.broadcasts, q2⟩,
    linkConfigRuns_append_normal hrun (runs_append hrun1 hrun2), ?_⟩
  · intro e he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    rcases List.mem_append.mp he0 with h1 | h2
    · exact hown1 e0 h1
    · obtain ⟨u, -, rfl⟩ := List.mem_map.mp h2; exact ⟨rfl, rfl⟩
  · intro e he t' ht'
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    rcases List.mem_append.mp he0 with h1 | h2
    · have ht0 : (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e0 = some t' := ht'
      rw [htime1 e0 h1] at ht0; cases ht0
    · obtain ⟨u, -, rfl⟩ := List.mem_map.mp h2; cases ht'
  · subst hq2
    refine ⟨⟨rfl, ?_⟩, rfl, inv.q_missed_false, fun h => by rw [inv.q_ipv6_disabled] at h; cases h⟩
    intro ea hea
    exact inv.fresh ea hea

theorem disabledV6EthConfig_onTime {c₀ : _root_.Link.Calls.Config}
    {s' : StackDriven.LinkState} {l es : List LinkConfigEv} {cs' : LinkConfigState}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) (l ++ es) cs')
    (inv' : DisabledV6EthInv (effectiveConfig c₀ cs') s' cs'.state) (t t' : Nat) :
    Machines.Calls.OnTime (linkConfigRfc c₀) l es t t' :=
  fun _ => disabledV6EthConfig_recoverable_any hrun inv' t

/-- `MeetsRfc.unblocked` for `DisabledV6EthConfigRel c₀`. -/
theorem disabledV6EthConfigRel_unblocked_spec {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : DisabledV6EthConfigRel c₀ s l h) :
    ∃ s', linkLayer.unblocked s = ok s' ∧ DisabledV6EthConfigRel c₀ s' l h := by
  obtain ⟨cs, body⟩ := rel
  exact ⟨_, LinkEffect.unblocked_eq Mem s, cs,
    { runs := body.runs
      kept := body.kept
      inv := body.inv.mark .Never
        (body.inv.shadow.mark .Never (fun _ hn => nomatch hn) (fun _ hn => nomatch hn)) }⟩

/-- `MeetsRfc.wake` for `DisabledV6EthConfigRel c₀`. -/
theorem disabledV6EthConfigRel_wake_spec {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : DisabledV6EthConfigRel c₀ s l h) :
    ∃ w, linkLayer.wake s = ok w ∧
      ∀ (_ : w.val = U64.max) (t : Nat), ¬ (linkConfigRfc c₀).Recoverable l t → False := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨w, hw, -⟩ := LinkEffect.wake_effect Mem s
  exact ⟨w, hw, fun _ t hnot => absurd (disabledV6EthConfig_recoverable_any body.runs body.inv t) hnot⟩

private theorem linkConfigRuns_off {c₀ : _root_.Link.Calls.Config} (hc : c₀.deviceMtu < 1280)
    {l : List LinkConfigEv} {cs : LinkConfigState}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs) :
    LinkMtu.Off cs.state.nd := by
  induction hrun with
  | nil h0 => subst h0; exact LinkMtu.initial_off hc
  | @snoc _ _ _ ev _ hstep ih =>
    cases ev with
    | normal _ | directAddress4 _ | directRequest6 _ _ _ _ =>
      exact LinkMtu.step_off hstep.1 ih
    | directSetIpv4Broadcasts _ => rw [hstep]; exact ih

/-- `ParametricJoinedBundle.hand₁` for `DisabledV6EthConfigRel c₀`: an IPv6-disabled
Ethernet link never hands an IPv6 packet up to IP (`LinkMtu.no_ipv6_up`), so
`StackTcpHandOff.linkV6Ok deviceMtu` holds unconditionally for any `deviceMtu`. -/
theorem disabledV6EthConfigRel_hands_v6_ok {c₀ : _root_.Link.Calls.Config}
    (deviceMtu : U32) :
    HandsOff (fun s h => ∃ l, DisabledV6EthConfigRel c₀ s l h)
      (StackTcpHandOff.linkV6Ok deviceMtu) := by
  rintro s h x ⟨l, cs, body⟩ mem b m rfl
  have hc : c₀.deviceMtu < 1280 := by
    change (effectiveConfig c₀ cs).deviceMtu < 1280
    rw [body.inv.device_mtu_eq]; exact body.inv.device_mtu_lt
  have hx : Told.record (fictionet_interface_packets.ToIp.Packet
      (fictionet_interface_packets.IpInput.Ipv6 b m)) ∈ ups h :=
    List.mem_filterMap.mpr ⟨_, mem, rfl⟩
  obtain ⟨u, hu, hr⟩ := LinkMtu.forall₂_mem_left body.kept.up hx
  change u = _ at hr
  subst hr
  obtain ⟨ev, hev, hue⟩ := List.mem_flatMap.mp hu
  obtain ⟨l₁, cs₁, cs₂, hrun₁, hst⟩ := LinkMtu.runs_mem body.runs hev
  cases ev with
  | normal e =>
    exact False.elim (LinkMtu.no_ipv6_up hst.1 (linkConfigRuns_off hc hrun₁) hue)
  | directAddress4 _ | directSetIpv4Broadcasts _ | directRequest6 _ _ _ _ =>
    simp [linkConfigRfc, Machines.Rfc.ofSteps] at hue

/-- `Link.resolving_v6` preserves `DisabledV6EthConfigRel c₀` and appends the
optional resolution token. -/
theorem disabledV6EthConfigRel_resolving_v6 {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : DisabledV6EthConfigRel c₀ s l h)
    (request : fictionet_interface_packets.Frame U32) :
    ∃ token,
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 Mem s request =
        ok (token, s) ∧
      DisabledV6EthConfigRel c₀ s l (h ++ token.toList.map fun t => Ev.resolving t.val) := by
  obtain ⟨token, run, _⟩ := LinkEffect.resolving_v6_read s request
  refine ⟨token, run, ?_⟩
  cases token with
  | none => simpa using rel
  | some t =>
    obtain ⟨cs, body⟩ := rel
    have prior := body.kept
    refine ⟨cs, { body with kept := ⟨prior.allowed, ?_, ?_, ?_, ?_⟩ }⟩
    · simpa [tookBelow_append, tookBelow] using prior.below
    · simpa [tookAbove_append, tookAbove] using prior.above
    · simpa using prior.up
    · simpa using prior.down

/-- Link-IP `JoinResolution` (`ParametricJoinedBundle.resi`) for
`DisabledV6EthConfigRel c₀`. -/
theorem disabledV6EthConfig_ip_resolution
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c₀ : _root_.Link.Calls.Config)
    (hosts : FictionetSpec.Ip.Host.Whole.Hosts)
    (ipConfig : fictionet_layer_ip.Config) (addresses4 : List fictionet_layer_ip.Cidr4)
    (groups4 : List U32) (groups6 : List U128) (initial : FictionetSpec.Ip.Host.Whole.State → Prop)
    (okTime : U64 → Prop) :
    JoinResolution
      (fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple
        LinkLayerState.Mem)
      (fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
        mem)
      (fun s h => ∃ l, DisabledV6EthConfigRel c₀ s l h)
      (fun s h => ∃ l, IpLayerTop.IpRelHosts mem hosts ipConfig addresses4 groups4 groups6 initial s l h)
      okTime where
  takeFailed := by
    rintro s h related
    exact ⟨none, s, rfl, by simpa using related⟩
  failed := by
    rintro _ _ _ s h _ token _ _ _ ⟨l, related⟩
    exact ⟨s, rfl, l, related.record_failed token.val⟩
  resolving := by
    rintro s h request ⟨l, related⟩
    obtain ⟨token, read, after⟩ := disabledV6EthConfigRel_resolving_v6 related request
    exact ⟨token, s, read, l, after⟩
  waiting := by
    intro _ _ _ s next _ _ _ _ _ token _ _ deferred kept _ _ _
    obtain ⟨log, related⟩ := kept
    exact ⟨s, next, rfl, deferred, log, related.record_waiting token.val⟩

#print axioms configure_loop0_preserves_disabledV6EthConfigRel
#print axioms configure_loop1_preserves_disabledV6EthConfigRel
#print axioms configure_loop2_preserves_disabledV6EthConfigRel
#print axioms configure_loop3_preserves_disabledV6EthConfigRel
#print axioms stack_configure_link_preserves_disabledV6EthConfigRel
#print axioms chain_outer_disabledV6_linkRoutes_step
#print axioms chain_outer_stack_configure_disabledV6_link_step
#print axioms disabledV6EthConfig_clock_eq_max
#print axioms disabledV6EthConfig_recoverable_any
#print axioms disabledV6EthConfig_onTime
#print axioms disabledV6EthConfigRel_unblocked_spec
#print axioms disabledV6EthConfigRel_wake_spec
#print axioms disabledV6EthConfigRel_hands_v6_ok
#print axioms disabledV6EthConfigRel_resolving_v6
#print axioms disabledV6EthConfig_ip_resolution

end StackGlue.Poll
