import StackProofs.Top.Glue.PollEntryBareIpConfigMeets
import StackProofs.Top.Glue.PollEntryRoutesReplay
import StackProofs.Top.Glue.PollLayerLiveHistoryParametric
import LinkLayer.Top.Mtu.Ipv6Up
import LinkLayer.Effect.Discovery.Resolving

/-! # Bare-IP configured Link: `Stack.configure` replay, chain hooks, and `ParametricJoinedBundle`

Builds on `PollEntryBareIpConfigMeets` (transitively re-exporting
`PollEntryBareIpConfigRel` and `PollEntryBareIpConfigRequest`) to provide:
1. Full 5-stage native `Stack.configure` Link replay into `BareIpConfigRel c₀`
   with zero clock premise (`stack_configure_link_preserves_bareIpConfigRel`),
   exposing unchanged `now`, `medium = .Ip`, BOTH outgoing Link MTUs
   (`device_mtu` and `nd.link_mtu`), and `neighbours_used = 0#usize`.
2. Nested four-layer `ChainInv` hooks for direct `LinkRoutesCall` steps and
   `Stack.configure`'s Link half.
3. Bare-IP `ParametricJoinedBundle` components (`bareIpConfig_hands_v6_ok`,
   `BareIpConfigRel.resolving_v6`, `bareIpConfig_joinResolution_of_ip`,
   `bareIpConfig_link_ip_resolution`, `bareIpConfig_ip_fits_link`, and
   `bareIpConfig_parametricJoinedBundle`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerNdWire LinkLayerProgress LinkLayerBareIp LinkDriven LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: Native `Stack.configure` 5-stage Link replay (zero clock premise) -/

theorem configure_loop0_preserves_bareIpConfigRel {c₀ : _root_.Link.Calls.Config}
    {link : StackDriven.LinkState} {t : _} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop0 link = ok t)
    (hrel : BareIpConfigRel c₀ link g₁ h₁) :
    ∃ es₁, BareIpConfigRel c₀ (unpackLoop0 t) (g₁ ++ es₁) h₁ ∧
      (unpackLoop0 t).now = link.now := by
  have hMain : ∀ link t, Stack.configure_loop0 link = ok t →
      ∀ g₁, BareIpConfigRel c₀ link g₁ h₁ →
        ∃ es₁, BareIpConfigRel c₀ (unpackLoop0 t) (g₁ ++ es₁) h₁ ∧ (unpackLoop0 t).now = link.now := by
    refine Stack.configure_loop0.fixpoint_induct
      (motive := fun f => ∀ link t, f link = ok t →
        ∀ g₁, BareIpConfigRel c₀ link g₁ h₁ →
          ∃ es₁, BareIpConfigRel c₀ (unpackLoop0 t) (g₁ ++ es₁) h₁ ∧ (unpackLoop0 t).now = link.now)
      (Loop.answers_admissible1 fun link t =>
        ∀ g₁, BareIpConfigRel c₀ link g₁ h₁ →
          ∃ es₁, BareIpConfigRel c₀ (unpackLoop0 t) (g₁ ++ es₁) h₁ ∧ (unpackLoop0 t).now = link.now)
      ?_
    intro rec ih link t h g₁ hrel
    dsimp only at h
    by_cases hpos : link.addresses_len > 0#usize
    · simp only [hpos, ↓reduceIte] at h
      obtain ⟨held, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨link1, ha4, h⟩ := Library.bind_ok_inv h
      obtain ⟨link1', hrun1, hrel1, hnow1⟩ := hrel.address4_step (.Withdraw held)
      cases Library.ok_inj (ha4.symm.trans hrun1)
      obtain ⟨es2, hrel2, hnow2⟩ := ih link1 t h _ hrel1
      exact ⟨[.directAddress4 (readAddress4Request (.Withdraw held))] ++ es2,
        by simpa [List.append_assoc] using hrel2, hnow2.trans hnow1⟩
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

theorem configure_loop1_preserves_bareIpConfigRel {R MB : Usize} {c₀ : _root_.Link.Calls.Config}
    {addrs4 : Array Cidr4 8#usize} {len4 : Usize}
    {host host' : StackHost R MB} {link link' : StackDriven.LinkState}
    {bcasts bcasts' : Array U32 4#usize} {cnt cnt' i : Usize}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop1 addrs4 len4 host link bcasts cnt i =
      ok (host', link', bcasts', cnt'))
    (hrel : BareIpConfigRel c₀ link g₁ h₁) :
    ∃ es₁, BareIpConfigRel c₀ link' (g₁ ++ es₁) h₁ ∧ link'.now = link.now := by
  have hMain : ∀ (host : StackHost R MB) (link : StackDriven.LinkState) bcasts cnt i
      (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize),
      Stack.configure_loop1 addrs4 len4 host link bcasts cnt i = ok r →
      ∀ g₁, BareIpConfigRel c₀ link g₁ h₁ →
        ∃ es₁, BareIpConfigRel c₀ r.2.1 (g₁ ++ es₁) h₁ ∧ r.2.1.now = link.now := by
    refine Stack.configure_loop1.fixpoint_induct addrs4 len4
      (motive := fun f => ∀ (host : StackHost R MB) (link : StackDriven.LinkState) bcasts cnt i
        (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize),
        f host link bcasts cnt i = ok r →
        ∀ g₁, BareIpConfigRel c₀ link g₁ h₁ →
          ∃ es₁, BareIpConfigRel c₀ r.2.1 (g₁ ++ es₁) h₁ ∧ r.2.1.now = link.now)
      (Loop.answers_admissible5 fun (_ : StackHost R MB) (link : StackDriven.LinkState) _ _ _
        (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize) =>
        ∀ g₁, BareIpConfigRel c₀ link g₁ h₁ →
          ∃ es₁, BareIpConfigRel c₀ r.2.1 (g₁ ++ es₁) h₁ ∧ r.2.1.now = link.now)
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
      obtain ⟨link1', hrun1, hrel1, hnow1⟩ := hrel.address4_step (.Install cidr1.address)
      cases Library.ok_inj (ha4.symm.trans hrun1)
      obtain ⟨es2, hrel2, hnow2⟩ := ih host2 link1 bcasts1 cnt1 i1 r h _ hrel1
      exact ⟨[.directAddress4 (readAddress4Request (.Install cidr1.address))] ++ es2,
        by simpa [List.append_assoc] using hrel2, hnow2.trans hnow1⟩
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h
      exact ⟨[], by simpa using hrel, rfl⟩
  exact hMain host link bcasts cnt i (host', link', bcasts', cnt') run g₁ hrel

/-- Replay `Stack.configure_loop2` into `BareIpConfigRel c₀` with **zero clock premise**. -/
theorem configure_loop2_preserves_bareIpConfigRel {c₀ : _root_.Link.Calls.Config}
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize}
    {link link' : StackDriven.LinkState} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop2 addrs6 now len6 link j = ok link')
    (hrel : BareIpConfigRel c₀ link g₁ h₁) :
    ∃ es₁, BareIpConfigRel c₀ link' (g₁ ++ es₁) h₁ ∧ link'.now = link.now := by
  have hMain : ∀ (link : StackDriven.LinkState) (j : Usize) (link' : StackDriven.LinkState),
      Stack.configure_loop2 addrs6 now len6 link j = ok link' →
      ∀ g₁, BareIpConfigRel c₀ link g₁ h₁ →
        ∃ es₁, BareIpConfigRel c₀ link' (g₁ ++ es₁) h₁ ∧ link'.now = link.now := by
    refine Stack.configure_loop2.fixpoint_induct addrs6 now len6
      (motive := fun f => ∀ (link : StackDriven.LinkState) (j : Usize) (link' : StackDriven.LinkState),
        f link j = ok link' →
        ∀ g₁, BareIpConfigRel c₀ link g₁ h₁ →
          ∃ es₁, BareIpConfigRel c₀ link' (g₁ ++ es₁) h₁ ∧ link'.now = link.now)
      (Loop.answers_admissible2 fun (link : StackDriven.LinkState) (_ : Usize) (link' : StackDriven.LinkState) =>
        ∀ g₁, BareIpConfigRel c₀ link g₁ h₁ →
          ∃ es₁, BareIpConfigRel c₀ link' (g₁ ++ es₁) h₁ ∧ link'.now = link.now)
      ?_
    intro rec ih link j link' h g₁ hrel
    dsimp only at h
    by_cases hlt : j < len6
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨cidr, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨link1, hreq, h⟩ := Library.bind_ok_inv h
      obtain ⟨j1, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨link1', own', reports, hrun1, hrel1, hnow1⟩ :=
        hrel.request6_step now (.Install cidr.address false none none)
      cases Library.ok_inj (hreq.symm.trans hrun1)
      obtain ⟨es2, hrel2, hnow2⟩ := ih link1 j1 link' h _ hrel1
      exact ⟨[.directRequest6 link.now.val (readAddressRequest (.Install cidr.address false none none))
          own' reports] ++ es2,
        by simpa [List.append_assoc] using hrel2, hnow2.trans hnow1⟩
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h
      exact ⟨[], by simpa using hrel, rfl⟩
  exact hMain link j link' run g₁ hrel

theorem configure_loop3_preserves_bareIpConfigRel {c₀ : _root_.Link.Calls.Config}
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize}
    {link : StackDriven.LinkState} {t : _} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop3 addrs6 now len6 link j = ok t)
    (hrel : BareIpConfigRel c₀ link g₁ h₁) :
    ∃ es₁, BareIpConfigRel c₀ (unpackLoop3 t) (g₁ ++ es₁) h₁ ∧
      (unpackLoop3 t).now = link.now := by
  have hMain : ∀ link j t, Stack.configure_loop3 addrs6 now len6 link j = ok t →
      ∀ g₁, BareIpConfigRel c₀ link g₁ h₁ →
        ∃ es₁, BareIpConfigRel c₀ (unpackLoop3 t) (g₁ ++ es₁) h₁ ∧ (unpackLoop3 t).now = link.now := by
    refine Stack.configure_loop3.fixpoint_induct addrs6 now len6
      (motive := fun f => ∀ link j t, f link j = ok t →
        ∀ g₁, BareIpConfigRel c₀ link g₁ h₁ →
          ∃ es₁, BareIpConfigRel c₀ (unpackLoop3 t) (g₁ ++ es₁) h₁ ∧ (unpackLoop3 t).now = link.now)
      (Loop.answers_admissible2 fun link _ t =>
        ∀ g₁, BareIpConfigRel c₀ link g₁ h₁ →
          ∃ es₁, BareIpConfigRel c₀ (unpackLoop3 t) (g₁ ++ es₁) h₁ ∧ (unpackLoop3 t).now = link.now)
      ?_
    intro rec ih link j t h g₁ hrel
    dsimp only at h
    by_cases hlt : j < link.nd.own_len
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨own, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨kept, _, h⟩ := Library.bind_ok_inv h
      cases kept with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨j1, _, h⟩ := Library.bind_ok_inv h
        exact ih link j1 t h g₁ hrel
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨link1, hreq, h⟩ := Library.bind_ok_inv h
        obtain ⟨link1', own', reports, hrun1, hrel1, hnow1⟩ :=
          hrel.request6_step now (.Withdraw own.address)
        cases Library.ok_inj (hreq.symm.trans hrun1)
        obtain ⟨es2, hrel2, hnow2⟩ := ih link1 j t h _ hrel1
        exact ⟨[.directRequest6 link.now.val (readAddressRequest (.Withdraw own.address))
            own' reports] ++ es2,
          by simpa [List.append_assoc] using hrel2, hnow2.trans hnow1⟩
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h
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
      exact ⟨[], by rw [hEq]; simpa using hrel, by rw [hEq]⟩
  exact hMain link j t run g₁ hrel

/-- Replay the full 5-stage Link half of native `Stack.configure` into
`BareIpConfigRel c₀` with **zero clock premise**, exposing unchanged `now`,
`medium = .Ip`, BOTH outgoing Link MTUs (`device_mtu`, `nd.link_mtu`), and
`neighbours_used = 0#usize`. -/
theorem stack_configure_link_preserves_bareIpConfigRel {R MB : Usize}
    {c₀ : _root_.Link.Calls.Config}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : Routing}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (hcfg : Stack.configure self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (hrel : BareIpConfigRel c₀ self.link g₁ h₁) :
    ∃ es₁, BareIpConfigRel c₀ out.link (g₁ ++ es₁) h₁ ∧
      out.link.now = self.link.now ∧
      out.link.medium = .Ip ∧
      out.link.device_mtu = self.link.device_mtu ∧
      out.link.nd.link_mtu = self.link.nd.link_mtu ∧
      out.link.neighbours_used = 0#usize := by
  obtain ⟨⟨steps⟩, -, -, -, -⟩ := stack_configure_factor hcfg
  rcases steps with ⟨_, len6, _, _, link0, _, link1, _, _, bcastSlice, link2, link3, link4, _, _, _, _,
    _, _, _, _, _, hLoop0Step, hLoop1, _, hBcast, hLoop2, hLoop3Step, _, _, _, _, _, hLinkEq, _⟩
  rcases hLoop0Step with ⟨t0, hLoop0, hLink0Eq⟩
  rcases hLoop3Step with ⟨t3, hLoop3, hLink4Eq⟩
  obtain ⟨es0, hrel0, hnow0⟩ := configure_loop0_preserves_bareIpConfigRel hLoop0 hrel
  rw [← hLink0Eq] at hrel0 hnow0
  obtain ⟨es1, hrel1, hnow1⟩ := configure_loop1_preserves_bareIpConfigRel hLoop1 hrel0
  obtain ⟨link2', hBcast', hrel2, hnow2⟩ := hrel1.set_ipv4_broadcasts_step bcastSlice
  cases Library.ok_inj (hBcast.symm.trans hBcast')
  obtain ⟨es3, hrel3, hnow3⟩ := configure_loop2_preserves_bareIpConfigRel hLoop2 hrel2
  obtain ⟨es4, hrel4, hnow4⟩ := configure_loop3_preserves_bareIpConfigRel hLoop3 hrel3
  rw [← hLink4Eq] at hrel4 hnow4
  have hrelOut : BareIpConfigRel c₀ out.link
      (g₁ ++ (es0 ++ es1 ++
        [.directSetIpv4Broadcasts ((bcastSlice.val.take (min link1.broadcasts_capacity.val 4)).map bytes4)] ++
        es3 ++ es4)) h₁ := by
    rw [hLinkEq]; simpa [List.append_assoc] using hrel4
  obtain ⟨_, hD0, _, hL0, _, _⟩ := hrel.outgoing_mtus
  obtain ⟨hMed, hD1, _, hL1, _, _⟩ := hrelOut.outgoing_mtus
  have hDmtu : out.link.device_mtu = self.link.device_mtu := UScalar.eq_of_val_eq (hD1.trans hD0.symm)
  refine ⟨_, hrelOut, ?_, hMed, hDmtu, by rw [hL1, hL0, hDmtu], hrelOut.neighbours_used_eq⟩
  rw [hLinkEq]; exact hnow4.trans (hnow3.trans (hnow2.trans (hnow1.trans hnow0)))

/-! ## Section 2: Nested four-layer chain hooks for bare-IP routes -/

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

theorem chain_inner_bareIpConfig_routes_step {c₀ : _root_.Link.Calls.Config}
    {net : layer.Chain StackDriven.LinkState L₂ Rq₂ (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal}
    {link' : StackDriven.LinkState} {lc : LinkRoutesCall}
    {H_inner : List (Ev (fictionet_interface_frames.Wire (Slice U8)) Ab' Rq₂ Ur₂
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q₂ A₂
      fictionet_interface_datagrams.SendRefusal)}
    (inv : ChainInv StackDriven.Prepare.linkTakes up (fun s h => ∃ g, BareIpConfigRel c₀ s g h) I₂
      net H_inner)
    (hrun : applyLinkRoutesCall net.lower lc = ok link') :
    ChainInv StackDriven.Prepare.linkTakes up (fun s h => ∃ g, BareIpConfigRel c₀ s g h) I₂
      { net with lower := link' } H_inner := by
  refine chain_inner_link_routes_step inv ?_
  rintro h₁ ⟨g₁, hrel⟩
  obtain ⟨link'', es₁, hrun', hrel'⟩ := bareIpConfig_linkRoutesStep c₀ net.lower g₁ h₁ lc hrel
  cases Library.ok_inj (hrun.symm.trans hrun')
  exact ⟨g₁ ++ es₁, hrel'⟩

theorem unlessoned_bareIpConfig_routes_step {c₀ : _root_.Link.Calls.Config}
    {net : layer.Chain StackDriven.LinkState L₂ Rq₂ (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal}
    {link' : StackDriven.LinkState} {lc : LinkRoutesCall}
    {H_u : List (Ev (fictionet_interface_frames.Wire (Slice U8)) Ab' Rq₂ Ur₂
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q₂ A₂
      fictionet_interface_datagrams.SendRefusal)}
    (inv : Unlessoned ci ai
      (ChainInv StackDriven.Prepare.linkTakes up (fun s h => ∃ g, BareIpConfigRel c₀ s g h) I₂)
      net H_u)
    (hrun : applyLinkRoutesCall net.lower lc = ok link') :
    Unlessoned ci ai
      (ChainInv StackDriven.Prepare.linkTakes up (fun s h => ∃ g, BareIpConfigRel c₀ s g h) I₂)
      { net with lower := link' } H_u := by
  refine unlessoned_link_routes_step inv ?_
  rintro h₁ ⟨g₁, hrel⟩
  obtain ⟨link'', es₁, hrun', hrel'⟩ := bareIpConfig_linkRoutesStep c₀ net.lower g₁ h₁ lc hrel
  cases Library.ok_inj (hrun.symm.trans hrun')
  exact ⟨g₁ ++ es₁, hrel'⟩

theorem chain_outer_bareIpConfig_routes_step {c₀ : _root_.Link.Calls.Config}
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
        (fun s h => ∃ g, BareIpConfigRel c₀ s g h) I₂))
      upperInv state H_outer)
    (hrun : applyLinkRoutesCall state.lower.lower lc = ok link') :
    ChainInv netTakes transTakes
      (Unlessoned ci ai (ChainInv StackDriven.Prepare.linkTakes up
        (fun s h => ∃ g, BareIpConfigRel c₀ s g h) I₂))
      upperInv { state with lower := { state.lower with lower := link' } } H_outer := by
  refine chain_outer_link_routes_step inv ?_
  rintro h₁ ⟨g₁, hrel⟩
  obtain ⟨link'', es₁, hrun', hrel'⟩ :=
    bareIpConfig_linkRoutesStep c₀ state.lower.lower g₁ h₁ lc hrel
  cases Library.ok_inj (hrun.symm.trans hrun')
  exact ⟨g₁ ++ es₁, hrel'⟩

theorem chain_outer_stack_configure_bareIp_link_step {R MB : Usize} {c₀ : _root_.Link.Calls.Config}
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
        (fun s h => ∃ g, BareIpConfigRel c₀ s g h) I₂))
      upperInv state H_outer)
    (hcfg : Stack.configure self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out)) :
    ChainInv netTakes transTakes
      (Unlessoned ci ai (ChainInv StackDriven.Prepare.linkTakes up
        (fun s h => ∃ g, BareIpConfigRel c₀ s g h) I₂))
      upperInv { state with lower := { state.lower with lower := out.link } } H_outer := by
  refine chain_outer_link_routes_step inv ?_
  rintro h₁ ⟨g₁, hrel⟩
  rw [hLinkEq] at hrel
  obtain ⟨es₁, hrel', _, _, _, _, _⟩ := stack_configure_link_preserves_bareIpConfigRel hcfg hrel
  exact ⟨g₁ ++ es₁, hrel'⟩

end ChainHooks

/-! ## Section 3: Bare-IP `ParametricJoinedBundle` feed (`hand₁`, `resi`, `ip_fits_link`) -/

private theorem linkConfigRuns_off {c₀ : _root_.Link.Calls.Config}
    (hc : c₀.deviceMtu < 1280) {l : List LinkConfigEv} {cs : LinkConfigState}
    (run : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs) :
    LinkMtu.Off cs.state.nd := by
  induction run with
  | nil h0 => subst h0; exact LinkMtu.initial_off hc
  | @snoc _ _ _ ev _ st ih =>
    cases ev with
    | normal _ | directAddress4 _ | directRequest6 _ _ _ _ => exact LinkMtu.step_off st.1 ih
    | directSetIpv4Broadcasts _ => rw [st]; exact ih

/-- IPv6 arrival-evidence handoff (`hand₁`) for `BareIpConfigRel c₀` over `linkConfigRfc c₀`. -/
theorem bareIpConfig_hands_v6_ok {c₀ : _root_.Link.Calls.Config} {deviceMtu : U32}
    (hMtu : c₀.deviceMtu = deviceMtu.val) :
    HandsOff (fun s h => ∃ l, BareIpConfigRel c₀ s l h) (StackTcpHandOff.linkV6Ok deviceMtu) := by
  intro s h x ⟨l, cs, body⟩ hx b m heq
  subst heq
  have hmem : Told.record (fictionet_interface_packets.ToIp.Packet (.Ipv6 b m)) ∈ Machines.Calls.ups h :=
    List.mem_filterMap.mpr ⟨.up (.record (.Packet (.Ipv6 b m))), hx, rfl⟩
  have hup := LinkMtu.forall₂_mem_left body.kept.up hmem
  obtain ⟨u, hu_mem, hread⟩ := hup
  have hu_eq : u = _root_.Link.Calls.Up.ip (.ipv6 (b.val.map _root_.Link.ofWire) m) := by
    cases u with
    | ip pkt =>
      cases pkt with
      | ipv4 _ _ | failure _ => cases hread
      | ipv6 _ _ => simp [_root_.Link.Calls.linkReading] at hread; obtain ⟨rfl, rfl⟩ := hread; rfl
    | report _ | parameters _ | unreachable _ | answerDone | answerReport _ | answerParameters _ | sendRefused _ =>
      cases hread
  subst hu_eq
  rw [← hMtu]
  refine Nat.le_of_not_lt fun hlt => ?_
  obtain ⟨ev, hev_mem, hev_up⟩ := List.mem_flatMap.mp hu_mem
  obtain ⟨l₁, cs₁, cs₂, run₁, st₁⟩ := LinkMtu.runs_mem body.runs hev_mem
  cases ev with
  | normal e => exact LinkMtu.no_ipv6_up st₁.1 (linkConfigRuns_off hlt run₁) hev_up
  | directAddress4 _ | directSetIpv4Broadcasts _ | directRequest6 _ _ _ _ =>
    simp [linkConfigRfc, Machines.Rfc.ofSteps] at hev_up

/-- Resolution-token read preserves `BareIpConfigRel c₀`. -/
theorem BareIpConfigRel.resolving_v6 {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpConfigRel c₀ s l h) (request : fictionet_interface_packets.Frame U32) :
    ∃ token,
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 Mem s request =
        ok (token, s) ∧
      BareIpConfigRel c₀ s l (h ++ token.toList.map fun t => Ev.resolving t.val) := by
  obtain ⟨token, run, _⟩ := LinkEffect.resolving_v6_read s request
  refine ⟨token, run, ?_⟩
  cases token with
  | none => simpa using rel
  | some t =>
    obtain ⟨cs, body⟩ := rel
    refine ⟨cs, { body with kept := ?_ }⟩
    have prior := body.kept
    refine ⟨prior.allowed, ?_, ?_, ?_, ?_⟩
    · simpa [tookBelow_append, tookBelow] using prior.below
    · simpa [tookAbove_append, tookAbove] using prior.above
    · simpa using prior.up
    · simpa using prior.down

/-- Generic Link-IP `JoinResolution` (`resi`) pairing `BareIpConfigRel c₀` with
any IP relation `Rel₂` supplying `failed` and `waiting` hooks. -/
theorem bareIpConfig_joinResolution_of_ip
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 E₂ : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c₀ : _root_.Link.Calls.Config)
    (Rel₂ : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → List E₂ → List PollIpEv → Prop)
    (okTime : U64 → Prop)
    (hFailed : ∀ {s : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
      {l : List E₂} {h : List PollIpEv} (token : U64),
      Rel₂ s l h → Rel₂ s l (h ++ [.failed token.val]))
    (hWaiting : ∀ {s : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
      {l : List E₂} {h : List PollIpEv} {now : Nat} (token : U64),
      Rel₂ s l (h ++ [.deferred now]) → Rel₂ s l (h ++ [.waiting token.val, .deferred now])) :
    JoinResolution
      (Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple Mem)
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem)
      (fun s h => ∃ l, BareIpConfigRel c₀ s l h)
      (fun s h => ∃ l, Rel₂ s l h)
      okTime where
  takeFailed := by
    rintro s h related
    exact ⟨none, s, rfl, by simpa using related⟩
  failed := by
    rintro _ _ _ s h _ token _ _ _ ⟨l, rel⟩
    exact ⟨s, rfl, l, hFailed token rel⟩
  resolving := by
    rintro s h request ⟨l, rel⟩
    obtain ⟨token, read, after⟩ := rel.resolving_v6 request
    exact ⟨token, s, read, l, after⟩
  waiting := by
    intro _ _ _ s next _ _ _ _ _ token _ _ deferred ⟨l, rel⟩ _ _ _
    exact ⟨s, next, rfl, deferred, l, hWaiting token rel⟩

/-- Link-IP `JoinResolution` (`resi`) pairing `BareIpConfigRel c₀` with `IpRelHosts`. -/
theorem bareIpConfig_link_ip_resolution
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c₀ : _root_.Link.Calls.Config)
    (hosts : FictionetSpec.Ip.Host.Whole.Hosts)
    (ipConfig : fictionet_layer_ip.Config) (addresses4 : List fictionet_layer_ip.Cidr4)
    (groups4 : List U32) (groups6 : List U128) (initial : FictionetSpec.Ip.Host.Whole.State → Prop)
    (okTime : U64 → Prop) :
    JoinResolution
      (Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple Mem)
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem)
      (fun s h => ∃ l, BareIpConfigRel c₀ s l h)
      (fun s h => ∃ l, IpLayerTop.IpRelHosts mem hosts ipConfig addresses4 groups4 groups6 initial s l h)
      okTime :=
  bareIpConfig_joinResolution_of_ip mem c₀ _ okTime
    (fun token rel => rel.record_failed token.val)
    (fun token rel => rel.record_waiting token.val)

/-- Derive `StackDriven.Own.ip_fits_link` from `BareIpConfigRel c₀` and `IpRelHosts`
using BOTH outgoing Link MTUs (`device_mtu` and `nd.link_mtu`). -/
theorem bareIpConfig_ip_fits_link
    {R MB : Usize} {c₀ : _root_.Link.Calls.Config}
    {s₀ s₁ : StackDriven.LinkState} {l₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    {H : FictionetSpec.Ip.Host.Whole.Hosts} {ipCfg : fictionet_layer_ip.Config}
    {e4 : List fictionet_layer_ip.Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : FictionetSpec.Ip.Host.Whole.State → Prop}
    {s₂ : StackDriven.IpState R MB} {l₂ h₂}
    (start₁ : BareIpConfigRel c₀ s₀ [] [])
    (live₁ : BareIpConfigRel c₀ s₁ l₁ h₁)
    (live₂ : IpLayerTop.IpRelHosts (StackEffect.Tx.ipMem R MB) H ipCfg e4 g4 g6 ct s₂ l₂ h₂)
    (initMtu : s₀.device_mtu.val = ipCfg.mtu.val) :
    s₁.medium = .Ip →
      s₁.device_mtu.val = s₂.host.config.mtu.val ∧
      s₁.nd.link_mtu.val = s₂.host.config.mtu.val := by
  intro _
  obtain ⟨hDmtu, hLmtu⟩ := start₁.mtu_eq_start live₁
  obtain ⟨_, _, _, -, -, hIpMtu, -⟩ := ipInv_of_ipRelHosts live₂
  rw [hDmtu, hLmtu, hIpMtu]
  exact ⟨initMtu, initMtu⟩

/-- Assemble a `ParametricJoinedBundle` with `BareIpConfigRel c₀` over
`linkConfigRfc c₀` as the Link layer (`m₁`, `start₁`, `hand₁`, `joini` filled
from the bare-IP configured Link proofs, with `ev₂ = none` matching
`IpLayerTop.ip_meets_rfc_join`; pair `bareIpConfig_hands_v6_ok` with
`chainInv_handsOff` to supply `hand`). -/
theorem bareIpConfig_parametricJoinedBundle
    {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ Q₃ A₃ Q₄ A₄ : Type}
    {a₃ : Api (fictionet_layer_tcp.Tcp TM B G C O) Q₃ A₃}
    {a₄ : Api (fictionet_layer_udp.Udp UM U P Rows Addr) Q₄ A₄}
    (c₀ : _root_.Link.Calls.Config)
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
    {bk₂ : fictionet_interface_datagrams.PortUnreachable
      (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
    {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
    {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
    {al₂ : Bool}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃} {b₃ : Nat}
    {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
    {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄} {b₄ : Nat}
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
    {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
    {initial : Joined R MB TM UM B G C O U P Rows Addr}
    (start₁ : BareIpConfigRel c₀ initial.lower.lower [] [])
    (m₂ : MeetsRfc (StackDriven.Prepare.ipTakes R MB) (StackIpLessons.ipApi (StackEffect.Tx.ipMem R MB))
      r₂ rd₂ b₂ (fun _ _ => True) (pairBack bk₂) Rel₂ sz₂ _root_.Link.Calls.linkSized al₂ none)
    (m₃ : MeetsRfc (StackHeadlineJoin.tcpTakes tcp.fictionet_layer_tcpmemoryMemoryInst) a₃ r₃ rd₃ b₃
      bk₂ (fun _ _ => True) Rel₃ (fun _ _ => True) sz₂ al₃ ev₃)
    (m₄ : MeetsRfc (StackHeadlineJoin.udpTakes udp.fictionet_layer_udpmemoryMemoryInst) a₄ r₄ rd₄ b₄
      bk₂ (fun _ _ => True) Rel₄ (fun _ _ => True) sz₂ al₄ ev₄)
    (hand : HandsOff (ChainInv StackDriven.Prepare.linkTakes (StackDriven.Prepare.ipTakes R MB)
      (fun s h => ∃ l, BareIpConfigRel c₀ s l h) (fun s h => ∃ l, Rel₂ s l h))
      (fun x => evidenceOk ev₃ x ∧ evidenceOk ev₄ x))
    (p₂ : PadsNothing (StackDriven.Prepare.ipTakes R MB) (fun t => ∃ l h, Rel₂ t l h))
    (p₃ : PadsNothing (StackHeadlineJoin.tcpTakes tcp.fictionet_layer_tcpmemoryMemoryInst)
      (fun t => ∃ l h, Rel₃ t l h))
    (p₄ : PadsNothing (StackHeadlineJoin.udpTakes udp.fictionet_layer_udpmemoryMemoryInst)
      (fun t => ∃ l h, Rel₄ t l h))
    (hb : max 60 (14 + c₀.station.deviceMtu) + b₂ + max b₃ b₄ ≤ Usize.max)
    (join : JoinLessons (StackDriven.Prepare.networkTakes R MB)
      (StackDriven.Prepare.transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst)
      (StackDriven.Prepare.networkTold R MB)
      (StackDriven.Prepare.transportsLearns tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst)
      (Unlessoned StackIpTold.ipLessonCall StackIpTold.ipLessonAnswer
        (ChainInv StackDriven.Prepare.linkTakes (StackDriven.Prepare.ipTakes R MB)
          (fun s h => ∃ l, BareIpConfigRel c₀ s l h) (fun s h => ∃ l, Rel₂ s l h)))
      (PairInv StackHeadlineJoin.ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
      (pairBack bk₂) (pairBackUp (fun _ _ => True) (fun _ _ => True))
      (fun _ => True) (fun _ => True))
    (insideRetry : (StackHeadlineJoin.link_ip_lessons (StackEffect.Tx.ipMem R MB)
      (backM := fun _ _ => True) (backU := pairBack bk₂) (okT := fun _ => True)
      (I₁ := fun s h => ∃ l, BareIpConfigRel c₀ s l h) (I₂ := fun s h => ∃ l, Rel₂ s l h)).Operations)
    (retries : join.Operations)
    (resi : JoinResolution StackDriven.Prepare.linkTakes (StackDriven.Prepare.ipTakes R MB)
      (fun s h => ∃ l, BareIpConfigRel c₀ s l h) (fun s h => ∃ l, Rel₂ s l h) (fun _ => True))
    (res : JoinResolution (StackDriven.Prepare.networkTakes R MB)
      (StackDriven.Prepare.transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst)
      (ChainInv StackDriven.Prepare.linkTakes (StackDriven.Prepare.ipTakes R MB)
        (fun s h => ∃ l, BareIpConfigRel c₀ s l h) (fun s h => ∃ l, Rel₂ s l h))
      (PairInv StackHeadlineJoin.ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
      (fun _ => True))
    (start₂ : Rel₂ initial.lower.upper [] [])
    (start₃ : Rel₃ initial.upper.first [] [])
    (start₄ : Rel₄ initial.upper.second [] []) :
    ParametricJoinedBundle R MB tcp udp a₃ a₄
      (linkConfigRfc c₀) _root_.Link.Calls.linkReading (max 60 (14 + c₀.station.deviceMtu))
      (fun _ _ => True) (BareIpConfigRel c₀) _root_.Link.Calls.linkSized
      (fun _ n => n ≤ max 60 (14 + c₀.station.deviceMtu))
      r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ none
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial where
  m₁ := bareIpConfig_meets_rfc c₀
  m₂ := m₂
  m₃ := m₃
  m₄ := m₄
  hand₁ := fun _ _ _ _ _ => trivial
  hand := hand
  p₂ := p₂
  p₃ := p₃
  p₄ := p₄
  hb := hb
  joini := StackHeadlineJoin.link_ip_lessons (StackEffect.Tx.ipMem R MB)
  join := join
  insideRetry := insideRetry
  retries := retries
  resi := resi
  res := res
  start₁ := start₁
  start₂ := start₂
  start₃ := start₃
  start₄ := start₄

#print axioms configure_loop0_preserves_bareIpConfigRel
#print axioms configure_loop1_preserves_bareIpConfigRel
#print axioms configure_loop2_preserves_bareIpConfigRel
#print axioms configure_loop3_preserves_bareIpConfigRel
#print axioms stack_configure_link_preserves_bareIpConfigRel
#print axioms chain_inner_bareIpConfig_routes_step
#print axioms unlessoned_bareIpConfig_routes_step
#print axioms chain_outer_bareIpConfig_routes_step
#print axioms chain_outer_stack_configure_bareIp_link_step
#print axioms bareIpConfig_hands_v6_ok
#print axioms BareIpConfigRel.resolving_v6
#print axioms bareIpConfig_joinResolution_of_ip
#print axioms bareIpConfig_link_ip_resolution
#print axioms bareIpConfig_ip_fits_link
#print axioms bareIpConfig_parametricJoinedBundle

end StackGlue.Poll
