import StackProofs.Top.Glue.PollEntryBareIpConfigRel
import StackProofs.Top.Glue.PollConfigureLinkReplay
import StackProofs.Top.Glue.PollEntryRoutesFactor

/-! # `Stack.configure` on a bare IP Link

Bare IP has no Duplicate Address Detection and reads no clock: an installed
address is assigned and reported at once, and the IPv6 calls need no clock
premise. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerNdWire LinkLayerProgress LinkLayerBareIp LinkDriven LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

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

/-- The withdrawals keep the relation, one request event for each. -/
theorem ConfigureWithdrawals.bareIpConfigRel {c₀ : _root_.Link.Calls.Config}
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 at_ : Usize} {link out : StackDriven.LinkState}
    {gone : List U128} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (calls : ConfigureWithdrawals addrs6 now len6 link at_ gone out) (hrel : BareIpConfigRel c₀ link g₁ h₁) :
    ∃ es₁, BareIpConfigRel c₀ out (g₁ ++ es₁) h₁ ∧ out.now = link.now ∧
      linkRequests6 es₁ = withdrawals6 link.now gone := by
  sorry

/-- The installs keep the relation, one request event for each, at any clock. -/
theorem ConfigureInstalls.bareIpConfigRel {c₀ : _root_.Link.Calls.Config}
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize} {link out : StackDriven.LinkState}
    {added : List U128} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (calls : ConfigureInstalls addrs6 now len6 link j added out) (hrel : BareIpConfigRel c₀ link g₁ h₁) :
    ∃ es₁, BareIpConfigRel c₀ out (g₁ ++ es₁) h₁ ∧ out.now = link.now ∧
      linkRequests6 es₁ = installs6 link.now added := by
  sorry

/-- Replay `Stack.configure_loop2`, the withdrawals, on the returned tuple. -/
theorem configure_loop2_preserves_bareIpConfigRel {c₀ : _root_.Link.Calls.Config}
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 at_ : Usize}
    {link : StackDriven.LinkState} {t : _} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop2 addrs6 now len6 link at_ = ok t)
    (hrel : BareIpConfigRel c₀ link g₁ h₁) :
    ∃ es₁, BareIpConfigRel c₀ (unpackLoop3 t) (g₁ ++ es₁) h₁ ∧
      (unpackLoop3 t).now = link.now := by
  sorry

/-- Replay `Stack.configure_loop3`, the installs of the missing addresses. -/
theorem configure_loop3_preserves_bareIpConfigRel {c₀ : _root_.Link.Calls.Config}
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize}
    {link link' : StackDriven.LinkState} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop3 addrs6 now len6 link j = ok link')
    (hrel : BareIpConfigRel c₀ link g₁ h₁) :
    ∃ es₁, BareIpConfigRel c₀ link' (g₁ ++ es₁) h₁ ∧ link'.now = link.now := by
  sorry

/-- The whole Link half of one accepted configuration, with its IPv6 calls. -/
theorem NativeStackConfigureStages.LinkCalls.bareIpConfigRel {R MB : Usize}
    {c₀ : _root_.Link.Calls.Config}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : Routing}
    {stages : NativeStackConfigureStages self addrs4 addrs4Len addrs6 addrs6Len routing out}
    {gone added : List U128} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (calls : stages.LinkCalls gone added) (hrel : BareIpConfigRel c₀ self.link g₁ h₁) :
    ∃ es₁, BareIpConfigRel c₀ out.link (g₁ ++ es₁) h₁ ∧
      linkRequests6 es₁ = withdrawals6 self.link.now gone ++ installs6 self.link.now added ∧
      out.link.now = self.link.now := by
  sorry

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
  sorry

end StackGlue.Poll
