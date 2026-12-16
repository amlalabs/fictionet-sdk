import StackProofs.Top.Glue.PollEntryLinkClockSpec
import StackProofs.Top.Glue.PollConfigureLinkConfigRel

/-! # `Stack.configure` on a Link whose clock is behind the stack's

`Stack.configure` runs at the stack's clock and does not move the Link's.
`LinkClockRel` carries both. A withdrawal and a skipped address leave the
relation's clock where it was; an install moves it to the stack's clock. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link fictionet_layer_ip
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerNdCore LinkLayerNdBridge LinkDriven LinkEffect
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- Replay `Stack.configure_loop0` under `LinkClockRel c₀` with zero clock premise. -/
theorem configure_loop0_preserves_linkClockRel {c₀ : _root_.Link.Calls.Config}
    {link : StackDriven.LinkState} {targetClock : U64} {t : _}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop0 link = ok t)
    (hrel : LinkClockRel c₀ link targetClock g₁ h₁) :
    ∃ es₁, LinkClockRel c₀ (unpackLoop0 t) targetClock (g₁ ++ es₁) h₁ ∧
      (unpackLoop0 t).now = link.now := by
  have hMain : ∀ link t, Stack.configure_loop0 link = ok t →
      ∀ g₁, LinkClockRel c₀ link targetClock g₁ h₁ →
        ∃ es₁, LinkClockRel c₀ (unpackLoop0 t) targetClock (g₁ ++ es₁) h₁ ∧
          (unpackLoop0 t).now = link.now := by
    refine Stack.configure_loop0.fixpoint_induct
      (motive := fun f => ∀ link t, f link = ok t →
        ∀ g₁, LinkClockRel c₀ link targetClock g₁ h₁ →
          ∃ es₁, LinkClockRel c₀ (unpackLoop0 t) targetClock (g₁ ++ es₁) h₁ ∧
            (unpackLoop0 t).now = link.now)
      (Loop.answers_admissible1 fun link t =>
        ∀ g₁, LinkClockRel c₀ link targetClock g₁ h₁ →
          ∃ es₁, LinkClockRel c₀ (unpackLoop0 t) targetClock (g₁ ++ es₁) h₁ ∧
            (unpackLoop0 t).now = link.now) ?_
    intro rec ih link t h g₁ hrel
    dsimp only at h
    by_cases hpos : link.addresses_len > 0#usize
    · simp only [hpos, ↓reduceIte] at h
      obtain ⟨held, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨link1, ha4, h⟩ := Library.bind_ok_inv h
      obtain ⟨link1', hrun1, hnow1, hrel1⟩ := LinkClockRel.address4_step hrel (.Withdraw held)
      cases Library.ok_inj (ha4.symm.trans hrun1)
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

/-- Replay the Link half of `Stack.configure_loop1` under `LinkClockRel c₀` with zero clock premise. -/
theorem configure_loop1_preserves_linkClockRel {R MB : Usize} {c₀ : _root_.Link.Calls.Config}
    {addrs4 : Array Cidr4 8#usize} {len4 : Usize}
    {host host' : StackHost R MB} {link link' : StackDriven.LinkState} {targetClock : U64}
    {bcasts bcasts' : Array U32 4#usize} {cnt cnt' i : Usize}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop1 addrs4 len4 host link bcasts cnt i = ok (host', link', bcasts', cnt'))
    (hrel : LinkClockRel c₀ link targetClock g₁ h₁) :
    ∃ es₁, LinkClockRel c₀ link' targetClock (g₁ ++ es₁) h₁ ∧ link'.now = link.now := by
  have hMain : ∀ (host : StackHost R MB) (link : StackDriven.LinkState) bcasts cnt i
      (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize),
      Stack.configure_loop1 addrs4 len4 host link bcasts cnt i = ok r →
      ∀ g₁, LinkClockRel c₀ link targetClock g₁ h₁ →
        ∃ es₁, LinkClockRel c₀ r.2.1 targetClock (g₁ ++ es₁) h₁ ∧ r.2.1.now = link.now := by
    refine Stack.configure_loop1.fixpoint_induct addrs4 len4
      (motive := fun f => ∀ (host : StackHost R MB) (link : StackDriven.LinkState) bcasts cnt i
        (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize),
        f host link bcasts cnt i = ok r →
        ∀ g₁, LinkClockRel c₀ link targetClock g₁ h₁ →
          ∃ es₁, LinkClockRel c₀ r.2.1 targetClock (g₁ ++ es₁) h₁ ∧ r.2.1.now = link.now)
      (Loop.answers_admissible5 fun (_ : StackHost R MB) (link : StackDriven.LinkState) _ _ _
        (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize) =>
        ∀ g₁, LinkClockRel c₀ link targetClock g₁ h₁ →
          ∃ es₁, LinkClockRel c₀ r.2.1 targetClock (g₁ ++ es₁) h₁ ∧ r.2.1.now = link.now) ?_
    intro rec ih host link bcasts cnt i r h g₁ hrel
    dsimp only at h
    by_cases hlt : i < len4
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨cidr, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨added, host1⟩, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨host2, bcasts1, cnt1, cidr1⟩, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨link1, ha4, h⟩ := Library.bind_ok_inv h
      obtain ⟨i1, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨link1', hrun1, hnow1, hrel1⟩ := LinkClockRel.address4_step hrel (.Install cidr1.address)
      cases Library.ok_inj (ha4.symm.trans hrun1)
      obtain ⟨es2, hrel2, hnow2⟩ := ih host2 link1 bcasts1 cnt1 i1 r h _ hrel1
      refine ⟨[.directAddress4 (readAddress4Request (.Install cidr1.address))] ++ es2, ?_, hnow2.trans hnow1⟩
      simpa [List.append_assoc] using hrel2
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h; exact ⟨[], by simpa using hrel, rfl⟩
  exact hMain host link bcasts cnt i (host', link', bcasts', cnt') run g₁ hrel

/-- The withdrawals keep `LinkClockRel` at the same clock. -/
theorem ConfigureWithdrawals.linkClockRel {c₀ : _root_.Link.Calls.Config}
    {addrs6 : Array Cidr6 8#usize} {now targetClock : U64} {len6 at_ : Usize}
    {link out : StackDriven.LinkState} {gone : List U128} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (calls : ConfigureWithdrawals addrs6 now len6 link at_ gone out)
    (hrel : LinkClockRel c₀ link targetClock g₁ h₁) :
    ∃ es₁, LinkClockRel c₀ out targetClock (g₁ ++ es₁) h₁ ∧ out.now = link.now ∧
      linkRequests6 es₁ = withdrawals6 targetClock gone := by
  sorry

/-- The installs keep `LinkClockRel`. The clock moves to `now` only where an
address was missing; with every address held the relation and its history stay. -/
theorem ConfigureInstalls.linkClockRel {c₀ : _root_.Link.Calls.Config}
    {addrs6 : Array Cidr6 8#usize} {now targetClock : U64} {len6 j : Usize}
    {link out : StackDriven.LinkState} {added : List U128} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (calls : ConfigureInstalls addrs6 now len6 link j added out)
    (hMono : added = [] ∨ targetClock.val ≤ now.val)
    (hrel : LinkClockRel c₀ link targetClock g₁ h₁) :
    ∃ es₁, LinkClockRel c₀ out (if added = [] then targetClock else now) (g₁ ++ es₁) h₁ ∧
      out.now = link.now ∧ linkRequests6 es₁ = installs6 now added ∧ (added = [] → es₁ = []) := by
  sorry

/-- Time passes with no call: `LinkClockRel` moves to a later clock. -/
theorem LinkClockRel.later {c₀ : _root_.Link.Calls.Config} {s : StackDriven.LinkState}
    {targetClock later : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h) (hle : targetClock.val ≤ later.val) :
    ∃ ticks : List _root_.Link.Calls.Ev, LinkClockRel c₀ s later (l ++ ticks.map LinkConfigEv.normal) h := by
  sorry

/-- Replay `Stack.configure_loop2`, the withdrawals, with no clock premise. -/
theorem configure_loop2_preserves_linkClockRel {c₀ : _root_.Link.Calls.Config}
    {addrs6 : Array Cidr6 8#usize} {now targetClock : U64} {len6 at_ : Usize}
    {link : StackDriven.LinkState} {t : _} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop2 addrs6 now len6 link at_ = ok t)
    (hrel : LinkClockRel c₀ link targetClock g₁ h₁) :
    ∃ es₁, LinkClockRel c₀ (unpackLoop3 t) targetClock (g₁ ++ es₁) h₁ ∧
      (unpackLoop3 t).now = link.now := by
  sorry

/-- Replay `Stack.configure_loop3`, the installs of the missing addresses,
read at `now` where any address was asked for. -/
theorem configure_loop3_preserves_linkClockRel {c₀ : _root_.Link.Calls.Config}
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize}
    {link link' : StackDriven.LinkState} {targetClock : U64}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop3 addrs6 now len6 link j = ok link')
    (hMono : len6.val ≤ j.val ∨ targetClock.val ≤ now.val)
    (hrel : LinkClockRel c₀ link targetClock g₁ h₁) :
    ∃ es₁, LinkClockRel c₀ link' (if len6.val ≤ j.val then targetClock else now) (g₁ ++ es₁) h₁ ∧
      link'.now = link.now := by
  sorry

private theorem address_count_zero_iff {n len : Usize} (h : address_count n = ok len) :
    len.val ≤ (0#usize : Usize).val ↔ n = 0#usize := by
  unfold address_count at h
  obtain ⟨m, hm, h⟩ := Library.bind_ok_inv h
  have hmVal : m.val = 8 := by
    unfold IFACE_MAX_ADDR_COUNT fictionet_layer_ip.ADDRESSES at hm
    obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
    cases Library.ok_inj (hv.symm.trans hm); simpa using hvv
  by_cases hlt : n < m
  · simp only [hlt, ↓reduceIte, ok.injEq] at h; subst h
    have h0 : (0#usize : Usize).val = 0 := rfl
    exact ⟨fun hle => UScalar.eq_of_val_eq (by omega),
      fun hn => by subst hn; exact Nat.le_refl _⟩
  · simp only [hlt, ↓reduceIte, ok.injEq] at h; subst h
    have h0 : (0#usize : Usize).val = 0 := rfl
    have hge : m.val ≤ n.val := by have : ¬ (n.val < m.val) := hlt; omega
    exact ⟨fun hle => by exfalso; omega, fun hn => by subst hn; exfalso; omega⟩

/-- Weakest monotonic Link clock guard for `Stack.configure`. -/
def CombinedLinkMonotonicGuard {R MB : Usize} (self : Stack R MB) (addrs6Len : Usize) : Prop :=
  addrs6Len = 0#usize ∨ self.link.now.val ≤ self.last_now.val

/-- The whole Link half of one accepted configuration, with its IPv6 calls:
the withdrawals at the Link's clock, the installs at the stack's. With
nothing installed the Link is at its own clock, whatever was asked for. -/
theorem NativeStackConfigureStages.LinkCalls.linkClockRel {R MB : Usize}
    {c₀ : _root_.Link.Calls.Config}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : Routing}
    {stages : NativeStackConfigureStages self addrs4 addrs4Len addrs6 addrs6Len routing out}
    {gone added : List U128} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (calls : stages.LinkCalls gone added)
    (hMono : added = [] ∨ self.link.now.val ≤ self.last_now.val)
    (hrel : LinkConfigRel c₀ self.link g₁ h₁) :
    ∃ es₁, LinkClockRel c₀ out.link (if added = [] then self.link.now else self.last_now) (g₁ ++ es₁) h₁ ∧
      linkRequests6 es₁ = withdrawals6 self.link.now gone ++ installs6 self.last_now added ∧
      out.link.now = self.link.now ∧ out.link.medium = self.link.medium ∧
      (added = [] → LinkConfigRel c₀ out.link (g₁ ++ es₁) h₁) := by
  sorry

/-- Replay the full 5-stage Link half of `Stack.configure self ... = ok (true, out)`
from `LinkConfigRel` under ONLY `CombinedLinkMonotonicGuard` (zero dummy clock advance). -/
theorem stack_configure_link_preserves_linkClockRel {R MB : Usize}
    {c₀ : _root_.Link.Calls.Config}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : Routing}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (hcfg : Stack.configure self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (hMono : CombinedLinkMonotonicGuard self addrs6Len)
    (hrel : LinkConfigRel c₀ self.link g₁ h₁) :
    let targetClock : U64 := if addrs6Len = 0#usize then self.link.now else self.last_now
    ∃ es₁,
      LinkClockRel c₀ out.link targetClock (g₁ ++ es₁) h₁ ∧
      out.link.now = self.link.now ∧ out.link.medium = self.link.medium ∧
      (addrs6Len = 0#usize → LinkConfigRel c₀ out.link (g₁ ++ es₁) h₁) := by
  sorry

end StackGlue.Poll
