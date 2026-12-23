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

open LinkLayerForm

namespace StackGlue.Poll

private theorem linkClockRel_address4 {c₀ : _root_.Link.Calls.Config} {h₁ : LinkCrossed} {clock target : U64}
    {link : StackDriven.LinkState} {events : List LinkConfigEv}
    (request : fictionet_interface_packets.Address4Request)
    (rel : LinkClockRel c₀ link target events h₁ ∧ link.now = clock) :
    ∃ next more, Link.address4 StackEffect.Tx.linkMem link request = ok next ∧
      (LinkClockRel c₀ next target (events ++ more) h₁ ∧ next.now = clock) ∧ linkRequests6 more = [] := by
  obtain ⟨next, run, same, after⟩ := rel.1.address4_step request
  exact ⟨next, _, run, ⟨after, same.trans rel.2⟩, rfl⟩

/-- Replay `Stack.configure_loop0` under `LinkClockRel c₀` with zero clock premise. -/
theorem configure_loop0_preserves_linkClockRel {c₀ : _root_.Link.Calls.Config}
    {link : StackDriven.LinkState} {targetClock : U64} {t : _}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop0 link = ok t)
    (hrel : LinkClockRel c₀ link targetClock g₁ h₁) :
    ∃ es₁, LinkClockRel c₀ (unpackLoop0 t) targetClock (g₁ ++ es₁) h₁ ∧
      (unpackLoop0 t).now = link.now := by
  obtain ⟨es₁, ⟨rel, clock⟩, _⟩ := (configure_loop0_calls run).replay
    (Rel := fun s l => LinkClockRel c₀ s targetClock l h₁ ∧ s.now = link.now) linkClockRel_address4 ⟨hrel, rfl⟩
  exact ⟨es₁, rel, clock⟩

/-- Replay the Link half of `Stack.configure_loop1` under `LinkClockRel c₀` with zero clock premise. -/
theorem configure_loop1_preserves_linkClockRel {R MB : Usize} {c₀ : _root_.Link.Calls.Config}
    {addrs4 : Array Cidr4 8#usize} {len4 : Usize}
    {host host' : StackHost R MB} {link link' : StackDriven.LinkState} {targetClock : U64}
    {bcasts bcasts' : Array U32 4#usize} {cnt cnt' i : Usize}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop1 addrs4 len4 host link bcasts cnt i = ok (host', link', bcasts', cnt'))
    (hrel : LinkClockRel c₀ link targetClock g₁ h₁) :
    ∃ es₁, LinkClockRel c₀ link' targetClock (g₁ ++ es₁) h₁ ∧ link'.now = link.now := by
  obtain ⟨es₁, ⟨rel, clock⟩, _⟩ := (configure_loop1_calls run).replay
    (Rel := fun s l => LinkClockRel c₀ s targetClock l h₁ ∧ s.now = link.now) linkClockRel_address4 ⟨hrel, rfl⟩
  exact ⟨es₁, rel, clock⟩

/-- Time passes with no call: `LinkClockRel` moves to a later clock. -/
theorem LinkClockRel.later {c₀ : _root_.Link.Calls.Config} {s : StackDriven.LinkState}
    {targetClock later : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h) (hle : targetClock.val ≤ later.val) :
    ∃ ticks : List _root_.Link.Calls.Ev, LinkClockRel c₀ s later (l ++ ticks.map LinkConfigEv.normal) h := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨ticks, cs', after⟩ := LinkConfigRel.tick_to ⟨cs, body.at_target⟩ hle
  exact ⟨ticks, cs', ⟨Nat.le_trans body.clock_le hle, after⟩⟩

/-- The withdrawals keep `LinkClockRel` at the same clock. -/
theorem ConfigureWithdrawals.linkClockRel {c₀ : _root_.Link.Calls.Config}
    {addrs6 : Array Cidr6 8#usize} {now targetClock : U64} {len6 at_ : Usize}
    {link out : StackDriven.LinkState} {gone : List U128} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (calls : ConfigureWithdrawals addrs6 now len6 link at_ gone out)
    (hrel : LinkClockRel c₀ link targetClock g₁ h₁) :
    ∃ es₁, LinkClockRel c₀ out targetClock (g₁ ++ es₁) h₁ ∧ out.now = link.now ∧
      linkRequests6 es₁ = withdrawals6 targetClock gone := by
  obtain ⟨es₁, ⟨rel, clock⟩, requests⟩ := calls.replay
    (Rel := fun s l => LinkClockRel c₀ s targetClock l h₁ ∧ s.now = link.now)
    (fun address rel => by
      obtain ⟨next, _, _, run, same, after⟩ := rel.1.request6_withdraw_step (reqNow := now) address
      exact ⟨next, _, run, ⟨after, same.trans rel.2⟩, rfl⟩)
    ⟨hrel, rfl⟩
  exact ⟨es₁, rel, clock, requests⟩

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
  by_cases skipped : added = []
  · subst skipped
    rw [calls.none_added]
    exact ⟨[], by simpa using hrel, rfl, rfl, fun _ => rfl⟩
  · simp only [skipped, ↓reduceIte, false_or] at hMono ⊢
    obtain ⟨ticks, late⟩ := hrel.later hMono
    obtain ⟨more, ⟨rel, clock⟩, requests⟩ := calls.replay (time := now)
      (Rel := fun s l => LinkClockRel c₀ s now l h₁ ∧ s.now = link.now)
      (fun address rel => by
        obtain ⟨next, _, _, waits, run, same, after⟩ :=
          rel.1.request6_step (Nat.le_refl _) (.Install address false none none)
        refine ⟨next, waits.map LinkConfigEv.normal ++ [_], run,
          ⟨by simpa [List.append_assoc] using after, same.trans rel.2⟩, ?_⟩
        rw [linkRequests6_append, linkRequests6_normal]
        rfl)
      ⟨late, rfl⟩
    exact ⟨ticks.map LinkConfigEv.normal ++ more, by simpa [List.append_assoc] using rel, clock,
      by simpa using requests, fun empty => empty.elim⟩

/-- Replay `Stack.configure_loop2`, the withdrawals, with no clock premise. -/
theorem configure_loop2_preserves_linkClockRel {c₀ : _root_.Link.Calls.Config}
    {addrs6 : Array Cidr6 8#usize} {now targetClock : U64} {len6 at_ : Usize}
    {link : StackDriven.LinkState} {t : _} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop2 addrs6 now len6 link at_ = ok t)
    (hrel : LinkClockRel c₀ link targetClock g₁ h₁) :
    ∃ es₁, LinkClockRel c₀ (unpackLoop3 t) targetClock (g₁ ++ es₁) h₁ ∧
      (unpackLoop3 t).now = link.now := by
  obtain ⟨gone, calls⟩ := configure_loop2_calls run
  obtain ⟨es₁, rel, clock, _⟩ := calls.linkClockRel hrel
  exact ⟨es₁, rel, clock⟩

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
  obtain ⟨added, calls⟩ := configure_loop3_calls run
  obtain ⟨es₁, rel, clock, _⟩ := calls.linkClockRel (hMono.imp_left calls.none_asked) hrel
  by_cases nothing : len6.val ≤ j.val
  · simp only [calls.none_asked nothing, ↓reduceIte] at rel
    exact ⟨es₁, by simpa only [nothing, ↓reduceIte] using rel, clock⟩
  · simp only [nothing, ↓reduceIte]
    by_cases skipped : added = []
    · simp only [skipped, ↓reduceIte] at rel
      obtain ⟨ticks, late⟩ := rel.later (hMono.resolve_left nothing)
      exact ⟨es₁ ++ ticks.map LinkConfigEv.normal, by simpa [List.append_assoc] using late, clock⟩
    · simp only [skipped, ↓reduceIte] at rel
      exact ⟨es₁, rel, clock⟩

/-- Weakest monotonic Link clock guard for `Stack.configure`. -/
def CombinedLinkMonotonicGuard {R MB : Usize} (self : Stack R MB) (addrs6Len : Usize) : Prop :=
  addrs6Len = 0#usize ∨ self.link.now.val ≤ self.last_now.val

/-- The whole Link half of one accepted configuration, with its IPv6 calls,
from a Link already at a later clock `t₀`: the withdrawals at `t₀`, the
installs at the stack's clock. With nothing installed the clock stays `t₀`. Without `spaced` it is false
(`PollConfigureLinkUnspaced`). -/
theorem NativeStackConfigureStages.LinkCalls.linkClockRel_from_lag {R MB : Usize}
    {c₀ : _root_.Link.Calls.Config}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {stages : NativeStackConfigureStages self addrs4 addrs4Len addrs6 addrs6Len routing out}
    {gone added : List U128} {t₀ : U64} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (calls : stages.LinkCalls gone added)
    (hMono : added = [] ∨ t₀.val ≤ self.last_now.val)
    (hrel : LinkClockRel c₀ self.link t₀ g₁ h₁)
    (spaced : self.link.now.val < t₀.val → EmptySpaced self.link) :
    ∃ es₁, LinkClockRel c₀ out.link (if added = [] then t₀ else self.last_now) (g₁ ++ es₁) h₁ ∧
      linkRequests6 es₁ = withdrawals6 t₀ gone ++ installs6 self.last_now added ∧
      out.link.now = self.link.now ∧ out.link.medium = self.link.medium := by
  obtain ⟨one, ⟨rel, clock, _⟩, withdrawn⟩ := calls.replay_withdrawn (time := t₀)
    (Rel := fun s l => LinkClockRel c₀ s t₀ l h₁ ∧ s.now = self.link.now ∧
      (self.link.now.val < t₀.val → EmptySpaced s))
    (fun request ⟨rel, clock, spaced⟩ => by
      obtain ⟨next, run, same, after⟩ := rel.address4_step request
      exact ⟨next, _, run, ⟨after, same.trans clock, fun behind => (spaced behind).address4 run⟩, rfl⟩)
    (fun addresses ⟨rel, clock, spaced⟩ => by
      obtain ⟨next, run, same, after⟩ := rel.set_ipv4_broadcasts_step (by rwa [clock]) addresses
      exact ⟨next, _, run, ⟨after, same.trans clock, fun behind => (spaced behind).set_ipv4_broadcasts run⟩, rfl⟩)
    (fun address ⟨rel, clock, spaced⟩ => by
      obtain ⟨next, _, _, run, same, after⟩ := rel.request6_withdraw_step (reqNow := self.last_now) address
      exact ⟨next, _, run, ⟨after, same.trans clock, fun behind => (spaced behind).request run⟩, rfl⟩)
    ⟨hrel, rfl, spaced⟩
  obtain ⟨two, rel, _, installed, _⟩ := calls.installs.linkClockRel hMono rel
  rw [← stages.returned_layers.1, List.append_assoc] at rel
  exact ⟨one ++ two, rel, by rw [linkRequests6_append, withdrawn, installed],
    stages.linkStable.2.1, stages.linkStable.1⟩

/-- The whole Link half of one accepted configuration, with its IPv6 calls:
the withdrawals at the Link's clock, the installs at the stack's. With
nothing installed the Link is at its own clock, whatever was asked for. -/
theorem NativeStackConfigureStages.LinkCalls.linkClockRel {R MB : Usize}
    {c₀ : _root_.Link.Calls.Config}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {stages : NativeStackConfigureStages self addrs4 addrs4Len addrs6 addrs6Len routing out}
    {gone added : List U128} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (calls : stages.LinkCalls gone added)
    (hMono : added = [] ∨ self.link.now.val ≤ self.last_now.val)
    (hrel : LinkConfigRel c₀ self.link g₁ h₁) :
    ∃ es₁, LinkClockRel c₀ out.link (if added = [] then self.link.now else self.last_now) (g₁ ++ es₁) h₁ ∧
      linkRequests6 es₁ = withdrawals6 self.link.now gone ++ installs6 self.last_now added ∧
      out.link.now = self.link.now ∧ out.link.medium = self.link.medium ∧
      (added = [] → LinkConfigRel c₀ out.link (g₁ ++ es₁) h₁) := by
  obtain ⟨es₁, rel, requests, clock, medium⟩ :=
    calls.linkClockRel_from_lag hMono (LinkClockRel.of_linkConfigRel hrel)
      fun behind => absurd behind (Nat.lt_irrefl _)
  refine ⟨es₁, rel, requests, clock, medium, fun skipped => ?_⟩
  rw [ite_eq_left skipped] at rel
  exact rel.to_linkConfigRel clock

/-- Replay the full 5-stage Link half of `Stack.configure self ... = ok (true, out)`
from `LinkConfigRel` under ONLY `CombinedLinkMonotonicGuard` (zero dummy clock advance). -/
theorem stack_configure_link_preserves_linkClockRel {R MB : Usize}
    {c₀ : _root_.Link.Calls.Config}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (hcfg : Stack.configure self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (hMono : CombinedLinkMonotonicGuard self addrs6Len)
    (hrel : LinkConfigRel c₀ self.link g₁ h₁) :
    let targetClock : U64 := if addrs6Len = 0#usize then self.link.now else self.last_now
    ∃ es₁,
      LinkClockRel c₀ out.link targetClock (g₁ ++ es₁) h₁ ∧
      out.link.now = self.link.now ∧ out.link.medium = self.link.medium ∧
      (addrs6Len = 0#usize → LinkConfigRel c₀ out.link (g₁ ++ es₁) h₁) := by
  intro targetClock
  obtain ⟨stages⟩ := Stack_configure_native_stages hcfg
  obtain ⟨gone, added, calls⟩ := stages.linkCalls
  obtain ⟨es₁, rel, _, clock, medium, same⟩ := calls.linkClockRel (hMono.imp_left calls.none_asked) hrel
  by_cases nothing : addrs6Len = 0#usize
  · have skipped := calls.none_asked nothing
    simp only [targetClock, nothing, ↓reduceIte]
    rw [ite_eq_left skipped] at rel
    exact ⟨es₁, rel, clock, medium, fun _ => same skipped⟩
  · simp only [targetClock, nothing, ↓reduceIte]
    by_cases skipped : added = []
    · rw [ite_eq_left skipped] at rel
      obtain ⟨ticks, late⟩ := rel.later (hMono.resolve_left nothing)
      exact ⟨es₁ ++ ticks.map LinkConfigEv.normal, by simpa [List.append_assoc] using late, clock, medium,
        False.elim⟩
    · rw [ite_eq_right skipped] at rel
      exact ⟨es₁, rel, clock, medium, False.elim⟩

/-- Native `Stack.configure = ok (true, out)` also composes directly from an
already-lagging `LinkClockRel c₀ self.link t₀ g₁ h₁` whenever
`addrs6Len = 0#usize ∨ t₀.val ≤ self.last_now.val`. Without `spaced` it is false
(`PollConfigureLinkUnspaced`). -/
theorem stack_configure_link_preserves_linkClockRel_from_lag {R MB : Usize}
    {c₀ : _root_.Link.Calls.Config}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {t₀ : U64} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (hcfg : Stack.configure self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (hMono : addrs6Len = 0#usize ∨ t₀.val ≤ self.last_now.val)
    (hrel : LinkClockRel c₀ self.link t₀ g₁ h₁)
    (spaced : self.link.now.val < t₀.val → EmptySpaced self.link) :
    let nextTarget : U64 := if addrs6Len = 0#usize then t₀ else self.last_now
    ∃ es₁,
      LinkClockRel c₀ out.link nextTarget (g₁ ++ es₁) h₁ ∧
      out.link.now = self.link.now ∧ out.link.medium = self.link.medium := by
  intro nextTarget
  obtain ⟨stages⟩ := Stack_configure_native_stages hcfg
  obtain ⟨gone, added, calls⟩ := stages.linkCalls
  obtain ⟨es₁, rel, _, clock, medium⟩ := calls.linkClockRel_from_lag (hMono.imp_left calls.none_asked) hrel spaced
  by_cases nothing : addrs6Len = 0#usize
  · simp only [nextTarget, nothing, ↓reduceIte]
    rw [ite_eq_left (calls.none_asked nothing)] at rel
    exact ⟨es₁, rel, clock, medium⟩
  · simp only [nextTarget, nothing, ↓reduceIte]
    by_cases skipped : added = []
    · rw [ite_eq_left skipped] at rel
      obtain ⟨ticks, late⟩ := rel.later (hMono.resolve_left nothing)
      exact ⟨es₁ ++ ticks.map LinkConfigEv.normal, by simpa [List.append_assoc] using late, clock, medium⟩
    · rw [ite_eq_right skipped] at rel
      exact ⟨es₁, rel, clock, medium⟩

/-- The IPv6 address rows of a Link under `LinkClockRel`. -/
theorem LinkClockRel.rows_fit {c₀ : _root_.Link.Calls.Config} {s : StackDriven.LinkState}
    {targetClock : U64} {l : List LinkConfigEv} {h : LinkCrossed} (rel : LinkClockRel c₀ s targetClock l h) :
    s.nd.own_len.val ≤ 4 ∧ ((heldOwn s).map nd.Own.address).Nodup := by
  obtain ⟨_, body⟩ := rel
  exact ⟨body.at_target.inv.own_len_le, body.at_target.inv.own_nodup⟩

#print axioms LinkClockRel.later
#print axioms configure_loop0_preserves_linkClockRel
#print axioms configure_loop1_preserves_linkClockRel
#print axioms ConfigureWithdrawals.linkClockRel
#print axioms ConfigureInstalls.linkClockRel
#print axioms configure_loop2_preserves_linkClockRel
#print axioms configure_loop3_preserves_linkClockRel
#print axioms NativeStackConfigureStages.LinkCalls.linkClockRel
#print axioms stack_configure_link_preserves_linkClockRel
#print axioms NativeStackConfigureStages.LinkCalls.linkClockRel_from_lag
#print axioms stack_configure_link_preserves_linkClockRel_from_lag
#print axioms LinkClockRel.rows_fit

end StackGlue.Poll
