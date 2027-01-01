import LinkLayer.Top.Form.Tested
import StackProofs.Top.Glue.PollConfigureLinkConfigRel
import LinkLayer.Top.Form.Ethernet.Recover
import StackProofs.Top.Glue.PollNetTraceReached

/-! # Link has a deadline while it tests an address

`PublicReached.link_deadline`: at a state public calls reach at time 0 on an Ethernet device, with
an IPv6 address being tested, Link's log can still meet its RFC, and no longer can from some time on.

`configure_tests`: a first IPv6 address given to an Ethernet interface is such an address. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls LinkLayerForm

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- At time 0 nothing is late, and past some time the address under test is. -/
theorem LinkConfigRel.tested_deadline {c₀ : _root_.Link.Calls.Config} {s : lm.State}
    {l : List LinkConfigEv} {h : LinkCrossed} (rel : LinkConfigRel c₀ s l h) (zero : s.now.val = 0)
    (tested : TestsAddress s) :
    (linkConfigRfc c₀).Recoverable l ((linkConfigRfc c₀).latest l) ∧ ∃ t, ¬ (linkConfigRfc c₀).Recoverable l t := by
  obtain ⟨cs, body⟩ := rel
  have latest : (linkConfigRfc c₀).latest l = 0 := (linkConfigRuns_latest body.runs body.inv).trans zero
  have clock : cs.state.arp.clock = 0 := (linkConfigRuns_clock_eq_latest body.runs).trans latest
  have clean := linkConfig_none_missed body.runs clock
  obtain ⟨live, same, rows⟩ := owed_na_live body.inv zero clean
  obtain ⟨t, _, late, still⟩ := tested_overdue body.inv tested
  rw [latest]
  exact ⟨(linkConfig_not_overdue_finishes body.inv clean (overdue_zero _) (by omega) same rows).recoverable body.runs,
    t, linkConfig_overdue_not_recoverable body.runs late still⟩

/-- The one IPv6 address asked of a Link that holds none is tested. -/
theorem ConfigureInstalls.tests {c₀ : _root_.Link.Calls.Config} {v6 : Array fictionet_layer_ip.Cidr6 8#usize}
    {now : U64} {link out : lm.State} {added : List U128} {l : List LinkConfigEv} {h : LinkCrossed}
    {cidr : fictionet_layer_ip.Cidr6} (calls : ConfigureInstalls v6 now 1#usize link 0#usize added out)
    (rel : LinkConfigRel c₀ link l h) (clock : now = link.now) (empty : link.nd.own_len = 0#usize)
    (first : Array.index_usize v6 0#usize = ok cidr) (some_ : cidr.address ≠ 0#u128) (away : cidr.address ≠ 1#u128)
    (one : cidr.address.val / 2 ^ 120 ≠ 0xff) : TestsAddress out := by
  cases calls with
  | done last => exact absurd (by decide) last
  | held _ _ place found => exact absurd (own_place_empty empty place) found
  | installed _ read _ call step rest =>
    cases Library.ok_inj (read.symm.trans first)
    obtain ⟨_, body⟩ := rel
    subst clock
    have tested := request_tests body.inv empty some_ away one call
    cases rest with
    | done _ => exact tested
    | held more | installed more =>
      obtain ⟨sum, run, value⟩ := Library.ok_of_spec (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
      cases Library.ok_inj (step.symm.trans run)
      exact absurd (show _ < (1#usize).val from more) (by rw [value]; decide)

/-- An accepted configuration with one IPv6 address, of an Ethernet Link that holds none. -/
theorem NativeStackConfigureStages.tests {im : IpMemory} {c₀ : _root_.Link.Calls.Config} {before out : stackOn! lm im}
    {v4 : Array fictionet_layer_ip.Cidr4 8#usize} {n4 : Usize} {v6 : Array fictionet_layer_ip.Cidr6 8#usize}
    {routing : fictionet_layer_ip.given.Routing} {l : List LinkConfigEv} {h : LinkCrossed}
    {cidr : fictionet_layer_ip.Cidr6} (stages : NativeStackConfigureStages before v4 n4 v6 1#usize routing out)
    (rel : LinkConfigRel c₀ before.link l h) (clock : before.last_now = before.link.now)
    (empty : before.link.nd.own_len = 0#usize) (first : Array.index_usize v6 0#usize = ok cidr)
    (some_ : cidr.address ≠ 0#u128) (away : cidr.address ≠ 1#u128) (one : cidr.address.val / 2 ^ 120 ≠ 0xff) :
    TestsAddress out.link := by
  obtain ⟨gone, added, calls⟩ := stages.linkCalls
  have single : stages.len6 = 1#usize :=
    UScalar.eq_of_val_eq (by rw [StackEffect.address_count_val stages.length6]; rfl)
  obtain ⟨_, withdraw, kept⟩ := stages.withdraw4
  obtain ⟨_, rel, clock1⟩ := configure_loop0_preserves_linkConfigRel withdraw rel
  change LinkConfigRel c₀ (unpackConfigureKept4 _) _ h at rel
  rw [← kept] at rel
  obtain ⟨_, rel, clock2⟩ := configure_loop1_preserves_linkConfigRel stages.address4 rel
  obtain ⟨⟨_, rel⟩, clock3⟩ : (∃ more, LinkConfigRel c₀ stages.withBroadcasts more h) ∧
      stages.withBroadcasts.now = stages.linkV4.now :=
    stages.from_broadcasts (P := fun link => (∃ more, LinkConfigRel c₀ link more h) ∧ link.now = stages.linkV4.now)
      ⟨⟨_, rel⟩, rfl⟩ fun _ ran => by
        obtain ⟨_, set, rel⟩ := rel.set_ipv4_broadcasts_step stages.broadcastSlice
        cases Library.ok_inj (ran.symm.trans set)
        exact ⟨⟨_, rel⟩, (set_ipv4_broadcasts_keeps ran).1.2.1⟩
  have rows : stages.withBroadcasts.nd.own_len = 0#usize := stages.rows_before_withdrawals.2.trans empty
  have same : stages.linkWithdrawn = stages.withBroadcasts := by
    have run := calls.withdrawals
    generalize stages.linkWithdrawn = done at run
    cases run with
    | done _ => rfl
    | kept more | withdrawn more => rw [rows] at more; exact absurd more (Nat.not_lt_zero _)
  have installs := calls.installs
  rw [single, same] at installs
  rw [stages.returned_layers.1]
  refine installs.tests rel ?_ rows first some_ away one
  rw [clock, clock3, clock2, kept]
  exact clock1.symm

section Reached

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

/-- At time 0 Link is at its log. -/
theorem PublicReached.linkConfigRel_zero (reached : PublicReached p state m)
    (zero : state.ifaceState.stack.last_now = 0#u64) (ethernet : state.ifaceState.stack.link.medium = .Ethernet)
    (six : 1280 ≤ state.ifaceState.cx.device_ip_mtu.val) :
    LinkConfigRel m.base.linkCfg (unlimitedStack state.ifaceState.stack).link m.linkLog m.linkEvents ∧
      state.ifaceState.stack.link.now = 0#u64 := by
  have low : state.ifaceState.stack.link.now = 0#u64 := UScalar.eq_of_val_eq (by
    have : state.ifaceState.stack.link.now.val ≤ state.ifaceState.stack.last_now.val := reached.lower.ready.linkClock
    rw [zero] at this
    exact Nat.le_zero.mp this)
  obtain ⟨target, early, stage⟩ : ∃ target, target.val ≤ state.ifaceState.stack.last_now.val ∧
      m.base.linkClock.Stage (unlimitedStack state.ifaceState.stack).link target m.linkLog m.linkEvents := by
    rcases reached.lower.lower with ⟨stage, early, _, _⟩ | ⟨rel, _, _⟩
    · exact ⟨_, by rw [(callNow_eq_of_le_max_instant_ms reached.lower.maxTime).2] at early; exact early, stage⟩
    · exact ⟨_, reached.lower.ready.any_limit.linkClock, m.base.linkClock.of_rel rel⟩
  have there : (unlimitedStack state.ifaceState.stack).link.now = target := by
    refine UScalar.eq_of_val_eq ?_
    rw [zero] at early
    rw [LinkReceiveLimit.limited_now, low]
    exact (Nat.le_zero.mp early).symm
  have rel := m.base.linkClock.to_rel stage there
  rw [m.base.linkRel, ← reached.lower.medium, ethernet] at rel
  rw [reached.lower.deviceMtu] at six
  simp only [configuredLinkLogRelForMedium, six, ↓reduceIte] at rel
  exact ⟨rel.1, low⟩

/-- An address under test at time 0 is a deadline of Link's log. -/
theorem PublicReached.link_deadline (reached : PublicReached p state m)
    (zero : state.ifaceState.stack.last_now = 0#u64) (ethernet : state.ifaceState.stack.link.medium = .Ethernet)
    (six : 1280 ≤ state.ifaceState.cx.device_ip_mtu.val) (tested : TestsAddress state.ifaceState.stack.link) :
    m.base.link.r₁.Recoverable m.linkLog (m.base.link.r₁.latest m.linkLog) ∧
      ∃ t, ¬ m.base.link.r₁.Recoverable m.linkLog t := by
  obtain ⟨rel, low⟩ := reached.linkConfigRel_zero zero ethernet six
  rw [m.base.linkRfc]
  exact LinkConfigRel.tested_deadline rel (congrArg UScalar.val ((LinkReceiveLimit.limited_now ..).trans low))
    (tests_any_limit.mpr tested)

end Reached

#print axioms PublicReached.link_deadline
#print axioms LinkConfigRel.tested_deadline
#print axioms NativeStackConfigureStages.tests

end StackGlue.Poll
