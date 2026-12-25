import LinkLayer.Lemmas.Arp.LearnClock
import LinkLayer.Step.Arp.Learned
import LinkLayer.Step.DisabledV6Eth.Mtu
import LinkLayer.Top.Form.DisabledV6.Clock
import LinkLayer.Top.Form.Ethernet.Clock
import LinkLayer.Top.Form.Taught

/-! # An IPv4 neighbour taught to a link on Ethernet, at its caller's clock

The call works at the clock it is given, which can be later than the link's. It does not move the link's
clock and does not read it. Any Ethernet address is taken, also one no ARP packet may teach. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerTop LinkLayerArp LinkLayerDisabledV6Eth

set_option autoImplicit false

namespace LinkLayerForm

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer

variable {c₀ : _root_.Link.Calls.Config} {s : ArrayLink} {t : U64} {l : List LinkConfigEv} {h : LinkCrossed}

/-- A taught row is no open lookup, so there is room for every failure notice as before. -/
theorem capacity_learned {link out : ArrayLink} {now : U64} {address : U32} {mac : Std.Array U8 6#usize}
    (learned : LinkLearn.Learned link now address mac out) (room : ResolutionCapacity link) :
    ResolutionCapacity out := by
  have fewer : pendingArpCount out ≤ pendingArpCount link := by
    have table := learned.table
    change (LinkLearn.rows out).countP isPendingArp ≤ (LinkLearn.rows link).countP isPendingArp
    generalize LinkLearn.rows out = found at table
    have one : ∀ {i : Nat} {old row : Neighbour}, (LinkLearn.rows link)[i]? = some old → row.kept = .Resolved →
        ((LinkLearn.rows link).set i row).countP isPendingArp ≤ (LinkLearn.rows link).countP isPendingArp := by
      intro i old row at_ resolved
      rw [List.countP_set (List.getElem?_eq_some_iff.mp at_).1]
      have no : isPendingArp row = false := by unfold isPendingArp; simp [resolved]
      simp [no]
    cases table with
    | group | locked | full => exact Nat.le_refl _
    | merged _ at_ _ live => exact one at_ live.1
    | renewed _ at_ | added _ _ at_ => exact one at_ rfl
  have same := learned.rest
  unfold ResolutionCapacity at room ⊢
  have up : out.owed_up_len = link.owed_up_len := by rw [same]
  have nd : pendingNdCount out = pendingNdCount link := by unfold pendingNdCount; rw [same]
  rw [up, nd]
  omega

/-- The event crosses no side of the link. -/
private theorem kept_learn {reading} {cs next : LinkConfigState} {address : U32} {mac : Std.Array U8 6#usize}
    {clock : U64} (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (kept : Machines.Calls.Kept (linkConfigRfc c₀) reading l h)
    (step : LinkConfigStep c₀ cs (.directLearn4 address mac clock) next) :
    Machines.Calls.Kept (linkConfigRfc c₀) reading (l ++ [.directLearn4 address mac clock]) h where
  allowed := ⟨next, .snoc runs step⟩
  below := by simpa [List.flatMap_append, linkConfigRfc, Machines.Rfc.ofSteps] using kept.below
  above := by simpa [List.flatMap_append, linkConfigRfc, Machines.Rfc.ofSteps] using kept.above
  up := by simpa [Machines.Rfc.madeUp, List.flatMap_append, linkConfigRfc, Machines.Rfc.ofSteps] using kept.up
  down := by simpa [Machines.Rfc.madeDown, List.flatMap_append, linkConfigRfc, Machines.Rfc.ofSteps] using kept.down

/-- The pair taught is live in the rule's table: it was updated now. -/
private theorem taught_fresh {timeout : Nat} {q : _root_.Link.Calls.State} {address : U32}
    {mac : Std.Array U8 6#usize} (clock : q.arp.clock = t.val) (keep : s.keep_ms = KEEP_MS)
    (same : timeout = s.keep_ms.val) (fresh : ∀ entry ∈ q.arp.table, q.arp.clock < entry.2 + timeout) :
    ∀ entry ∈ (taughtState q address mac t).arp.table, q.arp.clock < entry.2 + timeout := by
  intro entry found
  rcases List.mem_append.mp found with old | new
  · exact fresh entry (List.mem_filter.mp old).1
  · cases List.mem_singleton.mp new
    have positive : 0 < s.keep_ms.val := by rw [keep, KEEP_MS]; decide
    show q.arp.clock < t.val + timeout
    omega

/-- What the call gives on Ethernet: it returns, leaves the clock, does what `LinkLearn.Learned` says, and
the rule takes the pair as `directLearn4` unless nothing changed. -/
def LearnStep (Ahead : ArrayLink → U64 → List LinkConfigEv → LinkCrossed → Prop) (s : ArrayLink) (t : U64)
    (l : List LinkConfigEv) (h : LinkCrossed) (address : U32) (mac : Std.Array U8 6#usize) : Prop :=
  ∃ held s', Link.learn Mem s address mac t .Yes .No = ok (held, s') ∧ s'.now = s.now ∧
    LinkLearn.Learned s t address mac s' ∧
    (Ahead s' t (l ++ [.directLearn4 address mac t]) h ∨ s' = s)

private theorem unchanged_of_rows {out : ArrayLink} {address : U32} {mac : Std.Array U8 6#usize}
    (learned : LinkLearn.Learned s t address mac out) (rows : out.neighbours = s.neighbours)
    (used : out.neighbours_used = s.neighbours_used) (hint : out.neighbour_hint = s.neighbour_hint) :
    out = s := by
  rw [learned.rest, rows, used, hint]

/-- Ethernet with IPv6. -/
theorem LinkClockRel.learn_step (rel : LinkClockRel c₀ s t l h) (address : U32) (mac : Std.Array U8 6#usize) :
    LearnStep (LinkClockRel c₀) s t l h address mac := by
  obtain ⟨cs, body⟩ := rel
  have facts := body.at_target
  have rows := LinkCoherent.of_stateInv facts.inv
  have table : LinkCoherent s ∧ Distinct s :=
    ⟨⟨rows.used_le, rows.tail_empty, rows.hint_valid⟩, facts.inv.nb_nodup⟩
  obtain ⟨held, out, ran, outcome⟩ := LinkLearn.learned_of_table table t address mac
  have same := outcome.rest
  have clock : out.now = s.now := by rw [same]
  refine ⟨held, out, ran, clock, outcome, ?_⟩
  rcases (stateInv_learn_neighbour4 facts.inv facts.cap_fresh.2 (learn_at_clock t ran)).2 with
    unchanged | inv
  · have rows := congrArg (fun x : ArrayLink => (x.neighbours, x.neighbours_used, x.neighbour_hint)) unchanged
    simp only [Prod.mk.injEq] at rows
    exact .inr (unchanged_of_rows outcome rows.1 rows.2.1 rows.2.2)
  · have step : LinkConfigStep c₀ cs (.directLearn4 address mac t)
        { cs with state := taughtState cs.state address mac t } := ⟨facts.inv.clock_eq.symm, rfl⟩
    have nd : out.nd = s.nd := by rw [same]
    have room : ResolutionCapacity s := facts.cap_fresh.1
    have after : ResolutionCapacity out := capacity_learned outcome room
    exact .inl ⟨_, by rw [clock]; exact body.clock_le, {
      runs := .snoc facts.runs step
      kept := kept_learn facts.runs facts.kept step
      typed := facts.typed.direct
      inv := inv
      solicit_at := solicitAtInv_of_rsFields (congrArg rsFields nd) facts.solicit_at
      cap_fresh := ⟨after, taught_fresh (s := s) facts.inv.clock_eq facts.inv.keep_ms_eq facts.inv.station_timeout facts.cap_fresh.2⟩
      quiet := facts.quiet
      ns_late := facts.ns_late
      quiet_next := facts.quiet_next }⟩

/-- Ethernet without IPv6: its invariant is that of a link with a larger MTU, and `learn` reads no MTU. -/
theorem DisabledV6EthClockRel.learn_step (rel : DisabledV6EthClockRel c₀ s t l h) (address : U32)
    (mac : Std.Array U8 6#usize) : LearnStep (DisabledV6EthClockRel c₀) s t l h address mac := by
  obtain ⟨early, cs, body⟩ := rel
  have inv := body.inv
  have rows := LinkCoherent.of_stateInv inv.shadow
  have table : LinkCoherent s ∧ Distinct s :=
    ⟨⟨rows.used_le, rows.tail_empty, rows.hint_valid⟩, inv.shadow.nb_nodup⟩
  obtain ⟨held, out, ran, outcome⟩ := LinkLearn.learned_of_table table t address mac
  have same := outcome.rest
  have clock : out.now = s.now := by rw [same]
  refine ⟨held, out, ran, clock, outcome, ?_⟩
  have shadowed := (learn_withMtu 1500#u32 _ _ _ _ _ _ _ _ (learn_at_clock t ran)).1
  rcases (stateInv_learn_neighbour4 inv.shadow inv.fresh shadowed).2 with unchanged | shadow
  · have rows := congrArg (fun x : ArrayLink => (x.neighbours, x.neighbours_used, x.neighbour_hint)) unchanged
    simp only [shadowLink, withMtu, Prod.mk.injEq] at rows
    exact .inr (unchanged_of_rows outcome rows.1 rows.2.1 rows.2.2)
  · have step : LinkConfigStep c₀ cs (.directLearn4 address mac t)
        { cs with state := taughtState cs.state address mac t } := ⟨inv.shadow.clock_eq.symm, rfl⟩
    have room : ResolutionCapacity out := capacity_learned outcome (show ResolutionCapacity s from inv.cap)
    have capacity : ResolutionCapacity (shadowLink { out with now := t }) := room
    have fresh := taught_fresh (s := s) (address := address) (mac := mac) inv.shadow.clock_eq
      inv.shadow.keep_ms_eq inv.shadow.station_timeout inv.fresh
    refine .inl ⟨by rw [clock]; exact early, _, {
      runs := .snoc body.runs step
      kept := kept_learn body.runs body.kept step
      typed := body.typed.direct
      inv := ?_ }⟩
    clear ran shadowed outcome clock room
    generalize out = o at same shadow capacity
    rw [same] at shadow capacity ⊢
    exact { inv with
      nd_empty := { inv.nd_empty with }
      shadow := shadow
      cap := capacity
      fresh := fresh }

end LinkLayerForm
