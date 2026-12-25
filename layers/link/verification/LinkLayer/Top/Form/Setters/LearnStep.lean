import LinkLayer.Step.DisabledV6Eth.Arrive
import LinkLayer.Lemmas.Arp.LearnClock
import LinkLayer.Lemmas.Arp.Clock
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

theorem arp_keeps_now {s out : ArrayLink} {now : U64} {packet : Slice U8}
    (ran : Link.arp Mem s now packet = ok out) : out.now = s.now :=
  clock_of_clockParts (arp_clockParts ran)

theorem learn_neighbour4_frame {s next : ArrayLink} {address : U32} {mac : Std.Array U8 6#usize}
    {now : U64} {merged : Bool} (ran : Link.learn Mem s address mac now .Yes .No = ok (merged, next)) :
    next = { s with
      neighbours := next.neighbours
      neighbours_used := next.neighbours_used
      neighbour_hint := next.neighbour_hint } :=
  ((LinkEffect.learn_effect Mem _ _ _ _ _ _ _ _).mp ran).frame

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
    | renewed _ at_ | recovered _ at_ | added _ _ at_ => exact one at_ rfl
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


/-- If the literal teaching changed the link, the pair it wrote is live at the caller's clock. -/
theorem taught_pair_held {out : ArrayLink} {address : U32} {mac : Std.Array U8 6#usize}
    (native : NeighbourLearned s t address mac out) (changed : out ≠ s)
    (keep : 0 < s.keep_ms.val) (clock : t.val < U64.max) :
    ArpEntryHasRow { out with now := t }
      (⟨0x0800, bytes4 address, mac.val.map _root_.Link.ofWire⟩, t.val) := by
  have until_ : t.val < (learnUntil t s.keep_ms).val := by
    rw [learnUntil, Library.u64_saturating_add_val]
    exact Nat.lt_min.mpr ⟨clock, by omega⟩
  have writtenHeld {index : Usize} {row : Neighbour} {next : ArrayLink}
      (written : NeighbourWritten s index row next)
      (resolved : row.kept = .Resolved) (live : t.val < row.until.val) (named : row.address = address) :
      ArpEntryHasRow { next with now := t }
        (⟨0x0800, bytes4 address, mac.val.map _root_.Link.ofWire⟩, t.val) := by
    refine ⟨row, ?_, resolved, live, congrArg bytes4 named⟩
    change row ∈ next.neighbours.val
    rw [written.rows]
    exact List.mem_of_getElem? (List.getElem?_set_self (by rw [nb_len_8]; exact written.place))
  cases native with
  | group _ | locked _ _ _ _ _ _ | full _ _ _ => exact (changed rfl).elim
  | merged _ _ resolved named _ _ written => exact writtenHeld written resolved until_ named
  | renewed _ _ _ _ _ written | recovered _ _ _ _ _ written | added _ _ _ written =>
    exact writtenHeld written rfl until_ rfl

/-- The native teaching result and the silent forget events of the rows it displaced. -/
def LearnStepWithForget (Ahead : ArrayLink → U64 → List LinkConfigEv → LinkCrossed → Prop)
    (s : ArrayLink) (t : U64) (l : List LinkConfigEv) (h : LinkCrossed)
    (address : U32) (mac : Std.Array U8 6#usize) : Prop :=
  ∃ held out events, Link.learn Mem s address mac t .Yes .No = ok (held, out) ∧ out.now = s.now ∧
    LinkLearn.Learned s t address mac out ∧
    (out = s ∧ events = [] ∨
      out ≠ s ∧ ∃ forgot : List _root_.Link.Calls.Ev,
        events = .directLearn4 address mac t :: forgot.map .normal ∧
        (∀ e ∈ forgot, ∃ entry, ArpEntryHasRow { s with now := t } entry ∧
          ¬ ArpEntryHasRow { out with now := t } entry ∧
          e = .station (.forget entry.1 entry.2)) ∧ Ahead out t (l ++ events) h) ∧
    (t.val < U64.max → LinkArpTableHeld c₀ { s with now := t } l →
      LinkArpTableHeld c₀ { out with now := t } (l ++ events)) ∧
    (LinkArpRequestsRecorded c₀ { s with now := t } l →
      LinkArpRequestsRecorded c₀ { out with now := t } (l ++ events))

private theorem taught_table_supported {out : ArrayLink} {cs : LinkConfigState}
    {address : U32} {mac : Std.Array U8 6#usize}
    (ran : Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀)
      (l ++ [.directLearn4 address mac t]) cs)
    (held : LinkArpTableHeld c₀ { s with now := t } l)
    (pair : ArpEntryHasRow { out with now := t }
      (⟨0x0800, bytes4 address, mac.val.map _root_.Link.ofWire⟩, t.val)) :
    ∀ entry ∈ cs.state.arp.table,
      ArpEntryHasRow { s with now := t } entry ∨ ArpEntryHasRow { out with now := t } entry := by
  obtain ⟨_, prefixRun, recorded⟩ := linkConfigRuns_taught_table ran
  intro entry member
  rw [recorded] at member
  rcases List.mem_append.mp member with old | learned
  · exact .inl (held.read prefixRun entry (List.mem_filter.mp old).1)
  · cases List.mem_singleton.mp learned
    exact .inr pair

private theorem taught_requests_recorded {out : ArrayLink} {cs : LinkConfigState}
    {address : U32} {mac : Std.Array U8 6#usize}
    (ran : Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀)
      (l ++ [.directLearn4 address mac t]) cs)
    (learned : NeighbourLearned s t address mac out)
    (requests : LinkArpRequestsRecorded c₀ { s with now := t } l) :
    LinkArpRequestsRecorded c₀ { out with now := t } (l ++ [.directLearn4 address mac t]) := by
  obtain ⟨prior, prefixRun, same⟩ := linkConfigRuns_taught_requests ran
  have kept : ArpRequestsRecorded out prior.state :=
    learned.requests_recorded (requests.read prefixRun)
  refine ⟨cs, ran, fun row member at_ asked => ?_⟩
  rw [same]
  exact kept row member at_ asked

private theorem LinkConfigRelBody.forget_displaced {before after : ArrayLink} {cs : LinkConfigState}
    (body : LinkConfigRelBody c₀ after l h cs) :
    ∃ forgot : List _root_.Link.Calls.Ev, LinkConfigRel c₀ after (l ++ forgot.map .normal) h ∧
      (∀ e ∈ forgot, ∃ entry, ArpEntryHasRow before entry ∧ ¬ ArpEntryHasRow after entry ∧
        e = .station (.forget entry.1 entry.2)) ∧
      (∀ entry ∈ cs.state.arp.table, ArpEntryHasRow before entry → ¬ ArpEntryHasRow after entry →
        .station (.forget entry.1 entry.2) ∈ forgot) ∧
      ((∀ entry ∈ cs.state.arp.table, ArpEntryHasRow before entry ∨ ArpEntryHasRow after entry) →
        LinkArpTableHeld c₀ after (l ++ forgot.map .normal)) ∧
      (LinkArpRequestsRecorded c₀ after l →
        LinkArpRequestsRecorded c₀ after (l ++ forgot.map .normal)) := by
  let c := effectiveConfig c₀ cs
  obtain ⟨events, record, ran, quiet, kept, frame, sub, remaining, _, forgot, complete⟩ :=
    body.inv.forget_entries (fun entry => ArpEntryHasRow before entry ∧ ¬ ArpEntryHasRow after entry)
      (fun _ _ removed => removed.2)
  have clock : record.arp.clock = cs.state.arp.clock := by rw [frame]
  have sameNd : record.nd = cs.state.nd := by rw [frame]
  have fresh : ∀ ea ∈ record.arp.table, record.arp.clock < ea.2 + c.station.timeout :=
    fun ea there => clock.symm ▸ body.cap_fresh.2 ea (sub.subset there)
  refine ⟨events, ⟨{ cs with state := record }, ?_⟩, ?_, fun entry member before after =>
    complete entry member ⟨before, after⟩, ?_, ?_⟩
  · refine {
      runs := linkConfigRuns_append_normal body.runs ran
      kept := ?_
      typed := body.typed.extend (fun e there => LinkLayerArp.typedFrame_of_silent (quiet e there).below_nil)
      inv := kept
      solicit_at := body.solicit_at
      cap_fresh := ⟨body.cap_fresh.1, fresh⟩
      quiet := ?_
      ns_late := ?_
      quiet_next := ?_ }
    · simpa only [List.append_nil] using
        linkConfigKept_extend_normal body.runs ran body.kept (xs := [])
          (by rw [List.flatMap_eq_nil_iff.mpr (fun e there => (quiet e there).below_nil)]; rfl)
          (by rw [List.flatMap_eq_nil_iff.mpr (fun e there => (quiet e there).above_nil)]; rfl)
          (by rw [List.flatMap_eq_nil_iff.mpr (fun e there => (quiet e there).up_nil)]; exact .nil)
          (by rw [List.flatMap_eq_nil_iff.mpr (fun e there => (quiet e there).down_nil)]; exact .nil)
    · intro a b
      rw [sameNd] at a b ⊢
      exact body.quiet a b
    · intro a
      rw [sameNd] at a ⊢
      exact body.ns_late a
    · intro a
      rw [sameNd] at a ⊢
      exact body.quiet_next a
  · intro ev there
    obtain ⟨entry, _, removed, rfl⟩ := forgot ev there
    exact ⟨entry, removed.1, removed.2, rfl⟩
  · intro prior
    refine ⟨{ cs with state := record }, linkConfigRuns_append_normal body.runs ran, ?_⟩
    intro entry member
    rcases prior entry (sub.subset member) with wasHeld | hasRow
    · exact Classical.byContradiction (fun missing => remaining entry member ⟨wasHeld, missing⟩)
    · exact hasRow
  · intro prior
    have same : record.arp.asked = cs.state.arp.asked := by rw [frame]
    refine ⟨{ cs with state := record }, linkConfigRuns_append_normal body.runs ran, fun row member at_ asked => ?_⟩
    rw [same]
    exact prior.read body.runs row member at_ asked

/-- An Ethernet teaching records the pairs displaced by the native write. -/
theorem LinkClockRel.learn_step_with_forget (rel : LinkClockRel c₀ s t l h)
    (address : U32) (mac : Std.Array U8 6#usize) :
    LearnStepWithForget (c₀ := c₀) (LinkClockRel c₀) s t l h address mac := by
  have prior := rel.choose_spec.at_target.inv
  obtain ⟨held, out, ran, clock, native, taught | same⟩ := rel.learn_step address mac
  · by_cases equal : out = s
    · exact ⟨held, out, [], ran, clock, native, .inl ⟨equal, rfl⟩, fun _ recorded => by
        simpa [equal] using recorded, fun requests => by simpa [equal] using requests⟩
    · obtain ⟨_, typed⟩ := taught
      obtain ⟨forgot, updated, lost, _, complete, keepRequests⟩ := typed.at_target.forget_displaced (before := { s with now := t })
      have exactLog : l ++ .directLearn4 address mac t :: forgot.map .normal =
          (l ++ [.directLearn4 address mac t]) ++ forgot.map .normal := by
        rw [List.append_assoc]; rfl
      refine ⟨held, out, .directLearn4 address mac t :: forgot.map .normal,
        ran, clock, native, .inr ⟨equal, forgot, rfl, lost, ?_⟩, ?_, ?_⟩
      · rw [exactLog]
        exact ⟨_, typed.clock_le, updated.choose_spec⟩
      · intro withinClock recorded
        rw [exactLog]
        have rows := LinkCoherent.of_stateInv prior
        have table : LinkCoherent s ∧ Distinct s :=
          ⟨⟨rows.used_le, rows.tail_empty, rows.hint_valid⟩, prior.nb_nodup⟩
        have kept : 0 < s.keep_ms.val := by
          have keepEq : s.keep_ms = KEEP_MS := prior.keep_ms_eq
          rw [keepEq, keep_ms_eq]
          decide
        exact complete (taught_table_supported typed.at_target.runs recorded
          (taught_pair_held (neighbourLearned_of_run table ran) equal kept withinClock))
      · intro requests
        rw [exactLog]
        have rows := LinkCoherent.of_stateInv prior
        have table : LinkCoherent s ∧ Distinct s :=
          ⟨⟨rows.used_le, rows.tail_empty, rows.hint_valid⟩, prior.nb_nodup⟩
        exact keepRequests (taught_requests_recorded typed.at_target.runs (neighbourLearned_of_run table ran) requests)
  · exact ⟨held, out, [], ran, clock, native, .inl ⟨same, rfl⟩, fun _ recorded => by
      simpa [same] using recorded, fun requests => by simpa [same] using requests⟩


private theorem DisabledV6EthConfigRelBody.forget_displaced {before after : ArrayLink} {cs : LinkConfigState}
    (body : DisabledV6EthConfigRelBody c₀ after l h cs) :
    ∃ forgot : List _root_.Link.Calls.Ev, DisabledV6EthConfigRel c₀ after (l ++ forgot.map .normal) h ∧
      (∀ e ∈ forgot, ∃ entry, ArpEntryHasRow before entry ∧ ¬ ArpEntryHasRow after entry ∧
        e = .station (.forget entry.1 entry.2)) ∧
      (∀ entry ∈ cs.state.arp.table, ArpEntryHasRow before entry → ¬ ArpEntryHasRow after entry →
        .station (.forget entry.1 entry.2) ∈ forgot) ∧
      ((∀ entry ∈ cs.state.arp.table, ArpEntryHasRow before entry ∨ ArpEntryHasRow after entry) →
        LinkArpTableHeld c₀ after (l ++ forgot.map .normal)) ∧
      (LinkArpRequestsRecorded c₀ after l →
        LinkArpRequestsRecorded c₀ after (l ++ forgot.map .normal)) := by
  let c := effectiveConfig c₀ cs
  have inv := body.inv
  obtain ⟨forgot, recordSh, forgetRun, _, recordInv, _, sub, remaining, _, lost, complete⟩ :=
    inv.shadow.forget_entries (fun entry => ArpEntryHasRow before entry ∧ ¬ ArpEntryHasRow after entry)
      (fun _ _ removed => removed.2)
  obtain ⟨table, tableSh, ran⟩ := project_forget_runs (c := c) inv.shadow.bareIp_false forgetRun
    (fun e member => by
      obtain ⟨entry, _, _, rfl⟩ := lost e member
      exact ⟨entry.1, entry.2, rfl⟩)
  let record : _root_.Link.Calls.State := { cs.state with arp := { cs.state.arp with table } }
  have updated : DisabledV6EthInv c after record := by
    have shadow : shadowState record = recordSh := tableSh.symm
    refine { inv with nd_empty := { inv.nd_empty with }, shadow := ?_, fresh := ?_ }
    · rw [shadow]
      exact recordInv
    · intro ea member
      apply inv.fresh ea
      apply sub.subset
      rw [tableSh]
      exact member
  refine ⟨forgot, ⟨{ cs with state := record }, ?_⟩, ?_, fun entry member prior after =>
    complete entry member ⟨prior, after⟩, ?_, ?_⟩
  · have quiet : ∀ e ∈ forgot, LinkSilentUntimed c e := by
      intro e member
      obtain ⟨entry, _, _, rfl⟩ := lost e member
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have below := List.flatMap_eq_nil_iff.mpr (fun e member => (quiet e member).below_nil)
    have above := List.flatMap_eq_nil_iff.mpr (fun e member => (quiet e member).above_nil)
    have up := List.flatMap_eq_nil_iff.mpr (fun e member => (quiet e member).up_nil)
    have down := List.flatMap_eq_nil_iff.mpr (fun e member => (quiet e member).down_nil)
    simpa only [List.append_nil] using body.extend_normal ran (xs := [])
      (by rw [below]; rfl) (by rw [above]; rfl) (by rw [up]; exact .nil) (by rw [down]; exact .nil) updated
  · intro e member
    obtain ⟨entry, _, removed, actual⟩ := lost e member
    exact ⟨entry, removed.1, removed.2, actual⟩
  · intro prior
    refine ⟨{ cs with state := record }, linkConfigRuns_append_normal body.runs ran, ?_⟩
    intro entry member
    have shadowMember : entry ∈ recordSh.arp.table := by rw [tableSh]; exact member
    rcases prior entry (sub.subset shadowMember) with wasHeld | hasRow
    · exact Classical.byContradiction (fun missing => remaining entry shadowMember ⟨wasHeld, missing⟩)
    · exact hasRow
  · intro prior
    have same : record.arp.asked = cs.state.arp.asked := rfl
    refine ⟨{ cs with state := record }, linkConfigRuns_append_normal body.runs ran, fun row member at_ asked => ?_⟩
    rw [same]
    exact prior.read body.runs row member at_ asked

/-- Ethernet without IPv6 records the same displacement at its actual teaching clock. -/
theorem DisabledV6EthClockRel.learn_step_with_forget (rel : DisabledV6EthClockRel c₀ s t l h)
    (address : U32) (mac : Std.Array U8 6#usize) :
    LearnStepWithForget (c₀ := c₀) (DisabledV6EthClockRel c₀) s t l h address mac := by
  have prior := rel.at_target.choose_spec.inv.shadow
  obtain ⟨held, out, ran, clock, native, taught | same⟩ := rel.learn_step address mac
  · by_cases equal : out = s
    · exact ⟨held, out, [], ran, clock, native, .inl ⟨equal, rfl⟩, fun _ recorded => by
        simpa [equal] using recorded, fun requests => by simpa [equal] using requests⟩
    · obtain ⟨early, _, typed⟩ := taught
      obtain ⟨forgot, updated, lost, _, complete, keepRequests⟩ := typed.forget_displaced (before := { s with now := t })
      have exactLog : l ++ .directLearn4 address mac t :: forgot.map .normal =
          (l ++ [.directLearn4 address mac t]) ++ forgot.map .normal := by
        rw [List.append_assoc]; rfl
      refine ⟨held, out, .directLearn4 address mac t :: forgot.map .normal,
        ran, clock, native, .inr ⟨equal, forgot, rfl, lost, ?_⟩, ?_, ?_⟩
      · rw [exactLog]
        exact ⟨early, updated⟩
      · intro withinClock recorded
        rw [exactLog]
        have rows := LinkCoherent.of_stateInv prior
        have table : LinkCoherent s ∧ Distinct s :=
          ⟨⟨rows.used_le, rows.tail_empty, rows.hint_valid⟩, prior.nb_nodup⟩
        have kept : 0 < s.keep_ms.val := by
          have keepEq : s.keep_ms = KEEP_MS := prior.keep_ms_eq
          rw [keepEq, keep_ms_eq]
          decide
        exact complete (taught_table_supported typed.runs recorded
          (taught_pair_held (neighbourLearned_of_run table ran) equal kept withinClock))
      · intro requests
        rw [exactLog]
        have rows := LinkCoherent.of_stateInv prior
        have table : LinkCoherent s ∧ Distinct s :=
          ⟨⟨rows.used_le, rows.tail_empty, rows.hint_valid⟩, prior.nb_nodup⟩
        exact keepRequests (taught_requests_recorded typed.runs (neighbourLearned_of_run table ran) requests)
  · exact ⟨held, out, [], ran, clock, native, .inl ⟨same, rfl⟩, fun _ recorded => by
      simpa [same] using recorded, fun requests => by simpa [same] using requests⟩

/-- A broadcast update keeps its actual setting event and adds the silent losses at that call. -/
def SetIpv4BroadcastsWithForget (Ahead : ArrayLink → U64 → List LinkConfigEv → LinkCrossed → Prop)
    (s : ArrayLink) (t : U64) (l : List LinkConfigEv) (h : LinkCrossed) (addresses : Slice U32) : Prop :=
  ∃ (out : ArrayLink) (forgot : List _root_.Link.Calls.Ev),
    Link.set_ipv4_broadcasts Mem s addresses = ok out ∧ out.now = s.now ∧
    Ahead out t ((l ++ [.directSetIpv4Broadcasts
      ((addresses.val.take (min s.broadcasts_capacity.val 4)).map bytes4)]) ++ forgot.map .normal) h ∧
    (∀ e ∈ forgot, ∃ entry, ArpEntryHasRow { s with now := t } entry ∧
      ¬ ArpEntryHasRow { out with now := t } entry ∧ e = .station (.forget entry.1 entry.2)) ∧
    (LinkArpTableHeld c₀ { s with now := t } l →
      LinkArpTableHeld c₀ { out with now := t }
        ((l ++ [.directSetIpv4Broadcasts
          ((addresses.val.take (min s.broadcasts_capacity.val 4)).map bytes4)]) ++ forgot.map .normal)) ∧
    (LinkArpRequestsRecorded c₀ { s with now := t } l →
      LinkArpRequestsRecorded c₀ { out with now := t }
        ((l ++ [.directSetIpv4Broadcasts
          ((addresses.val.take (min s.broadcasts_capacity.val 4)).map bytes4)]) ++ forgot.map .normal))

/-- The Ethernet broadcast-setting step also records the live pairs it removes. -/
theorem LinkClockRel.set_ipv4_broadcasts_with_forget (rel : LinkClockRel c₀ s t l h)
    (spaced : s.now.val < t.val → EmptySpaced s) (addresses : Slice U32) :
    SetIpv4BroadcastsWithForget (c₀ := c₀) (LinkClockRel c₀) s t l h addresses := by
  obtain ⟨out, native, clock, _, returned⟩ := rel.set_ipv4_broadcasts_step spaced addresses
  obtain ⟨forgot, updated, loss, _, complete, keepRequests⟩ :=
    returned.at_target.forget_displaced (before := { s with now := t })
  refine ⟨out, forgot, native, clock, ⟨_, returned.clock_le, updated.choose_spec⟩, loss, (fun held => complete ?_), ?_⟩
  · obtain ⟨before, prefixRun, table⟩ := linkConfigRuns_broadcasts_table returned.at_target.runs
    intro entry member
    rw [table] at member
    exact .inl (held.read prefixRun entry member)
  · intro prior
    obtain ⟨_, earlier, asked⟩ := linkConfigRuns_broadcasts_requests returned.at_target.runs
    have requests := set_ipv4_broadcasts_keeps_requests native (prior.read earlier)
    apply keepRequests
    refine ⟨_, returned.at_target.runs, fun row member time stamp => ?_⟩
    rw [asked]
    exact requests row member time stamp

/-- Ethernet without IPv6 records the same removals at the reached clock. -/
theorem DisabledV6EthClockRel.set_ipv4_broadcasts_with_forget (rel : DisabledV6EthClockRel c₀ s t l h)
    (spaced : s.now.val < t.val → EmptySpaced s) (addresses : Slice U32) :
    SetIpv4BroadcastsWithForget (c₀ := c₀) (DisabledV6EthClockRel c₀) s t l h addresses := by
  obtain ⟨out, native, returned, clock⟩ := rel.set_ipv4_broadcasts_step spaced addresses
  obtain ⟨early, _, body⟩ := returned
  obtain ⟨forgot, updated, loss, _, complete, keepRequests⟩ :=
    body.forget_displaced (before := { s with now := t })
  refine ⟨out, forgot, native, clock, ⟨early, updated⟩, loss, (fun held => complete ?_), ?_⟩
  · obtain ⟨before, prefixRun, table⟩ := linkConfigRuns_broadcasts_table body.runs
    intro entry member
    rw [table] at member
    exact .inl (held.read prefixRun entry member)
  · intro prior
    obtain ⟨_, earlier, asked⟩ := linkConfigRuns_broadcasts_requests body.runs
    have requests := set_ipv4_broadcasts_keeps_requests native (prior.read earlier)
    apply keepRequests
    refine ⟨_, body.runs, fun row member time stamp => ?_⟩
    rw [asked]
    exact requests row member time stamp

end LinkLayerForm
