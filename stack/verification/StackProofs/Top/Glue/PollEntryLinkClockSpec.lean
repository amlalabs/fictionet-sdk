import StackProofs.Top.Glue.PollEntryLinkClockNative
import LinkLayer.Lemmas.NoHangs.PrepareNone
import LinkLayer.Step.Nd.Bridge.Arrive
import LinkLayer.Top.Deps.Calls
import FictionetStack.Groups.facade_MAX_INSTANT_MS

/-! # Two-clock Link configuration relation and native recovery receipts

Imports `PollEntryLinkClockNative` (re-exporting the pure native `.now`-commutation
laws, `BareIp`/`DisabledV6Eth` scope lemmas, and the `U64.max` unrecoverable trace)
and proves:
1. `callNow_eq_of_le_max_instant_ms`: any real poll clock bounded by
   `facade.MAX_INSTANT_MS` is strictly below `U64.max` and fixed by `Machines.callNow`.
2. `LinkClockRelBody` / `LinkClockRel`: weakest changed Link relation during the
   `link.now ≤ targetClock` interval after future-clock `request6` calls. Keeps
   both real clocks (`s.now` = unmodified native Link clock, `targetClock` =
   configuration/stack clock), effective station identity (`effectiveConfig c₀ cs`),
   and pending ARP/DAD/ND reports in exact FIFO order; all replay execution runs
   strictly on the unmodified native state.
3. Direct configuration steps (`address4_step`, `set_ipv4_broadcasts_step`,
   `request6_step`, `request6_withdraw_step`, `applyLinkRoutesCall_step`) under
   `LinkClockRel` without `last_now = link.now` and with zero dummy Link clock
   advancement.
4. Next native receipts recovering original `LinkConfigRel` / `StateInv`
   (`recover_by_advance`, `pull_step`, `tentative_install_forces_pull_recovery`,
   `arrive_recovers`, `prepare_recovers_stateInv`), plus `advance_below_target_keeps`
   and `refused_step` characterizing the exact supported boundary before recovery. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link
open Machines Machines.Calls
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerNdCore LinkLayerNdBridge LinkDriven LinkEffect

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

/-! ## Section 1: `MAX_INSTANT_MS` bound, `LinkClockRel`, and silent RFC tick -/

/-- Any real poll clock bounded by `facade.MAX_INSTANT_MS` is strictly below
`U64.max`, so `Machines.callNow` keeps it verbatim and discharges the `U64.max`
exclusion for native Link clock recovery. -/
theorem callNow_eq_of_le_max_instant_ms {t : U64} (hle : t ≤ facade.MAX_INSTANT_MS) :
    t.val < U64.max ∧ Machines.callNow t = t := by
  have hlt : t.val < U64.max := by
    have h1 : t.val ≤ facade.MAX_INSTANT_MS.val := hle
    have h2 : facade.MAX_INSTANT_MS.val = 9223372036854775 := by
      unfold facade.MAX_INSTANT_MS; decide
    rw [LinkLayerState.u64_max_nat]
    omega
  refine ⟨hlt, UScalar.eq_of_val_eq ?_⟩
  rw [Machines.callNow_val]
  omega

/-- Witnessed body of the weakest changed Link relation during the
`s.now ≤ targetClock` interval after future-clock `request6` configuration calls.
Carries both real clocks (`s.now` = unmodified native Link clock, `targetClock` =
configuration/stack clock), effective station identity (`effectiveConfig c₀ cs`),
and pending ARP/DAD/ND reports in exact FIFO order. -/
structure LinkClockRelBody (c₀ : _root_.Link.Calls.Config)
    (s : StackDriven.LinkState) (targetClock : U64)
    (l : List LinkConfigEv) (h : LinkCrossed) (cs : LinkConfigState) : Prop where
  clock_le : s.now.val ≤ targetClock.val
  at_target : LinkConfigRelBody c₀ { s with now := targetClock } l h cs

/-- Two-clock evolving Link relation over `linkConfigRfc c₀` during `s.now ≤ targetClock`. -/
def LinkClockRel (c₀ : _root_.Link.Calls.Config)
    (s : StackDriven.LinkState) (targetClock : U64)
    (l : List LinkConfigEv) (h : LinkCrossed) : Prop :=
  ∃ cs : LinkConfigState, LinkClockRelBody c₀ s targetClock l h cs

/-- Zero-loss lift of `LinkConfigRel` into `LinkClockRel` at `targetClock := s.now`. -/
theorem LinkClockRel.of_linkConfigRel {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkConfigRel c₀ s l h) :
    LinkClockRel c₀ s s.now l h := by
  obtain ⟨cs, body⟩ := rel
  exact ⟨cs, ⟨le_refl _, by cases s; exact body⟩⟩

/-- Exact collapse back to original `LinkConfigRel` once native `s.now` reaches `targetClock`. -/
theorem LinkClockRel.to_linkConfigRel {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {targetClock : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h) (heq : s.now = targetClock) :
    LinkConfigRel c₀ s l h := by
  obtain ⟨cs, body⟩ := rel
  have hst : ({ s with now := targetClock } : StackDriven.LinkState) = s := by
    cases s; simp only at heq; subst heq; rfl
  exact ⟨cs, hst ▸ body.at_target⟩

/-- Pending Link-to-IP reports in `s.owed_up` agree in exact FIFO order with
`cs.state.nd.owedUp` throughout the `s.now ≤ targetClock` interval. -/
theorem LinkClockRel.pending_reports_eq {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {targetClock : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    {cs : LinkConfigState} (body : LinkClockRelBody c₀ s targetClock l h cs) :
    cs.state.nd.owedUp = (linkPendingReports s).map readOwedUp := by
  simpa [linkPendingReports] using LinkConfigRel.pending_reports_eq body.at_target

/-- Silent RFC clock advancement for `LinkConfigRel` from `s.now` to any
`targetClock` with `s.now.val ≤ targetClock.val` (via `.tick` and
`flush_expired_clean`, leaving `h` verbatim). -/
theorem LinkConfigRel.tick_to {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {targetClock : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkConfigRel c₀ s l h) (hle : s.now.val ≤ targetClock.val) :
    ∃ es_tick : List _root_.Link.Calls.Ev,
      LinkConfigRel c₀ { s with now := targetClock } (l ++ es_tick.map LinkConfigEv.normal) h := by
  obtain ⟨cs, body⟩ := rel
  let c := effectiveConfig c₀ cs
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c cs.state.nd targetClock.val
  let q1 : _root_.Link.Calls.State :=
    { cs.state.at targetClock.val with nd := { cs.state.nd with missedDeadline := m } }
  have hstep : _root_.Link.Calls.Step c cs.state (.tick targetClock.val) q1 :=
    ⟨by rw [body.inv.clock_eq]; exact hle, m, hm, rfl⟩
  have hinv1 : StateInv c { s with now := targetClock } q1 :=
    (body.inv.tick targetClock hle).with_missedDeadline m (fun hmd => hm.mpr (Or.inl hmd))
  have hclean : LinkLayerTop.CleanAt c s cs.state targetClock.val →
      LinkLayerTop.CleanAt c { s with now := targetClock } q1 targetClock.val := by
    intro hcl
    have hm_f : m = false := by
      cases hm_val : m with
      | false => rfl
      | true =>
        exfalso
        rcases hm.mp hm_val with h1 | h2
        · rw [hcl.1] at h1; cases h1
        · exact hcl.2.1 h2
    exact cleanAt_of_not_overdue hinv1 (le_refl _) hm_f
      (by change ¬ cs.state.nd.Overdue c targetClock.val; exact hcl.2.1)
  obtain ⟨es_all, qf, body'⟩ :=
    body.normal_extend (xs := []) (runs_single hstep)
      (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, Machines.Calls.tookBelow])
      (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, Machines.Calls.tookAbove])
      (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, Machines.Calls.ups])
      (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, Machines.Calls.downs])
      hinv1 body.solicit_at body.cap_fresh.1 hle
      (fun e he _ hc => by simp at he; subst he; cases hc) hclean
  exact ⟨es_all, { cs with state := qf }, by simpa using body'⟩

/-! ## Section 2: Direct configuration steps under `LinkClockRel` -/

/-- Direct `Link.address4` under `LinkClockRel`: executes on native `s`, keeps
`s'.now = s.now`, keeps `targetClock`, and leaves `h` unchanged. -/
theorem LinkClockRel.address4_step {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {targetClock : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h) (rq : fictionet_interface_packets.Address4Request) :
    ∃ s', Link.address4 StackEffect.Tx.linkMem s rq = ok s' ∧ s'.now = s.now ∧
      LinkClockRel c₀ s' targetClock (l ++ [.directAddress4 (readAddress4Request rq)]) h := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨s_t', hrun_t, cs', body'⟩ := LinkConfigRel.address4_step ⟨cs, body.at_target⟩ rq
  obtain ⟨s', hrun, rfl⟩ := (link_address4_with_now s targetClock rq s_t').mp hrun_t
  have hnow : s'.now = s.now := (LinkEffect.address4_keeps_parts StackEffect.Tx.linkMem hrun).now
  exact ⟨s', hrun, hnow, cs', ⟨hnow.symm ▸ body.clock_le, body'⟩⟩

/-- Direct `Link.set_ipv4_broadcasts` under `LinkClockRel`: executes on native `s`,
keeps `s'.now = s.now`, keeps `targetClock`, and leaves `h` unchanged. Without `spaced`
it is false (`PollEntryLinkClockUnspaced`). -/
theorem LinkClockRel.set_ipv4_broadcasts_step {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {targetClock : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h)
    (spaced : s.now.val < targetClock.val → EmptySpaced s) (bs : Slice U32) :
    ∃ s', Link.set_ipv4_broadcasts StackEffect.Tx.linkMem s bs = ok s' ∧ s'.now = s.now ∧
      LinkClockRel c₀ s' targetClock
        (l ++ [.directSetIpv4Broadcasts ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4)]) h := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨s', hrun, cs', body'⟩ := LinkConfigRel.set_ipv4_broadcasts_step_at (clock := s.now)
    ⟨cs, body.at_target⟩ body.clock_le spaced bs
  have hnow : s'.now = s.now := (set_ipv4_broadcasts_keeps hrun).1.2.1
  exact ⟨s', hrun, hnow, cs', ⟨hnow.symm ▸ body.clock_le, body'⟩⟩

/-- Direct `discovery.Link.request` at ANY `reqNow` with `targetClock.val ≤ reqNow.val`
under `LinkClockRel`: executes natively on unmodified `s` with `s'.now = s.now`
(zero dummy Link clock advancement), updating `targetClock` to `reqNow`, preserving
FIFO report order and leaving `h` unchanged. -/
theorem LinkClockRel.request6_step {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {targetClock reqNow : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h) (hle : targetClock.val ≤ reqNow.val)
    (rq : fictionet_interface_packets.AddressRequest) :
    ∃ (s' : StackDriven.LinkState) (own' : _) (reports : _) (es_tick : List _root_.Link.Calls.Ev),
      discovery.Link.request StackEffect.Tx.linkMem s reqNow rq = ok s' ∧ s'.now = s.now ∧
      LinkClockRel c₀ s' reqNow
        (l ++ es_tick.map LinkConfigEv.normal ++ [.directRequest6 reqNow.val (readAddressRequest rq) own' reports]) h := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨es_tick, hrel_tick⟩ := LinkConfigRel.tick_to ⟨cs, body.at_target⟩ (by exact hle)
  have h_eta : ({ { s with now := targetClock } with now := reqNow } : StackDriven.LinkState) =
      { s with now := reqNow } := rfl
  rw [h_eta] at hrel_tick
  obtain ⟨s_t', own', reports, hrun_t, cs', body'⟩ := LinkConfigRel.request6_step hrel_tick rq
  obtain ⟨s', hrun, rfl⟩ := (link_request6_with_now s reqNow reqNow rq s_t'
    body.at_target.inv.own_len_le body.at_target.inv.owed_start_lt body.at_target.inv.owed_len_le).mp hrun_t
  have hnow : s'.now = s.now := (request6_keeps hrun).1.2.1
  exact ⟨s', own', reports, es_tick, hrun, hnow, cs', ⟨by rw [hnow]; exact Nat.le_trans body.clock_le hle, body'⟩⟩

/-- Direct `discovery.Link.request` withdraw under `LinkClockRel` at arbitrary
`reqNow` with zero clock bound. -/
theorem LinkClockRel.request6_withdraw_step {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {targetClock reqNow : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h) (addr : U128) :
    ∃ s' own' reports,
      discovery.Link.request StackEffect.Tx.linkMem s reqNow (.Withdraw addr) = ok s' ∧
      s'.now = s.now ∧
      LinkClockRel c₀ s' targetClock
        (l ++ [.directRequest6 targetClock.val (.withdraw (bytes16 addr)) own' reports]) h := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨s_t', own', reports, hrun_t, cs', body'⟩ :=
    LinkConfigRel.request6_step ⟨cs, body.at_target⟩ (.Withdraw addr)
  rw [request6_withdraw_ignores_now _ targetClock reqNow addr] at hrun_t
  obtain ⟨s', hrun, rfl⟩ := (link_request6_with_now s targetClock reqNow (.Withdraw addr) s_t'
    body.at_target.inv.own_len_le body.at_target.inv.owed_start_lt body.at_target.inv.owed_len_le).mp hrun_t
  have hnow : s'.now = s.now := (request6_keeps hrun).1.2.1
  exact ⟨s', own', reports, hrun, hnow, cs', ⟨hnow.symm ▸ body.clock_le, body'⟩⟩

/-- Unified `applyLinkRoutesCall` step under `LinkClockRel`: requires only
`targetClock.val ≤ reqNow.val` on `.request6 reqNow (.Install ...)` and zero
clock premise on `address4`, `setIpv4Broadcasts`, and `.request6 _ (.Withdraw _)`.
Without `spaced` it is false (`PollEntryLinkClockUnspaced`). -/
theorem LinkClockRel.applyLinkRoutesCall_step {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {targetClock : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h)
    (spaced : s.now.val < targetClock.val → EmptySpaced s) (lc : LinkRoutesCall)
    (hmono : match lc with
      | .request6 reqNow (.Install _ _ _ _) => targetClock.val ≤ reqNow.val
      | _ => True) :
    let nextTarget : U64 := match lc with
      | .request6 reqNow (.Install _ _ _ _) => reqNow
      | _ => targetClock
    ∃ s' es, applyLinkRoutesCall s lc = ok s' ∧ s'.now = s.now ∧
      LinkClockRel c₀ s' nextTarget (l ++ es) h := by
  cases lc with
  | address4 rq =>
    obtain ⟨s', hrun, hnow, hrel'⟩ := rel.address4_step rq
    exact ⟨s', _, hrun, hnow, hrel'⟩
  | setIpv4Broadcasts bs =>
    obtain ⟨s', hrun, hnow, hrel'⟩ := rel.set_ipv4_broadcasts_step spaced bs
    exact ⟨s', _, hrun, hnow, hrel'⟩
  | request6 reqNow rq =>
    cases rq with
    | Install a anyc pref val =>
      obtain ⟨s', _, _, es_t, hrun, hnow, hrel'⟩ := rel.request6_step hmono (.Install a anyc pref val)
      exact ⟨s', _, hrun, hnow, by simpa [List.append_assoc] using hrel'⟩
    | Withdraw a =>
      obtain ⟨s', _, _, hrun, hnow, hrel'⟩ := rel.request6_withdraw_step (reqNow := reqNow) a
      exact ⟨s', _, hrun, hnow, hrel'⟩

/-! ## Section 3: Next native receipts recovering `LinkConfigRel` / `StateInv` -/

private theorem link_advance_agrees_with_target
    {s : StackDriven.LinkState} {targetClock pollNow : U64}
    (hle : s.now.val ≤ targetClock.val)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val) :
    LinkEffect.advancedLink s pollNow = { s with now := Machines.callNow pollNow } ∧
    LinkEffect.advancedLink { s with now := targetClock } pollNow = { s with now := Machines.callNow pollNow } ∧
    Link.advance StackEffect.Tx.linkMem s pollNow = ok { s with now := Machines.callNow pollNow } ∧
    Link.advance StackEffect.Tx.linkMem s pollNow =
      Link.advance StackEffect.Tx.linkMem { s with now := targetClock } pollNow := by
  have h1 : LinkEffect.advancedNow s.now pollNow = Machines.callNow pollNow := by
    apply UScalar.eq_of_val_eq
    rw [LinkEffect.advancedNow_val, ← Machines.callNow_val]; omega
  have h2 : LinkEffect.advancedNow targetClock pollNow = Machines.callNow pollNow := by
    apply UScalar.eq_of_val_eq
    rw [LinkEffect.advancedNow_val, ← Machines.callNow_val]; omega
  have ha1 : LinkEffect.advancedLink s pollNow = { s with now := Machines.callNow pollNow } := by
    simp only [LinkEffect.advancedLink, h1]
  have ha2 : LinkEffect.advancedLink { s with now := targetClock } pollNow =
      { s with now := Machines.callNow pollNow } := by
    simp only [LinkEffect.advancedLink, h2]
  refine ⟨ha1, ha2, ?_, ?_⟩
  · rw [LinkEffect.advance_eq, ha1]
  · rw [LinkEffect.advance_eq, LinkEffect.advance_eq, ha1, ha2]

/-- **Idle/no-frame recovery (`tx.Stack.prepare_lower` else-branch):** native
`Link.advance linkMem s pollNow` recovers full original `LinkConfigRel` (and
`StateInv`) directly on `s'` whenever `targetClock.val ≤ (Machines.callNow pollNow).val`
(automatically satisfied for `targetClock ≤ pollNow` and `targetClock ≤ facade.MAX_INSTANT_MS`). -/
theorem LinkClockRel.recover_by_advance {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {targetClock pollNow : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val) :
    ∃ (s' : StackDriven.LinkState) (es : List _root_.Link.Calls.Ev),
      Link.advance StackEffect.Tx.linkMem s pollNow = ok s' ∧
      s'.now = Machines.callNow pollNow ∧
      LinkConfigRel c₀ s' (l ++ es.map LinkConfigEv.normal) h := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨-, -, hadv, -⟩ := link_advance_agrees_with_target body.clock_le hreach
  obtain ⟨es, hrel'⟩ := LinkConfigRel.tick_to ⟨cs, body.at_target⟩ (by exact hreach)
  exact ⟨{ s with now := Machines.callNow pollNow }, es, hadv, rfl, hrel'⟩

/-- **Supported boundary before recovery:** when `(Machines.callNow pollNow).val < targetClock.val`,
native `Link.advance` advances `s.now` without reaching `targetClock`, preserving
`LinkClockRel c₀ s' targetClock l h` verbatim. -/
theorem LinkClockRel.advance_below_target_keeps {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {targetClock pollNow : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h)
    (hbelow : (Machines.callNow pollNow).val < targetClock.val) :
    ∃ s', Link.advance StackEffect.Tx.linkMem s pollNow = ok s' ∧
      s'.now = LinkEffect.advancedNow s.now pollNow ∧
      LinkClockRel c₀ s' targetClock l h := by
  obtain ⟨cs, body⟩ := rel
  have hadv := LinkEffect.advance_eq StackEffect.Tx.linkMem s pollNow
  have hle' : (LinkEffect.advancedNow s.now pollNow).val ≤ targetClock.val := by
    rw [LinkEffect.advancedNow_val, ← Machines.callNow_val]; have := body.clock_le; omega
  exact ⟨LinkEffect.advancedLink s pollNow, hadv, rfl, cs, ⟨hle', body.at_target⟩⟩

/-- **Next native `linkTakes.pull` receipt (including idle/no-frame `pull_phase`):**
at any `pollNow` with `targetClock.val ≤ (Machines.callNow pollNow).val`, actual
`linkTakes.pull s pollNow` preserves exact `Pulled` outcomes and FIFO report order:
- on the slow path (`¬ (s.owed_up_len = 0#usize ∧ pollNow < s.due ∧ pollNow < s.arp_due)`),
  it immediately recovers FULL original `LinkConfigRel` (and `StateInv`) and strictly
  lowers `pullsLeft`;
- on the fast path (`s.owed_up_len = 0#usize ∧ pollNow < s.due ∧ pollNow < s.arp_due`),
  it returns `(.Nothing, s)` untouched and preserves `LinkClockRel`. -/
theorem LinkClockRel.pull_step {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {targetClock pollNow : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val) :
    ∃ p s' es, StackDriven.Prepare.linkTakes.pull s pollNow = ok (p, s') ∧
      (p = .Nothing ∨ ∃ x, p = .Up x) ∧
      ((s.owed_up_len = 0#usize ∧ pollNow < s.due ∧ pollNow < s.arp_due ∧
          p = .Nothing ∧ s' = s ∧ es = [] ∧ LinkClockRel c₀ s targetClock l h) ∨
       (¬ (s.owed_up_len = 0#usize ∧ pollNow < s.due ∧ pollNow < s.arp_due) ∧
          LinkConfigRel c₀ s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
          (∀ x, p = .Up x → pullsLeft pollNow s' < pullsLeft pollNow s))) := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨ha1, ha2, -, hadvEq⟩ := link_advance_agrees_with_target body.clock_le hreach
  by_cases hfast : s.owed_up_len = 0#usize ∧ pollNow < s.due ∧ pollNow < s.arp_due
  · have hcond : ((s.owed_up_len = 0#usize) && (pollNow < s.due) && (pollNow < s.arp_due)) = true := by
      simp [hfast.1, hfast.2.1, hfast.2.2]
    refine ⟨.Nothing, s, [], ?_, Or.inl rfl, Or.inl ⟨hfast.1, hfast.2.1, hfast.2.2, rfl, rfl, rfl, cs, body⟩⟩
    dsimp only [StackDriven.Prepare.linkTakes,
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple]
    unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
    simp only [hcond, ↓reduceIte]
  · have hpullEq : StackDriven.Prepare.linkTakes.pull s pollNow =
        StackDriven.Prepare.linkTakes.pull { s with now := targetClock } pollNow := by
      dsimp only [StackDriven.Prepare.linkTakes,
        Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple]
      unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      have hcf : ((s.owed_up_len = 0#usize) && (pollNow < s.due) && (pollNow < s.arp_due)) = false := by
        cases hc : ((s.owed_up_len = 0#usize) && (pollNow < s.due) && (pollNow < s.arp_due))
        · rfl
        · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hfast ⟨hc.1.1, hc.1.2, hc.2⟩
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      unfold Link.pull_owed
      rw [hadvEq]
    obtain ⟨p, s', es, hrun_t, hcases, hrel', hrank⟩ := linkConfigRel_pull_step pollNow ⟨cs, body.at_target⟩
    rw [← hpullEq] at hrun_t
    have hplEq : pullsLeft pollNow s = pullsLeft pollNow { s with now := targetClock } := by
      unfold pullsLeft; rw [ha1, ha2]
    exact ⟨p, s', es, hrun_t, hcases, Or.inr ⟨hfast, hrel', fun x hx => hplEq ▸ (hrank x hx).1⟩⟩

/-- **Tentative IPv6 install forces immediate recovery on the very first `pull`:**
after a real future-clock unicast IPv6 install (`request6 reqNow (.Install addr false none none)`)
on a valid, fitting Ethernet Link with `reqNow.val < U64.max` (automatically discharged
by `callNow_eq_of_le_max_instant_ms` whenever `reqNow ≤ facade.MAX_INSTANT_MS`), native
`new_own` schedules `s'.due.val ≤ reqNow.val`. Consequently, at ANY `pollNow` with
`reqNow.val ≤ pollNow.val`, the very first native `linkTakes.pull s' pollNow` (including
on the idle/no-frame `pull_phase` path) cannot take the fast path and unconditionally
recovers FULL original `LinkConfigRel` (and `StateInv`). -/
theorem LinkClockRel.tentative_install_forces_pull_recovery {c₀ : _root_.Link.Calls.Config}
    {s s' : StackDriven.LinkState} {targetClock reqNow pollNow : U64}
    {l : List LinkConfigEv} {h : LinkCrossed} {addr : U128}
    (rel : LinkClockRel c₀ s targetClock l h)
    (hle : targetClock.val ≤ reqNow.val) (hltMax : reqNow.val < U64.max)
    (hpoll : reqNow.val ≤ pollNow.val)
    (hNz : addr ≠ 0#u128) (hLb : addr ≠ 1#u128) (hMc : addr.val / 2 ^ 120 ≠ 0xff)
    (hFit : (∃ i < s.nd.own_len.val, (s.nd.own.val[i]?).map nd.Own.address = some addr) ∨
      s.nd.own_len.val < 4)
    (hreq : discovery.Link.request StackEffect.Tx.linkMem s reqNow (.Install addr false none none) = ok s') :
    s'.due.val ≤ reqNow.val ∧
    ∃ es_req p s'' es_pull,
      StackDriven.Prepare.linkTakes.pull s' pollNow = ok (p, s'') ∧
      (p = .Nothing ∨ ∃ x, p = .Up x) ∧
      LinkConfigRel c₀ s'' (l ++ es_req ++ es_pull) (h ++ Machines.Calls.pulled p) := by
  obtain ⟨cs0, body0⟩ := rel
  have hinv0 := body0.at_target.inv
  have hdue_le : s'.due.val ≤ reqNow.val :=
    (request6_valid_unicast_due_and_enabled (s := s) hinv0.medium hinv0.device_mtu_bounds.1
      hinv0.dad_one hinv0.own_len_le hinv0.owed_start_lt hinv0.owed_len_le
      hNz hLb hMc hFit hreq).1
  obtain ⟨s'1, own', reports, es_t, hrun1, _, hrel1⟩ :=
    LinkClockRel.request6_step ⟨cs0, body0⟩ hle (.Install addr false none none)
  cases Library.ok_inj (hreq.symm.trans hrun1)
  have hreach : reqNow.val ≤ (Machines.callNow pollNow).val := by
    rw [Machines.callNow_val]; omega
  obtain ⟨p, s'', es_pull, hpull, hcases, hbr⟩ := LinkClockRel.pull_step hrel1 hreach
  rcases hbr with ⟨_, hlt, -, -, -, -, -⟩ | ⟨_, hrel'', _⟩
  · exfalso; have : pollNow.val < s'.due.val := hlt; omega
  · exact ⟨hdue_le, es_t.map LinkConfigEv.normal ++
      [.directRequest6 reqNow.val (readAddressRequest (.Install addr false none none)) own' reports],
      p, s'', es_pull, hpull, hcases, by simpa [List.append_assoc] using hrel''⟩

/-- **Next native Ethernet frame arrival receipt:** at any `pollNow` with
`targetClock.val ≤ (Machines.callNow pollNow).val`, actual
`linkTakes.arrive s pollNow below` agrees identically with arriving at
`{ s with now := targetClock }`, preserves exact observable `Arrival` outcomes,
and recovers FULL original `LinkConfigRel` (and `StateInv`) on both normal
arrival and control-only `OwesPrepare ∨ HeldBack` drops. -/
theorem LinkClockRel.arrive_recovers {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {targetClock pollNow : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val)
    (below : fictionet_interface_frames.Wire (Slice U8)) :
    ∃ (a : _) (s' : _) (es : List _root_.Link.Calls.Ev),
      StackDriven.Prepare.linkTakes.arrive s pollNow below = ok (a, s') ∧
      (a = .Done ∨ ∃ x, a = .Up x) ∧
      (LinkConfigRel c₀ s' (l ++ es.map LinkConfigEv.normal)
          (h ++ .below below :: Machines.Calls.answer a) ∨
       (a = .Done ∧
          (Machines.Calls.OwesPrepare StackDriven.Prepare.linkTakes s pollNow ∨
            Machines.Calls.HeldBack StackDriven.Prepare.linkTakes s pollNow) ∧
          LinkConfigRel c₀ s' (l ++ es.map LinkConfigEv.normal) (h ++ [.offered below]))) := by
  obtain ⟨cs, body⟩ := rel
  have hmed : s.medium = .Ethernet := body.at_target.inv.medium
  have hreach_call : targetClock.val ≤ (Machines.callNow (Machines.callNow pollNow)).val := by
    rw [LinkLayerState.callNow_callNow]; exact hreach
  obtain ⟨-, -, -, hadvEq⟩ := link_advance_agrees_with_target
    (s := { s with medium := .Ethernet }) body.clock_le hreach_call
  have harrEq : StackDriven.Prepare.linkTakes.arrive s pollNow below =
      StackDriven.Prepare.linkTakes.arrive { s with now := targetClock } pollNow below := by
    dsimp only [StackDriven.Prepare.linkTakes,
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple]
    unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
    rw [Machines.call_time_eq, bind_ok, hmed]
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    have hmed_t : ({ { s with now := targetClock } with medium := .Ethernet } : StackDriven.LinkState) =
        { { s with medium := .Ethernet } with now := targetClock } := rfl
    rw [hmed_t, hadvEq]
  obtain ⟨a, s', es, q', post⟩ := arrive_dispatch_top_spec body.at_target.inv pollNow below
  have hrun_s : StackDriven.Prepare.linkTakes.arrive s pollNow below = ok (a, s') := by
    rw [harrEq]; exact post.run
  have hsol' : SolicitAtInv s' := arrive_preserves_solicitAtInv post.run body.at_target.inv.medium body.at_target.solicit_at
  have hcap' : ResolutionCapacity s' :=
    LinkLayerResCap.arrive_preserves_resolution_capacity body.at_target.inv body.at_target.cap_fresh.1 post.run
  have hnowLe : targetClock.val ≤ s'.now.val := by rw [post.now_eq]; exact le_max_left _ _
  have hclean' : LinkLayerTop.CleanAt (effectiveConfig c₀ cs) { s with now := targetClock } cs.state s'.now.val →
      LinkLayerTop.CleanAt (effectiveConfig c₀ cs) s' q' s'.now.val := by
    rw [post.now_eq]; exact post.clean
  rcases post.below_eq with ⟨hb, hu⟩ | ⟨rfl, howes, _, hb, hu⟩
  · have hnodef : ∀ e ∈ es, ∀ t, e ≠ .deferred t := by
      rintro e he t rfl
      have hmem : _root_.Link.Calls.Below.later ∈ es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).below :=
        List.mem_flatMap.mpr ⟨_, he, by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps]⟩
      rw [hb] at hmem; simp at hmem
    obtain ⟨es_all, qf, body'⟩ :=
      body.at_target.normal_extend (xs := .below below :: Machines.Calls.answer a) post.runs
        (by rcases post.cases with rfl | ⟨x, rfl⟩ <;> simpa [Machines.Calls.answer, Machines.Calls.tookBelow, linkReading] using hb)
        (by rcases post.cases with rfl | ⟨x, rfl⟩ <;> simpa [Machines.Calls.answer, Machines.Calls.tookAbove] using post.above_nil)
        (by rcases post.cases with rfl | ⟨x, rfl⟩
            · rw [hu]; exact .nil
            · rw [hu]; exact .cons rfl .nil)
        (by rcases post.cases with rfl | ⟨x, rfl⟩ <;> (rw [post.down_nil]; exact .nil))
        post.inv hsol' hcap' hnowLe hnodef hclean'
    exact ⟨a, s', es_all, hrun_s, post.cases, Or.inl ⟨{ cs with state := qf }, body'⟩⟩
  · have hnodef : ∀ e ∈ es, ∀ t, e ≠ .deferred t :=
      LinkLayerProgress.no_deferred_of_below_nil (List.flatMap_eq_nil_iff.mp hb)
    obtain ⟨es_all, qf, body'⟩ :=
      body.at_target.normal_extend (xs := [.offered below]) post.runs
        (by simpa [Machines.Calls.tookBelow] using hb)
        (by simpa [Machines.Calls.tookAbove] using post.above_nil)
        (by rw [hu]; exact .nil)
        (by rw [post.down_nil]; exact .nil)
        post.inv hsol' hcap' hnowLe hnodef hclean'
    have hprepEq : ∀ (u : StackDriven.LinkState), u.now.val ≤ targetClock.val →
        linkLayer.prepare u pollNow = linkLayer.prepare { u with now := targetClock } pollNow := by
      intro u hu
      obtain ⟨-, -, -, hadvU⟩ := link_advance_agrees_with_target hu hreach
      dsimp only [linkLayer, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal,
        Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare]
      have hmem : LinkLayerState.Mem = StackEffect.Tx.linkMem := rfl
      rw [hmem, hadvU]
    have howes_s : Machines.Calls.OwesPrepare StackDriven.Prepare.linkTakes s pollNow ∨
        Machines.Calls.HeldBack StackDriven.Prepare.linkTakes s pollNow := by
      rcases howes with ⟨hd, s1, hp⟩ | ⟨s1, hunb, hd, s2, hp⟩
      · left; exact ⟨hd, s1, (hprepEq s body.clock_le).trans hp⟩
      · right
        have hunb_t := LinkEffect.unblocked_eq LinkLayerState.Mem { s with now := targetClock }
        cases Library.ok_inj (hunb.symm.trans hunb_t)
        have hEq_def : ({ { s with now := targetClock } with deferred := .Never } : StackDriven.LinkState) =
            { { s with deferred := .Never } with now := targetClock } := rfl
        rw [hEq_def] at hp
        exact ⟨{ s with deferred := .Never }, LinkEffect.unblocked_eq LinkLayerState.Mem s,
          hd, s2, (hprepEq { s with deferred := .Never } body.clock_le).trans hp⟩
    exact ⟨.Done, s', es_all, hrun_s, Or.inl rfl, Or.inr ⟨rfl, howes_s, { cs with state := qf }, body'⟩⟩

/-- **Idle/no-frame `tx.Stack.prepare_lower_link` recovery (`linkLayer.prepare`):**
at any `pollNow` with `targetClock.val ≤ (Machines.callNow pollNow).val`, actual
`linkLayer.prepare s pollNow` agrees identically with preparing at
`{ s with now := targetClock }`, sets `s'.now = Machines.callNow pollNow`, and
recovers original `StateInv (effectiveConfig c₀ cs) s' q'` for both `o = none`
and `o = some hd`. -/
theorem LinkClockRel.prepare_recovers_stateInv {c₀ : _root_.Link.Calls.Config}
    {s s' : StackDriven.LinkState} {targetClock pollNow : U64}
    {l : List LinkConfigEv} {h : LinkCrossed} {cs : LinkConfigState}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (body : LinkClockRelBody c₀ s targetClock l h cs)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val)
    (hprep : linkLayer.prepare s pollNow = ok (o, s')) :
    linkLayer.prepare { s with now := targetClock } pollNow = ok (o, s') ∧
    s'.now = Machines.callNow pollNow ∧
    ∃ q', StateInv (effectiveConfig c₀ cs) s' q' := by
  obtain ⟨-, ha2, -, hadvEq⟩ := link_advance_agrees_with_target body.clock_le hreach
  have hprepEq : linkLayer.prepare s pollNow = linkLayer.prepare { s with now := targetClock } pollNow := by
    dsimp only [linkLayer, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal,
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare]
    have hmem : LinkLayerState.Mem = StackEffect.Tx.linkMem := rfl
    rw [hmem, hadvEq]
  have hprep_t : linkLayer.prepare { s with now := targetClock } pollNow = ok (o, s') := hprepEq ▸ hprep
  refine ⟨hprep_t, ?_⟩
  cases o with
  | none =>
    obtain ⟨hinv', hnow', -⟩ := LinkNoHangs.prepare_none_read body.at_target.inv body.at_target.solicit_at hprep_t
    have hnow_eq : LinkEffect.advancedNow targetClock pollNow = Machines.callNow pollNow := by
      have := congrArg Link.now ha2; simpa [LinkEffect.advancedLink] using this
    exact ⟨hnow'.trans hnow_eq, hinv'⟩
  | some hd =>
    have run := (LinkEffect.prepare_effect StackEffect.Tx.linkMem { s with now := targetClock } pollNow (some hd) s').mp hprep_t
    have inv1 : StateInv (effectiveConfig c₀ cs) { s with now := Machines.callNow pollNow }
        (cs.state.at (Machines.callNow pollNow).val) := body.at_target.inv.tick _ hreach
    obtain ⟨s2, q2, hs2_exec, _, _, _, _, _, inv2, _, s3, q3, hs3_exec, hs3_now, _, _, _, inv3, _⟩ :=
      LinkLayerWakeProgress.settle_quiet inv1 body.at_target.solicit_at
    have settle0 : LinkEffect.PrepareSettle StackEffect.Tx.linkMem { s with now := targetClock } pollNow
        { s with now := Machines.callNow pollNow } s2 s3 :=
      { advance := by rw [LinkEffect.advance_eq, ha2], timers := hs2_exec, prune := hs3_exec }
    have hnow3 : s3.now = Machines.callNow pollNow := hs3_now
    cases run with
    | owed settle =>
      obtain ⟨_, _, rfl⟩ := settle.unique StackEffect.Tx.linkMem settle0; exact ⟨hnow3, q3, inv3⟩
    | nd settle =>
      obtain ⟨_, _, rfl⟩ := settle.unique StackEffect.Tx.linkMem settle0; exact ⟨hnow3, q3, inv3⟩
    | due settle _ _ _ _ _ hdue harp =>
      obtain ⟨_, _, rfl⟩ := settle.unique StackEffect.Tx.linkMem settle0
      obtain ⟨d', hd', hdb, -⟩ := LinkLayerNdCore.next_due_spec s3 inv3.own_len_le
      cases Library.ok_inj (hdue.symm.trans hd')
      cases harp with
      | request _ hreq =>
        obtain ⟨o', sr, _, qr, post⟩ := LinkLayerArp.request_header_spec (inv3.with_due hdb)
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hreq.symm.trans post.run)
        exact ⟨by rw [post.frame]; exact hnow3, qr, post.inv⟩
    | idle settle _ _ _ harp =>
      obtain ⟨_, _, rfl⟩ := settle.unique StackEffect.Tx.linkMem settle0
      cases harp with
      | request _ hreq =>
        obtain ⟨o', sr, _, qr, post⟩ := LinkLayerArp.request_header_spec inv3
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hreq.symm.trans post.run)
        exact ⟨by rw [post.frame]; exact hnow3, qr, post.inv⟩

/-- Native `linkTakes.refused` is a no-op on `s` and preserves `LinkClockRel`. -/
theorem LinkClockRel.refused_step {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {targetClock pollNow : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h) (why : fictionet_interface_packets.Taken) :
    StackDriven.Prepare.linkTakes.refused s pollNow why = ok s ∧
    LinkClockRel c₀ s targetClock (l ++ [.normal (.station .taken)]) (h ++ [.above (.refusal why)]) := by
  obtain ⟨cs, body⟩ := rel
  have post := refused_spec body.at_target.inv pollNow why
  have href_s : StackDriven.Prepare.linkTakes.refused s pollNow why = ok s := rfl
  refine ⟨href_s, cs, body.clock_le, ?_⟩
  exact
    { runs := linkConfigRuns_append_normal body.at_target.runs (runs_single post.step)
      kept := linkConfigKept_extend_normal body.at_target.runs (runs_single post.step) body.at_target.kept
        (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, Machines.Calls.tookBelow])
        (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, Machines.Calls.tookAbove, linkReading])
        (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, Machines.Calls.ups])
        (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, Machines.Calls.downs])
      inv := body.at_target.inv
      solicit_at := body.at_target.solicit_at
      cap_fresh := body.at_target.cap_fresh
      quiet := body.at_target.quiet
      ns_late := body.at_target.ns_late
      quiet_next := body.at_target.quiet_next }

/-- **Exact real unrecoverable trace at `U64.max` (sharp recovery boundary):**
when an IPv6-capable Ethernet Link starts with `s.nd.enabled = .No` and
`s.now.val < U64.max`, and a valid fitting unicast `discovery.Link.request` runs
at `reqNow = U64.max`, native `install` sets `s'.nd.enabled = .Yes` and
`s'.nd.enabled_at = U64.max`. Because `Link.advance` clamps via `call_time` to
`U64.max - 1`, **no subsequent `Link.advance` at any `pollNow : U64` can ever
recover `StateInv`**. Paired with `callNow_eq_of_le_max_instant_ms` and the
recovery theorems above, `targetClock.val < U64.max` is the exact sharp boundary. -/
theorem request6_u64_max_unrecoverable_stateInv
    {c : _root_.Link.Calls.Config} {s s' : StackDriven.LinkState} {q : _root_.Link.Calls.State}
    {addr : U128}
    (hinv : StateInv c s q)
    (hLtMax : s.now.val < U64.max) (hDis : s.nd.enabled = .No)
    (hNz : addr ≠ 0#u128) (hLb : addr ≠ 1#u128) (hMc : addr.val / 2 ^ 120 ≠ 0xff)
    (hFit : (∃ i < s.nd.own_len.val, (s.nd.own.val[i]?).map nd.Own.address = some addr) ∨
      s.nd.own_len.val < 4)
    (hrun : discovery.Link.request StackEffect.Tx.linkMem s core.num.U64.MAX
      (.Install addr false none none) = ok s') :
    s'.nd.enabled = .Yes ∧ s'.nd.enabled_at = core.num.U64.MAX ∧
    ∀ (pollNow : U64) (s'' : StackDriven.LinkState),
      Link.advance StackEffect.Tx.linkMem s' pollNow = ok s'' →
      ∀ c' q', ¬ StateInv c' s'' q' := by
  have hnowEq : s'.now = s.now := (request6_keeps hrun).1.2.1
  obtain ⟨_, hEn⟩ := request6_valid_unicast_due_and_enabled hinv.medium hinv.device_mtu_bounds.1
    hinv.dad_one hinv.own_len_le hinv.owed_start_lt hinv.owed_len_le hNz hLb hMc hFit hrun
  obtain ⟨hYes, hAt⟩ := hEn hDis
  refine ⟨hYes, hAt, fun pollNow s'' hadv c' q' hinv'' => ?_⟩
  rw [LinkEffect.advance_eq, ok.injEq] at hadv
  subst hadv
  have hlt'' : (LinkEffect.advancedLink s' pollNow).now.val < U64.max := by
    change (LinkEffect.advancedNow s'.now pollNow).val < U64.max
    rw [LinkEffect.advancedNow_val, hnowEq]; omega
  have hle_en : s'.nd.enabled_at.val ≤ (LinkEffect.advancedLink s' pollNow).now.val :=
    (hinv''.enabled_inv.2 hYes).1
  rw [hAt, LinkLayerState.u64_max_val] at hle_en
  omega

/-- On disabled-IPv6 links (`device_mtu < 1280`), `discovery.Link.request` on
`.Install` returns `ok s` immediately (and `.Withdraw` ignores `now`), so it
never depends on `now`. -/
theorem request6_disabledV6_ignores_now (s : StackDriven.LinkState) (now₁ now₂ : U64)
    (rq : fictionet_interface_packets.AddressRequest) (hDis : s.device_mtu.val < 1280) :
    discovery.Link.request StackEffect.Tx.linkMem s now₁ rq =
      discovery.Link.request StackEffect.Tx.linkMem s now₂ rq := by
  cases rq with
  | Withdraw addr => rfl
  | Install addr anycast pref val =>
    unfold discovery.Link.request
    dsimp only
    by_cases hl : (core.option.Option.is_some pref || core.option.Option.is_some val) = true
    · simp only [hl, ↓reduceIte]
    · simp only [hl, Bool.false_eq_true, ↓reduceIte]
      unfold discovery.Link.install
      have hdis_t : Link.ipv6_disabled StackEffect.Tx.linkMem s = ok true := by
        unfold Link.ipv6_disabled
        have hlt : s.device_mtu < nd.MIN_LINK_MTU := by
          show s.device_mtu.val < nd.MIN_LINK_MTU.val; simp [nd.MIN_LINK_MTU]; omega
        simp [hlt]
      obtain ⟨hmc, _⟩ := LinkLayerNdCore.is_multicast_spec addr
      simp only [hdis_t, hmc, bind_ok, Bool.true_or, ↓reduceIte]

#print axioms callNow_eq_of_le_max_instant_ms
#print axioms LinkClockRel.of_linkConfigRel
#print axioms LinkClockRel.to_linkConfigRel
#print axioms LinkClockRel.pending_reports_eq
#print axioms LinkConfigRel.tick_to
#print axioms LinkClockRel.address4_step
#print axioms LinkClockRel.set_ipv4_broadcasts_step
#print axioms LinkClockRel.request6_step
#print axioms LinkClockRel.request6_withdraw_step
#print axioms LinkClockRel.applyLinkRoutesCall_step
#print axioms LinkClockRel.recover_by_advance
#print axioms LinkClockRel.advance_below_target_keeps
#print axioms LinkClockRel.pull_step
#print axioms LinkClockRel.tentative_install_forces_pull_recovery
#print axioms LinkClockRel.arrive_recovers
#print axioms LinkClockRel.prepare_recovers_stateInv
#print axioms LinkClockRel.refused_step
#print axioms request6_u64_max_unrecoverable_stateInv
#print axioms request6_disabledV6_ignores_now

end StackGlue.Poll
