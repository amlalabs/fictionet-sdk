import LinkLayer.Top.Form.StartTick
import LinkLayer.Effect.Discovery.ArpKeptRx
import LinkLayer.Lemmas.NoHangs.PrepareNone
import LinkLayer.Top.Form.Ethernet.Pull
import LinkLayer.Top.Form.Setters.Clock
import LinkLayer.Top.Form.Setters.Keeps
import LinkLayer.Top.Form.Setters.Withdraw6

/-! # Ethernet with IPv6 while the caller's clock is ahead of the link's

A setter can come at a clock later than the link's own. `LinkClockRel c₀ s t l h` says that the link
with its clock moved to `t` has the log `l`. The setters keep it, and the first call that moves the link's
clock to `t` or past it gives `LinkConfigRel` back. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open Machines Machines.Calls
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerNdCore LinkLayerNdBridge LinkDriven LinkEffect

set_option autoImplicit false

namespace LinkLayerForm

/-! ## `MAX_INSTANT_MS` bound, `LinkClockRel`, and silent RFC tick -/

/-- Witnessed body of the weakest changed Link relation during the
`s.now ≤ targetClock` interval after future-clock `request6` configuration calls.
Carries both real clocks (`s.now` = unmodified native Link clock, `targetClock` =
configuration/stack clock), effective station identity (`effectiveConfig c₀ cs`),
and pending ARP/DAD/ND reports in exact FIFO order. -/
structure LinkClockRelBody (c₀ : _root_.Link.Calls.Config)
    (s : ArrayLink) (targetClock : U64)
    (l : List LinkConfigEv) (h : LinkCrossed) (cs : LinkConfigState) : Prop where
  clock_le : s.now.val ≤ targetClock.val
  at_target : LinkConfigRelBody c₀ { s with now := targetClock } l h cs

/-- Two-clock evolving Link relation over `linkConfigRfc c₀` during `s.now ≤ targetClock`. -/
def LinkClockRel (c₀ : _root_.Link.Calls.Config)
    (s : ArrayLink) (targetClock : U64)
    (l : List LinkConfigEv) (h : LinkCrossed) : Prop :=
  ∃ cs : LinkConfigState, LinkClockRelBody c₀ s targetClock l h cs

/-- Zero-loss lift of `LinkConfigRel` into `LinkClockRel` at `targetClock := s.now`. -/
theorem LinkClockRel.of_linkConfigRel {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkConfigRel c₀ s l h) :
    LinkClockRel c₀ s s.now l h := by
  obtain ⟨cs, body⟩ := rel
  exact ⟨cs, ⟨le_refl _, by cases s; exact body⟩⟩

/-- Exact collapse back to original `LinkConfigRel` once native `s.now` reaches `targetClock`. -/
theorem LinkClockRel.to_linkConfigRel {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {targetClock : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h) (heq : s.now = targetClock) :
    LinkConfigRel c₀ s l h := by
  obtain ⟨cs, body⟩ := rel
  have hst : ({ s with now := targetClock } : ArrayLink) = s := by
    cases s; simp only at heq; subst heq; rfl
  exact ⟨cs, hst ▸ body.at_target⟩

/-- Pending Link-to-IP reports in `s.owed_up` agree in exact FIFO order with
`cs.state.nd.owedUp` throughout the `s.now ≤ targetClock` interval. -/
theorem LinkClockRel.pending_reports_eq {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {targetClock : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    {cs : LinkConfigState} (body : LinkClockRelBody c₀ s targetClock l h cs) :
    cs.state.nd.owedUp = (linkPendingReports s).map readOwedUp := by
  simpa [linkPendingReports] using LinkConfigRel.pending_reports_eq body.at_target

/-- Silent RFC clock advancement for `LinkConfigRel` from `s.now` to any
`targetClock` with `s.now.val ≤ targetClock.val` (via `.tick` and
`flush_expired_clean`, leaving `h` verbatim). The `.tick` is among them, also when no time passes. -/
theorem LinkConfigRel.tick_to {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {targetClock : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkConfigRel c₀ s l h) (hle : s.now.val ≤ targetClock.val) :
    ∃ es_tick : List _root_.Link.Calls.Ev, (OnlyTime targetClock.val es_tick ∧ .tick targetClock.val ∈ es_tick) ∧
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
  have hclean : LinkLayerTop.SettledAt c s cs.state targetClock.val →
      LinkLayerTop.SettledAt c { s with now := targetClock } q1 targetClock.val := fun settled => by
    have hm_f : m = false := Bool.eq_false_iff.mpr fun marked =>
      (hm.mp marked).elim (fun h1 => by rw [settled.1] at h1; cases h1) settled.2.1
    exact settledAt_of_not_overdue hinv1 (le_refl _) hm_f settled.2.1
  have hquiet1 : Quiet c { s with now := targetClock } q1 :=
    Quiet.of_clean (runs_single hstep) body.inv body.quiet hle
      (fun e he _ hc => by simp at he; subst he; cases hc) hclean
  obtain ⟨esf, qf, flPost⟩ := flush_expired_clean hinv1 hquiet1
  have hrun_all : Machines.Rfc.Runs (fun x => x = cs.state) (_root_.Link.Calls.Step c)
      ([.tick targetClock.val] ++ esf) qf :=
    runs_append (runs_single hstep) flPost.runs
  have hkept_all : Machines.Calls.Kept (linkConfigRfc c₀) linkReading
      (l ++ ([_root_.Link.Calls.Ev.tick targetClock.val] ++ esf).map LinkConfigEv.normal) h := by
    simpa using linkConfigKept_extend_normal body.runs hrun_all body.kept (xs := [])
      (by rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (flPost.silent e he).below_nil)]
          simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, Machines.Calls.tookBelow])
      (by rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (flPost.silent e he).above_nil)]
          simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, Machines.Calls.tookAbove])
      (by rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (flPost.silent e he).up_nil)]
          simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, Machines.Calls.ups])
      (by rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (flPost.silent e he).down_nil)]
          simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, Machines.Calls.downs])
  have hnd_eq : ∃ m', qf.nd = { cs.state.nd with missedDeadline := m' } := by
    suffices ∀ {es_f q_f},
        Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) es_f q_f →
        (∀ e ∈ es_f, ∃ entry after, e = .station (.flush targetClock.val entry after)) →
        ∃ m', q_f.nd = { cs.state.nd with missedDeadline := m' } from
      this flPost.runs flPost.flushes
    intro es_f q_f hruns hfl
    induction hruns with
    | nil h => subst h; exact ⟨m, rfl⟩
    | @snoc _ _ _ e_f _ hst ih =>
      obtain ⟨m', hm'⟩ := ih (fun e he => hfl e (List.mem_append_left _ he))
      obtain ⟨entry, after, rfl⟩ := hfl e_f (by simp)
      obtain ⟨_, m'', _, _, hq', -⟩ := hst
      exact ⟨m'', by rw [hq', hm']⟩
  obtain ⟨m', hm'⟩ := hnd_eq
  have hlateF : NsLate { s with now := targetClock } qf := by
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · unfold NsLate; rw [hm', ← heq]; exact body.ns_late
    · apply nsLate_of_no_deferral; rw [hm']; by_contra hne
      have hsome : (cs.state.nd.deferrals targetClock.val).isSome := Option.isSome_iff_ne_none.mpr hne
      have := body.inv.deferral_at_now hle hsome; omega
  have hqnextF : QuietNext c { s with now := targetClock } qf := by
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · unfold QuietNext; rw [hm', ← heq]; exact body.quiet_next
    · apply quietNext_of_no_deferral; rw [hm']; by_contra hne
      have hsome : (cs.state.nd.deferrals targetClock.val).isSome := Option.isSome_iff_ne_none.mpr hne
      have := body.inv.deferral_at_now hle hsome; omega
  refine ⟨[.tick targetClock.val] ++ esf,
    ⟨fun e he => (List.mem_append.mp he).imp (List.mem_singleton.mp) (flPost.flushes e), by simp⟩,
    { cs with state := qf },
    { runs := linkConfigRuns_append_normal body.runs hrun_all
      kept := hkept_all
      plain := body.plain.extend fun e there => (List.mem_append.mp there).elim
        (fun h1 => by rw [List.mem_singleton.mp h1]; trivial)
        (fun h2 => plainFrame_of_silent (flPost.silent e h2).below_nil (flPost.silent e h2).down_nil)
      inv := flPost.inv
      solicit_at := body.solicit_at
      cap_fresh := ⟨body.cap_fresh.1, flPost.fresh⟩
      quiet := flPost.quiet
      ns_late := hlateF
      quiet_next := hqnextF }⟩

/-- Time passes with no call. -/
theorem LinkClockRel.later {c₀ : _root_.Link.Calls.Config} {s : ArrayLink}
    {targetClock later : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h) (hle : targetClock.val ≤ later.val) :
    ∃ ticks : List _root_.Link.Calls.Ev, (OnlyTime later.val ticks ∧ .tick later.val ∈ ticks) ∧
      LinkClockRel c₀ s later (l ++ ticks.map LinkConfigEv.normal) h := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨ticks, just, cs', after⟩ := LinkConfigRel.tick_to ⟨cs, body.at_target⟩ hle
  exact ⟨ticks, just, cs', ⟨Nat.le_trans body.clock_le hle, after⟩⟩

/-- Keep the complete ARP table relation across the actual tick and flush prefix. -/
theorem LinkClockRel.later_with_arp_table {c₀ : _root_.Link.Calls.Config} {s : ArrayLink}
    {targetClock later : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h)
    (hle : targetClock.val ≤ later.val) (withinClock : later.val < U64.max) :
    ∃ ticks : List _root_.Link.Calls.Ev, (OnlyTime later.val ticks ∧ .tick later.val ∈ ticks) ∧
      LinkClockRel c₀ s later (l ++ ticks.map LinkConfigEv.normal) h ∧
      (LinkArpTableHeld c₀ { s with now := targetClock } l →
        LinkArpTableHeld c₀ { s with now := later } (l ++ ticks.map LinkConfigEv.normal)) := by
  obtain ⟨ticks, just, next⟩ := rel.later hle
  have prior := rel.choose_spec
  have after := next.choose_spec
  exact ⟨ticks, just, next, fun held => held.after_time prior.at_target.runs prior.at_target.inv
    just.1 after.at_target.runs after.at_target.inv rfl rfl after.at_target.cap_fresh.2 withinClock⟩

/-- Advancing the clock preserves both ARP facts on the chosen tick and expiry log. -/
theorem LinkClockRel.later_with_arp_record {c₀ : _root_.Link.Calls.Config} {s : ArrayLink}
    {targetClock later : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h)
    (hle : targetClock.val ≤ later.val) (withinClock : later.val < U64.max) :
    ∃ ticks : List _root_.Link.Calls.Ev, (OnlyTime later.val ticks ∧ .tick later.val ∈ ticks) ∧
      LinkClockRel c₀ s later (l ++ ticks.map LinkConfigEv.normal) h ∧
      (LinkArpRecord c₀ { s with now := targetClock } l →
        LinkArpRecord c₀ { s with now := later } (l ++ ticks.map LinkConfigEv.normal)) := by
  obtain ⟨ticks, just, next, table⟩ := rel.later_with_arp_table hle withinClock
  exact ⟨ticks, just, next, fun record => ⟨table record.1,
    record.2.after_time rfl just.1 next.choose_spec.at_target.runs⟩⟩

/-! ## Direct configuration steps under `LinkClockRel` -/

/-- Direct `Link.address4` under `LinkClockRel`: executes on native `s`, keeps
`s'.now = s.now`, keeps `targetClock`, and leaves `h` unchanged. -/
theorem LinkClockRel.address4_step {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {targetClock : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h) (rq : fictionet_interface_packets.Address4Request) :
    ∃ s', Link.address4 Mem s rq = ok s' ∧ s'.now = s.now ∧
      LinkClockRel c₀ s' targetClock (l ++ [.directAddress4 (readAddress4Request rq)]) h := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨s_t', hrun_t, cs', body'⟩ := LinkConfigRel.address4_step ⟨cs, body.at_target⟩ rq
  obtain ⟨s', hrun, rfl⟩ := (link_address4_with_now s targetClock rq s_t').mp hrun_t
  have hnow : s'.now = s.now := (LinkEffect.address4_keeps_parts Mem hrun).now
  exact ⟨s', hrun, hnow, cs', ⟨hnow.symm ▸ body.clock_le, body'⟩⟩

/-- Direct `Link.set_ipv4_broadcasts` under `LinkClockRel`: executes on native `s`,
keeps `s'.now = s.now`, keeps `targetClock`, and leaves `h` unchanged. -/
theorem LinkClockRel.set_ipv4_broadcasts_step {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {targetClock : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h) (bs : Slice U32) :
    ∃ s', Link.set_ipv4_broadcasts Mem s bs = ok s' ∧ s'.now = s.now ∧
      LinkClockRel c₀ s' targetClock
        (l ++ [.directSetIpv4Broadcasts ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4)]) h := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨s', hrun, cs', body'⟩ :=
    LinkConfigRel.set_ipv4_broadcasts_step_at (clock := s.now) ⟨cs, body.at_target⟩ body.clock_le bs
  have hrun : Link.set_ipv4_broadcasts Mem s bs = ok s' := hrun
  have hnow : s'.now = s.now := (set_ipv4_broadcasts_keeps hrun).1.2.1
  exact ⟨s', hrun, hnow, cs', ⟨hnow.symm ▸ body.clock_le, body'⟩⟩

/-- `discovery.Link.request` at the clock of the relation, preceded by `startEvents`
putting off waiting solicitations at `now`, while the link's own clock stays. -/
theorem LinkClockRel.request6_at {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {now : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s now l h) (rq : fictionet_interface_packets.AddressRequest) :
    ∃ s' own' reports cs, discovery.Link.request Mem s now rq = ok s' ∧ s'.now = s.now ∧
      LinkClockRelBody c₀ s now l h cs ∧
      LinkClockRel c₀ s' now
        (l ++ (LinkLayerProgress.startEvents cs.state.nd now.val).map LinkConfigEv.normal ++
          [.directRequest6 now.val (readAddressRequest rq) own' reports]) h := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨s_t', own', reports, cs0, hrun_t, body0, cs', body'⟩ := LinkConfigRel.request6_step ⟨cs, body.at_target⟩ rq
  obtain ⟨s', hrun, rfl⟩ := (link_request6_with_now s now now rq s_t'
    body.at_target.inv.own_len_le body.at_target.inv.owed_start_lt body.at_target.inv.owed_len_le).mp hrun_t
  have hnow : s'.now = s.now := (request6_keeps hrun).1.2.1
  exact ⟨s', own', reports, cs0, hrun, hnow, ⟨body.clock_le, body0⟩, cs', ⟨hnow.symm ▸ body.clock_le, body'⟩⟩

/-- Direct `discovery.Link.request` at ANY `reqNow` with `targetClock.val ≤ reqNow.val`
under `LinkClockRel`: executes natively on unmodified `s` with `s'.now = s.now`
(zero dummy Link clock advancement), updating `targetClock` to `reqNow`, preserving
FIFO report order and leaving `h` unchanged. -/
theorem LinkClockRel.request6_step {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {targetClock reqNow : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h) (hle : targetClock.val ≤ reqNow.val)
    (rq : fictionet_interface_packets.AddressRequest) :
    ∃ (s' : ArrayLink) (own' : _) (reports : _) (es_tick : List _root_.Link.Calls.Ev) (cs : LinkConfigState),
      discovery.Link.request Mem s reqNow rq = ok s' ∧ s'.now = s.now ∧ OnlyTime reqNow.val es_tick ∧
      LinkClockRelBody c₀ s reqNow (l ++ es_tick.map LinkConfigEv.normal) h cs ∧
      LinkClockRel c₀ s' reqNow
        (l ++ es_tick.map LinkConfigEv.normal ++
          (LinkLayerProgress.startEvents cs.state.nd reqNow.val).map LinkConfigEv.normal ++
          [.directRequest6 reqNow.val (readAddressRequest rq) own' reports]) h := by
  obtain ⟨es_tick, ⟨just, -⟩, ahead⟩ := rel.later hle
  obtain ⟨s', own', reports, cs, run, clock, body0, after⟩ := ahead.request6_at rq
  exact ⟨s', own', reports, es_tick, cs, run, clock, just, body0, after⟩

/-- Direct `discovery.Link.request` withdraw under `LinkClockRel` at arbitrary
`reqNow` with zero clock bound. -/
theorem LinkClockRel.request6_withdraw_step {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {targetClock reqNow : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h) (addr : U128) :
    ∃ s' own' reports cs,
      discovery.Link.request Mem s reqNow (.Withdraw addr) = ok s' ∧
      s'.now = s.now ∧
      LinkClockRelBody c₀ s targetClock l h cs ∧
      LinkClockRel c₀ s' targetClock
        (l ++ (LinkLayerProgress.startEvents cs.state.nd targetClock.val).map LinkConfigEv.normal ++
          [.directRequest6 targetClock.val (.withdraw (bytes16 addr)) own' reports]) h := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨s_t', own', reports, cs0, hrun_t, body0, cs', body'⟩ :=
    LinkConfigRel.request6_step ⟨cs, body.at_target⟩ (.Withdraw addr)
  rw [request6_withdraw_ignores_now _ targetClock reqNow addr] at hrun_t
  obtain ⟨s', hrun, rfl⟩ := (link_request6_with_now s targetClock reqNow (.Withdraw addr) s_t'
    body.at_target.inv.own_len_le body.at_target.inv.owed_start_lt body.at_target.inv.owed_len_le).mp hrun_t
  have hnow : s'.now = s.now := (request6_keeps hrun).1.2.1
  exact ⟨s', own', reports, cs0, hrun, hnow, ⟨body.clock_le, body0⟩, cs', ⟨hnow.symm ▸ body.clock_le, body'⟩⟩

/-! ## Next native receipts recovering `LinkConfigRel` / `StateInv` -/

private theorem link_advance_agrees_with_target
    {s : ArrayLink} {targetClock pollNow : U64}
    (hle : s.now.val ≤ targetClock.val)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val) :
    LinkEffect.advancedLink s pollNow = { s with now := Machines.callNow pollNow } ∧
    LinkEffect.advancedLink { s with now := targetClock } pollNow = { s with now := Machines.callNow pollNow } ∧
    Link.advance Mem s pollNow = ok { s with now := Machines.callNow pollNow } ∧
    Link.advance Mem s pollNow =
      Link.advance Mem { s with now := targetClock } pollNow := by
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
    {s : ArrayLink} {targetClock pollNow : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val) :
    ∃ (s' : ArrayLink) (es : List _root_.Link.Calls.Ev),
      Link.advance Mem s pollNow = ok s' ∧
      s'.now = Machines.callNow pollNow ∧ OnlyTime (Machines.callNow pollNow).val es ∧
      LinkConfigRel c₀ s' (l ++ es.map LinkConfigEv.normal) h := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨-, -, hadv, -⟩ := link_advance_agrees_with_target body.clock_le hreach
  obtain ⟨es, ⟨just, -⟩, hrel'⟩ := LinkConfigRel.tick_to ⟨cs, body.at_target⟩ (by exact hreach)
  exact ⟨{ s with now := Machines.callNow pollNow }, es, hadv, rfl, just, hrel'⟩

/-- **Supported boundary before recovery:** when `(Machines.callNow pollNow).val < targetClock.val`,
native `Link.advance` advances `s.now` without reaching `targetClock`, preserving
`LinkClockRel c₀ s' targetClock l h` verbatim. -/
theorem LinkClockRel.advance_below_target_keeps {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {targetClock pollNow : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h)
    (hbelow : (Machines.callNow pollNow).val < targetClock.val) :
    ∃ s', Link.advance Mem s pollNow = ok s' ∧
      s'.now = LinkEffect.advancedNow s.now pollNow ∧
      LinkClockRel c₀ s' targetClock l h := by
  obtain ⟨cs, body⟩ := rel
  have hadv := LinkEffect.advance_eq Mem s pollNow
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
    {s : ArrayLink} {targetClock pollNow : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val) :
    ∃ p s' es, linkTakes.pull s pollNow = ok (p, s') ∧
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
    dsimp only [linkTakes,
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple]
    unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
    simp only [hcond, ↓reduceIte]
  · have hpullEq : linkTakes.pull s pollNow =
        linkTakes.pull { s with now := targetClock } pollNow := by
      dsimp only [linkTakes,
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
    {s s' : ArrayLink} {targetClock reqNow pollNow : U64}
    {l : List LinkConfigEv} {h : LinkCrossed} {addr : U128}
    (rel : LinkClockRel c₀ s targetClock l h)
    (hle : targetClock.val ≤ reqNow.val) (hltMax : reqNow.val < U64.max)
    (hpoll : reqNow.val ≤ pollNow.val)
    (hNz : addr ≠ 0#u128) (hLb : addr ≠ 1#u128) (hMc : addr.val / 2 ^ 120 ≠ 0xff)
    (hFit : (∃ i < s.nd.own_len.val, (s.nd.own.val[i]?).map nd.Own.address = some addr) ∨
      s.nd.own_len.val < 4)
    (hreq : discovery.Link.request Mem s reqNow (.Install addr false none none) = ok s') :
    s'.due.val ≤ reqNow.val ∧
    ∃ es_req p s'' es_pull,
      linkTakes.pull s' pollNow = ok (p, s'') ∧
      (p = .Nothing ∨ ∃ x, p = .Up x) ∧
      LinkConfigRel c₀ s'' (l ++ es_req ++ es_pull) (h ++ Machines.Calls.pulled p) := by
  obtain ⟨cs0, body0⟩ := rel
  have hinv0 := body0.at_target.inv
  have hdue_le : s'.due.val ≤ reqNow.val :=
    (request6_valid_unicast_due_and_enabled (s := s) hinv0.medium hinv0.device_mtu_bounds.1
      hinv0.dad_one hinv0.own_len_le hinv0.owed_start_lt hinv0.owed_len_le
      hNz hLb hMc hFit hreq).1
  obtain ⟨s'1, own', reports, es_t, cs1, hrun1, _, -, -, hrel1⟩ :=
    LinkClockRel.request6_step ⟨cs0, body0⟩ hle (.Install addr false none none)
  cases Library.ok_inj (hreq.symm.trans hrun1)
  have hreach : reqNow.val ≤ (Machines.callNow pollNow).val := by
    rw [Machines.callNow_val]; omega
  obtain ⟨p, s'', es_pull, hpull, hcases, hbr⟩ := LinkClockRel.pull_step hrel1 hreach
  rcases hbr with ⟨_, hlt, -, -, -, -, -⟩ | ⟨_, hrel'', _⟩
  · exfalso; have : pollNow.val < s'.due.val := hlt; omega
  · exact ⟨hdue_le, es_t.map LinkConfigEv.normal ++
      (LinkLayerProgress.startEvents cs1.state.nd reqNow.val).map LinkConfigEv.normal ++
      [.directRequest6 reqNow.val (readAddressRequest (.Install addr false none none)) own' reports],
      p, s'', es_pull, hpull, hcases, by simpa [List.append_assoc] using hrel''⟩

/-- **Next native Ethernet frame arrival receipt:** at any `pollNow` with
`targetClock.val ≤ (Machines.callNow pollNow).val`, actual
`linkTakes.arrive s pollNow below` agrees identically with arriving at
`{ s with now := targetClock }`, preserves exact observable `Arrival` outcomes,
and recovers FULL original `LinkConfigRel` (and `StateInv`) on both normal
arrival and control-only `OwesPrepare ∨ HeldBack` drops. -/
theorem LinkClockRel.arrive_recovers {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {targetClock pollNow : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val)
    (below : fictionet_interface_frames.Wire (Slice U8))
    (fits : below.bytes.length ≤ s.receive_limit.val) :
    ∃ (a : _) (s' : _) (es : List _root_.Link.Calls.Ev),
      linkTakes.arrive s pollNow below = ok (a, s') ∧
      (a = .Done ∨ ∃ x, a = .Up x) ∧
      (LinkConfigRel c₀ s' (l ++ es.map LinkConfigEv.normal)
          (h ++ .below below :: Machines.Calls.answer a) ∨
       (a = .Done ∧
          (Machines.Calls.OwesPrepare linkTakes s pollNow ∨
            Machines.Calls.HeldBack linkTakes s pollNow) ∧
          LinkConfigRel c₀ s' (l ++ es.map LinkConfigEv.normal) (h ++ [.offered below]))) := by
  obtain ⟨cs, body⟩ := rel
  have hmed : s.medium = .Ethernet := body.at_target.inv.medium
  have hreach_call : targetClock.val ≤ (Machines.callNow (Machines.callNow pollNow)).val := by
    rw [LinkLayerState.callNow_callNow]; exact hreach
  obtain ⟨-, -, -, hadvEq⟩ := link_advance_agrees_with_target
    (s := { s with medium := .Ethernet }) body.clock_le hreach_call
  have harrEq : linkTakes.arrive s pollNow below =
      linkTakes.arrive { s with now := targetClock } pollNow below := by
    dsimp only [linkTakes,
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple]
    unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
    rw [Machines.call_time_eq, bind_ok, hmed]
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    have hmed_t : ({ { s with now := targetClock } with medium := .Ethernet } : ArrayLink) =
        { { s with medium := .Ethernet } with now := targetClock } := rfl
    rw [hmed_t, hadvEq]
  obtain ⟨a, s', es, q', post⟩ := arrive_dispatch_top_spec body.at_target.inv pollNow below fits
  have hrun_s : linkTakes.arrive s pollNow below = ok (a, s') := by
    rw [harrEq]; exact post.run
  have hsol' : SolicitAtInv s' := arrive_preserves_solicitAtInv post.run body.at_target.inv.medium body.at_target.solicit_at
  have hcap' : ResolutionCapacity s' :=
    LinkLayerResCap.arrive_preserves_resolution_capacity body.at_target.inv body.at_target.cap_fresh.1 post.run
  have hnowLe : targetClock.val ≤ s'.now.val := by rw [post.now_eq]; exact le_max_left _ _
  have hclean' : LinkLayerTop.SettledAt (effectiveConfig c₀ cs) { s with now := targetClock } cs.state s'.now.val →
      LinkLayerTop.SettledAt (effectiveConfig c₀ cs) s' q' s'.now.val := by
    rw [post.now_eq]; exact post.clean
  rcases post.below_eq with ⟨hb, hu⟩ | ⟨rfl, howes, _, _, hb, hu⟩
  · have hnodef : ∀ e ∈ es, ∀ t, e ≠ .deferred t := by
      rintro e he t rfl
      have hmem : _root_.Link.Calls.Below.later ∈ es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).below :=
        List.mem_flatMap.mpr ⟨_, he, by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps]⟩
      rw [hb] at hmem; simp at hmem
    obtain ⟨es_all, qf, body', -⟩ :=
      body.at_target.normal_extend (xs := .below below :: Machines.Calls.answer a) post.runs
        (by rcases post.cases with rfl | ⟨x, rfl⟩ <;> simpa [Machines.Calls.answer, Machines.Calls.tookBelow, linkReading] using hb)
        (by rcases post.cases with rfl | ⟨x, rfl⟩ <;> simpa [Machines.Calls.answer, Machines.Calls.tookAbove] using post.above_nil)
        (by rcases post.cases with rfl | ⟨x, rfl⟩
            · rw [hu]; exact .nil
            · rw [hu]; exact .cons rfl .nil)
        (by rcases post.cases with rfl | ⟨x, rfl⟩ <;> (rw [post.down_nil]; exact .nil))
        post.inv hsol' hcap' hnowLe hnodef hclean' post.puts (.inr post.plainFrame)
    exact ⟨a, s', es_all, hrun_s, post.cases, Or.inl ⟨{ cs with state := qf }, body'⟩⟩
  · have hnodef : ∀ e ∈ es, ∀ t, e ≠ .deferred t :=
      LinkLayerProgress.no_deferred_of_below_nil (List.flatMap_eq_nil_iff.mp hb)
    obtain ⟨es_all, qf, body', -⟩ :=
      body.at_target.normal_extend (xs := [.offered below]) post.runs
        (by simpa [Machines.Calls.tookBelow] using hb)
        (by simpa [Machines.Calls.tookAbove] using post.above_nil)
        (by rw [hu]; exact .nil)
        (by rw [post.down_nil]; exact .nil)
        post.inv hsol' hcap' hnowLe hnodef hclean' post.puts
    have hprepEq : ∀ (u : ArrayLink), u.now.val ≤ targetClock.val →
        linkLayer.prepare u pollNow = linkLayer.prepare { u with now := targetClock } pollNow := by
      intro u hu
      obtain ⟨-, -, -, hadvU⟩ := link_advance_agrees_with_target hu hreach
      dsimp only [linkLayer, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal,
        Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare]
      have hmem : Mem = Mem := rfl
      rw [hmem, hadvU]
    have howes_s : Machines.Calls.OwesPrepare linkTakes s pollNow ∨
        Machines.Calls.HeldBack linkTakes s pollNow := by
      rcases howes with ⟨hd, s1, hp⟩ | ⟨s1, hunb, hd, s2, hp⟩
      · left; exact ⟨hd, s1, (hprepEq s body.clock_le).trans hp⟩
      · right
        have hunb_t := LinkEffect.unblocked_eq Mem { s with now := targetClock }
        cases Library.ok_inj (hunb.symm.trans hunb_t)
        have hEq_def : ({ { s with now := targetClock } with deferred := .Never } : ArrayLink) =
            { { s with deferred := .Never } with now := targetClock } := rfl
        rw [hEq_def] at hp
        exact ⟨{ s with deferred := .Never }, LinkEffect.unblocked_eq Mem s,
          hd, s2, (hprepEq { s with deferred := .Never } body.clock_le).trans hp⟩
    exact ⟨.Done, s', es_all, hrun_s, Or.inl rfl, Or.inr ⟨rfl, howes_s, { cs with state := qf }, body'⟩⟩

/-- **Idle/no-frame `tx.Stack.prepare_lower_link` recovery (`linkLayer.prepare`):**
at any `pollNow` with `targetClock.val ≤ (Machines.callNow pollNow).val`, actual
`linkLayer.prepare s pollNow` agrees identically with preparing at
`{ s with now := targetClock }`, sets `s'.now = Machines.callNow pollNow`, and
recovers original `StateInv (effectiveConfig c₀ cs) s' q'` for both `o = none`
and `o = some hd`. -/
theorem LinkClockRel.prepare_recovers_stateInv {c₀ : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {targetClock pollNow : U64}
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
    have hmem : LinkLayerState.Mem = Mem := rfl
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
    have run := (LinkEffect.prepare_effect Mem { s with now := targetClock } pollNow (some hd) s').mp hprep_t
    have read {s1 s2 s3 : ArrayLink} (settle : LinkEffect.PrepareSettle Mem { s with now := targetClock } pollNow s1 s2 s3) :
        s3.now = Machines.callNow pollNow ∧ ∃ q3, StateInv (effectiveConfig c₀ cs) s3 q3 := by
      obtain ⟨q3, post⟩ := LinkLayerWakeProgress.settle_post body.at_target.inv settle
      obtain rfl := Library.ok_inj ((LinkEffect.advance_eq Mem _ pollNow).symm.trans settle.advance)
      exact ⟨post.now_eq.trans (congrArg Link.now ha2), q3, post.inv⟩
    cases run with
    | owed settle => exact read settle
    | nd settle => exact read settle
    | due settle _ _ _ _ _ hdue harp =>
      obtain ⟨hnow3, _, inv3⟩ := read settle
      obtain ⟨d', hd', hdb, -⟩ := LinkLayerNdCore.next_due_spec _ inv3.own_len_le
      cases Library.ok_inj (hdue.symm.trans hd')
      cases harp with
      | request _ hreq =>
        obtain ⟨o', sr, _, qr, post⟩ := LinkLayerArp.request_header_spec (inv3.with_due hdb)
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hreq.symm.trans post.run)
        exact ⟨by rw [post.frame]; exact hnow3, qr, post.inv⟩
    | idle settle _ _ _ harp =>
      obtain ⟨hnow3, _, inv3⟩ := read settle
      cases harp with
      | request _ hreq =>
        obtain ⟨o', sr, _, qr, post⟩ := LinkLayerArp.request_header_spec inv3
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hreq.symm.trans post.run)
        exact ⟨by rw [post.frame]; exact hnow3, qr, post.inv⟩

end LinkLayerForm
