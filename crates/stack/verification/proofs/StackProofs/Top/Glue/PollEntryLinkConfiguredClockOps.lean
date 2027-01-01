import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollConfigureLinkClockRel
import StackProofs.Effect.Tx.PrepareLowerIdle
import StackProofs.Effect.Stack.SyncLinkDue
import LinkLayer.Effect.Pull
import LinkLayer.Top.Form.Ethernet.Calls
import LinkLayer.Top.Form.Ethernet.Prepare
import LinkLayer.Top.LimitKept
import LinkLayer.Top.ReachedClock
import StackProofs.Top.Glue.PollRelation

/-! # Native Link `.request6` chronology and fused Link-crossing recovery receipts

Reuses `PollEntryLinkConfiguredMeets` and `PollEntryLinkClockSpec` /
`PollConfigureLinkClockRel` to prove:
1. `LinkConfigureChronology` and `stack_configure_link_chronology`: exact
   native `.request6` chronology for `Stack.configure = ok (true, out)` under
   only the monotonic clock guard (`CombinedLinkMonotonicGuard`, no
   `clockAligned` assumption), isolating `LinkClockRel` strictly to genuine
   clock lag (`addrs6Len ≠ 0 ∧ self.link.now < self.last_now`) and recovering
   immediate `LinkConfigRel` when `addrs6Len = 0 ∨ self.link.now = self.last_now`.
2. Fused next-Link-crossing recovery receipts upgrading `PollEntryLinkClockSpec`
   to full configured Link `MeetsRfc` postconditions (`At`, `OnTime`, `Hands`, `refused`,
   `emit`, `unsent`, `deferred`, `¬ Due`, `Finished`):
   - `linkClockRel_arrive_recovers_meets` (`lm.takes.arrive`)
   - `linkClockRel_pull_recovers_meets` (`lm.takes.pull`, preserving the fast
     pull branch that leaves `LinkClockRel` intact for `prepare_lower`, while
     recovering full `LinkConfigRel` on the slow path)
   - `linkClockRel_want_recovers_meets` and `linkClockRel_call_recovers_meets`
   - `linkClockRel_unblocked_keeps` and `linkClockRel_resolving_v6_keeps`. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_layer_link
open Machines Machines.Calls
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerNdCore LinkLayerNdBridge LinkDriven LinkEffect

set_option autoImplicit false

open LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-! ## Section 1: Exact `.request6` chronology receipt for `Stack.configure` -/

/-- Exact native Link chronology witness produced by `Stack.configure ... = ok (true, out)`
starting from `LinkConfigRel c₀ self.link g₁ h₁` under only `CombinedLinkMonotonicGuard`. -/
structure LinkConfigureChronology {im : IpMemory}
    (c₀ : _root_.Link.Calls.Config) (self : stackOn! lm im)
    (addrs4 : Array Cidr4 8#usize) (addrs4Len : Usize)
    (addrs6 : Array Cidr6 8#usize) (addrs6Len : Usize) (routing : fictionet_layer_ip.given.Routing)
    (out : stackOn! lm im) (g₁ : List LinkConfigEv) (h₁ : LinkCrossed)
    (es₁ : List LinkConfigEv) (targetClock : U64) : Prop where
  target_eq : targetClock = if addrs6Len = 0#usize then self.link.now else self.last_now
  steps : Nonempty (StackConfigureSteps (clocked self) addrs4 addrs4Len addrs6 addrs6Len routing out)
  clock_le : out.link.now.val ≤ targetClock.val
  now_eq : out.link.now = self.link.now
  last_now_eq : out.last_now = self.last_now
  medium_eq : out.link.medium = self.link.medium
  stable : LinkConfigStable self.link out.link
  clock_rel : LinkClockRel c₀ out.link targetClock (g₁ ++ es₁) h₁
  zero_lag : addrs6Len = 0#usize ∨ self.link.now = self.last_now →
    LinkConfigRel c₀ out.link (g₁ ++ es₁) h₁
  pending_reports : ∃ cs',
    LinkClockRelBody c₀ out.link targetClock (g₁ ++ es₁) h₁ cs' ∧
    cs'.state.nd.owedUp = (linkPendingReports out.link).map readOwedUp

/-- Derive the exact `.request6` chronology receipt from native
`Stack.configure ... = ok (true, out)` under `CombinedLinkMonotonicGuard`
(without any `clockAligned` assumption). -/
theorem stack_configure_link_chronology {im : IpMemory}
    {c₀ : _root_.Link.Calls.Config}
    {self out : stackOn! lm im} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (hcfg : Stack.configure lm.mem im.mem self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (hMono : CombinedLinkMonotonicGuard self addrs6Len)
    (hrel : LinkConfigRel c₀ self.link g₁ h₁) :
    let targetClock : U64 := if addrs6Len = 0#usize then self.link.now else self.last_now
    ∃ es₁, LinkConfigureChronology c₀ self addrs4 addrs4Len addrs6 addrs6Len routing
      out g₁ h₁ es₁ targetClock := by
  intro targetClock
  obtain ⟨hSteps, hStable, -, -, hLastNow⟩ := stack_configure_factor hcfg
  obtain ⟨es₁, hClkRel, hNowEq, hMedEq, hRec0⟩ :=
    stack_configure_link_preserves_linkClockRel hcfg hMono hrel
  obtain ⟨cs', body'⟩ := hClkRel
  refine ⟨es₁,
    { target_eq := rfl
      steps := hSteps
      clock_le := body'.clock_le
      now_eq := hNowEq
      last_now_eq := hLastNow
      medium_eq := hMedEq
      stable := hStable
      clock_rel := ⟨cs', body'⟩
      zero_lag := fun hzl => by
        rcases hzl with hz | heq
        · exact hRec0 hz
        · have hTcEq : targetClock = self.link.now := by
            by_cases hz : addrs6Len = 0#usize
            · simp [targetClock, hz]
            · simp [targetClock, hz, heq]
          exact LinkClockRel.to_linkConfigRel ⟨cs', body'⟩ (hNowEq.trans hTcEq.symm)
      pending_reports := ⟨cs', body', LinkClockRel.pending_reports_eq body'⟩ }⟩

/-! ## Section 2: The stack's lower prepare at the staged Link clock -/

/-- Link/IP prepare agrees with the target-clock view once its first
Link prepare reads a clock at or beyond the staged target. -/
theorem chain_prepare_eq_at_link_target
    {im : IpMemory} (network : Network lm im) {targetClock now : U64}
    (clock : network.lower.now.val ≤ targetClock.val)
    (reached : targetClock.val ≤ (Machines.callNow now).val) :
    StackDriven.Prepare.chainPrepare lm im network now =
      StackDriven.Prepare.chainPrepare lm im
        { network with lower := { network.lower with now := targetClock } } now := by
  have linkEq := ReachedClock.prepare (s := network.lower) clock reached
  unfold StackDriven.Prepare.chainPrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
  change lm.takes.LayerInst.prepare network.lower now =
    lm.takes.LayerInst.prepare { network.lower with now := targetClock } now at linkEq
  rw [linkEq]

/-- The native lower prepare agrees with preparation at the staged Link
clock. Both branches replace the input Link state before continuing into IP. -/
theorem stack_prepare_lower_eq_at_link_target
    {im : IpMemory} (s : stackOn! lm im) {targetClock : U64}
    (clock : s.link.now.val ≤ targetClock.val)
    (reached : targetClock.val ≤ (Machines.callNow s.last_now).val) :
    tx.Stack.prepare_lower lm.mem im.mem s =
      tx.Stack.prepare_lower lm.mem im.mem { s with link := { s.link with now := targetClock } } := by
  have prepareEq := ReachedClock.prepare (s := s.link) clock reached
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      lm.mem s.link s.last_now =
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      lm.mem { s.link with now := targetClock } s.last_now at prepareEq
  have advanceEq := ReachedClock.advance (s := s.link) clock reached
  unfold tx.Stack.prepare_lower tx.Stack.needs_link_drain tx.Stack.prepare_lower_link tx.Stack.prepare_link
  simp only [prepareEq, advanceEq]

/-- Exact native low-level transmit replay is insensitive to the pre-prepare
Link clock when both clocks are reached by this prepare. -/
theorem lower_step_eq_at_link_target
    {im : IpMemory} {D : Type} (driver : device.Device D) (s : stackOn! lm im)
    (timestamp : fictionet_core.Time) (dev : D) {targetClock : U64}
    (clock : s.link.now.val ≤ targetClock.val)
    (reached : targetClock.val ≤ (Machines.callNow s.last_now).val) :
    iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s timestamp dev =
      iface.egress.InterfaceOf.lower_step lm.mem im.mem driver
        { s with link := { s.link with now := targetClock } } timestamp dev := by
  unfold iface.egress.InterfaceOf.lower_step
  rw [stack_prepare_lower_eq_at_link_target s clock reached]

/-! ## Section 3: Fused next-Link-crossing recovery receipts (full configured `MeetsRfc`) -/

/-- **Fused Operation A (`receive_frames` / `lm.takes.arrive`):** at any
`pollNow` with `targetClock ≤ callNow pollNow`, native `lm.takes.arrive`
recovers full `LinkConfigRel` with all configured `MeetsRfc.arrive` postconditions. -/
theorem linkClockRel_arrive_recovers_meets {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {targetClock pollNow : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val)
    (below : fictionet_interface_frames.Wire (Slice U8)) (fits : below.bytes.length ≤ s.receive_limit.val) :
    ∃ a s', lm.takes.arrive s pollNow below = ok (a, s') ∧
      Machines.Calls.Hands (fun _ _ => True) below a ∧
      ((∃ es, LinkConfigRel c₀ s' (l ++ es) (h ++ .below below :: Machines.Calls.answer a) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l pollNow) es ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) l es
          ((linkConfigRfc c₀).clock l pollNow) ((linkConfigRfc c₀).clock l pollNow) ∧
        (a = .Held → Machines.Calls.HeldThen lm.takes (linkConfigRfc c₀)
          (fun _ _ => True) (LinkConfigRel c₀) s' (l ++ es) (h ++ [.below below]) pollNow) ∧
        ∀ x, a = .Up x → ∀ why, True → ∃ s'' es', lm.takes.refused s' pollNow why = ok s'' ∧
          LinkConfigRel c₀ s'' (l ++ es ++ es')
            (h ++ .below below :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) pollNow) es' ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
            ((linkConfigRfc c₀).clock (l ++ es) pollNow)
            ((linkConfigRfc c₀).clock (l ++ es) pollNow)) ∨
       (a = .Done ∧
        (Machines.Calls.OwesPrepare lm.takes s pollNow ∨ Machines.Calls.HeldBack lm.takes s pollNow) ∧
        (linkConfigRfc c₀).controlOnly l (linkReading.below (Machines.Calls.downs h) (.record below)) ∧
        ∃ es, LinkConfigRel c₀ s' (l ++ es) (h ++ [.offered below]) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l pollNow) es ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) l es
            ((linkConfigRfc c₀).clock l pollNow) ((linkConfigRfc c₀).clock l pollNow))) := by
  obtain ⟨cs, body⟩ := rel
  have hmed : s.medium = .Ethernet := body.at_target.inv.medium
  obtain ⟨a, s', harr, hhands, hdisj⟩ :=
    linkConfigRel_arrive_spec pollNow below ⟨cs, body.at_target⟩ fits
  refine ⟨a, s', (ReachedClock.arrive body.clock_le hreach hmed below).trans harr, hhands, ?_⟩
  rcases hdisj with ⟨es, hr, hat, hon, hhe, hrf, -⟩ | ⟨rfl, howes, -, hctrl, es, hr, hat, hon, -⟩
  · refine Or.inl ⟨es, hr, hat, hon, hhe, fun x up why back => ?_⟩
    obtain ⟨s'', es', refused, rel, at_time, on_time, -⟩ := hrf x up why back
    exact ⟨s'', es', refused, rel, at_time, on_time⟩
  · right
    refine ⟨rfl, ?_, hctrl, es, hr, hat, hon⟩
    rcases howes with ⟨hd, s1, hp⟩ | ⟨s1, hunb, hd, s2, hp⟩
    · left; exact ⟨hd, s1, (ReachedClock.prepare body.clock_le hreach).trans hp⟩
    · right
      have hunb_t := LinkEffect.unblocked_eq lm.mem { s with now := targetClock }
      cases Library.ok_inj (hunb.symm.trans hunb_t)
      have hEq_def : ({ { s with now := targetClock } with deferred := .Never } : lm.State) =
          { { s with deferred := .Never } with now := targetClock } := rfl
      rw [hEq_def] at hp
      exact ⟨{ s with deferred := .Never }, LinkEffect.unblocked_eq lm.mem s, hd, s2,
        (ReachedClock.prepare (s := { s with deferred := .Never }) body.clock_le hreach).trans hp⟩

/-- **Fused Operation B (`pull_phase` / `lm.takes.pull`):** at any `pollNow`
with `targetClock ≤ callNow pollNow`:
- on the fast path (`owed_up_len = 0 ∧ pollNow < due ∧ pollNow < arp_due`),
  returns `(.Nothing, s)` untouched and preserves `LinkClockRel` verbatim
  (leaving the lagged relation ready for `tx.Stack.prepare_lower`);
- on the slow path (forced immediately on any valid fitting unicast IPv6
  install via `tentative_install_forces_pull_recovery`), recovers full
  `LinkConfigRel` with all configured `MeetsRfc.pull` postconditions and
  strict `pullsLeft` drop on `.Up`. -/
theorem linkClockRel_pull_recovers_meets {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {targetClock pollNow : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val) :
    ∃ p s' es, lm.takes.pull s pollNow = ok (p, s') ∧
      (p = .Nothing ∨ ∃ x, p = .Up x) ∧
      ((s.owed_up_len = 0#usize ∧ pollNow < s.due ∧ pollNow < s.arp_due ∧
          p = .Nothing ∧ s' = s ∧ es = [] ∧ LinkClockRel c₀ s targetClock l h) ∨
       (¬ (s.owed_up_len = 0#usize ∧ pollNow < s.due ∧ pollNow < s.arp_due) ∧
          LinkConfigRel c₀ s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l pollNow) es ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) l es
            ((linkConfigRfc c₀).clock l pollNow) ((linkConfigRfc c₀).clock l pollNow) ∧
          (∀ x, p = .Up x → pullsLeft pollNow s' < pullsLeft pollNow s) ∧
          (∀ x, p = .Up x → ∀ why, True → ∃ s'' es', lm.takes.refused s' pollNow why = ok s'' ∧
            LinkConfigRel c₀ s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
            (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) pollNow) es' ∧
            Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
              ((linkConfigRfc c₀).clock (l ++ es) pollNow)
              ((linkConfigRfc c₀).clock (l ++ es) pollNow)))) := by
  obtain ⟨cs, body⟩ := rel
  by_cases hfast : s.owed_up_len = 0#usize ∧ pollNow < s.due ∧ pollNow < s.arp_due
  · exact ⟨.Nothing, s, [], LinkEffect.pull_fast lm.mem s pollNow hfast.1 hfast.2.1 hfast.2.2,
      Or.inl rfl, Or.inl ⟨hfast.1, hfast.2.1, hfast.2.2, rfl, rfl, rfl, cs, body⟩⟩
  · have hbusy : ¬ LinkEffect.Quiet s pollNow := fun q => by
      simp only [LinkEffect.Quiet, Bool.and_eq_true, decide_eq_true_eq] at q
      exact hfast ⟨q.1.1, q.1.2, q.2⟩
    obtain ⟨p, s', es, hpull, hrel', hat, hon, href, -⟩ :=
      linkConfigRel_pull_spec pollNow ⟨cs, body.at_target⟩
    have hpull_s := (ReachedClock.pull_busy (s := s) body.clock_le hreach hbusy).trans hpull
    have hcases : p = .Nothing ∨ ∃ x, p = .Up x := by
      cases p with
      | Nothing => exact Or.inl rfl
      | Up x => exact Or.inr ⟨x, rfl⟩
      | Taken => exact absurd hpull (pull_ne_taken _ _ _)
    obtain ⟨p0, s0, _, hpull0, -, hbr0⟩ := LinkClockRel.pull_step ⟨cs, body⟩ hreach
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hpull0.symm.trans hpull_s)
    refine ⟨p0, s0, es, hpull_s, hcases, Or.inr ⟨hfast, hrel', hat, hon, ?_, fun x up why back => by
      obtain ⟨s'', es', run, rel', at', on', -⟩ := href x up why back
      exact ⟨s'', es', run, rel', at', on'⟩⟩⟩
    rcases hbr0 with ⟨h1, h2, h3, -⟩ | ⟨-, -, hlow⟩
    · exact absurd ⟨h1, h2, h3⟩ hfast
    · exact hlow

/-- Advancing `lm.layer.want` at `targetClock ≤ callNow pollNow` recovers full `LinkConfigRel`. -/
theorem linkClockRel_want_recovers_meets {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {targetClock pollNow : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val)
    (rq : fictionet_interface_packets.Frame U32) :
    ∃ s' es, lm.layer.want s pollNow rq = ok s' ∧
      LinkConfigRel c₀ s' (l ++ es) h ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l pollNow) es ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l pollNow) ((linkConfigRfc c₀).clock l pollNow) := by
  obtain ⟨cs, body⟩ := rel
  have hmed : s.medium = .Ethernet := body.at_target.inv.medium
  have hEq := ReachedClock.want body.clock_le hreach hmed rq
  obtain ⟨s', es, hw, hrel', hat, hon, -⟩ := linkConfigRel_want_spec pollNow rq ⟨cs, body.at_target⟩
  exact ⟨s', es, hEq.trans hw, hrel', hat, hon⟩

/-- Advancing `linkApi.call` at `targetClock ≤ callNow pollNow` recovers full `LinkConfigRel`. -/
theorem linkClockRel_call_recovers_meets {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {targetClock pollNow : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val)
    (call : fictionet_interface_packets.LinkCall) :
    ∃ x s' es, linkApi.call s pollNow call = ok (x, s') ∧
      LinkConfigRel c₀ s' (l ++ es) (h ++ [.above (.call call), .up (.answer x)]) ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l pollNow) es ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l pollNow) ((linkConfigRfc c₀).clock l pollNow) := by
  obtain ⟨cs, body⟩ := rel
  have hEq := ReachedClock.call body.clock_le hreach call
  obtain ⟨x, s', es, hc, hrel', hat, hon, -⟩ :=
    linkConfigRel_call_spec pollNow call trivial ⟨cs, body.at_target⟩
  exact ⟨x, s', es, hEq.trans hc, hrel', hat, hon⟩

/-- Non-advancing `lm.layer.unblocked` preserves `LinkClockRel` verbatim while lagging. -/
theorem linkClockRel_unblocked_keeps {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {targetClock : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h) :
    ∃ s', lm.layer.unblocked s = ok s' ∧ LinkClockRel c₀ s' targetClock l h := by
  obtain ⟨cs, body⟩ := rel
  refine ⟨{ s with deferred := .Never }, LinkEffect.unblocked_eq lm.mem s, cs, body.clock_le, ?_⟩
  have hTarget : ({ { s with deferred := .Never } with now := targetClock } : lm.State) =
      { { s with now := targetClock } with deferred := .Never } := rfl
  rw [hTarget]
  exact { body.at_target with
    inv := StateInv.mark body.at_target.inv .Never (fun _ hn => nomatch hn) (fun _ hn => nomatch hn) }

/-- Non-advancing `Link.resolving_v6` preserves `LinkClockRel` verbatim while lagging. -/
theorem linkClockRel_resolving_v6_keeps {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {targetClock : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h)
    (request : fictionet_interface_packets.Frame U32) :
    ∃ token,
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 lm.mem s request =
        ok (token, s) ∧
      LinkClockRel c₀ s targetClock l (h ++ token.toList.map fun t => Ev.resolving t.val) := by
  obtain ⟨token, run, _⟩ := LinkEffect.resolving_v6_read s request
  refine ⟨token, run, ?_⟩
  cases token with
  | none => simpa using rel
  | some t =>
    obtain ⟨cs, body⟩ := rel
    have prior := body.at_target.kept
    refine ⟨cs, body.clock_le, { body.at_target with kept := ⟨prior.allowed, ?_, ?_, ?_, ?_⟩ }⟩
    · simpa [tookBelow_append, tookBelow] using prior.below
    · simpa [tookAbove_append, tookAbove] using prior.above
    · simpa using prior.up
    · simpa using prior.down

end StackGlue.Poll
