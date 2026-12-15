import StackProofs.Top.Glue.PollEntryLinkConfiguredMeets
import StackProofs.Top.Glue.PollEntryCombinedClockRoutesReplay
import StackProofs.Effect.Tx.PrepareLowerIdle
import StackProofs.Effect.Stack.SyncLinkDue

/-! # Native Link `.request6` chronology and fused Link-crossing recovery receipts

Reuses `PollEntryLinkConfiguredMeets` and `PollEntryLinkClockSpec` /
`PollEntryCombinedClockRoutesReplay` to prove:
1. `LinkConfigureChronology` and `stack_configure_link_chronology`: exact
   native `.request6` chronology for `Stack.configure = ok (true, out)` under
   only the monotonic clock guard (`CombinedLinkMonotonicGuard`, no
   `clockAligned` assumption), isolating `LinkClockRel` strictly to genuine
   clock lag (`addrs6Len ≠ 0 ∧ self.link.now < self.last_now`) and recovering
   immediate `LinkConfigRel` when `addrs6Len = 0 ∨ self.link.now = self.last_now`.
2. Fused next-Link-crossing recovery receipts upgrading `PollEntryLinkClockSpec`
   to full configured Link `MeetsRfc` postconditions (`At`, `OnTime`, `Hands`, `refused`,
   `emit`, `unsent`, `deferred`, `¬ Due`, `Finished`):
   - `linkClockRel_arrive_recovers_meets` (`linkTakes.arrive`)
   - `linkClockRel_pull_recovers_meets` (`linkTakes.pull`, preserving the fast
     pull branch that leaves `LinkClockRel` intact for `prepare_lower`, while
     recovering full `LinkConfigRel` on the slow path)
   - `linkClockRel_prepare_recovers_meets` (`linkLayer.prepare`)
   - `linkClockRel_prepare_link_recovers` and `linkClockRel_prepare_lower_entry_recovers`
     (actual active `needs_link_drain = true` and quiet `needs_link_drain = false`
     branches of `tx.Stack.prepare_lower`)
   - `linkClockRel_want_recovers_meets` and `linkClockRel_call_recovers_meets`
   - `linkClockRel_unblocked_keeps` and `linkClockRel_resolving_v6_keeps`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_layer_link
open Machines Machines.Calls
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerNdCore LinkLayerNdBridge LinkDriven LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: Exact `.request6` chronology receipt for `Stack.configure` -/

/-- Exact native Link chronology witness produced by `Stack.configure ... = ok (true, out)`
starting from `LinkConfigRel c₀ self.link g₁ h₁` under only `CombinedLinkMonotonicGuard`. -/
structure LinkConfigureChronology {R MB : Usize}
    (c₀ : _root_.Link.Calls.Config) (self : Stack R MB)
    (addrs4 : Array Cidr4 8#usize) (addrs4Len : Usize)
    (addrs6 : Array Cidr6 8#usize) (addrs6Len : Usize) (routing : Routing)
    (out : Stack R MB) (g₁ : List LinkConfigEv) (h₁ : LinkCrossed)
    (es₁ : List LinkConfigEv) (targetClock : U64) : Prop where
  target_eq : targetClock = if addrs6Len = 0#usize then self.link.now else self.last_now
  steps : Nonempty (StackConfigureSteps self addrs4 addrs4Len addrs6 addrs6Len routing out)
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
theorem stack_configure_link_chronology {R MB : Usize}
    {c₀ : _root_.Link.Calls.Config}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : Routing}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (hcfg : Stack.configure self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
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

/-- Native `Stack.configure = ok (true, out)` also composes directly from an
already-lagging `LinkClockRel c₀ self.link t₀ g₁ h₁` whenever
`addrs6Len = 0#usize ∨ t₀.val ≤ self.last_now.val`. -/
theorem stack_configure_link_preserves_linkClockRel_from_lag {R MB : Usize}
    {c₀ : _root_.Link.Calls.Config}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : Routing}
    {t₀ : U64} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (hcfg : Stack.configure self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (hMono : addrs6Len = 0#usize ∨ t₀.val ≤ self.last_now.val)
    (hrel : LinkClockRel c₀ self.link t₀ g₁ h₁) :
    let nextTarget : U64 := if addrs6Len = 0#usize then t₀ else self.last_now
    ∃ es₁,
      LinkClockRel c₀ out.link nextTarget (g₁ ++ es₁) h₁ ∧
      out.link.now = self.link.now ∧ out.link.medium = self.link.medium := by
  intro nextTarget
  obtain ⟨⟨steps⟩, hLinkStable, -, -, -⟩ := stack_configure_factor hcfg
  rcases steps with ⟨_, len6, _, _, link0, _, link1, _, _, bcastSlice, link2, link3, link4, _, _, _, _,
    _, hLen6, _, _, _, hLoop0Step, hLoop1, _, hBcast, hLoop2, hLoop3Step, _, _, _, _, _, hLinkEq, _⟩
  rcases hLoop0Step with ⟨t_0, hLoop0, hLink0Eq⟩
  rcases hLoop3Step with ⟨t_3, hLoop3, hLink4Eq⟩
  obtain ⟨es0, hrel0, hnow0⟩ := configure_loop0_preserves_linkClockRel hLoop0 hrel
  rw [← hLink0Eq] at hrel0 hnow0
  obtain ⟨es1, hrel1, hnow1⟩ := configure_loop1_preserves_linkClockRel hLoop1 hrel0
  obtain ⟨link2', hBcast', hnow2, hrel2⟩ := LinkClockRel.set_ipv4_broadcasts_step hrel1 bcastSlice
  cases Library.ok_inj (hBcast.symm.trans hBcast')
  have hZeroIff : len6.val ≤ (0#usize : Usize).val ↔ addrs6Len = 0#usize := by
    unfold address_count at hLen6
    obtain ⟨m, hm, hLen6⟩ := Library.bind_ok_inv hLen6
    have hmVal : m.val = 8 := by
      unfold IFACE_MAX_ADDR_COUNT fictionet_layer_ip.ADDRESSES at hm
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec
        (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
      cases Library.ok_inj (hv.symm.trans hm); simpa using hvv
    by_cases hlt : addrs6Len < m
    · simp only [hlt, ↓reduceIte, ok.injEq] at hLen6; subst hLen6
      have h0 : (0#usize : Usize).val = 0 := rfl
      exact ⟨fun hle => UScalar.eq_of_val_eq (by omega), fun hn => by subst hn; exact Nat.le_refl _⟩
    · simp only [hlt, ↓reduceIte, ok.injEq] at hLen6; subst hLen6
      have h0 : (0#usize : Usize).val = 0 := rfl
      have hge : m.val ≤ addrs6Len.val := by have : ¬ (addrs6Len.val < m.val) := hlt; omega
      exact ⟨fun hle => by exfalso; omega, fun hn => by subst hn; exfalso; omega⟩
  have hMono2 : len6.val ≤ (0#usize : Usize).val ∨ t₀.val ≤ self.last_now.val :=
    hMono.elim (fun h0 => Or.inl (hZeroIff.mpr h0)) Or.inr
  obtain ⟨es3, hrel3, hnow3⟩ := configure_loop2_preserves_linkClockRel hLoop2 hMono2 hrel2
  have hTcEq : (if len6.val ≤ (0#usize : Usize).val then t₀ else self.last_now) = nextTarget := by
    by_cases hz : addrs6Len = 0#usize
    · simp only [nextTarget, hz, ↓reduceIte, hZeroIff.mpr hz]
    · have hnz : ¬ (len6.val ≤ (0#usize : Usize).val) := fun h => hz (hZeroIff.mp h)
      simp only [nextTarget, hz, hnz, ↓reduceIte]
  rw [hTcEq] at hrel3
  obtain ⟨es4, hrel4, hnow4⟩ := configure_loop3_preserves_linkClockRel hLoop3 hrel3
  rw [← hLink4Eq] at hrel4 hnow4
  have hNowOut : out.link.now = self.link.now := by
    rw [hLinkEq]; exact hnow4.trans (hnow3.trans (hnow2.trans (hnow1.trans hnow0)))
  refine ⟨es0 ++ es1 ++
      [.directSetIpv4Broadcasts ((bcastSlice.val.take (min link1.broadcasts_capacity.val 4)).map bytes4)] ++
      es3 ++ es4, ?_, hNowOut, hLinkStable.1⟩
  rw [hLinkEq]; simpa [List.append_assoc] using hrel4

/-! ## Section 2: Clock-agreement helpers for advancing Link operations -/

private theorem link_advance_agrees_with_target_local
    {s : StackDriven.LinkState} {targetClock pollNow : U64}
    (hle : s.now.val ≤ targetClock.val)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val) :
    LinkEffect.advancedLink s pollNow = { s with now := Machines.callNow pollNow } ∧
    LinkEffect.advancedLink { s with now := targetClock } pollNow = { s with now := Machines.callNow pollNow } ∧
    Link.advance Mem s pollNow = Link.advance Mem { s with now := targetClock } pollNow := by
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
  exact ⟨ha1, ha2, by rw [LinkEffect.advance_eq, LinkEffect.advance_eq, ha1, ha2]⟩

private theorem link_prepare_eq_at_target
    {s : StackDriven.LinkState} {targetClock pollNow : U64}
    (hle : s.now.val ≤ targetClock.val)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val) :
    linkLayer.prepare s pollNow = linkLayer.prepare { s with now := targetClock } pollNow := by
  obtain ⟨-, -, hadvEq⟩ := link_advance_agrees_with_target_local hle hreach
  dsimp only [linkLayer, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal,
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare]
  rw [hadvEq]

/-- Link/IP prepare agrees with the target-clock view once its first
Link prepare reads a clock at or beyond the staged target. -/
theorem chain_prepare_eq_at_link_target
    {R MB : Usize} (network : Network R MB) {targetClock now : U64}
    (clock : network.lower.now.val ≤ targetClock.val)
    (reached : targetClock.val ≤ (Machines.callNow now).val) :
    StackDriven.Prepare.chainPrepare R MB network now =
      StackDriven.Prepare.chainPrepare R MB
        { network with lower := { network.lower with now := targetClock } } now := by
  have linkEq := link_prepare_eq_at_target (s := network.lower) clock reached
  unfold StackDriven.Prepare.chainPrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
  change StackDriven.Prepare.linkTakes.LayerInst.prepare network.lower now =
    StackDriven.Prepare.linkTakes.LayerInst.prepare { network.lower with now := targetClock } now at linkEq
  rw [linkEq]

/-- The native lower prepare agrees with preparation at the staged Link
clock. Both branches replace the input Link state before continuing into IP. -/
theorem stack_prepare_lower_eq_at_link_target
    {R MB : Usize} (s : Stack R MB) {targetClock : U64}
    (clock : s.link.now.val ≤ targetClock.val)
    (reached : targetClock.val ≤ (Machines.callNow s.last_now).val) :
    tx.Stack.prepare_lower s =
      tx.Stack.prepare_lower { s with link := { s.link with now := targetClock } } := by
  have prepareEq := link_prepare_eq_at_target (s := s.link) clock reached
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      Mem s.link s.last_now =
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      Mem { s.link with now := targetClock } s.last_now at prepareEq
  have advanceEq := (link_advance_agrees_with_target_local (s := s.link) clock reached).2.2
  unfold tx.Stack.prepare_lower tx.Stack.needs_link_drain tx.Stack.prepare_lower_link tx.Stack.prepare_link
  simp only [prepareEq, advanceEq]

/-- Exact native low-level transmit replay is insensitive to the pre-prepare
Link clock when both clocks are reached by this prepare. -/
theorem lower_step_eq_at_link_target
    {R MB : Usize} {D : Type} (driver : device.Device D) (s : Stack R MB)
    (timestamp : time.Instant) (dev : D) {targetClock : U64}
    (clock : s.link.now.val ≤ targetClock.val)
    (reached : targetClock.val ≤ (Machines.callNow s.last_now).val) :
    iface.egress.InterfaceOf.lower_step driver s timestamp dev =
      iface.egress.InterfaceOf.lower_step driver
        { s with link := { s.link with now := targetClock } } timestamp dev := by
  unfold iface.egress.InterfaceOf.lower_step
  rw [stack_prepare_lower_eq_at_link_target s clock reached]

private theorem link_arrive_eq_at_target
    {s : StackDriven.LinkState} {targetClock pollNow : U64}
    (hmed : s.medium = .Ethernet)
    (hle : s.now.val ≤ targetClock.val)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val)
    (below : fictionet_interface_frames.Wire (Slice U8)) :
    linkTakes.arrive s pollNow below = linkTakes.arrive { s with now := targetClock } pollNow below := by
  have hreach_call : targetClock.val ≤ (Machines.callNow (Machines.callNow pollNow)).val := by
    rw [LinkLayerState.callNow_callNow]; exact hreach
  obtain ⟨-, -, hadvEq⟩ := link_advance_agrees_with_target_local
    (s := { s with medium := .Ethernet }) hle hreach_call
  dsimp only [linkTakes,
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple]
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
  rw [Machines.call_time_eq, bind_ok, hmed]
  simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  have hmed_t : ({ { s with now := targetClock } with medium := .Ethernet } : StackDriven.LinkState) =
      { { s with medium := .Ethernet } with now := targetClock } := rfl
  rw [hmed_t, hadvEq]

private theorem link_want_eq_at_target
    {s : StackDriven.LinkState} {targetClock pollNow : U64}
    (hmed : s.medium = .Ethernet)
    (hle : s.now.val ≤ targetClock.val)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val)
    (rq : fictionet_interface_packets.Frame U32) :
    linkLayer.want s pollNow rq = linkLayer.want { s with now := targetClock } pollNow rq := by
  obtain ⟨-, -, hadvEq⟩ := link_advance_agrees_with_target_local
    (s := { s with medium := .Ethernet }) hle hreach
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s pollNow rq =
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem
      { s with now := targetClock } pollNow rq
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
  rw [hmed]
  simp only [Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  have hmed_t : ({ { s with now := targetClock } with medium := .Ethernet } : StackDriven.LinkState) =
      { { s with medium := .Ethernet } with now := targetClock } := rfl
  rw [hmed_t, hadvEq]

private theorem link_call_eq_at_target
    {s : StackDriven.LinkState} {targetClock pollNow : U64}
    (hle : s.now.val ≤ targetClock.val)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val)
    (call : fictionet_interface_packets.LinkCall) :
    linkApi.call s pollNow call = linkApi.call { s with now := targetClock } pollNow call := by
  obtain ⟨-, -, hadvEq⟩ := link_advance_agrees_with_target_local hle hreach
  change fictionet_layer_link.Link.call Mem s pollNow call =
    fictionet_layer_link.Link.call Mem { s with now := targetClock } pollNow call
  unfold fictionet_layer_link.Link.call
  rw [hadvEq]

/-! ## Section 3: Fused next-Link-crossing recovery receipts (full configured `MeetsRfc`) -/

/-- **Fused Operation A (`receive_frames` / `linkTakes.arrive`):** at any
`pollNow` with `targetClock ≤ callNow pollNow`, native `linkTakes.arrive`
recovers full `LinkConfigRel` with all configured `MeetsRfc.arrive` postconditions. -/
theorem linkClockRel_arrive_recovers_meets {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {targetClock pollNow : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val)
    (below : fictionet_interface_frames.Wire (Slice U8)) :
    ∃ a s', linkTakes.arrive s pollNow below = ok (a, s') ∧
      Machines.Calls.Hands (fun _ _ => True) below a ∧
      ((∃ es, LinkConfigRel c₀ s' (l ++ es) (h ++ .below below :: Machines.Calls.answer a) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l pollNow) es ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) l es
          ((linkConfigRfc c₀).clock l pollNow) ((linkConfigRfc c₀).clock l pollNow) ∧
        (a = .Held → Machines.Calls.HeldThen linkTakes (linkConfigRfc c₀)
          (fun _ _ => True) (LinkConfigRel c₀) s' (l ++ es) (h ++ [.below below]) pollNow) ∧
        ∀ x, a = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s' pollNow why = ok s'' ∧
          LinkConfigRel c₀ s'' (l ++ es ++ es')
            (h ++ .below below :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) pollNow) es' ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
            ((linkConfigRfc c₀).clock (l ++ es) pollNow)
            ((linkConfigRfc c₀).clock (l ++ es) pollNow)) ∨
       (a = .Done ∧
        (Machines.Calls.OwesPrepare linkTakes s pollNow ∨ Machines.Calls.HeldBack linkTakes s pollNow) ∧
        (linkConfigRfc c₀).controlOnly l (linkReading.below (Machines.Calls.downs h) (.record below)) ∧
        ∃ es, LinkConfigRel c₀ s' (l ++ es) (h ++ [.offered below]) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l pollNow) es ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) l es
            ((linkConfigRfc c₀).clock l pollNow) ((linkConfigRfc c₀).clock l pollNow))) := by
  obtain ⟨cs, body⟩ := rel
  have hmed : s.medium = .Ethernet := body.at_target.inv.medium
  have harrEq := link_arrive_eq_at_target hmed body.clock_le hreach below
  obtain ⟨a, s', harr, hhands, hdisj⟩ :=
    linkConfigRel_arrive_spec pollNow below ⟨cs, body.at_target⟩
  refine ⟨a, s', harrEq.trans harr, hhands, ?_⟩
  rcases hdisj with hnorm | ⟨rfl, howes, hctrl, hrest⟩
  · exact Or.inl hnorm
  · right
    refine ⟨rfl, ?_, hctrl, hrest⟩
    rcases howes with ⟨hd, s1, hp⟩ | ⟨s1, hunb, hd, s2, hp⟩
    · left; exact ⟨hd, s1, (link_prepare_eq_at_target body.clock_le hreach).trans hp⟩
    · right
      have hunb_t := LinkEffect.unblocked_eq Mem { s with now := targetClock }
      cases Library.ok_inj (hunb.symm.trans hunb_t)
      have hEq_def : ({ { s with now := targetClock } with deferred := .Never } : StackDriven.LinkState) =
          { { s with deferred := .Never } with now := targetClock } := rfl
      rw [hEq_def] at hp
      exact ⟨{ s with deferred := .Never }, LinkEffect.unblocked_eq Mem s, hd, s2,
        (link_prepare_eq_at_target (s := { s with deferred := .Never }) body.clock_le hreach).trans hp⟩

/-- **Fused Operation B (`pull_phase` / `linkTakes.pull`):** at any `pollNow`
with `targetClock ≤ callNow pollNow`:
- on the fast path (`owed_up_len = 0 ∧ pollNow < due ∧ pollNow < arp_due`),
  returns `(.Nothing, s)` untouched and preserves `LinkClockRel` verbatim
  (leaving the lagged relation ready for `tx.Stack.prepare_lower`);
- on the slow path (forced immediately on any valid fitting unicast IPv6
  install via `tentative_install_forces_pull_recovery`), recovers full
  `LinkConfigRel` with all configured `MeetsRfc.pull` postconditions and
  strict `pullsLeft` drop on `.Up`. -/
theorem linkClockRel_pull_recovers_meets {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {targetClock pollNow : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val) :
    ∃ p s' es, linkTakes.pull s pollNow = ok (p, s') ∧
      (p = .Nothing ∨ ∃ x, p = .Up x) ∧
      ((s.owed_up_len = 0#usize ∧ pollNow < s.due ∧ pollNow < s.arp_due ∧
          p = .Nothing ∧ s' = s ∧ es = [] ∧ LinkClockRel c₀ s targetClock l h) ∨
       (¬ (s.owed_up_len = 0#usize ∧ pollNow < s.due ∧ pollNow < s.arp_due) ∧
          LinkConfigRel c₀ s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l pollNow) es ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) l es
            ((linkConfigRfc c₀).clock l pollNow) ((linkConfigRfc c₀).clock l pollNow) ∧
          (∀ x, p = .Up x → pullsLeft pollNow s' < pullsLeft pollNow s) ∧
          (∀ x, p = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s' pollNow why = ok s'' ∧
            LinkConfigRel c₀ s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
            (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) pollNow) es' ∧
            Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
              ((linkConfigRfc c₀).clock (l ++ es) pollNow)
              ((linkConfigRfc c₀).clock (l ++ es) pollNow)))) := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨ha1, ha2, hadvEq⟩ := link_advance_agrees_with_target_local body.clock_le hreach
  by_cases hfast : s.owed_up_len = 0#usize ∧ pollNow < s.due ∧ pollNow < s.arp_due
  · have hcond : ((s.owed_up_len = 0#usize) && (pollNow < s.due) && (pollNow < s.arp_due)) = true := by
      simp [hfast.1, hfast.2.1, hfast.2.2]
    refine ⟨.Nothing, s, [], ?_, Or.inl rfl, Or.inl ⟨hfast.1, hfast.2.1, hfast.2.2, rfl, rfl, rfl, cs, body⟩⟩
    dsimp only [linkTakes,
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple]
    unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
    simp only [hcond, ↓reduceIte]
  · have hcf : ((s.owed_up_len = 0#usize) && (pollNow < s.due) && (pollNow < s.arp_due)) = false := by
      cases hc : ((s.owed_up_len = 0#usize) && (pollNow < s.due) && (pollNow < s.arp_due))
      · rfl
      · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hfast ⟨hc.1.1, hc.1.2, hc.2⟩
    have hpullEq : linkTakes.pull s pollNow = linkTakes.pull { s with now := targetClock } pollNow := by
      dsimp only [linkTakes,
        Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple]
      unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      unfold Link.pull_owed
      rw [hadvEq]
    obtain ⟨p, s', es, hpull, hrel', hat, hon, href⟩ :=
      linkConfigRel_pull_spec pollNow ⟨cs, body.at_target⟩
    have hcases : p = .Nothing ∨ ∃ x, p = .Up x := by
      cases p with
      | Nothing => exact Or.inl rfl
      | Up x => exact Or.inr ⟨x, rfl⟩
      | Taken => exact absurd hpull (pull_ne_taken _ _ _)
    have hplEq : pullsLeft pollNow s = pullsLeft pollNow { s with now := targetClock } := by
      unfold pullsLeft; rw [ha1, ha2]
    refine ⟨p, s', es, hpullEq.trans hpull, hcases, Or.inr ⟨hfast, hrel', hat, hon, ?_, href⟩⟩
    intro x hpEq
    subst hpEq
    rw [hplEq]
    exact pullsLeft_lowers body.at_target.inv body.at_target.cap_fresh.1 hpull

/-- **Fused Operation C (`linkLayer.prepare`):** at any `pollNow` with
`targetClock ≤ callNow pollNow`, native `linkLayer.prepare` unconditionally
advances `s'.now = Machines.callNow pollNow` and recovers full `LinkConfigRel`
with all configured `MeetsRfc.prepare` postconditions (`emit`, `unsent`,
`deferred`, `OnTime (t + 1) t`, `¬ Due`, `Finished`). -/
theorem linkClockRel_prepare_recovers_meets {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {targetClock pollNow : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val) :
    ∃ o s' es, linkLayer.prepare s pollNow = ok (o, s') ∧
      s'.now = Machines.callNow pollNow ∧
      LinkConfigRel c₀ s' (l ++ es) h ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l pollNow) es ∧
      (∀ hd, o = some hd →
        hd.len.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧
        hd.len.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) l es
          ((linkConfigRfc c₀).clock l pollNow) ((linkConfigRfc c₀).clock l pollNow) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', linkLayer.emit s' pollNow out = ok (s'', out') ∧ out'.length = hd.len.val ∧
            LinkConfigRel c₀ s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) pollNow) es' ∧
            Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
              ((linkConfigRfc c₀).clock (l ++ es) pollNow)
              ((linkConfigRfc c₀).clock (l ++ es) pollNow)) ∧
        (∀ f : fictionet_interface_datagrams.SendRefusal,
          ∃ s'' es', linkLayer.unsent s' pollNow f = ok s'' ∧
            LinkConfigRel c₀ s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
            (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) pollNow) es' ∧
            Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
              ((linkConfigRfc c₀).clock (l ++ es) pollNow)
              ((linkConfigRfc c₀).clock (l ++ es) pollNow)) ∧
        (∃ s'' es', linkLayer.deferred s' pollNow = ok s'' ∧
          Machines.Calls.DeferredThen (linkConfigRfc c₀) linkReading (LinkConfigRel c₀) s'' (l ++ es) es' h
            hd.requested pollNow ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) pollNow) es' ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
            ((linkConfigRfc c₀).clock (l ++ es) pollNow)
            ((linkConfigRfc c₀).clock (l ++ es) pollNow))) ∧
      (o = none →
        Machines.Calls.OnTime (linkConfigRfc c₀) l es
          ((linkConfigRfc c₀).clock l pollNow + 1) ((linkConfigRfc c₀).clock l pollNow) ∧
        ((∃ s'', linkTakes.pull s' pollNow = ok (.Nothing, s'')) →
          (∀ w : U64, linkLayer.wake s' = ok w → (linkConfigRfc c₀).clock l pollNow < w.val →
            ¬ (linkConfigRfc c₀).Due (l ++ es) ((linkConfigRfc c₀).clock l pollNow)) ∧
          ∀ w : U64, linkLayer.wake s' = ok w → w.val = U64.max →
            (linkConfigRfc c₀).Recoverable (l ++ es) ((linkConfigRfc c₀).latest (l ++ es)) →
            (linkConfigRfc c₀).Finished (l ++ es))) := by
  obtain ⟨cs, body⟩ := rel
  have hprepEq := link_prepare_eq_at_target body.clock_le hreach
  obtain ⟨o, s', es, hprep, hrel', hat, hsome, hnone⟩ :=
    linkConfigRel_prepare_spec LinkLayerNdBridge.topDeps pollNow ⟨cs, body.at_target⟩
  have hprep_s : linkLayer.prepare s pollNow = ok (o, s') := hprepEq.trans hprep
  obtain ⟨-, hnow', -⟩ := LinkClockRel.prepare_recovers_stateInv body hreach hprep_s
  exact ⟨o, s', es, hprep_s, hnow', hrel', hat, hsome, hnone⟩

/-- Active `tx.Stack.prepare_link` recovers full `LinkConfigRel` on `self1.link`
with `self1.link.now = Machines.callNow self.last_now` and `self1.ip = self.ip`. -/
theorem linkClockRel_prepare_link_recovers {R MB : Usize}
    {c₀ : _root_.Link.Calls.Config}
    {self : Stack R MB} {targetClock : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ self.link targetClock l h)
    (hreach : targetClock.val ≤ (Machines.callNow self.last_now).val) :
    ∃ o self1 es,
      tx.Stack.prepare_link self = ok (o, self1) ∧
      self1.link.now = Machines.callNow self.last_now ∧
      self1.ip = self.ip ∧ self1.last_now = self.last_now ∧ self1.turn = self.turn ∧
      self1.link_due.val = min self1.link.due.val self1.link.arp_due.val ∧
      LinkConfigRel c₀ self1.link (l ++ es) h ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l self.last_now) es := by
  obtain ⟨o0, link1, es, hprep, hnow1, hrel1, hat, -, -⟩ :=
    linkClockRel_prepare_recovers_meets rel hreach
  have hprep' :
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
        Mem self.link self.last_now = ok (o0, link1) := hprep
  have hsync_eq := StackEffect.sync_link_due_eq { self with link := link1 }
  let self1 : Stack R MB :=
    if link1.due < link1.arp_due then { self with link := link1, link_due := link1.due }
    else { self with link := link1, link_due := link1.arp_due }
  have hsync : Stack.sync_link_due { self with link := link1 } = ok self1 := by
    rw [hsync_eq]; dsimp only [self1]; split <;> rfl
  have hDueEq : self1.link_due.val = min self1.link.due.val self1.link.arp_due.val := by
    dsimp only [self1]
    split
    · rename_i hlt; have : link1.due.val < link1.arp_due.val := hlt; simp only; omega
    · rename_i hge; have : ¬ (link1.due.val < link1.arp_due.val) := hge; simp only; omega
  have hFields : self1.link = link1 ∧ self1.ip = self.ip ∧
      self1.last_now = self.last_now ∧ self1.turn = self.turn := by
    dsimp only [self1]; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  cases o0 with
  | none =>
    refine ⟨none, self1, es, ?_, hFields.1 ▸ hnow1, hFields.2.1, hFields.2.2.1, hFields.2.2.2,
      hDueEq, hFields.1 ▸ hrel1, hat⟩
    unfold tx.Stack.prepare_link
    rw [hprep', Std.bind_ok, uncurry_apply_pair, hsync, Std.bind_ok]
  | some hd =>
    by_cases hlt : hd.len < hd.least
    · refine ⟨some { len := hd.len, frame_len := hd.least }, self1, es, ?_,
        hFields.1 ▸ hnow1, hFields.2.1, hFields.2.2.1, hFields.2.2.2, hDueEq, hFields.1 ▸ hrel1, hat⟩
      unfold tx.Stack.prepare_link
      rw [hprep', Std.bind_ok, uncurry_apply_pair, hsync, Std.bind_ok]; simp only [hlt, ↓reduceIte]
    · refine ⟨some { len := hd.len, frame_len := hd.len }, self1, es, ?_,
        hFields.1 ▸ hnow1, hFields.2.1, hFields.2.2.1, hFields.2.2.2, hDueEq, hFields.1 ▸ hrel1, hat⟩
      unfold tx.Stack.prepare_link
      rw [hprep', Std.bind_ok, uncurry_apply_pair, hsync, Std.bind_ok]; simp only [hlt, ↓reduceIte]

/-- Exact active-or-quiet entry equation for `tx.Stack.prepare_lower self`:
whether `needs_link_drain = ok true` (calling `tx.Stack.prepare_link`) OR
`needs_link_drain = ok false` (calling `Link.advance` directly, matching
`linkLayer.prepare = ok (none, advancedLink)` when `link_due` is cached),
native `tx.Stack.prepare_lower` unconditionally advances `link.now` to
`Machines.callNow self.last_now` and recovers full `LinkConfigRel` before any
IP preparation, `header`, `wake`, or transport egress step! -/
theorem linkClockRel_prepare_lower_entry_recovers {R MB : Usize}
    {c₀ : _root_.Link.Calls.Config}
    {self : Stack R MB} {targetClock : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ self.link targetClock l h)
    (hreach : targetClock.val ≤ (Machines.callNow self.last_now).val)
    (hDue : self.link_due.val = min self.link.due.val self.link.arp_due.val) :
    (tx.Stack.needs_link_drain self = ok true ∧
      ∃ o self1 es,
        tx.Stack.prepare_link self = ok (o, self1) ∧
        self1.link.now = Machines.callNow self.last_now ∧
        self1.ip = self.ip ∧ self1.last_now = self.last_now ∧
        LinkConfigRel c₀ self1.link (l ++ es) h ∧
        tx.Stack.prepare_lower self =
          match o with
          | none => do
              let b ← tx.Stack.needs_ip_drain self1
              if b then tx.Stack.prepare_lower_ip self1
              else
                let h' ← fictionet_layer_ip.Host.path_mtu_clock (StackEffect.Tx.ipMem R MB)
                  self1.ip.host self1.last_now
                ok (none, { self1 with ip := { self1.ip with host := h' } })
          | some plan => ok (some (tx.LowerStep.Link plan), self1)) ∨
    (tx.Stack.needs_link_drain self = ok false ∧
      ∃ (link1 : StackDriven.LinkState) (es : List _root_.Link.Calls.Ev),
        Link.advance StackEffect.Tx.linkMem self.link self.last_now = ok link1 ∧
        linkLayer.prepare self.link self.last_now = ok (none, link1) ∧
        link1.now = Machines.callNow self.last_now ∧
        LinkConfigRel c₀ link1 (l ++ es.map LinkConfigEv.normal) h ∧
        tx.Stack.prepare_lower self = do
          let b1 ← tx.Stack.needs_ip_drain { self with link := link1 }
          if b1 then tx.Stack.prepare_lower_ip { self with link := link1 }
          else
            let h' ← fictionet_layer_ip.Host.path_mtu_clock (StackEffect.Tx.ipMem R MB)
              self.ip.host self.last_now
            ok (none, { self with link := link1, ip := { self.ip with host := h' } })) := by
  cases hneed : (self.link.owed_len > 0#usize) || (self.last_now >= self.link_due) with
  | true =>
    left
    have hnd : tx.Stack.needs_link_drain self = ok true := by
      unfold tx.Stack.needs_link_drain; rw [hneed]
    obtain ⟨o, self1, es, hpl, hnow1, hip1, hln1, -, -, hrel1, -⟩ :=
      linkClockRel_prepare_link_recovers rel hreach
    refine ⟨hnd, o, self1, es, hpl, hnow1, hip1, hln1, hrel1, ?_⟩
    unfold tx.Stack.prepare_lower
    rw [hnd, Std.bind_ok]; simp only [↓reduceIte]
    unfold tx.Stack.prepare_lower_link
    rw [hpl, Std.bind_ok]; rfl
  | false =>
    right
    have hnd : tx.Stack.needs_link_drain self = ok false := by
      unfold tx.Stack.needs_link_drain; rw [hneed]
    obtain ⟨cs, body⟩ := rel
    have hclkLe : self.link.now.val ≤ self.last_now.val := by
      have h1 := body.clock_le
      have h2 := Machines.callNow_val self.last_now
      omega
    obtain ⟨link1, es, hadv, hnow1, hrel1⟩ := LinkClockRel.recover_by_advance ⟨cs, body⟩ hreach
    have hprepNone : linkLayer.prepare self.link self.last_now = ok (none, link1) := by
      have h1 := StackDriven.Prepare.link_prepare_when_stack_skips self hnd hDue hclkLe
      have h2 := LinkEffect.advance_eq StackEffect.Tx.linkMem self.link self.last_now
      rw [hadv, ok.injEq] at h2
      simpa [← h2] using h1
    refine ⟨hnd, link1, es, hadv, hprepNone, hnow1, hrel1, ?_⟩
    unfold tx.Stack.prepare_lower
    rw [hnd, Std.bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hadv' :
        fictionet_layer_link.Link.advance StackEffect.Tx.linkMem self.link self.last_now = ok link1 :=
      hadv
    change fictionet_layer_link.Link.advance StackEffect.Tx.linkMem self.link self.last_now >>= _ = _
    simp only [hadv', bind_tc_ok]

/-- Advancing `linkLayer.want` at `targetClock ≤ callNow pollNow` recovers full `LinkConfigRel`. -/
theorem linkClockRel_want_recovers_meets {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {targetClock pollNow : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h)
    (hreach : targetClock.val ≤ (Machines.callNow pollNow).val)
    (rq : fictionet_interface_packets.Frame U32) :
    ∃ s' es, linkLayer.want s pollNow rq = ok s' ∧
      LinkConfigRel c₀ s' (l ++ es) h ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l pollNow) es ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l pollNow) ((linkConfigRfc c₀).clock l pollNow) := by
  obtain ⟨cs, body⟩ := rel
  have hmed : s.medium = .Ethernet := body.at_target.inv.medium
  have hEq := link_want_eq_at_target hmed body.clock_le hreach rq
  obtain ⟨s', es, hw, hrel', hat, hon⟩ := linkConfigRel_want_spec pollNow rq ⟨cs, body.at_target⟩
  exact ⟨s', es, hEq.trans hw, hrel', hat, hon⟩

/-- Advancing `linkApi.call` at `targetClock ≤ callNow pollNow` recovers full `LinkConfigRel`. -/
theorem linkClockRel_call_recovers_meets {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {targetClock pollNow : U64}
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
  have hEq := link_call_eq_at_target body.clock_le hreach call
  obtain ⟨x, s', es, hc, hrel', hat, hon⟩ :=
    linkConfigRel_call_spec pollNow call trivial ⟨cs, body.at_target⟩
  exact ⟨x, s', es, hEq.trans hc, hrel', hat, hon⟩

/-- Non-advancing `linkLayer.unblocked` preserves `LinkClockRel` verbatim while lagging. -/
theorem linkClockRel_unblocked_keeps {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {targetClock : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h) :
    ∃ s', linkLayer.unblocked s = ok s' ∧ LinkClockRel c₀ s' targetClock l h := by
  obtain ⟨cs, body⟩ := rel
  refine ⟨{ s with deferred := .Never }, LinkEffect.unblocked_eq Mem s, cs, body.clock_le, ?_⟩
  have hTarget : ({ { s with deferred := .Never } with now := targetClock } : StackDriven.LinkState) =
      { { s with now := targetClock } with deferred := .Never } := rfl
  rw [hTarget]
  exact { body.at_target with
    inv := StateInv.mark body.at_target.inv .Never (fun _ hn => nomatch hn) (fun _ hn => nomatch hn) }

/-- Non-advancing `Link.resolving_v6` preserves `LinkClockRel` verbatim while lagging. -/
theorem linkClockRel_resolving_v6_keeps {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {targetClock : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s targetClock l h)
    (request : fictionet_interface_packets.Frame U32) :
    ∃ token,
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 Mem s request =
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

#print axioms stack_configure_link_chronology
#print axioms stack_configure_link_preserves_linkClockRel_from_lag
#print axioms linkClockRel_arrive_recovers_meets
#print axioms linkClockRel_pull_recovers_meets
#print axioms chain_prepare_eq_at_link_target
#print axioms stack_prepare_lower_eq_at_link_target
#print axioms lower_step_eq_at_link_target
#print axioms linkClockRel_prepare_recovers_meets
#print axioms linkClockRel_prepare_link_recovers
#print axioms linkClockRel_prepare_lower_entry_recovers
#print axioms linkClockRel_want_recovers_meets
#print axioms linkClockRel_call_recovers_meets
#print axioms linkClockRel_unblocked_keeps
#print axioms linkClockRel_resolving_v6_keeps

end StackGlue.Poll
