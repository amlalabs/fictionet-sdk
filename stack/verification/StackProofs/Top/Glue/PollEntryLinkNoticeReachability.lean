import StackProofs.Top.Glue.PollEntryLinkNoticeOff

/-! # Bare-IP and unified three-medium Link notice reachability (`HandsOff`)

Completes the per-medium `ToIp` link-notice classification across `68..65535`:
1. `BareIpNotices`: preserved across every `Link.Calls.Step` and `LinkConfigStep`
   when `c₀.bareIp = true`, `c₀.transmits = 0`, and `c₀.supportsLifetimes = false`.
2. `bareIpConfigRel_hands_notice_classification`: `BareIpConfigRel` never emits
   `ToIp.Parameters` at any MTU, never emits `ToIp.Address` or `Ipv6` packets
   below `1280`, and restricts any `ToIp.Address` at `1280..65535` strictly to
   `AddressReport.Assigned`.
3. `configuredLinkRelForMedium_hands_six_notice_mtu`: unified `HandsOff` across
   `LinkConfigRel`, `DisabledV6EthConfigRel`, and `BareIpConfigRel` proving
   `linkSixNoticeMtuOk deviceMtu` at the exact effective device MTU. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open Machines Machines.Calls
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

section BareIpNoticesInvariant

open _root_.Link.Calls

/-- Bare-IP notice invariant valid across the entire `68..65535` MTU range:
no routers, no neighbor cache, all owned IPv6 entries immediately assigned with
infinite lifetimes, and `owedUp` never holds `Up.parameters` or non-assigned
`Up.report` notices (and when `deviceMtu < 1280`, holds no IPv6/report notices). -/
structure BareIpNotices (n : NdState) : Prop where
  routersNone : ∀ a, n.routers a = none
  cacheNone : ∀ a, n.cache a = none
  failedNone : ∀ a, n.failedUntil a = none
  ownAssigned : ∀ o ∈ n.own, o.status = .assigned false ∧ o.preferredUntil = none ∧ o.validUntil = none
  owedOk : ∀ u ∈ n.owedUp,
    (∀ x, u ≠ Up.ip x) ∧
    (∀ p, u ≠ Up.parameters p) ∧
    (∀ r, u = Up.report r → n.ipv6Disabled = false ∧ ∃ a, r = .assigned a)

private theorem bareIpNotices_initial (c : Config) : BareIpNotices (State.initial c).nd where
  routersNone := fun _ => rfl
  cacheNone := fun _ => rfl
  failedNone := fun _ => rfl
  ownAssigned := fun _ hm => by cases hm
  owedOk := fun _ hm => by cases hm

private theorem bareIpNotices_step {c : Config}
    (hBare : c.bareIp = true) (hTx : c.transmits = 0) (hLife : c.supportsLifetimes = false)
    {q q' : State} {e : Ev} (st : Step c q e q') (h : BareIpNotices q.nd) :
    BareIpNotices q'.nd := by
  cases e with
  | station _ => obtain ⟨_, _, -, -, rfl, -, -⟩ := st; exact { h with }
  | ipv6DisabledDrop _ _ => obtain ⟨hf, -⟩ := st; rw [hBare] at hf; cases hf
  | tick _ => obtain ⟨-, _, -, rfl⟩ := st; exact { h with }
  | arpResolutionFailed _ => obtain ⟨hf, -⟩ := st; rw [hBare] at hf; cases hf
  | nd _ _ _ _ _ _ _ _ _ => obtain ⟨-, hf, -⟩ := st; rw [hBare] at hf; cases hf
  | na _ _ _ _ _ _ _ _ => obtain ⟨-, hf, -⟩ := st; rw [hBare] at hf; cases hf
  | dropUnresolvedNa _ _ =>
    obtain ⟨-, -, _, _, _, -, -, -, -, _, rfl⟩ := st
    exact { h with }
  | expireUnresolvedAnycastNa _ _ =>
    obtain ⟨-, -, _, _, _, -, -, -, -, -, -, -, rfl⟩ := st
    exact { h with }
  | retargetNa _ _ =>
    obtain ⟨-, -, _, _, _, -, -, -, -, rfl⟩ := st
    exact { h with }
  | ns _ _ _ _ _ _ _ _ => obtain ⟨-, hf, -⟩ := st; rw [hBare] at hf; cases hf
  | nsUnsendable _ _ _ => obtain ⟨-, -, _, -, _, -, rfl⟩ := st; exact { h with }
  | nsEnds _ target => obtain ⟨-, -, -, -, -, -, _, -, _, hc, -⟩ := st; rw [h.cacheNone target] at hc; cases hc
  | dadNs _ _ _ _ _ _ _ => obtain ⟨-, hf, -⟩ := st; rw [hBare] at hf; cases hf
  | dadEnd _ a =>
    obtain ⟨-, _, htest, -⟩ := st
    exfalso
    unfold NdState.test at htest
    obtain ⟨_, o, _, hEq, hoEq, -⟩ := List.findSome?_eq_some_iff.mp htest
    have hoMem : o ∈ q.nd.own := by rw [hEq]; exact List.mem_append_right _ List.mem_cons_self
    rw [(h.ownAssigned o hoMem).1] at hoEq
    split at hoEq <;> cases hoEq
  | rs _ _ _ _ _ _ => obtain ⟨-, hf, -⟩ := st; rw [hBare] at hf; cases hf
  | nud t a ev router =>
    obtain ⟨-, hEv, -, _, -, -, rfl⟩ := st
    have hPass : q.nd.passesRouter c.resolutionOwedUp a ev = false := by
      unfold NdState.passesRouter; rw [h.routersNone a]; simp
    rcases hEv with rfl | rfl | ⟨rfl, hAny, -⟩
    · have hNud : _root_.Link.Nd.Host.nudStep (q.nd.cache a) .reachableTimeout = (none, []) := by
        rw [h.cacheNone a]; rfl
      have hAfter : q.nd.afterNud c t a .reachableTimeout router = q.nd.setEntry t a none false := by
        unfold NdState.afterNud NdState.passedNud NdState.applyNud
        simp [hPass, hNud, NdState.act]
      rw [hAfter]
      exact
        { routersNone := h.routersNone
          cacheNone := fun x => congrFun (setEntry_none_keep h.cacheNone t a false) x
          failedNone := h.failedNone, ownAssigned := h.ownAssigned, owedOk := h.owedOk }
    · have hNud : _root_.Link.Nd.Host.nudStep (q.nd.cache a) .delayTimeout = (none, []) := by
        rw [h.cacheNone a]; rfl
      have hAfter : q.nd.afterNud c t a .delayTimeout router = q.nd.setEntry t a none false := by
        unfold NdState.afterNud NdState.passedNud NdState.applyNud
        simp [hPass, hNud, NdState.act]
      rw [hAfter]
      exact
        { routersNone := h.routersNone
          cacheNone := fun x => congrFun (setEntry_none_keep h.cacheNone t a false) x
          failedNone := h.failedNone, ownAssigned := h.ownAssigned, owedOk := h.owedOk }
    · rw [h.cacheNone a] at hAny; cases hAny
  | resolve _ _ => obtain ⟨-, hf, -⟩ := st; rw [hBare] at hf; cases hf
  | send6 _ _ _ _ _ => obtain ⟨-, hf, -⟩ := st; rw [hBare] at hf; cases hf
  | collect _ a => obtain ⟨-, -, _, -, hc, -⟩ := st; rw [h.cacheNone a] at hc; cases hc
  | evict _ claim a =>
    obtain ⟨-, -, -, -, _, -, hrem⟩ := st
    cases claim with
    | peer _ =>
      rcases hrem with ⟨_, hc, -⟩ | ⟨-, hf, -⟩
      · rw [h.cacheNone a] at hc; cases hc
      · rw [h.failedNone a] at hf; cases hf
    | send _ =>
      rcases hrem with ⟨_, hc, -⟩ | ⟨_, hc, -⟩ | ⟨-, hf, -⟩
      · rw [h.cacheNone a] at hc; cases hc
      · rw [h.cacheNone a] at hc; cases hc
      · rw [h.failedNone a] at hf; cases hf
    | router _ =>
      rcases hrem with ⟨_, hc, -⟩ | ⟨_, hc, -⟩ | ⟨-, hf, -⟩
      · rw [h.cacheNone a] at hc; cases hc
      · rw [h.cacheNone a] at hc; cases hc
      · rw [h.failedNone a] at hf; cases hf
  | collectDest _ => subst st; exact { h with }
  | collectRouter _ _ _ =>
    obtain ⟨-, ⟨r₁, _, _, _, _, hr1, _⟩, -⟩ := st; rw [h.routersNone r₁] at hr1; cases hr1
  | routerExpires _ a _ =>
    obtain ⟨-, _, hr, -⟩ := st; rw [h.routersNone a] at hr; cases hr
  | age t own' reports =>
    obtain ⟨-, ⟨hOwn', hReps⟩, _, -, rfl⟩ := st
    have hAgeId : ∀ L : List _root_.Link.Nd.Host.OwnAddress,
        (∀ o ∈ L, o.status = .assigned false ∧ o.preferredUntil = none ∧ o.validUntil = none) →
        L.filterMap (fun o => (_root_.Link.Nd.Host.age t o).1) = L ∧
        L.filterMap (fun o => (_root_.Link.Nd.Host.age t o).2) = [] := by
      intro L hL
      induction L with
      | nil => exact ⟨rfl, rfl⟩
      | cons o os ih =>
        have ho := hL o List.mem_cons_self
        have hstep : _root_.Link.Nd.Host.age t o = (some o, none) := by
          unfold _root_.Link.Nd.Host.age
          rw [ho.1, ho.2.1, ho.2.2]
          rfl
        have ⟨ih1, ih2⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
        simp only [List.filterMap_cons, hstep, ih1, ih2, and_self]
    have ⟨hO, hR⟩ := hAgeId q.nd.own h.ownAssigned
    rw [hO] at hOwn'; rw [hR] at hReps
    subst hOwn'; subst hReps
    refine { h with owedOk := ?_ }
    show ∀ u ∈ pushOwedUp c.maxOwedUp q.nd.owedUp [], _
    unfold pushOwedUp; split <;> simpa using h.owedOk
  | address4 rq =>
    cases rq with
    | install _ => subst st; split <;> exact h
    | withdraw _ => subst st; exact h
  | request t rq own' reports =>
    obtain ⟨-, _, -, hreq⟩ := st
    rcases hreq with ⟨-, -, -, rfl⟩ | ⟨hAllow, hGuard, -, -, -, rfl⟩
    · exact { h with }
    · cases rq with
      | install a anycast pref val =>
        have hDis : q.nd.ipv6Disabled = false := hGuard.1
        have hPV : pref = none ∧ val = none := by
          rcases hGuard.2.2.1 with hTrue | ⟨hp, hv⟩
          · rw [hLife] at hTrue; cases hTrue
          · exact ⟨Option.isNone_iff_eq_none.mp hp, Option.isNone_iff_eq_none.mp hv⟩
        rcases hPV with ⟨rfl, rfl⟩
        unfold _root_.Link.Nd.Host.AddressRequestAllowed at hAllow
        have hNoDad : _root_.Link.Nd.Host.NeedsDad c.transmits anycast = false := by
          rw [hTx]; unfold _root_.Link.Nd.Host.NeedsDad; simp
        rcases hAllow with ⟨addr, -, -, -, -, hBody⟩ | ⟨-, hOwnEq, hRepEq⟩
        · simp only [hNoDad, Bool.false_eq_true, ↓reduceIte] at hBody
          rcases hBody with ⟨hOwnEq, hRepEq⟩
          subst hOwnEq; subst hRepEq
          refine
            { routersNone := h.routersNone, cacheNone := h.cacheNone, failedNone := h.failedNone
              ownAssigned := fun o ho => ?_
              owedOk := fun u hu => ?_ }
          · rcases List.mem_append.mp ho with h1 | h2
            · exact h.ownAssigned o (List.mem_of_mem_filter h1)
            · rw [List.mem_singleton] at h2; subst h2; exact ⟨rfl, rfl, rfl⟩
          · dsimp only at hu
            split at hu
            · exact h.owedOk u hu
            · rcases List.mem_append.mp hu with h1 | h2
              · exact h.owedOk u h1
              · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
                subst h2
                exact ⟨fun _ e => Up.noConfusion e, fun _ e => Up.noConfusion e,
                  fun r hr => ⟨hDis, a, by cases hr; rfl⟩⟩
        · subst hOwnEq; subst hRepEq
          refine { h with owedOk := ?_ }
          dsimp only
          split
          · exact h.owedOk
          · simpa using h.owedOk
      | withdraw a =>
        unfold _root_.Link.Nd.Host.AddressRequestAllowed at hAllow
        have hOR : (∀ o ∈ own', o.status = .assigned false ∧ o.preferredUntil = none ∧ o.validUntil = none) ∧
            reports = [] := by
          rcases hAllow with ⟨_, -, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
          · exact ⟨fun o ho => h.ownAssigned o (List.mem_of_mem_filter ho), rfl⟩
          · exact ⟨h.ownAssigned, rfl⟩
        rcases hOR with ⟨hOwnA, rfl⟩
        refine { h with ownAssigned := hOwnA, owedOk := ?_ }
        dsimp only
        split
        · exact h.owedOk
        · simpa using h.owedOk
  | confirm t cf =>
    obtain ⟨-, _, -, hcf⟩ := st
    rcases hcf with ⟨a, -, rfl⟩ | ⟨-, rfl⟩
    · have hNud : _root_.Link.Nd.Host.nudStep (q.nd.cache a) (_root_.Link.Nd.Host.Confirm.event cf) = (none, []) := by
        rw [h.cacheNone a]; rfl
      have hAct : (q.nd.setObservedEntry t a none false).act a [] = q.nd.setObservedEntry t a none false := by
        simp [NdState.act]
      simp only [hNud, Option.any_none, hAct]
      exact
        { routersNone := h.routersNone
          cacheNone := fun x => congrFun (setObservedEntry_none_keep h.cacheNone t a false) x
          failedNone := fun x => by simp [NdState.setObservedEntry, NdState.setEntry, h.failedNone x]
          ownAssigned := h.ownAssigned, owedOk := h.owedOk }
    · exact { h with }
  | queryReport _ _ => obtain ⟨-, rfl⟩ := st; exact h
  | queryParameters _ => obtain ⟨-, rfl⟩ := st; exact h
  | sendRefused _ _ _ => obtain ⟨-, rfl⟩ := st; exact h
  | deviceRefusedSend _ _ _ => subst st; exact h
  | deviceRefusedOwn _ dropped =>
    cases dropped with
    | keep => subst st; exact h
    | reply _ _ | request _ _ _ _ _ => obtain ⟨_, -, -, -, -, hf⟩ := st; rw [hBare] at hf; cases hf
    | na _ _ _ _ _ _ _ _ | ns _ _ _ _ _ _ _ _ | dadNs _ _ | rs _ _ _ _ _ _ =>
      obtain ⟨-, hf, -⟩ := st; rw [hBare] at hf; cases hf
  | deferred _ => obtain ⟨-, _, -, _, -, rfl⟩ := st; exact { h with }
  | up _ _ =>
    obtain ⟨pre, post, hEq, hStep⟩ := st
    simp only [hBare, Bool.true_eq_false, false_and, ↓reduceIte] at hStep
    subst hStep
    refine { h with owedOk := fun v hv => ?_ }
    apply h.owedOk v
    rw [hEq]
    rcases List.mem_append.mp hv with hp | hq
    · exact List.mem_append_left _ hp
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)
  | bareIpIn _ _ => obtain ⟨-, rfl, -⟩ := st; exact h
  | bareIpOut _ => obtain ⟨-, rfl, -⟩ := st; exact h

private theorem bareIpNotices_linkConfigRuns {c₀ : Config}
    (hBare : c₀.bareIp = true) (hTx : c₀.transmits = 0) (hLife : c₀.supportsLifetimes = false)
    {l : List LinkConfigEv} {cs : LinkConfigState}
    (run : Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs) :
    BareIpNotices cs.state.nd := by
  induction run with
  | nil h0 => subst h0; exact bareIpNotices_initial c₀
  | @snoc _ _ _ ev _ hstep ih =>
    cases ev with
    | normal _ | directAddress4 _ | directRequest6 _ _ _ _ =>
      exact bareIpNotices_step (by simpa [effectiveConfig, LinkDriven.withBroadcasts, withStation] using hBare)
        (by simpa [effectiveConfig, LinkDriven.withBroadcasts, withStation] using hTx)
        (by simpa [effectiveConfig, LinkDriven.withBroadcasts, withStation] using hLife) hstep.1 ih
    | directSetIpv4Broadcasts _ | directSetAddress _ => rw [hstep]; exact ih
    | directLearn4 _ _ _ => rw [hstep.2]; exact ih

end BareIpNoticesInvariant

/-! ## Section 2: Bare-IP and unified three-medium `HandsOff` theorems -/

/-- **Bare IP (`BareIpConfigRel`, `68..65535`)**:
rules out `ToIp.Parameters` at every MTU, rules out `ToIp.Address` and
`ToIp.Packet (.Ipv6 ..)` below `1280`, and restricts any `ToIp.Address` at
`1280..65535` strictly to `AddressReport.Assigned`. -/
theorem bareIpConfigRel_hands_notice_classification {c₀ : _root_.Link.Calls.Config} {ahead : Prop}
    {deviceMtu : U32} (hMtu : c₀.deviceMtu = deviceMtu.val) :
    HandsOff (fun s h => ∃ l, BareIpLogRel ahead c₀ s l h) (bareIpNoticeOk deviceMtu) := by
  rintro s h x ⟨l, cs, body⟩ mem
  have hBare : c₀.bareIp = true := body.inv.bareIp_true
  have hTx : c₀.transmits = 0 := body.inv.transmits_zero
  have hLife : c₀.supportsLifetimes = false := body.inv.supportsLifetimes_eq
  cases x with
  | Packet pkt =>
    cases pkt with
    | Ipv4 _ _ | Failure _ => trivial
    | Ipv6 b m =>
      exact bareIpConfig_hands_v6_ok hMtu s h (.Packet (.Ipv6 b m)) ⟨l, cs, body⟩ mem b m rfl
  | Unreachable _ => trivial
  | Parameters p =>
    have hx : Told.record (.Parameters p) ∈ ups h :=
      List.mem_filterMap.mpr ⟨_, mem, rfl⟩
    obtain ⟨u, hu, hr⟩ := LinkMtu.forall₂_mem_left body.kept.up hx
    have hueq := (linkReading_up_of_record hr).1 p rfl
    subst hueq
    obtain ⟨ev, hev, hue⟩ := List.mem_flatMap.mp hu
    obtain ⟨l₁, cs₁, cs₂, hrun₁, hst⟩ := LinkMtu.runs_mem body.runs hev
    cases ev with
    | normal e =>
      have hB := bareIpNotices_linkConfigRuns hBare hTx hLife hrun₁
      cases e with
      | up _ _ =>
        simp only [linkConfigRfc, Machines.Rfc.ofSteps, _root_.Link.Calls.rfc, List.mem_singleton] at hue
        subst hue
        obtain ⟨pre, post, hEq, -⟩ := hst.1
        exact (hB.owedOk _ (by rw [hEq]; exact List.mem_append_right _ List.mem_cons_self)).2.1 _ rfl
      | station se => cases se <;> simp [linkConfigRfc, Machines.Rfc.ofSteps, _root_.Link.Calls.rfc] at hue
      | bareIpIn _ out =>
        change _root_.Link.Calls.Up.parameters _ ∈ out.toList.map _root_.Link.Calls.Up.ip at hue
        obtain ⟨_, -, hy⟩ := List.mem_map.mp hue; cases hy
      | _ => simp [linkConfigRfc, Machines.Rfc.ofSteps, _root_.Link.Calls.rfc] at hue
    | directAddress4 _ | directSetIpv4Broadcasts _ | directRequest6 _ _ _ _
    | directSetAddress _ | directLearn4 _ _ _ =>
      simp [linkConfigRfc, Machines.Rfc.ofSteps] at hue
  | Address r =>
    have hx : Told.record (.Address r) ∈ ups h :=
      List.mem_filterMap.mpr ⟨_, mem, rfl⟩
    obtain ⟨u, hu, hr⟩ := LinkMtu.forall₂_mem_left body.kept.up hx
    have hueq := (linkReading_up_of_record hr).2.1 r rfl
    subst hueq
    obtain ⟨ev, hev, hue⟩ := List.mem_flatMap.mp hu
    obtain ⟨l₁, cs₁, cs₂, hrun₁, hst⟩ := LinkMtu.runs_mem body.runs hev
    cases ev with
    | normal e =>
      have hB := bareIpNotices_linkConfigRuns hBare hTx hLife hrun₁
      cases e with
      | up _ _ =>
        simp only [linkConfigRfc, Machines.Rfc.ofSteps, _root_.Link.Calls.rfc, List.mem_singleton] at hue
        subst hue
        obtain ⟨pre, post, hEq, -⟩ := hst.1
        obtain ⟨hDisFalse, _, hRepEq⟩ :=
          (hB.owedOk _ (by rw [hEq]; exact List.mem_append_right _ List.mem_cons_self)).2.2 _ rfl
        have hGe : 1280 ≤ deviceMtu.val := by
          rw [← hMtu]
          refine Nat.le_of_not_lt fun hlt => ?_
          have hOff := offNotices_linkConfigRuns hlt hrun₁
          rw [hOff.disabled] at hDisFalse
          cases hDisFalse
        refine ⟨hGe, ?_⟩
        cases r with
        | Assigned a => exact ⟨a, rfl⟩
        | Duplicate _ _ | Invalid _ | Deprecated _ | Preferred _ =>
          simp [_root_.Link.Calls.linkAddressReportOf] at hRepEq
      | station se => cases se <;> simp [linkConfigRfc, Machines.Rfc.ofSteps, _root_.Link.Calls.rfc] at hue
      | bareIpIn _ out =>
        change _root_.Link.Calls.Up.report _ ∈ out.toList.map _root_.Link.Calls.Up.ip at hue
        obtain ⟨_, -, hy⟩ := List.mem_map.mp hue; cases hy
      | _ => simp [linkConfigRfc, Machines.Rfc.ofSteps, _root_.Link.Calls.rfc] at hue
    | directAddress4 _ | directSetIpv4Broadcasts _ | directRequest6 _ _ _ _
    | directSetAddress _ | directLearn4 _ _ _ =>
      simp [linkConfigRfc, Machines.Rfc.ofSteps] at hue

/-- **Unified `HandsOff` across all three Link media**:
every `ToIp.Parameters` or `ToIp.Address` handed up by `configuredLinkLogRelForMedium`
carries the proof `1280 ≤ deviceMtu.val` at the exact effective device MTU. -/
theorem configuredLinkRelForMedium_hands_six_notice_mtu
    {c₀ : _root_.Link.Calls.Config} {deviceMtu : U32}
    (medium : fictionet_layer_link.Medium)
    {ahead : Prop} (hMtu : c₀.deviceMtu = deviceMtu.val) :
    HandsOff (fun s h => ∃ l, configuredLinkLogRelForMedium c₀ deviceMtu medium ahead s l h)
      (evidenceOk (some (linkSixNoticeMtuOk deviceMtu))) := by
  intro s h x hRel mem
  cases medium with
  | Ip =>
    obtain ⟨l, rel⟩ := hRel
    exact bareIpNoticeOk_imp_mtuOk (bareIpConfigRel_hands_notice_classification hMtu s h x ⟨l, rel.1⟩ mem)
  | Ethernet =>
    by_cases h1280 : 1280 ≤ deviceMtu.val
    · cases x with
      | Parameters _ | Address _ => exact h1280
      | Packet _ | Unreachable _ => trivial
    · have hDis : ∃ l, DisabledV6EthConfigRel c₀ s l h := by
        obtain ⟨l, rel⟩ := hRel
        simp only [configuredLinkLogRelForMedium, h1280, ↓reduceIte] at rel
        exact ⟨l, rel.1⟩
      exact disabledV6NoticeOk_imp_mtuOk (disabledV6EthConfigRel_hands_no_six_notices s h x hDis mem)


end StackGlue.Poll
