import StackProofs.Top.Glue.PollConfiguredPublicApplicationsCore

/-! # Low-MTU (`deviceMtu < 1280`) Link notice exclusion and `HandsOff` evidence

Strengthens `LinkMtu.Off` to `OffNotices` on `Link.Calls.Step` and
`LinkConfigStep`: when `c₀.deviceMtu < 1280`, Neighbor Discovery stays
permanently empty (`own = []`, `routers = none`, `cache = none`,
`failedUntil = none`, `routerTold = none`), so `owedUp` never holds an IP
packet, `Up.parameters`, or `Up.report`.

Exports:
- `linkSixNoticeMtuOk`, `bareIpNoticeOk`, `disabledV6NoticeOk`, and
  `linkSixNoticeMtuOk_congr`;
- `offNotices_linkConfigRuns` and `no_six_notice_up_of_offNotices`;
- `disabledV6EthConfigRel_hands_no_six_notices`: `DisabledV6EthConfigRel`
  rules out `ToIp.Parameters`, `ToIp.Address`, and `ToIp.Packet (.Ipv6 ..)`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open Machines Machines.Calls
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: Link-to-IP notice MTU evidence predicates -/

/-- Arrival evidence delivered from the reached Link layer to IP: `Parameters`
and `Address` notices only cross when the link's effective device IP MTU is at
least the 1280-octet IPv6 minimum link MTU (RFC 8200 section 5). -/
def linkSixNoticeMtuOk (deviceMtu : U32) :
    fictionet_interface_packets.ToIp (Slice U8) → Prop
  | .Parameters _ | .Address _ => 1280 ≤ deviceMtu.val
  | .Packet _ | .Unreachable _ => True

/-- `linkSixNoticeMtuOk` is invariant under replacing `deviceMtu` by any
configuration carrying the same effective MTU value. -/
theorem linkSixNoticeMtuOk_congr {m₁ m₂ : U32} (hEq : m₁.val = m₂.val)
    (b : fictionet_interface_packets.ToIp (Slice U8)) :
    linkSixNoticeMtuOk m₁ b ↔ linkSixNoticeMtuOk m₂ b := by
  cases b <;> simp [linkSixNoticeMtuOk, hEq]

/-- Strengthened bare-IP notice classification: no `Parameters` at any MTU, no
`Address` or `Ipv6` packet below `1280`, and any `Address` at `1280..65535` is
strictly `AddressReport.Assigned`. -/
def bareIpNoticeOk (deviceMtu : U32) :
    fictionet_interface_packets.ToIp (Slice U8) → Prop
  | .Parameters _ => False
  | .Address r => 1280 ≤ deviceMtu.val ∧ ∃ a, r = .Assigned a
  | .Packet (.Ipv6 _ _) => 1280 ≤ deviceMtu.val
  | .Packet (.Ipv4 _ _) | .Packet (.Failure _) | .Unreachable _ => True

/-- Strong disabled-IPv6 notice classification: neither `Parameters`, nor
`Address`, nor `Ipv6` packets cross on a link with `deviceMtu < 1280`. -/
def disabledV6NoticeOk : fictionet_interface_packets.ToIp (Slice U8) → Prop
  | .Parameters _ | .Address _ | .Packet (.Ipv6 _ _) => False
  | .Packet (.Ipv4 _ _) | .Packet (.Failure _) | .Unreachable _ => True

theorem bareIpNoticeOk_imp_mtuOk {deviceMtu : U32}
    {b : fictionet_interface_packets.ToIp (Slice U8)} (h : bareIpNoticeOk deviceMtu b) :
    linkSixNoticeMtuOk deviceMtu b := by
  cases b with
  | Parameters _ => exact False.elim h
  | Address _ => exact h.1
  | Packet _ | Unreachable _ => trivial

theorem disabledV6NoticeOk_imp_mtuOk {deviceMtu : U32}
    {b : fictionet_interface_packets.ToIp (Slice U8)} (h : disabledV6NoticeOk b) :
    linkSixNoticeMtuOk deviceMtu b := by
  cases b with
  | Parameters _ | Address _ => exact False.elim h
  | Packet _ | Unreachable _ => trivial

/-! ## Section 2: Strengthened low-MTU (`deviceMtu < 1280`) ND-quiet invariant -/

section OffNoticesInvariant

open _root_.Link.Calls

/-- Low-MTU Neighbor Discovery quietness: IPv6 is disabled, no IPv6 addresses,
routers, neighbor cache entries, or router announcements exist, and `owedUp`
never holds an IP packet, `Up.parameters`, or `Up.report`. -/
structure OffNotices (n : NdState) : Prop where
  disabled : n.ipv6Disabled = true
  ownNil : n.own = []
  routersNone : ∀ a, n.routers a = none
  cacheNone : ∀ a, n.cache a = none
  failedNone : ∀ a, n.failedUntil a = none
  routerToldNone : n.routerTold = none
  owedNoSix : ∀ u ∈ n.owedUp,
    (∀ x, u ≠ Up.ip x) ∧ (∀ p, u ≠ Up.parameters p) ∧ (∀ r, u ≠ Up.report r)

theorem OffNotices.toOff {n : NdState} (h : OffNotices n) : LinkMtu.Off n :=
  ⟨h.disabled, fun u hu x => (h.owedNoSix u hu).1 x⟩

theorem offNotices_initial {c : Config} (hc : c.deviceMtu < 1280) :
    OffNotices (State.initial c).nd where
  disabled := by
    show decide (c.deviceMtu < 1280) = true
    exact decide_eq_true hc
  ownNil := rfl
  routersNone := fun _ => rfl
  cacheNone := fun _ => rfl
  failedNone := fun _ => rfl
  routerToldNone := rfl
  owedNoSix := fun _ hm => by cases hm

theorem defaultRouter_of_none {n : NdState}
    (hR : ∀ a, n.routers a = none) {d : Option _root_.Link.Nd.Ip6}
    (hD : n.DefaultRouter d) : d = none := by
  cases d with
  | none => rfl
  | some r =>
    have hSome := hD.1
    rw [hR r] at hSome
    cases hSome

theorem setEntry_none_keep {n : NdState} (hC : ∀ x, n.cache x = none)
    (t : Nat) (a : _root_.Link.Nd.Ip6) (cf : Bool) :
    (n.setEntry t a none cf).cache = fun _ => none := by
  funext x
  simp only [NdState.setEntry]
  by_cases hx : x = a
  · subst hx; simp
  · simp [hx, hC x]

theorem setObservedEntry_none_keep {n : NdState} (hC : ∀ x, n.cache x = none)
    (t : Nat) (a : _root_.Link.Nd.Ip6) (cf : Bool) :
    (n.setObservedEntry t a none cf).cache = fun _ => none := by
  funext x
  simp only [NdState.setObservedEntry, NdState.setEntry]
  by_cases hx : x = a
  · subst hx; simp
  · simp [hx, hC x]

theorem offNotices_step {c : Config} {q q' : State} {e : Ev}
    (st : Step c q e q') (h : OffNotices q.nd) : OffNotices q'.nd := by
  have hd := h.disabled
  cases e with
  | station _ => obtain ⟨_, _, -, -, rfl, -, -⟩ := st; exact { h with }
  | ipv6DisabledDrop _ _ => obtain ⟨-, -, -, -, rfl⟩ := st; exact h
  | tick _ => obtain ⟨-, _, -, rfl⟩ := st; exact { h with }
  | arpResolutionFailed nh =>
    obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := st
    refine { h with owedNoSix := fun u hu => ?_ }
    rcases List.mem_append.mp hu with h1 | h2
    · exact h.owedNoSix u h1
    · rw [List.mem_singleton] at h2; subst h2
      exact ⟨fun _ e => Up.noConfusion e, fun _ e => Up.noConfusion e, fun _ e => Up.noConfusion e⟩
  | nd _ _ _ _ _ out _ _ _ =>
    obtain ⟨-, -, -, -, hif, _, -, hm⟩ := st
    simp only [hd, Bool.true_eq_false, false_and, ↓reduceIte] at hif
    subst hif; dsimp only at hm
    split at hm
    · exact hm.elim
    · obtain ⟨-, rfl⟩ := hm; exact { h with }
  | na _ _ _ _ _ _ _ _ => obtain ⟨-, -, h6, -⟩ := st; rw [hd] at h6; cases h6
  | dropUnresolvedNa _ _ => obtain ⟨-, h6, -⟩ := st; rw [hd] at h6; cases h6
  | expireUnresolvedAnycastNa _ _ => obtain ⟨-, h6, -⟩ := st; rw [hd] at h6; cases h6
  | retargetNa _ _ => obtain ⟨-, h6, -⟩ := st; rw [hd] at h6; cases h6
  | ns _ _ _ _ _ _ _ _ => obtain ⟨-, -, h6, -⟩ := st; rw [hd] at h6; cases h6
  | nsUnsendable _ _ _ => obtain ⟨-, h6, -⟩ := st; rw [hd] at h6; cases h6
  | nsEnds _ _ => obtain ⟨-, h6, -⟩ := st; rw [hd] at h6; cases h6
  | dadNs _ _ _ _ _ _ _ => obtain ⟨-, -, h6, -⟩ := st; rw [hd] at h6; cases h6
  | dadEnd _ a =>
    obtain ⟨-, _, htest, -⟩ := st
    unfold NdState.test at htest; rw [h.ownNil] at htest; cases htest
  | rs _ _ _ _ _ _ => obtain ⟨-, -, h6, -⟩ := st; rw [hd] at h6; cases h6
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
        { disabled := hd, ownNil := h.ownNil, routersNone := h.routersNone
          cacheNone := fun x => congrFun (setEntry_none_keep h.cacheNone t a false) x
          failedNone := h.failedNone, routerToldNone := h.routerToldNone, owedNoSix := h.owedNoSix }
    · have hNud : _root_.Link.Nd.Host.nudStep (q.nd.cache a) .delayTimeout = (none, []) := by
        rw [h.cacheNone a]; rfl
      have hAfter : q.nd.afterNud c t a .delayTimeout router = q.nd.setEntry t a none false := by
        unfold NdState.afterNud NdState.passedNud NdState.applyNud
        simp [hPass, hNud, NdState.act]
      rw [hAfter]
      exact
        { disabled := hd, ownNil := h.ownNil, routersNone := h.routersNone
          cacheNone := fun x => congrFun (setEntry_none_keep h.cacheNone t a false) x
          failedNone := h.failedNone, routerToldNone := h.routerToldNone, owedNoSix := h.owedNoSix }
    · rw [h.cacheNone a] at hAny; cases hAny
  | resolve _ _ => obtain ⟨-, -, h6, -⟩ := st; rw [hd] at h6; cases h6
  | send6 _ _ _ _ _ => obtain ⟨-, -, h6, -⟩ := st; rw [hd] at h6; cases h6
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
  | age _ own' reports =>
    obtain ⟨-, ⟨hOwn', hReps⟩, _, -, rfl⟩ := st
    rw [h.ownNil] at hOwn' hReps
    have hO : own' = [] := by simpa using hOwn'
    have hR : reports = [] := by simpa using hReps
    subst hO; subst hR
    refine { h with ownNil := rfl, owedNoSix := ?_ }
    show ∀ u ∈ pushOwedUp c.maxOwedUp q.nd.owedUp [], _
    unfold pushOwedUp; split <;> simpa using h.owedNoSix
  | address4 rq =>
    cases rq with
    | install _ => subst st; split <;> exact h
    | withdraw _ => subst st; exact h
  | request _ rq own' reports =>
    obtain ⟨-, _, -, hreq⟩ := st
    rcases hreq with ⟨-, -, -, rfl⟩ | ⟨hAllow, hGuard, -, -, -, rfl⟩
    · exact { h with }
    · cases rq with
      | install _ _ _ _ => have hFalse := hGuard.1; rw [hd] at hFalse; cases hFalse
      | withdraw a =>
        have hOR : own' = [] ∧ reports = [] := by
          unfold _root_.Link.Nd.Host.AddressRequestAllowed at hAllow
          rw [h.ownNil] at hAllow
          rcases hAllow with ⟨_, -, h1, h2⟩ | ⟨-, h1, h2⟩
          · exact ⟨by simpa [_root_.Link.Nd.Host.without] using h1, h2⟩
          · exact ⟨h1, h2⟩
        rcases hOR with ⟨rfl, rfl⟩
        refine { h with ownNil := rfl, owedNoSix := ?_ }
        dsimp only
        split
        · exact h.owedNoSix
        · simpa using h.owedNoSix
  | confirm t cf =>
    obtain ⟨-, _, -, hcf⟩ := st
    rcases hcf with ⟨a, -, rfl⟩ | ⟨-, rfl⟩
    · have hNud : _root_.Link.Nd.Host.nudStep (q.nd.cache a) (_root_.Link.Nd.Host.Confirm.event cf) = (none, []) := by
        rw [h.cacheNone a]; rfl
      have hAct : (q.nd.setObservedEntry t a none false).act a [] = q.nd.setObservedEntry t a none false := by
        simp [NdState.act]
      simp only [hNud, Option.any_none, hAct]
      exact
        { disabled := hd, ownNil := h.ownNil, routersNone := h.routersNone
          cacheNone := fun x => congrFun (setObservedEntry_none_keep h.cacheNone t a false) x
          failedNone := fun x => by simp [NdState.setObservedEntry, NdState.setEntry, h.failedNone x]
          routerToldNone := h.routerToldNone, owedNoSix := h.owedNoSix }
    · exact { h with }
  | queryReport _ _ => obtain ⟨-, rfl⟩ := st; exact h
  | queryParameters _ => obtain ⟨-, rfl⟩ := st; exact h
  | sendRefused _ _ _ => obtain ⟨-, rfl⟩ := st; exact h
  | deviceRefusedSend _ _ _ => subst st; exact h
  | deviceRefusedOwn _ dropped =>
    cases dropped with
    | keep => subst st; exact h
    | reply _ _ | request _ _ _ _ _ => obtain ⟨_, -, -, -, rfl, -⟩ := st; exact { h with }
    | na _ _ _ _ _ _ _ _ | ns _ _ _ _ _ _ _ _ | rs _ _ _ _ _ _ =>
      obtain ⟨-, -, h6, -⟩ := st; rw [hd] at h6; cases h6
    | dadNs _ _ =>
      obtain ⟨-, -, h6, -⟩ := st; rw [hd] at h6; cases h6
  | deferred _ => obtain ⟨-, _, -, _, -, rfl⟩ := st; exact { h with }
  | up u selected =>
    obtain ⟨pre, post, hEq, hStep⟩ := st
    have hSub : ∀ v ∈ pre ++ post,
        (∀ x, v ≠ Up.ip x) ∧ (∀ p, v ≠ Up.parameters p) ∧ (∀ r, v ≠ Up.report r) := by
      intro v hv
      apply h.owedNoSix v
      rw [hEq]
      rcases List.mem_append.mp hv with hp | hq
      · exact List.mem_append_left _ hp
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)
    split at hStep
    · obtain ⟨hDef, rfl⟩ := hStep
      have hSel : selected = none := defaultRouter_of_none h.routersNone hDef
      subst hSel
      dsimp only
      rw [h.routerToldNone]
      simp only [↓reduceIte]
      exact { h with routerToldNone := rfl, owedNoSix := hSub }
    · subst hStep; exact { h with owedNoSix := hSub }
  | bareIpIn _ _ => obtain ⟨-, rfl, -⟩ := st; exact h
  | bareIpOut _ => obtain ⟨-, rfl, -⟩ := st; exact h

theorem offNotices_linkConfigRuns {c₀ : Config} (hc : c₀.deviceMtu < 1280)
    {l : List LinkConfigEv} {cs : LinkConfigState}
    (run : Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs) :
    OffNotices cs.state.nd := by
  induction run with
  | nil h0 => subst h0; exact offNotices_initial hc
  | @snoc _ _ _ ev _ hstep ih =>
    cases ev with
    | normal _ | directAddress4 _ | directRequest6 _ _ _ _ =>
      exact offNotices_step hstep.1 ih
    | directSetIpv4Broadcasts _ | directSetAddress _ => rw [hstep]; exact ih
    | directLearn4 _ _ _ => rw [hstep.2]; exact ih

theorem no_six_notice_up_of_offNotices {c : Config} {q q' : State} {e : Ev}
    (st : Step c q e q') (h : OffNotices q.nd) :
    ∀ u ∈ (rfc c).up e,
      (∀ b m, u ≠ Up.ip (.ipv6 b m)) ∧ (∀ p, u ≠ Up.parameters p) ∧ (∀ r, u ≠ Up.report r) := by
  intro u hu
  refine ⟨fun b m heq => LinkMtu.no_ipv6_up st h.toOff (heq ▸ hu), ?_, ?_⟩
  · intro p heq; subst heq
    cases e with
    | up _ _ =>
      simp only [rfc, Rfc.ofSteps, List.mem_singleton] at hu; subst hu
      obtain ⟨pre, post, hEq, -⟩ := st
      exact (h.owedNoSix _ (by rw [hEq]; exact List.mem_append_right _ List.mem_cons_self)).2.1 p rfl
    | station se => cases se <;> simp [rfc, Rfc.ofSteps] at hu
    | bareIpIn _ out =>
      change Up.parameters p ∈ out.toList.map Up.ip at hu
      obtain ⟨_, -, hx⟩ := List.mem_map.mp hu; cases hx
    | _ => simp [rfc, Rfc.ofSteps] at hu
  · intro r heq; subst heq
    cases e with
    | up _ _ =>
      simp only [rfc, Rfc.ofSteps, List.mem_singleton] at hu; subst hu
      obtain ⟨pre, post, hEq, -⟩ := st
      exact (h.owedNoSix _ (by rw [hEq]; exact List.mem_append_right _ List.mem_cons_self)).2.2 r rfl
    | station se => cases se <;> simp [rfc, Rfc.ofSteps] at hu
    | bareIpIn _ out =>
      change Up.report r ∈ out.toList.map Up.ip at hu
      obtain ⟨_, -, hx⟩ := List.mem_map.mp hu; cases hx
    | _ => simp [rfc, Rfc.ofSteps] at hu

end OffNoticesInvariant

/-! ## Section 3: Reading helper and `DisabledV6EthConfigRel` `HandsOff` -/

theorem linkReading_up_of_record {u : _root_.Link.Calls.Up}
    {x : fictionet_interface_packets.ToIp (Slice U8)}
    (hr : _root_.Link.Calls.linkReading.up (Told.record x) u) :
    (∀ p, x = .Parameters p → u = .parameters (_root_.Link.Calls.linkParametersOf p)) ∧
    (∀ r, x = .Address r → u = .report (_root_.Link.Calls.linkAddressReportOf r)) ∧
    (∀ b m, x = .Packet (.Ipv6 b m) → u = .ip (.ipv6 (b.val.map _root_.Link.ofWire) m)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hx; subst hx
    cases u <;> simp [_root_.Link.Calls.linkReading] at hr ⊢
    exact hr
  · intro r hx; subst hx
    cases u <;> simp [_root_.Link.Calls.linkReading] at hr ⊢
    exact hr
  · intro b m hx; subst hx
    cases u with
    | ip pkt =>
      cases pkt <;> simp [_root_.Link.Calls.linkReading] at hr ⊢
      exact ⟨hr.1, hr.2⟩
    | _ => simp [_root_.Link.Calls.linkReading] at hr

/-- **IPv6-disabled Ethernet (`DisabledV6EthConfigRel`, `68..1279`)**:
reached link states rule out `ToIp.Parameters`, `ToIp.Address`, and
`ToIp.Packet (.Ipv6 ..)` completely. -/
theorem disabledV6EthConfigRel_hands_no_six_notices {c₀ : _root_.Link.Calls.Config} :
    HandsOff (fun s h => ∃ l, DisabledV6EthConfigRel c₀ s l h) disabledV6NoticeOk := by
  rintro s h x ⟨l, cs, body⟩ mem
  have hc : c₀.deviceMtu < 1280 := by
    change (effectiveConfig c₀ cs).deviceMtu < 1280
    rw [body.inv.device_mtu_eq]; exact body.inv.device_mtu_lt
  cases x with
  | Packet pkt =>
    cases pkt with
    | Ipv4 _ _ | Failure _ => trivial
    | Ipv6 b m =>
      have hx : Told.record (.Packet (.Ipv6 b m)) ∈ ups h :=
        List.mem_filterMap.mpr ⟨_, mem, rfl⟩
      obtain ⟨u, hu, hr⟩ := LinkMtu.forall₂_mem_left body.kept.up hx
      have hueq := (linkReading_up_of_record hr).2.2 b m rfl
      subst hueq
      obtain ⟨ev, hev, hue⟩ := List.mem_flatMap.mp hu
      obtain ⟨l₁, cs₁, cs₂, hrun₁, hst⟩ := LinkMtu.runs_mem body.runs hev
      cases ev with
      | normal _ =>
        exact (no_six_notice_up_of_offNotices hst.1 (offNotices_linkConfigRuns hc hrun₁) _ hue).1
          (b.val.map _root_.Link.ofWire) m rfl
      | directAddress4 _ | directSetIpv4Broadcasts _ | directRequest6 _ _ _ _
      | directSetAddress _ | directLearn4 _ _ _ =>
        simp [linkConfigRfc, Machines.Rfc.ofSteps] at hue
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
    | normal _ =>
      exact (no_six_notice_up_of_offNotices hst.1 (offNotices_linkConfigRuns hc hrun₁) _ hue).2.1 _ rfl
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
    | normal _ =>
      exact (no_six_notice_up_of_offNotices hst.1 (offNotices_linkConfigRuns hc hrun₁) _ hue).2.2 _ rfl
    | directAddress4 _ | directSetIpv4Broadcasts _ | directRequest6 _ _ _ _
    | directSetAddress _ | directLearn4 _ _ _ =>
      simp [linkConfigRfc, Machines.Rfc.ofSteps] at hue


end StackGlue.Poll
