import StackProofs.Top.Glue.PollEntryBareIpConfigRequest
import LinkLayer.Step.BareIp
import LinkLayer.Effect.New

/-! # Evolving bare-IP Link relation, readbacks, obstruction, and `LinkRoutesStep`

Defines `BareIpConfigRel` over `linkConfigRfc c₀` (`LinkLayer.Top.Form.Rule`),
carrying `BareIpInv`. The ARP table may hold what the user taught; no call reads it.

Exports:
1. Constructor applicability (`new_ok_bareIpConfigRel`) and explicit
   bounded-table bridge from static `BareIpRel` (`BareIpConfigRel.of_bareIpRel`).
2. Readbacks of medium, `neighbours_used`, BOTH outgoing Link MTUs
   (`s.device_mtu`, `s.nd.link_mtu`, `LinkEffect.sendMtu`), and clock
   identification with `(linkConfigRfc c₀).latest l`.
3. Static `BareIpRel` obstruction on mutating `address4` (`bareIpRel_not_linkRoutesStep_address4`).
4. Ignored clock law (`applyLinkRoutesCall_bareIp_ignores_request6_now`) and
   literal, unguarded `LinkRoutesStep applyLinkRoutesCall (BareIpConfigRel c₀)`
   (`bareIpConfig_linkRoutesStep`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerNdWire LinkLayerProgress LinkLayerBareIp LinkDriven

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

/-! ## Section 1: Evolving bare-IP relation, constructor applicability, and readbacks -/

/-- Witnessed body of `BareIpConfigRel` for a bare-IP (`Medium.Ip`) Link at
evolving RFC state `cs`. -/
structure BareIpConfigRelBody (c₀ : _root_.Link.Calls.Config)
    (s : StackDriven.LinkState) (l : List LinkConfigEv) (h : LinkCrossed)
    (cs : LinkConfigState) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs
  kept : Machines.Calls.Kept (linkConfigRfc c₀) _root_.Link.Calls.linkReading l h
  inv : BareIpInv (effectiveConfig c₀ cs) s cs.state
  used_le : s.neighbours_used.val ≤ 8

/-- Evolving bare-IP Link relation over `linkConfigRfc c₀`. -/
def BareIpConfigRel (c₀ : _root_.Link.Calls.Config)
    (s : StackDriven.LinkState) (l : List LinkConfigEv) (h : LinkCrossed) : Prop :=
  ∃ cs : LinkConfigState, BareIpConfigRelBody c₀ s l h cs

private theorem bareConfig_forall₂_append {α β : Type} {R : α → β → Prop} {a₁ a₂ : List α} {b₁ b₂ : List β}
    (h₁ : List.Forall₂ R a₁ b₁) (h₂ : List.Forall₂ R a₂ b₂) :
    List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hab _ ih => exact .cons hab ih

private theorem bareConfigKept_of_normal {c₀ : _root_.Link.Calls.Config}
    {l : List _root_.Link.Calls.Ev} {h : LinkCrossed}
    (hkept : Machines.Calls.Kept (_root_.Link.Calls.rfc c₀) _root_.Link.Calls.linkReading l h) :
    Machines.Calls.Kept (linkConfigRfc c₀) _root_.Link.Calls.linkReading (l.map LinkConfigEv.normal) h := by
  obtain ⟨q, hrun⟩ := hkept.allowed
  refine
    { allowed := ⟨⟨c₀.station.ipv4Broadcasts, .ofConfig c₀, q⟩, linkConfigRuns_of_normal hrun⟩
      below := by simpa [linkConfigRfc, Machines.Rfc.ofSteps, List.flatMap_map] using hkept.below
      above := by simpa [linkConfigRfc, Machines.Rfc.ofSteps, List.flatMap_map] using hkept.above
      up := by simpa [linkConfigRfc, Machines.Rfc.ofSteps, Machines.Rfc.madeUp, List.flatMap_map] using hkept.up
      down := by simpa [linkConfigRfc, Machines.Rfc.ofSteps, Machines.Rfc.madeDown, List.flatMap_map] using hkept.down }

/-- Lift any reachable static `BareIpRel c₀` state carrying the explicit
bound on its ARP rows into `BareIpConfigRel c₀`. -/
theorem BareIpConfigRel.of_bareIpRel {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List _root_.Link.Calls.Ev} {h : LinkCrossed}
    (rel : BareIpRel c₀ s l h) (used_le : s.neighbours_used.val ≤ 8) :
    BareIpConfigRel c₀ s (l.map LinkConfigEv.normal) h := by
  obtain ⟨q, hrun, hkept, inv⟩ := rel
  have heff : effectiveConfig c₀ ⟨c₀.station.ipv4Broadcasts, .ofConfig c₀, q⟩ = c₀ := effectiveConfig_start c₀ q
  exact ⟨⟨c₀.station.ipv4Broadcasts, .ofConfig c₀, q⟩,
    { runs := linkConfigRuns_of_normal hrun
      kept := bareConfigKept_of_normal hkept
      inv := by rwa [heff]
      used_le }⟩

/-- Constructor applicability: `Link.new` on `Medium.Ip` directly establishes
`BareIpConfigRel` with zero extra premises. -/
theorem new_ok_bareIpConfigRel (config : memory.Config) (arenas : ArrayArenas)
    (address : Std.Array U8 6#usize) (sources : Sources)
    (deviceMtu : U32) (s₀ : ArrayLink) (routerPlaces : Nat)
    (hnew : Link.new Mem config arenas .Ip address sources deviceMtu = ok (some s₀)) :
    BareIpConfigRel (_root_.Link.Calls.linkLayerConfig address sources.nd true
      nd.sample_from KEEP_MS config.unreachable_ms config.upward_notices
      nd.REACHABLE_TIME_MS routerPlaces deviceMtu) s₀ [] [] := by
  have hrel := new_ok_bare_ip_rel config arenas address sources deviceMtu s₀ routerPlaces hnew
  have hunused : s₀.neighbours_used = 0#usize := by
    match LinkEffect.link_new_to_run Mem config arenas .Ip address sources deviceMtu _ hnew with
    | .created (fields := fields) .. => exact fields.neighboursUsedEq
  simpa using BareIpConfigRel.of_bareIpRel hrel (by rw [hunused]; exact Nat.zero_le _)

theorem BareIpConfigRel.medium_eq {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpConfigRel c₀ s l h) : s.medium = .Ip := by
  obtain ⟨_, body⟩ := rel; exact body.inv.medium

theorem BareIpConfigRel.neighbours_used_le {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpConfigRel c₀ s l h) : s.neighbours_used.val ≤ 8 := by
  obtain ⟨_, body⟩ := rel; exact body.used_le

/-- Readback of medium and BOTH outgoing Link MTUs (`s.device_mtu`,
`s.nd.link_mtu`, and `LinkEffect.sendMtu`) from `BareIpConfigRel`. -/
theorem BareIpConfigRel.outgoing_mtus {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpConfigRel c₀ s l h) :
    s.medium = .Ip ∧
    s.device_mtu.val = c₀.deviceMtu ∧
    s.device_mtu.val = c₀.station.deviceMtu ∧
    s.nd.link_mtu = s.device_mtu ∧
    (∀ hop, LinkEffect.sendMtu s hop = s.device_mtu) ∧
    s.device_mtu.val ≤ 65535 := by
  obtain ⟨_, body⟩ := rel
  refine ⟨body.inv.medium, body.inv.device_mtu_eq.1.symm, body.inv.device_mtu_eq.2.symm,
    body.inv.s_mtu, ?_, body.inv.device_mtu_le⟩
  intro hop; cases hop <;> simp [LinkEffect.sendMtu, body.inv.s_mtu]

/-- Both outgoing Link MTUs (`s.device_mtu` and `s.nd.link_mtu`) stay equal to
the initial link's `device_mtu` along any `BareIpConfigRel` run. -/
theorem BareIpConfigRel.mtu_eq_start {c₀ : _root_.Link.Calls.Config}
    {s₀ s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (start : BareIpConfigRel c₀ s₀ [] []) (live : BareIpConfigRel c₀ s l h) :
    s.device_mtu = s₀.device_mtu ∧ s.nd.link_mtu = s₀.device_mtu := by
  obtain ⟨_, hD0, _, _, _, _⟩ := start.outgoing_mtus
  obtain ⟨_, hD, _, hL, _, _⟩ := live.outgoing_mtus
  have hEq : s.device_mtu = s₀.device_mtu := UScalar.eq_of_val_eq (hD.trans hD0.symm)
  exact ⟨hEq, hL.trans hEq⟩

/-- Native clock `s.now.val` agrees with `(linkConfigRfc c₀).latest l`. -/
theorem BareIpConfigRel.now_eq_latest {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpConfigRel c₀ s l h) :
    s.now.val = (linkConfigRfc c₀).latest l := by
  obtain ⟨_, body⟩ := rel
  rw [← body.inv.clock_eq]
  exact linkConfigRuns_clock_eq_latest body.runs

theorem BareIpConfigRelBody.clock_eq_max {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed} {cs : LinkConfigState}
    (body : BareIpConfigRelBody c₀ s l h cs) (now : U64) :
    (linkConfigRfc c₀).clock l now = max s.now.val (min now.val (U64.max - 1)) := by
  simp only [Machines.Rfc.clock, Machines.callTime,
    ← linkConfigRuns_clock_eq_latest body.runs, body.inv.clock_eq]
  omega

private theorem bareConfig_drain_owedUp {c : _root_.Link.Calls.Config} (bare : c.bareIp = true) :
    ∀ (us : List _root_.Link.Calls.Up) (q : _root_.Link.Calls.State),
      q.nd.owedUp = us →
      ∃ q',
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
          (us.map (fun u => .up u none)) q' ∧
        q' = { q with nd := { q.nd with owedUp := [] } } := by
  intro us
  induction us with
  | nil =>
    intro q hup
    refine ⟨q, .nil rfl, ?_⟩
    cases q with | mk arp addrs4 dups nd => cases nd; dsimp only at hup; subst hup; rfl
  | cons u rest ih =>
    intro q hup
    let q1 : _root_.Link.Calls.State := { q with nd := { q.nd with owedUp := rest } }
    have hstep : _root_.Link.Calls.Step c q (.up u none) q1 :=
      ⟨[], rest, by simpa using hup, by simp [bare, q1]⟩
    obtain ⟨q', hrun', hq'⟩ := ih q1 rfl
    refine ⟨q', ?_, by rw [hq']⟩
    simpa using LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep) hrun'

theorem bareConfig_recoverable_any {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {cs : LinkConfigState}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (inv : BareIpInv (effectiveConfig c₀ cs) s cs.state) (t : Nat) :
    (linkConfigRfc c₀).Recoverable l t := by
  obtain ⟨q', hrun', hq'⟩ := bareConfig_drain_owedUp inv.bareIp_true cs.state.nd.owedUp cs.state rfl
  let tail : List _root_.Link.Calls.Ev := cs.state.nd.owedUp.map (fun u => .up u none)
  refine ⟨tail.map LinkConfigEv.normal, ?_, ?_, ?_⟩
  · intro e he
    rw [List.mem_map] at he; obtain ⟨e₀, he₀, rfl⟩ := he
    rw [List.mem_map] at he₀; obtain ⟨u, -, rfl⟩ := he₀
    exact ⟨rfl, rfl⟩
  · intro e he t' ht'
    rw [List.mem_map] at he; obtain ⟨e₀, he₀, rfl⟩ := he
    rw [List.mem_map] at he₀; obtain ⟨u, -, rfl⟩ := he₀
    cases ht'
  · refine ⟨{ cs with state := q' }, linkConfigRuns_append_normal hrun hrun', ?_⟩
    have inv' : BareIpInv (effectiveConfig c₀ cs) { s with owed_up_len := 0#usize } q' :=
      (LinkBareIpFrame.inv_frame inv [.owedUpLen] [.ndOwedUp]
        (by frame_same)
        (by frame_same [hq'])
        (by
          bare_frame_rest
          case owedUpLenLe => change (0#usize).val ≤ s.upward_notices.val; exact Nat.zero_le _
          case owedUpEq => rw [hq']; simp [ringElems]))
    exact (bare_done_iff inv').mpr (by rw [hq'])

theorem bareConfig_onTime {c₀ : _root_.Link.Calls.Config}
    {s' : StackDriven.LinkState} {l es : List LinkConfigEv} {cs' : LinkConfigState}
    (hrun' : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) (l ++ es) cs')
    (inv' : BareIpInv (effectiveConfig c₀ cs') s' cs'.state) (t1 t2 : Nat) :
    Machines.Calls.OnTime (linkConfigRfc c₀) l es t1 t2 :=
  fun _ => bareConfig_recoverable_any hrun' inv' t1

/-- Extend `BareIpConfigRelBody` along a normal `_root_.Link.Calls.Step` run at the
current effective configuration. -/
theorem BareIpConfigRelBody.extend_normal {c₀ : _root_.Link.Calls.Config}
    {s s' : StackDriven.LinkState} {l : List LinkConfigEv} {es : List _root_.Link.Calls.Ev}
    {h xs : LinkCrossed} {cs : LinkConfigState} {q' : _root_.Link.Calls.State}
    (body : BareIpConfigRelBody c₀ s l h cs)
    (hstep : Machines.Rfc.Runs (fun x => x = cs.state)
      (_root_.Link.Calls.Step (effectiveConfig c₀ cs)) es q')
    (inv' : BareIpInv (effectiveConfig c₀ cs) s' q')
    (used' : s'.neighbours_used.val ≤ 8)
    (hb : es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).below =
      Machines.Calls.tookBelow _root_.Link.Calls.linkReading h xs)
    (ha : es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).above =
      Machines.Calls.tookAbove _root_.Link.Calls.linkReading h xs)
    (hu : List.Forall₂ _root_.Link.Calls.linkReading.up (Machines.Calls.ups xs)
      (es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).up))
    (hd : List.Forall₂ _root_.Link.Calls.linkReading.down (Machines.Calls.downs xs)
      (es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).down)) :
    BareIpConfigRelBody c₀ s' (l ++ es.map LinkConfigEv.normal) (h ++ xs) { cs with state := q' } := by
  have hb' : (es.map LinkConfigEv.normal).flatMap (linkConfigRfc c₀).below =
      Machines.Calls.tookBelow _root_.Link.Calls.linkReading h xs := by
    simpa [linkConfigRfc, Machines.Rfc.ofSteps, _root_.Link.Calls.rfc, List.flatMap_map] using hb
  have ha' : (es.map LinkConfigEv.normal).flatMap (linkConfigRfc c₀).above =
      Machines.Calls.tookAbove _root_.Link.Calls.linkReading h xs := by
    simpa [linkConfigRfc, Machines.Rfc.ofSteps, _root_.Link.Calls.rfc, List.flatMap_map] using ha
  have hu' : List.Forall₂ _root_.Link.Calls.linkReading.up (Machines.Calls.ups xs)
      ((es.map LinkConfigEv.normal).flatMap (linkConfigRfc c₀).up) := by
    simpa [linkConfigRfc, Machines.Rfc.ofSteps, _root_.Link.Calls.rfc, List.flatMap_map] using hu
  have hd' : List.Forall₂ _root_.Link.Calls.linkReading.down (Machines.Calls.downs xs)
      ((es.map LinkConfigEv.normal).flatMap (linkConfigRfc c₀).down) := by
    simpa [linkConfigRfc, Machines.Rfc.ofSteps, _root_.Link.Calls.rfc, List.flatMap_map] using hd
  refine
    { runs := linkConfigRuns_append_normal body.runs hstep
      kept :=
        { allowed := ⟨{ cs with state := q' }, linkConfigRuns_append_normal body.runs hstep⟩
          below := by rw [List.flatMap_append, Machines.Calls.tookBelow_append, List.nil_append, body.kept.below, hb']
          above := by rw [List.flatMap_append, Machines.Calls.tookAbove_append, List.nil_append, body.kept.above, ha']
          up := by
            simp only [Machines.Calls.ups, Machines.Rfc.madeUp, List.filterMap_append, List.flatMap_append]
            exact bareConfig_forall₂_append body.kept.up hu'
          down := by
            simp only [Machines.Calls.downs, Machines.Rfc.madeDown, List.filterMap_append, List.flatMap_append]
            exact bareConfig_forall₂_append body.kept.down hd' }
      inv := inv'
      used_le := used' }

/-! ## Section 2: Static `BareIpRel` obstruction on mutating `address4` -/

private theorem step_addrs4_of_ne_address4 {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hs : _root_.Link.Calls.Step c q e q') (hne : ∀ rq, e ≠ .address4 rq) :
    q'.addrs4 = q.addrs4 := by
  cases e with
  | station _ => replace hs := LinkStep.station_iff.mp hs; obtain ⟨_, _, hs⟩ := hs; rw [hs.next]
  | ipv6DisabledDrop _ _ => replace hs := LinkStep.ipv6DisabledDrop_iff.mp hs; rw [hs.next]
  | tick _ => obtain ⟨_, _, -, rfl⟩ := hs; rfl
  | deferred _ => obtain ⟨_, _, -, _, -, rfl⟩ := hs; rfl
  | nd _ _ _ _ _ out _ _ _ =>
    replace hs := LinkStep.nd_iff.mp hs; obtain ⟨_, hs⟩ := hs; have hrest := hs.outcome
    cases out with
    | discard => rw [hs.discard_next]; rfl
    | accept _ _ => obtain ⟨_, -, -, rfl⟩ := hrest; rfl
    | routerRedirect => cases hrest
  | na _ _ _ _ _ _ _ _ => replace hs := LinkStep.na_iff.mp hs; obtain ⟨_, _, _, hs⟩ := hs; rw [hs.next]; rfl
  | dropUnresolvedNa _ _ => replace hs := LinkStep.dropUnresolvedNa_iff.mp hs; obtain ⟨_, _, _, hs⟩ := hs; rw [hs.next]; rfl
  | expireUnresolvedAnycastNa _ _ => replace hs := LinkStep.expireUnresolvedAnycastNa_iff.mp hs; obtain ⟨_, _, _, hs⟩ := hs; rw [hs.next]; rfl
  | ns _ _ _ _ _ _ _ _ => replace hs := LinkStep.ns_iff.mp hs; obtain ⟨_, hs⟩ := hs; rw [hs.next]; rfl
  | nsUnsendable _ _ _ => replace hs := LinkStep.nsUnsendable_iff.mp hs; obtain ⟨_, hs⟩ := hs; rw [hs.next]; rfl
  | dadNs _ _ _ _ _ _ _ => replace hs := LinkStep.dadNs_iff.mp hs; obtain ⟨_, _, hs⟩ := hs; rw [hs.next]; rfl
  | dadEnd _ _ => replace hs := LinkStep.dadEnd_iff.mp hs; obtain ⟨_, _, _, hs⟩ := hs; rw [hs.next]; rfl
  | rs _ _ _ _ _ _ => replace hs := LinkStep.rs_iff.mp hs; obtain ⟨_, hs⟩ := hs; rw [hs.next]; rfl
  | nud _ _ _ _ => replace hs := LinkStep.nud_iff.mp hs; obtain ⟨_, hs⟩ := hs; obtain ⟨_, _, _, rfl⟩ := hs.next_applyNud; rfl
  | resolve _ _ => replace hs := LinkStep.resolve_iff.mp hs; obtain ⟨_, hs⟩ := hs; rw [hs.next]; rfl
  | send6 _ _ hop _ _ =>
    replace hs := LinkStep.send6_iff.mp hs; obtain ⟨_, hs⟩ := hs; have hrest := hs.next
    by_cases hmc : _root_.Link.Nd.isMulticast hop = true
    · simp only [hmc, ↓reduceIte] at hrest; subst hrest; dsimp only [_root_.Link.Calls.State.at]; split <;> rfl
    · simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hrest; obtain ⟨_, _, -, -, -, -, rfl⟩ := hrest
      dsimp only [_root_.Link.Calls.State.at]; split <;> rfl
  | collect _ _ => replace hs := LinkStep.collect_iff.mp hs; obtain ⟨_, _, hs⟩ := hs; rw [hs.next]; rfl
  | evict _ cl _ =>
    replace hs := LinkStep.evict_iff.mp hs; obtain ⟨_, hs⟩ := hs; have hb := hs.body
    cases cl with
    | peer => obtain ⟨_, _, _, _, _, rfl⟩ := hb; rfl
    | send => rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
    | router => rcases hb with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  | retargetNa _ _ => replace hs := LinkStep.retargetNa_iff.mp hs; obtain ⟨_, _, hs⟩ := hs; rw [hs.next]
  | collectDest _ => subst hs; rfl
  | collectRouter _ _ _ => replace hs := LinkStep.collectRouter_iff.mp hs; obtain ⟨_, hs⟩ := hs; obtain ⟨_, _, rfl⟩ := hs.next_eq; rfl
  | routerExpires _ _ _ => replace hs := LinkStep.routerExpires_iff.mp hs; obtain ⟨_, _, hs⟩ := hs; obtain ⟨_, _, rfl⟩ := hs.next_eq; rfl
  | age _ _ _ => replace hs := LinkStep.age_iff.mp hs; obtain ⟨_, hs⟩ := hs; rw [hs.next]; rfl
  | address4 rq => exact absurd rfl (hne rq)
  | request _ _ _ _ =>
    obtain ⟨_, _, -, hrest⟩ := hs
    rcases hrest with ⟨-, -, -, rfl⟩ | ⟨-, -, -, -, -, rfl⟩ <;> rfl
  | confirm _ _ =>
    obtain ⟨_, _, -, hrest⟩ := hs
    rcases hrest with ⟨_, -, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  | queryReport _ _ | queryParameters _ | sendRefused _ _ _ => obtain ⟨-, rfl⟩ := hs; rfl
  | deviceRefusedSend _ _ _ => subst hs; rfl
  | deviceRefusedOwn _ dropped =>
    cases dropped with
    | keep => subst hs; rfl
    | reply _ _ => replace hs := LinkStepOwn.reply_iff.mp hs; obtain ⟨_, _, hs⟩ := hs; rw [hs.next]
    | request _ _ _ _ _ => replace hs := LinkStepOwn.request_iff.mp hs; obtain ⟨_, _, hs⟩ := hs; rw [hs.next]
    | na _ _ _ _ _ _ _ _ => replace hs := LinkStepOwn.na_iff.mp hs; obtain ⟨_, _, _, hs⟩ := hs; rw [hs.next]; rfl
    | ns _ _ _ _ _ _ _ _ => replace hs := LinkStepOwn.ns_iff.mp hs; obtain ⟨_, hs⟩ := hs; rw [hs.next]; rfl
    | dadNs _ _ => replace hs := LinkStepOwn.dadNs_iff.mp hs; obtain ⟨_, _, hs⟩ := hs; rw [hs.next]; rfl
    | rs _ _ _ _ _ _ => replace hs := LinkStepOwn.rs_iff.mp hs; obtain ⟨_, hs⟩ := hs; rw [hs.next]; rfl
  | arpResolutionFailed _ => replace hs := LinkStep.arpResolutionFailed_iff.mp hs; rw [hs.next]
  | up _ _ => obtain ⟨_, _, rfl⟩ := _root_.Link.Calls.step_up_frame hs; rfl
  | bareIpIn _ _ | bareIpOut _ => obtain ⟨-, rfl, -⟩ := hs; rfl

private theorem step_addrs4_eq_of_above_nil {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hst : _root_.Link.Calls.Step c q e q')
    (hab : (_root_.Link.Calls.rfc c).above e = []) :
    q'.addrs4 = q.addrs4 :=
  step_addrs4_of_ne_address4 hst fun rq heq => by
    subst heq; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hab

private theorem step_addrs4_det {c : _root_.Link.Calls.Config}
    {q₁ q₂ q₁' q₂' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (h1 : _root_.Link.Calls.Step c q₁ e q₁') (h2 : _root_.Link.Calls.Step c q₂ e q₂')
    (heq : q₁.addrs4 = q₂.addrs4) : q₁'.addrs4 = q₂'.addrs4 := by
  by_cases h : ∃ rq, e = .address4 rq
  · obtain ⟨rq, rfl⟩ := h
    cases rq with
    | install a => simp only [_root_.Link.Calls.Step] at h1 h2; rw [h1, h2, heq]; split <;> simp [heq]
    | withdraw a => simp only [_root_.Link.Calls.Step] at h1 h2; rw [h1, h2, heq]
  · have hne : ∀ rq, e ≠ .address4 rq := fun rq he => h ⟨rq, he⟩
    rw [step_addrs4_of_ne_address4 h1 hne, step_addrs4_of_ne_address4 h2 hne, heq]

private theorem runs_nil_inv {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop} {q : Q}
    (r : Machines.Rfc.Runs init step [] q) : init q := by
  generalize hl : ([] : List E) = l at r
  cases r with
  | nil h => exact h
  | snoc _ _ => exact absurd hl (by simp)

private theorem runs_snoc_inv {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop}
    {xs : List E} {e : E} {q : Q}
    (r : Machines.Rfc.Runs init step (xs ++ [e]) q) :
    ∃ qm, Machines.Rfc.Runs init step xs qm ∧ step qm e q := by
  generalize hl : xs ++ [e] = l at r
  cases r with
  | nil _ => exact absurd hl (by simp)
  | @snoc log' _ _ _ r' st =>
    have hlen : xs.length = log'.length := by
      have := congrArg List.length hl; simp at this; omega
    obtain ⟨h1, h2⟩ := List.append_inj hl hlen
    cases h1; cases List.cons.inj h2 |>.1
    exact ⟨_, r', st⟩

private theorem runs_addrs4_det {c : _root_.Link.Calls.Config}
    {l : List _root_.Link.Calls.Ev} {q₁ q₂ : _root_.Link.Calls.State}
    (r1 : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c) (_root_.Link.Calls.Step c) l q₁)
    (r2 : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c) (_root_.Link.Calls.Step c) l q₂) :
    q₁.addrs4 = q₂.addrs4 := by
  induction l using List.reverseRecOn generalizing q₁ q₂ with
  | nil => rw [runs_nil_inv r1, runs_nil_inv r2]
  | append_singleton xs e ih =>
    obtain ⟨m1, r1', s1⟩ := runs_snoc_inv r1
    obtain ⟨m2, r2', s2⟩ := runs_snoc_inv r2
    exact step_addrs4_det s1 s2 (ih r1' r2')

private theorem runs_split_append {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop}
    {l₁ l₂ : List E} {q : Q} (r : Machines.Rfc.Runs init step (l₁ ++ l₂) q) :
    ∃ qm, Machines.Rfc.Runs init step l₁ qm ∧ Machines.Rfc.Runs (fun x => x = qm) step l₂ q := by
  induction l₂ using List.reverseRecOn generalizing q with
  | nil => exact ⟨q, by simpa using r, .nil rfl⟩
  | append_singleton xs e ih =>
    rw [← List.append_assoc] at r
    obtain ⟨m, r', st⟩ := runs_snoc_inv r
    obtain ⟨qm, r1, r2⟩ := ih r'
    exact ⟨qm, r1, .snoc r2 st⟩

private theorem runs_addrs4_eq_of_above_nil {c : _root_.Link.Calls.Config}
    {es : List _root_.Link.Calls.Ev} {q q' : _root_.Link.Calls.State}
    (r : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hab : es.flatMap (_root_.Link.Calls.rfc c).above = []) :
    q'.addrs4 = q.addrs4 := by
  induction r with
  | nil h0 => rw [h0]
  | snoc _ st ih =>
    rw [List.flatMap_append, List.append_eq_nil_iff, List.flatMap_singleton] at hab
    exact (step_addrs4_eq_of_above_nil st hab.2).trans (ih hab.1)

/-- Exact obstruction: static `BareIpRel c` cannot satisfy `LinkRoutesStep applyLinkRoutesCall`
when installing a fresh IPv4 address with room (`s.addresses_len < 4`), because
keeping Link-to-IP history `h` unchanged forces zero `.address4` events in `es`. -/
theorem bareIpRel_not_linkRoutesStep_address4 {c : _root_.Link.Calls.Config}
    {s s' : StackDriven.LinkState} {l : List _root_.Link.Calls.Ev} {h : LinkCrossed}
    {addr : U32}
    (hrel : BareIpRel c s l h)
    (hRoom : s.addresses_len.val < 4)
    (hFresh : addr ∉ s.addresses.val.take s.addresses_len.val)
    (hrun : applyLinkRoutesCall s (.address4 (.Install addr)) = ok s') :
    ∀ es, ¬ BareIpRel c s' (l ++ es) h := by
  intro es hrel'
  obtain ⟨q, hrun_q, hkept, inv⟩ := hrel
  obtain ⟨q', hrun_q', hkept', inv'⟩ := hrel'
  have hab_eq : l.flatMap (_root_.Link.Calls.rfc c).above ++ es.flatMap (_root_.Link.Calls.rfc c).above =
      l.flatMap (_root_.Link.Calls.rfc c).above := by
    rw [← List.flatMap_append, hkept'.above, hkept.above]
  have hab_nil : es.flatMap (_root_.Link.Calls.rfc c).above = [] := by
    have hlen := congrArg List.length hab_eq
    rw [List.length_append] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  obtain ⟨qm, hrm, hres⟩ := runs_split_append hrun_q'
  have hq'_addrs : q'.addrs4 = q.addrs4 :=
    (runs_addrs4_eq_of_above_nil hres hab_nil).trans (runs_addrs4_det hrm hrun_q)
  obtain ⟨s1, q1, post⟩ := bare_address4_spec inv (.Install addr)
  cases Library.ok_inj (hrun.symm.trans post.run)
  have hnmem : (_root_.Link.Eth.etherTypeIPv4, bytes4 addr) ∉ q.addrs4 := by
    rw [inv.addrs4_eq, List.mem_map]
    rintro ⟨x, hx, heq⟩
    exact hFresh (bare_addrs4_pair_inj heq ▸ hx)
  have hlen_lt : q.addrs4.length < 4 := by
    rw [inv.addrs4_eq, List.length_map, List.length_take, s.addresses.property]; omega
  have hq1 : q1 = { q with addrs4 := q.addrs4 ++ [(_root_.Link.Eth.etherTypeIPv4, bytes4 addr)] } := by
    have hst := post.step
    simp only [_root_.Link.Calls.Step, readAddress4Request, bytes4_length, hnmem, not_false_eq_true,
      inv.maxAddrs4_eq, Option.any_some, show ¬ (4 ≤ q.addrs4.length) by omega, decide_false,
      Bool.not_false, and_self, ↓reduceIte] at hst
    exact hst
  have hlen_q1 : q1.addrs4.length = q.addrs4.length + 1 := by rw [hq1]; simp
  have hlen_eq : q'.addrs4.length = q1.addrs4.length := by rw [inv'.addrs4_eq, post.inv.addrs4_eq]
  rw [hq'_addrs, hlen_q1] at hlen_eq
  omega

/-! ## Section 3: Ignored clock parameter and literal, unguarded `LinkRoutesStep` -/

private theorem linkConfigKept_append_silent_bare {c₀ : _root_.Link.Calls.Config}
    {l : List LinkConfigEv} {h : LinkCrossed} {cs cs' : LinkConfigState} {ev : LinkConfigEv}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (hkept : Machines.Calls.Kept (linkConfigRfc c₀) _root_.Link.Calls.linkReading l h)
    (hstep : LinkConfigStep c₀ cs ev cs')
    (hb : (linkConfigRfc c₀).below ev = []) (ha : (linkConfigRfc c₀).above ev = [])
    (hu : (linkConfigRfc c₀).up ev = []) (hd : (linkConfigRfc c₀).down ev = []) :
    Machines.Calls.Kept (linkConfigRfc c₀) _root_.Link.Calls.linkReading (l ++ [ev]) h :=
  { allowed := ⟨cs', .snoc hrun hstep⟩
    below := by simp [List.flatMap_append, hb, hkept.below]
    above := by simp [List.flatMap_append, ha, hkept.above]
    up := by simpa [Machines.Rfc.madeUp, List.flatMap_append, hu] using hkept.up
    down := by simpa [Machines.Rfc.madeDown, List.flatMap_append, hd] using hkept.down }

/-- Under `BareIpConfigRel`, `applyLinkRoutesCall` on `.request6 now rq` ignores
the explicit `now` parameter completely. -/
theorem applyLinkRoutesCall_bareIp_ignores_request6_now {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpConfigRel c₀ s l h) (now₁ now₂ : U64)
    (rq : fictionet_interface_packets.AddressRequest) :
    applyLinkRoutesCall s (.request6 now₁ rq) = applyLinkRoutesCall s (.request6 now₂ rq) := by
  obtain ⟨_, body⟩ := rel
  exact request6_bareIp_ignores_now s now₁ now₂ rq body.inv.medium body.inv.owed_start_lt
    (by rw [body.inv.owed_len_zero]; decide)

theorem BareIpConfigRel.address4_step {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpConfigRel c₀ s l h) (rq : fictionet_interface_packets.Address4Request) :
    ∃ s', Link.address4 StackEffect.Tx.linkMem s rq = ok s' ∧
      BareIpConfigRel c₀ s' (l ++ [.directAddress4 (readAddress4Request rq)]) h ∧
      s'.now = s.now := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨s', q', hrun, hstep, hinv', hnb', hnow⟩ := bareIp_address4_spec_unused body.inv rq
  let cs' : LinkConfigState := { cs with state := q' }
  have hstep' : LinkConfigStep c₀ cs (.directAddress4 (readAddress4Request rq)) cs' := ⟨hstep, rfl, rfl⟩
  exact ⟨s', hrun, ⟨cs',
    { runs := .snoc body.runs hstep'
      kept := linkConfigKept_append_silent_bare body.runs body.kept hstep' rfl rfl rfl rfl
      inv := hinv'
      used_le := by rw [hnb']; exact body.used_le }⟩, hnow⟩

theorem BareIpConfigRel.set_ipv4_broadcasts_step {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpConfigRel c₀ s l h) (bs : Slice U32) :
    ∃ s', Link.set_ipv4_broadcasts StackEffect.Tx.linkMem s bs = ok s' ∧
      BareIpConfigRel c₀ s'
        (l ++ [.directSetIpv4Broadcasts ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4)]) h ∧
      s'.now = s.now := by
  obtain ⟨cs, body⟩ := rel
  let newBs := (bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4
  obtain ⟨s', hrun, hinv', hused', hnow⟩ := bareIp_set_ipv4_broadcasts_spec body.inv body.used_le bs
  let cs' : LinkConfigState :=
    { cs with broadcasts := newBs, state := filterBroadcastArp (withBroadcasts c₀ newBs) cs.state }
  have hstep' : LinkConfigStep c₀ cs (.directSetIpv4Broadcasts newBs) cs' := rfl
  have hCfgEq : withBroadcasts (effectiveConfig c₀ cs) newBs = effectiveConfig c₀ cs' := rfl
  exact ⟨s', hrun, ⟨cs',
    { runs := .snoc body.runs hstep'
      kept := linkConfigKept_append_silent_bare body.runs body.kept hstep' rfl rfl rfl rfl
      inv := by rwa [← hCfgEq]
      used_le := hused' }⟩, hnow⟩

theorem BareIpConfigRel.request6_step {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpConfigRel c₀ s l h) (now : U64)
    (rq : fictionet_interface_packets.AddressRequest) :
    ∃ s' own' reports, discovery.Link.request StackEffect.Tx.linkMem s now rq = ok s' ∧
      BareIpConfigRel c₀ s' (l ++ [.directRequest6 s.now.val (readAddressRequest rq) own' reports]) h ∧
      s'.now = s.now := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨s', own', reports, q', hrun, hstep, hinv', hnb', hnow⟩ := bareIp_request_spec_unused body.inv now rq
  let cs' : LinkConfigState := { cs with state := q' }
  have hstep' : LinkConfigStep c₀ cs (.directRequest6 s.now.val (readAddressRequest rq) own' reports) cs' :=
    ⟨hstep, rfl, rfl⟩
  exact ⟨s', own', reports, hrun, ⟨cs',
    { runs := .snoc body.runs hstep'
      kept := linkConfigKept_append_silent_bare body.runs body.kept hstep' rfl rfl rfl rfl
      inv := hinv'
      used_le := by rw [hnb']; exact body.used_le }⟩, hnow⟩

/-- Literal, unguarded `LinkRoutesStep applyLinkRoutesCall (BareIpConfigRel c₀)`
across all three `LinkRoutesCall` arms and arbitrary `now : U64`. -/
theorem bareIpConfig_linkRoutesStep (c₀ : _root_.Link.Calls.Config) :
    LinkRoutesStep applyLinkRoutesCall (BareIpConfigRel c₀) := by
  intro link g₁ h₁ lc hrel
  cases lc with
  | address4 rq =>
    obtain ⟨link', hrun, hrel', _⟩ := hrel.address4_step rq
    exact ⟨link', [.directAddress4 (readAddress4Request rq)], hrun, hrel'⟩
  | setIpv4Broadcasts bs =>
    obtain ⟨link', hrun, hrel', _⟩ := hrel.set_ipv4_broadcasts_step bs
    exact ⟨link',
      [.directSetIpv4Broadcasts ((bs.val.take (min link.broadcasts_capacity.val 4)).map bytes4)],
      hrun, hrel'⟩
  | request6 now rq =>
    obtain ⟨link', own', reports, hrun, hrel', _⟩ := hrel.request6_step now rq
    exact ⟨link', [.directRequest6 link.now.val (readAddressRequest rq) own' reports], hrun, hrel'⟩

#print axioms BareIpConfigRel.of_bareIpRel
#print axioms new_ok_bareIpConfigRel
#print axioms BareIpConfigRel.medium_eq
#print axioms BareIpConfigRel.neighbours_used_le
#print axioms BareIpConfigRel.outgoing_mtus
#print axioms BareIpConfigRel.mtu_eq_start
#print axioms BareIpConfigRel.now_eq_latest
#print axioms BareIpConfigRelBody.clock_eq_max
#print axioms bareConfig_recoverable_any
#print axioms bareConfig_onTime
#print axioms BareIpConfigRelBody.extend_normal
#print axioms bareIpRel_not_linkRoutesStep_address4
#print axioms applyLinkRoutesCall_bareIp_ignores_request6_now
#print axioms BareIpConfigRel.address4_step
#print axioms BareIpConfigRel.set_ipv4_broadcasts_step
#print axioms BareIpConfigRel.request6_step
#print axioms bareIpConfig_linkRoutesStep

end StackGlue.Poll
