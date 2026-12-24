import LinkLayer.Top.Form.DisabledV6.Rel
import LinkLayer.Top.Mtu.Off

/-! # Clock, recovery and wake on Ethernet under MTU 1280

IPv6 is off, so no deadline can be missed: the log can be finished from any time. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open Machines Machines.Calls
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerDisabledV6Eth LinkDriven LinkEffect

set_option autoImplicit false

namespace LinkLayerForm

/-! ## Recoverability, `unblocked`, `wake`, IPv6-free handoff, and `JoinResolution` -/

theorem disabledV6EthConfig_clock_eq_max {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {l : List LinkConfigEv} {cs : LinkConfigState}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (inv : DisabledV6EthInv (effectiveConfig c₀ cs) s cs.state) (now : U64) :
    (linkConfigRfc c₀).clock l now = max s.now.val (min now.val (U64.max - 1)) := by
  have hclk : cs.state.arp.clock = s.now.val := inv.shadow.clock_eq
  simp only [Machines.Rfc.clock, Machines.callTime, ← linkConfigRuns_clock_eq_latest hrun, hclk]
  omega

private theorem drain_owedUp_steps_cfg {c : _root_.Link.Calls.Config} :
    ∀ (us : List _root_.Link.Calls.Up) (q : _root_.Link.Calls.State),
      q.nd.owedUp = us → (∀ a, q.nd.routers a = none) → q.nd.routerTold = none →
      ∃ q', Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) (us.map (fun u => .up u none)) q' ∧
        q' = { q with nd := { q.nd with owedUp := [] } } := by
  intro us
  induction us with
  | nil =>
    intro q hq _ _
    exact ⟨q, .nil rfl, by cases q with | mk _ _ _ nd0 _ => cases nd0; simp only at hq; subst hq; rfl⟩
  | cons u rest ih =>
    intro q hq empty told
    let q1 : _root_.Link.Calls.State := { q with nd := { q.nd with owedUp := rest } }
    have hst : _root_.Link.Calls.Step c q (.up u none) q1 := disabled_up_step empty told hq
    obtain ⟨q', hr', hq'⟩ := ih q1 rfl empty told
    refine ⟨q', ?_, by rw [hq']⟩
    simpa [List.singleton_append] using runs_append (runs_single hst) hr'

/-- Every state under `DisabledV6EthConfigRelBody` is `Recoverable` at any time `t`:
draining ARP replies and upward reports uses only untimed own events and reaches `Done`. -/
theorem disabledV6EthConfig_recoverable_any {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {l : List LinkConfigEv} {cs : LinkConfigState}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (inv : DisabledV6EthInv (effectiveConfig c₀ cs) s cs.state) (t : Nat) :
    (linkConfigRfc c₀).Recoverable l t := by
  have henc := LinkLayerProgress.arp_owed_encodable_of_stateInv inv.shadow
  obtain ⟨ext1, hown1, htime1, hrun1⟩ :=
    LinkLayerProgress.drain_arp_owed (c := effectiveConfig c₀ cs)
      inv.shadow.bareIp_false cs.state.arp.owed.length cs.state rfl henc
  let q1 : _root_.Link.Calls.State := { cs.state with arp := { cs.state.arp with owed := [] } }
  obtain ⟨q2, hrun2, hq2⟩ := drain_owedUp_steps_cfg (c := effectiveConfig c₀ cs)
    q1.nd.owedUp q1 rfl inv.nd_empty.q_routers_none inv.router_told_none
  let ext : List _root_.Link.Calls.Ev := ext1 ++ q1.nd.owedUp.map (fun u => .up u none)
  refine ⟨ext.map LinkConfigEv.normal, ?_, ?_, { cs with state := q2 },
    linkConfigRuns_append_normal hrun (runs_append hrun1 hrun2), ?_⟩
  · intro e he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    rcases List.mem_append.mp he0 with h1 | h2
    · exact hown1 e0 h1
    · obtain ⟨u, -, rfl⟩ := List.mem_map.mp h2; exact ⟨rfl, rfl⟩
  · intro e he t' ht'
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    rcases List.mem_append.mp he0 with h1 | h2
    · have ht0 : (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e0 = some t' := ht'
      rw [htime1 e0 h1] at ht0; cases ht0
    · obtain ⟨u, -, rfl⟩ := List.mem_map.mp h2; cases ht'
  · subst hq2
    refine ⟨⟨rfl, ?_⟩, rfl, inv.q_missed_false, fun h => by rw [inv.q_ipv6_disabled] at h; cases h⟩
    intro ea hea
    exact inv.fresh ea hea

theorem disabledV6EthConfig_onTime {c₀ : _root_.Link.Calls.Config}
    {s' : ArrayLink} {l es : List LinkConfigEv} {cs' : LinkConfigState}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) (l ++ es) cs')
    (inv' : DisabledV6EthInv (effectiveConfig c₀ cs') s' cs'.state) (t t' : Nat) :
    Machines.Calls.OnTime (linkConfigRfc c₀) l es t t' :=
  fun _ => disabledV6EthConfig_recoverable_any hrun inv' t

/-- No event of such a link leaves anything late, at any time: it owes nothing with a deadline. -/
theorem DisabledV6EthConfigRel.onTime {c₀ : _root_.Link.Calls.Config} {s : ArrayLink}
    {l es : List LinkConfigEv} {h : LinkCrossed} (rel : DisabledV6EthConfigRel c₀ s (l ++ es) h) (t t' : Nat) :
    Machines.Calls.OnTime (linkConfigRfc c₀) l es t t' := by
  obtain ⟨_, body⟩ := rel
  exact disabledV6EthConfig_onTime body.runs body.inv t t'

/-- `MeetsRfc.unblocked` for `DisabledV6EthConfigRel c₀`. -/
theorem disabledV6EthConfigRel_unblocked_spec {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : DisabledV6EthConfigRel c₀ s l h) :
    ∃ s', linkLayer.unblocked s = ok s' ∧ DisabledV6EthConfigRel c₀ s' l h := by
  obtain ⟨cs, body⟩ := rel
  exact ⟨_, LinkEffect.unblocked_eq Mem s, cs,
    { runs := body.runs
      kept := body.kept
      inv := body.inv.mark .Never
        (body.inv.shadow.mark .Never (fun _ hn => nomatch hn) (fun _ hn => nomatch hn)) }⟩

/-- `MeetsRfc.wake` for `DisabledV6EthConfigRel c₀`. -/
theorem disabledV6EthConfigRel_wake_spec {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : DisabledV6EthConfigRel c₀ s l h) :
    ∃ w, linkLayer.wake s = ok w ∧
      ∀ (_ : w.val = U64.max) (t : Nat), ¬ (linkConfigRfc c₀).Recoverable l t → False := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨w, hw, -⟩ := LinkEffect.wake_effect Mem s
  exact ⟨w, hw, fun _ t hnot => absurd (disabledV6EthConfig_recoverable_any body.runs body.inv t) hnot⟩

/-- IPv6 is off at every state of a log with an MTU under 1280. -/
theorem linkConfigRuns_off {c₀ : _root_.Link.Calls.Config} (hc : c₀.deviceMtu < 1280)
    {l : List LinkConfigEv} {cs : LinkConfigState}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs) :
    LinkMtu.Off cs.state.nd := by
  induction hrun with
  | nil h0 => subst h0; exact LinkMtu.initial_off hc
  | @snoc _ _ _ ev _ hstep ih =>
    cases ev with
    | normal _ | directAddress4 _ | directRequest6 _ _ _ _ =>
      exact LinkMtu.step_off hstep.1 ih
    | directSetIpv4Broadcasts _ | directSetAddress _ => rw [hstep]; exact ih
    | directLearn4 _ _ _ => rw [hstep.2]; exact ih

/-- `Link.resolving_v6` preserves `DisabledV6EthConfigRel c₀` and appends the
optional resolution token. -/
theorem disabledV6EthConfigRel_resolving_v6 {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : DisabledV6EthConfigRel c₀ s l h)
    (request : fictionet_interface_packets.Frame U32) :
    ∃ token,
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 Mem s request =
        ok (token, s) ∧
      DisabledV6EthConfigRel c₀ s l (h ++ token.toList.map fun t => Ev.resolving t.val) := by
  obtain ⟨token, run, _⟩ := LinkEffect.resolving_v6_read s request
  refine ⟨token, run, ?_⟩
  cases token with
  | none => simpa using rel
  | some t =>
    obtain ⟨cs, body⟩ := rel
    have prior := body.kept
    refine ⟨cs, { body with kept := ⟨prior.allowed, ?_, ?_, ?_, ?_⟩ }⟩
    · simpa [tookBelow_append, tookBelow] using prior.below
    · simpa [tookAbove_append, tookAbove] using prior.above
    · simpa using prior.up
    · simpa using prior.down

end LinkLayerForm
