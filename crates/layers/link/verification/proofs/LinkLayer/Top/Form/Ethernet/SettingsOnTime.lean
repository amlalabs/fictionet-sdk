import LayerOnTime
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Top.Form.Agree
import LinkLayer.Top.Form.Late
import LinkLayer.Top.Form.SettingAt

/-! # The calls that set something at an Ethernet link with IPv6 leave nothing late

What the log could still do in time before such calls, it can still do after them: a setting makes nothing
due that was not, and an address given is tested from the time of the call. -/

open LinkLayerState LinkLayerNdBridge
open _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Each address the link holds is one a host may have. -/
private theorem own_hosts {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    ∀ o ∈ q.nd.own,
      _root_.Link.Nd.isUnspecified o.address = false ∧
      _root_.Link.Nd.isLoopback o.address = false ∧
      _root_.Link.Nd.isMulticast o.address = false := by
  intro o ho
  refine (LinkLayerNdWire.sender_wellFormed inv).addresses_ok o.address ?_
  unfold _root_.Link.Calls.NdState.sender _root_.Link.Calls.NdState.assigned
  cases hst : o.status with
  | assigned _ => exact .inl (List.any_eq_true.mpr ⟨o, ho, by simp [hst]⟩)
  | tentative d =>
    refine .inr (.inr ?_)
    dsimp only
    unfold _root_.Link.Calls.NdState.tentative _root_.Link.Calls.NdState.test
    rw [Option.isSome_iff_exists]
    cases hf : q.nd.own.findSome? _ with
    | some d' => exact ⟨d', rfl⟩
    | none =>
      have hnone := List.findSome?_eq_none_iff.mp hf o ho
      simp [hst] at hnone

/-- A request to add or give up an address leaves such addresses alone. -/
private theorem step_request_hosts {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State} {t : Nat}
    {rq : StackBoundary.AddressRequest} {own' : List _root_.Link.Nd.Host.OwnAddress}
    {reports : List StackBoundary.AddressReport} (step : _root_.Link.Calls.Step c q (.request t rq own' reports) q')
    {Host : _root_.Link.Nd.Ip6 → Prop}
    (host : ∀ a, _root_.Link.Nd.isUnspecified a = false → _root_.Link.Nd.isLoopback a = false →
      _root_.Link.Nd.isMulticast a = false → Host a)
    (hosts : ∀ o ∈ q.nd.own, Host o.address) : ∀ o ∈ q'.nd.own, Host o.address := by
  obtain ⟨_, _, _, ⟨_, _, _, rfl⟩ | ⟨allowed, _, _, _, _, rfl⟩⟩ := step
  · exact hosts
  have kept {a} : ∀ o ∈ _root_.Link.Nd.Host.without q.nd.own a, Host o.address :=
    fun o here => hosts o (List.mem_of_mem_filter here)
  intro o here
  replace here : o ∈ own' := here
  cases rq with
  | install a anycast preferred valid =>
    rcases allowed with ⟨addr, _, one, two, three, rest⟩ | ⟨_, same, _⟩
    · split_ifs at rest <;> rw [rest.1] at here <;> rcases List.mem_append.mp here with old | new <;>
        first
        | exact kept o old
        | (rw [List.mem_singleton.mp new]; exact host addr one two three)
    · exact hosts o (same ▸ here)
  | withdraw a =>
    rcases allowed with ⟨_, _, same, _⟩ | ⟨_, same, _⟩ <;> rw [same] at here
    · exact kept o here
    · exact hosts o here

variable {c₀ : _root_.Link.Calls.Config} {cs next : LinkConfigState} {t : Nat}

/-- At `t` Neighbor Discovery has missed nothing and nothing is past its time, and each address held is one a
host may have. -/
private structure InTime (c₀ : _root_.Link.Calls.Config) (cs : LinkConfigState) (t : Nat) : Prop where
  met : cs.state.nd.missedDeadline = false
  due : ¬ cs.state.nd.Overdue (effectiveConfig c₀ cs) t
  hosts : ∀ o ∈ cs.state.nd.own,
    isUnspecified o.address = false ∧ isLoopback o.address = false ∧ isMulticast o.address = false

private theorem InTime.same (ok : InTime c₀ cs t) (nd : next.state.nd = cs.state.nd) : InTime c₀ next t := by
  obtain ⟨met, due, hosts⟩ := ok
  exact ⟨by rw [nd]; exact met, by rw [nd]; exact due, by rw [nd]; exact hosts⟩

/-- Time passes to `t`. -/
private theorem InTime.passed (ok : InTime c₀ cs t) {m : Bool}
    (missed : _root_.Link.Calls.missedAt (effectiveConfig c₀ cs) cs.state.nd t m)
    (nd : next.state.nd = { cs.state.nd with missedDeadline := m }) : InTime c₀ next t := by
  have clean : m = false := Bool.eq_false_iff.mpr fun marked =>
    (missed.mp marked).elim (fun old => by rw [ok.met] at old; cases old) ok.due
  rw [clean, ← ok.met] at nd
  exact ok.same nd

/-- Putting off an unsendable solicitation at `t` makes nothing overdue at `t`. -/
private theorem overdue_after_refresh_since {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {t : Nat} {a : Ip6} {m : Bool}
    (h : ({ n with
        since := fun x => if x = a then t else n.since x
        missedDeadline := m } : _root_.Link.Calls.NdState).Overdue c t) :
    n.Overdue c t := by
  rcases h with ⟨enabled, dad | ⟨x, entry, cached, due⟩ | ⟨x, act, member, ⟨waits, due⟩ | due⟩ | anycast | router⟩
  · exact ⟨enabled, .inl dad⟩
  · by_cases same : x = a
    · subst x
      rcases due with ⟨_, late⟩ | ⟨_, _, _, late⟩ <;> simp at late <;> omega
    · simp only [same, ↓reduceIte] at due
      exact ⟨enabled, .inr (.inl ⟨x, entry, cached, due⟩)⟩
  · by_cases same : x = a
    · subst x; simp at due; omega
    · simp only [same, ↓reduceIte] at due
      exact ⟨enabled, .inr (.inr (.inl ⟨x, act, member, .inl ⟨waits, due⟩⟩))⟩
  · exact ⟨enabled, .inr (.inr (.inl ⟨x, act, member, .inr due⟩))⟩
  · exact ⟨enabled, .inr (.inr (.inr (.inl anycast)))⟩
  · exact ⟨enabled, .inr (.inr (.inr (.inr router)))⟩

/-- Normal setting events at `t` keep `ipv6Disabled`, `own`, `owedNs`, and stamp `since` to `t` for each put-off target. -/
private theorem setting_normal_keeps {start_ev : List _root_.Link.Calls.Ev} {cs₀ cs₁ : LinkConfigState}
    (settings : ∀ e ∈ start_ev, SettingAt t (.normal e))
    (runs : Machines.Rfc.Runs (fun x => x = cs₀) (LinkConfigStep c₀) (start_ev.map .normal) cs₁) :
    cs₁.state.nd.ipv6Disabled = cs₀.state.nd.ipv6Disabled ∧
    cs₁.state.nd.own = cs₀.state.nd.own ∧
    cs₁.state.nd.owedNs = cs₀.state.nd.owedNs ∧
    ∀ target, (∃ act, _root_.Link.Calls.Ev.nsUnsendable t target act ∈ start_ev) → t ≤ cs₁.state.nd.since target := by
  induction start_ev using List.reverseRecOn generalizing cs₁ with
  | nil =>
    rw [List.map_nil] at runs
    generalize hl : ([] : List LinkConfigEv) = l0 at runs
    cases runs with
    | nil h => subst h; exact ⟨rfl, rfl, rfl, fun _ ⟨_, h⟩ => nomatch h⟩
    | snoc _ _ => simp at hl
  | append_singleton pre e ih =>
    rw [List.map_append, List.map_singleton] at runs
    obtain ⟨cs_m, runs_pre, run_last⟩ := LinkLayerProgress.runs_split_append runs
    have htook : LinkConfigStep c₀ cs_m (.normal e) cs₁ := by
      generalize hl : ([LinkConfigEv.normal e] : List LinkConfigEv) = l0 at run_last
      cases run_last with
      | nil _ => simp at hl
      | @snoc log_l q_a _ ev_l run_z took =>
        have hnil : log_l = [] ∧ ev_l = LinkConfigEv.normal e := by
          cases log_l with
          | nil => exact ⟨rfl, by simpa using hl.symm⟩
          | cons x xs => simp at hl
        obtain ⟨rfl, rfl⟩ := hnil
        have hqa : q_a = cs_m := by
          generalize hz : ([] : List LinkConfigEv) = l1 at run_z
          cases run_z with
          | nil h => exact h
          | snoc _ _ => simp at hz
        exact hqa ▸ took
    obtain ⟨hdis, hown, howed, hsince⟩ := ih (fun x hx => settings x (List.mem_append_left _ hx)) runs_pre
    rcases settings e (by simp) with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨target', act', rfl⟩
    · obtain ⟨⟨_, _, _, state⟩, _⟩ := htook
      refine ⟨by rw [state]; exact hdis, by rw [state]; exact hown, by rw [state]; exact howed, fun target ⟨act, hmem⟩ => ?_⟩
      rw [state]
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hsince target ⟨act, h1⟩
      · simp at h2
    · obtain ⟨⟨_, _, _, _, state, _⟩, _⟩ := htook
      refine ⟨by rw [state]; exact hdis, by rw [state]; exact hown, by rw [state]; exact howed, fun target ⟨act, hmem⟩ => ?_⟩
      rw [state]
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hsince target ⟨act, h1⟩
      · simp at h2
    · obtain ⟨⟨_, _, _, _, state, _⟩, _⟩ := htook
      refine ⟨by rw [state]; exact hdis, by rw [state]; exact hown, by rw [state]; exact howed, fun target ⟨act, hmem⟩ => ?_⟩
      rw [state]
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hsince target ⟨act, h1⟩
      · simp at h2
    · obtain ⟨m, hstep⟩ := LinkStep.nsUnsendable_iff.mp htook.1
      have hst : cs₁.state = _ := hstep.next
      refine ⟨by rw [hst]; exact hdis, by rw [hst]; exact hown, by rw [hst]; exact howed, fun target ⟨act, hmem⟩ => ?_⟩
      rw [hst]; dsimp only
      by_cases hsame : target = target'
      · subst hsame; simp
      · simp only [hsame, ↓reduceIte]
        rcases List.mem_append.mp hmem with h1 | h2
        · exact hsince target ⟨act, h1⟩
        · simp at h2; exact absurd h2.1 hsame

private theorem not_late_of_putOff {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    (not_over : ¬ n.Overdue c t)
    (put : n.ipv6Disabled = false → n.AwaitsTest → ∀ p ∈ n.owedNs, t ≤ n.since p.1) :
    ¬ Late c n t := by
  intro late
  by_cases waits : n.AwaitsTest
  · rcases late with ⟨enabled, dad | cache | ⟨a, act, member, ⟨due, -⟩ | due⟩ | anycast | router⟩
    · exact not_over ⟨enabled, .inl dad⟩
    · exact not_over ⟨enabled, .inr (.inl cache)⟩
    · have hge : t ≤ n.since a := put enabled waits (a, act) member
      omega
    · exact not_over ⟨enabled, .inr (.inr (.inl ⟨a, act, member, .inr due⟩))⟩
    · exact not_over ⟨enabled, .inr (.inr (.inr (.inl anycast)))⟩
    · exact not_over ⟨enabled, .inr (.inr (.inr (.inr router)))⟩
  · exact not_over (late.overdue waits)

private theorem InTime.run {l es : List LinkConfigEv} {start : LinkConfigState}
    (hinit : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l start)
    (ok : InTime c₀ start t) (settings : ∀ e ∈ es, SettingAt t e)
    (starts : RequestsPutOff c₀ t l es)
    (runs : Machines.Rfc.Runs (fun x => x = start) (LinkConfigStep c₀) es next) : InTime c₀ next t := by
  induction runs with
  | nil same => subst same; exact ok
  | @snoc pre cs mid e runs_pre took ih =>
    have ok_pre : InTime c₀ cs t := ih
      (fun x hx => settings x (List.mem_append_left _ hx))
      (fun first at_ rq own rep rest heq =>
        starts first at_ rq own rep (rest ++ [e]) (by rw [heq, List.append_assoc, List.cons_append]))
    have set_e : SettingAt t e := settings e (by simp)
    cases e with
    | normal ev =>
      rcases set_e with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨target, act, rfl⟩
      · obtain ⟨⟨_, _, missed, state⟩, _⟩ := took
        exact ok_pre.passed missed (by rw [state])
      · obtain ⟨⟨_, _, _, missed, state, _⟩, _⟩ := took
        exact ok_pre.passed missed (by rw [state])
      · obtain ⟨⟨_, _, _, missed, state, _⟩, _⟩ := took
        exact ok_pre.same (by rw [state, missed])
      · obtain ⟨m, hstep⟩ := LinkStep.nsUnsendable_iff.mp took.1
        have clean : m = false := Bool.eq_false_iff.mpr fun marked =>
          (hstep.missed.mp marked).elim (fun old => by rw [ok_pre.met] at old; cases old) ok_pre.due
        have hst : mid.state = _ := hstep.next
        exact ⟨by rw [hst]; exact clean,
          fun ov => ok_pre.due (overdue_after_refresh_since (by rw [hst] at ov; exact ov)),
          by rw [hst]; exact ok_pre.hosts⟩
    | directAddress4 _ => exact ok_pre.same (address4_keeps_nd took.1)
    | directRequest6 t' rq own reports =>
      have ht : t' = t := set_e
      subst t'
      obtain ⟨earlier, start_ev, hpre, hputs⟩ := starts pre t rq own reports [] rfl
      have hrun_full : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀)
          ((l ++ earlier) ++ start_ev.map .normal) cs := by
        rw [List.append_assoc, ← hpre]
        exact LinkLayerState.runs_append hinit runs_pre
      obtain ⟨cs_e, hrun_e, hrun_s⟩ := LinkLayerProgress.runs_split_append hrun_full
      have hset_s : ∀ x ∈ start_ev, SettingAt t (.normal x) := fun x hx =>
        settings (.normal x) (List.mem_append_left _ (hpre ▸ List.mem_append_right _ (List.mem_map_of_mem hx)))
      obtain ⟨hdis, hown, howed, hsince⟩ := setting_normal_keeps hset_s hrun_s
      have hnot_late : ¬ Late (effectiveConfig c₀ cs) cs.state.nd t :=
        not_late_of_putOff ok_pre.due fun enabled waits p hp => by
          have hdis_e : cs_e.state.nd.ipv6Disabled = false := hdis.symm.trans enabled
          have hwaits_e : cs_e.state.nd.AwaitsTest := by
            unfold _root_.Link.Calls.NdState.AwaitsTest _root_.Link.Calls.NdState.assignedUnicast
              _root_.Link.Calls.NdState.tentative _root_.Link.Calls.NdState.test at waits ⊢
            rwa [← hown]
          have hp_e : p ∈ cs_e.state.nd.owedNs := howed ▸ hp
          exact hsince p.1 ⟨p.2, hputs cs_e hrun_e hdis_e hwaits_e p hp_e⟩
      have kept := step_request_preserves_not_overdue took.1 ok_pre.met hnot_late ok_pre.hosts
      exact ⟨kept.1, fun ov => kept.2 (.of_overdue ov), step_request_hosts took.1
        (Host := fun a => isUnspecified a = false ∧ isLoopback a = false ∧ isMulticast a = false)
        (fun _ one two three => ⟨one, two, three⟩) ok_pre.hosts⟩
    | directSetIpv4Broadcasts _ | directSetAddress _ => exact ok_pre.same (by rw [took]; rfl)
    | directLearn4 _ _ _ => exact ok_pre.same (by rw [took.2]; rfl)

theorem LinkConfigRel.onTime_settings {s s' : lm.State} {l es : List LinkConfigEv} {h h' : LinkCrossed}
    (before : LinkConfigRel c₀ s l h) (after : LinkConfigRel c₀ s' (l ++ es) h')
    (reached : (linkConfigRfc c₀).latest l ≤ t) (settings : ∀ e ∈ es, SettingAt t e)
    (starts : RequestsPutOff c₀ t l es) :
    Machines.Calls.OnTime (linkConfigRfc c₀) l es t t := by
  obtain ⟨cs, body⟩ := before
  obtain ⟨last, body'⟩ := after
  intro recoverable
  have done : s'.now.val ≤ t := by
    rw [← linkConfigRuns_latest body'.runs body'.inv, Machines.Calls.latest_append]
    exact Nat.max_le.mpr ⟨reached, Machines.Calls.latest_le_at (settings_at settings)⟩
  rw [linkConfigRuns_latest body.runs body.inv] at reached
  have met : cs.state.nd.missedDeadline = false := Bool.eq_false_of_not_eq_true fun missed =>
    TooLate.not_recoverable (.inl missed) body.runs recoverable
  obtain ⟨start, first, rest⟩ := LinkLayerProgress.runs_split_append body'.runs
  obtain ⟨_, agree⟩ := linkConfigRuns_agree body.runs first
  have ok : InTime c₀ start t := {
    met := agree.missedDeadline_eq ▸ met
    due := fun late => by
      have overdue := (agree.overdue_iff (c := effectiveConfig c₀ cs) t).mpr late
      exact TooLate.not_recoverable (.inr ⟨overdue, no_deferral_of_quiet body.inv body.quiet met reached overdue⟩)
        body.runs recoverable
    hosts := agree.own_eq ▸ own_hosts body.inv }
  have ended := ok.run first settings starts rest
  rcases body'.finishes_or_late done with finishes | missed | ⟨overdue, _⟩
  · exact finishes.recoverable body'.runs
  · exact absurd (ended.met.symm.trans missed) Bool.false_ne_true
  · exact absurd overdue ended.due

end LinkLayerForm
