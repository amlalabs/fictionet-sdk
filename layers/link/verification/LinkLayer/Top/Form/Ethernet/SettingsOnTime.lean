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

/-- Each address the link holds is one a host may have. -/
private theorem own_hosts {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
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
  rw [missedAt_false missed ok.met ok.due, ← ok.met] at nd
  exact ok.same nd

private theorem InTime.step (ok : InTime c₀ cs t) {e : LinkConfigEv} (setting : SettingAt t e)
    (took : LinkConfigStep c₀ cs e next) : InTime c₀ next t := by
  cases e with
  | normal e =>
    rcases setting with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · obtain ⟨⟨_, _, missed, state⟩, _⟩ := took
      exact ok.passed missed (by rw [state])
    · obtain ⟨⟨_, _, _, missed, state, _⟩, _⟩ := took
      exact ok.passed missed (by rw [state])
    · obtain ⟨⟨_, _, _, missed, state, _⟩, _⟩ := took
      exact ok.same (by rw [state, missed])
  | directAddress4 _ => exact ok.same (address4_keeps_nd took.1)
  | directRequest6 t' _ _ _ =>
    obtain rfl : t' = t := setting
    have kept := step_request_preserves_not_overdue took.1 ok.met ok.due ok.hosts
    exact ⟨kept.1, kept.2, step_request_hosts took.1
      (Host := fun a => isUnspecified a = false ∧ isLoopback a = false ∧ isMulticast a = false)
      (fun _ one two three => ⟨one, two, three⟩) ok.hosts⟩
  | directSetIpv4Broadcasts _ | directSetAddress _ => exact ok.same (by rw [took]; rfl)
  | directLearn4 _ _ _ => exact ok.same (by rw [took.2]; rfl)

private theorem InTime.run (ok : InTime c₀ cs t) {es : List LinkConfigEv} (settings : ∀ e ∈ es, SettingAt t e)
    (runs : Machines.Rfc.Runs (fun x => x = cs) (LinkConfigStep c₀) es next) : InTime c₀ next t := by
  induction runs with
  | nil same => subst same; exact ok
  | snoc _ took ih => exact (ih fun e here => settings e (List.mem_append_left _ here)).step (settings _ (by simp)) took

theorem LinkConfigRel.onTime_settings {s s' : ArrayLink} {l es : List LinkConfigEv} {h h' : LinkCrossed}
    (before : LinkConfigRel c₀ s l h) (after : LinkConfigRel c₀ s' (l ++ es) h')
    (reached : (linkConfigRfc c₀).latest l ≤ t) (settings : ∀ e ∈ es, SettingAt t e) :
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
  have ended := ok.run settings rest
  rcases body'.finishes_or_late done with finishes | missed | ⟨overdue, _⟩
  · exact finishes.recoverable body'.runs
  · exact absurd (ended.met.symm.trans missed) Bool.false_ne_true
  · exact absurd overdue ended.due

#print axioms LinkConfigRel.onTime_settings

end LinkLayerForm
