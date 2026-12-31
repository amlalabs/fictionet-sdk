import LinkLayer.Lemmas.Nd.ParametersTold
import LinkLayer.Top.Form.Agree
import LinkLayer.Top.Form.Rule

/-! # What Link tells IP of its parameters

Every router in them has a link-local address (`linkConfigRuns_router`). An IP that took all that Link handed up has the link's
MTU once nothing is owed (`MtuTold.of_none`), and has it until Link takes a frame again (`MtuTold.append`). So till then Link
refuses no IPv6 packet of that size (`MtuTold.takes`). -/

open Machines LinkLayerNdRecv

set_option autoImplicit false

namespace LinkLayerForm

variable {c : _root_.Link.Calls.Config} {log : List LinkConfigEv} {q q' : LinkConfigState} {e : LinkConfigEv}
  {p : StackBoundary.LinkParameters} {hop : List UInt8} {bytes : Nat}

/-- The last step of a run. -/
theorem linkConfigRuns_last (runs : Rfc.Runs (· = linkConfigInit c) (LinkConfigStep c) (log ++ [e]) q') :
    ∃ q, Rfc.Runs (· = linkConfigInit c) (LinkConfigStep c) log q ∧ LinkConfigStep c q e q' := by
  generalize is : log ++ [e] = all at runs
  cases runs with
  | nil => simp at is
  | snoc before step =>
    obtain ⟨rfl, same⟩ := List.append_inj' is rfl
    cases same
    exact ⟨_, before, step⟩

/-- The parameters handed up in a step were owed before it. -/
private theorem told_owed (step : LinkConfigStep c q e q') (told : .parameters p ∈ (linkConfigRfc c).up e) :
    .parameters p ∈ q.state.nd.owedUp := by
  cases e with
  | normal e =>
    cases e with
    | up u =>
      cases List.mem_singleton.mp told
      obtain ⟨⟨_, owed, -⟩, -⟩ := step
      exact owed ▸ List.mem_cons_self
    | station e => cases e <;> simp [linkConfigRfc, _root_.Link.Calls.rfc, Rfc.ofSteps] at told
    | _ => simp [linkConfigRfc, _root_.Link.Calls.rfc, Rfc.ofSteps] at told
  | _ => cases told

/-- The MTU that Link had told IP of after the events `log`. -/
abbrev toldMtu (c : _root_.Link.Calls.Config) (log : List LinkConfigEv) : Nat :=
  mtuTold c.vars₀.linkMtu (log.flatMap (linkConfigRfc c).up)

/-- The link's parameters, where they go up. -/
def parametersUp : _root_.Link.Calls.Up → Option StackBoundary.LinkParameters
  | .parameters p => some p
  | _ => none

/-- It is that of the last of them that IPv6 can use. -/
theorem toldMtu_eq : toldMtu c log = ((log.flatMap (linkConfigRfc c).up).filterMap parametersUp).foldl
    (fun mtu p => if 1280 ≤ p.linkMtu then p.linkMtu else mtu) c.vars₀.linkMtu := by
  rw [toldMtu]
  generalize c.vars₀.linkMtu = mtu
  induction log.flatMap (linkConfigRfc c).up generalizing mtu with
  | nil => rfl
  | cons u _ ih => cases u <;> exact ih _

variable {still : Prop}

private theorem parametersTold_step {mtu : Nat} (bound : c.configuredMtuBound = true)
    (was : ParametersTold c still mtu q.state.nd) (quiet : still → ∀ b, .frame b ∉ (linkConfigRfc c).below e)
    (step : LinkConfigStep c q e q') : ParametersTold c still (mtuTold mtu ((linkConfigRfc c).up e)) q'.state.nd := by
  have now_ : ParametersTold (effectiveConfig c q) still mtu q.state.nd := { was with }
  replace bound : (effectiveConfig c q).configuredMtuBound = true := bound
  cases e with
  | normal e =>
    have next := now_.step (e := e) bound (by cases e <;> exact quiet) step.1
    have same : mtuTold mtu ((linkConfigRfc c).up (.normal e)) = mtuAfter mtu e := by
      cases e with
      | station e => cases e <;> first
        | rfl
        | exact mtuTold_quiet (by simp [linkConfigRfc, _root_.Link.Calls.rfc, Rfc.ofSteps])
      | bareIpIn => exact mtuTold_quiet (by simp [linkConfigRfc, _root_.Link.Calls.rfc, Rfc.ofSteps])
      | _ => rfl
    rw [same]
    exact { next with }
  | directAddress4 address => exact { now_.step (e := .address4 address) bound (fun _ _ => List.not_mem_nil) step.1 with }
  | directRequest6 now a b d => exact { now_.step (e := .request now a b d) bound (fun _ _ => List.not_mem_nil) step.1 with }
  | directSetIpv4Broadcasts | directSetAddress => obtain rfl := step; exact { was with }
  | directLearn4 => obtain ⟨-, rfl⟩ := step; exact { was with }

/-- What Link tells IP of its parameters, from its start on. -/
theorem linkConfigRuns_parameters (bound : c.configuredMtuBound = true)
    (runs : Rfc.Runs (· = linkConfigInit c) (LinkConfigStep c) log q) :
    ParametersTold c False (toldMtu c log) q.state.nd ∧ ∀ p, .parameters p ∈ log.flatMap (linkConfigRfc c).up → NamesLocal p := by
  induction runs with
  | nil start =>
    subst start
    exact ⟨⟨fun _ is => (by cases is), fun _ is => (by cases is), .inl ⟨rfl, fun _ is => (by cases is)⟩⟩, fun _ told =>
        (by cases told)⟩
  | snoc _ step ih =>
    rw [toldMtu, List.flatMap_append, List.flatMap_singleton, mtuTold_append]
    exact ⟨parametersTold_step bound ih.1 False.elim step, fun p told =>
      (List.mem_append.mp told).elim (ih.2 p) fun new => ih.1.owed p (told_owed step new)⟩

/-- After the events `log` IP, told of all that Link handed up in them, has the link's MTU. -/
def MtuTold (c : _root_.Link.Calls.Config) (log : List LinkConfigEv) : Prop :=
  ∀ q, Rfc.Runs (· = linkConfigInit c) (LinkConfigStep c) log q → ParametersTold c True (toldMtu c log) q.state.nd

/-- **An IP that is owed nothing has the link's MTU.** -/
theorem MtuTold.of_none (bound : c.configuredMtuBound = true) (room : c.maxOwedUp.any (· ≤ 0) = false)
    (runs : Rfc.Runs (· = linkConfigInit c) (LinkConfigStep c) log q) (none_ : q.state.nd.owedUp = []) : MtuTold c log := by
  intro q' runs'
  have told := (linkConfigRuns_parameters bound runs').1
  have empty : q'.state.nd.owedUp = [] := (none_ ▸ (linkConfigRuns_agree runs runs').2.owedUp_perm).nil_eq.symm
  refine ⟨told.listed, told.owed, .inl (told.mtu.elim id fun ⟨_, _, _, same⟩ => ?_)⟩
  rw [empty] at same
  exact ⟨same.resolve_right fun full => absurd (room.symm.trans full.2) nofun, by rw [empty]; exact fun _ => (nomatch ·)⟩

/-- On bare IP Link has no MTU of a router. -/
theorem MtuTold.of_bare (bound : c.configuredMtuBound = true) (bare : c.bareIp = true) : MtuTold c log := fun _ runs =>
  have told := (linkConfigRuns_parameters bound runs).1
  ⟨told.listed, told.owed, .inl (told.mtu.resolve_right fun ⟨_, ethernet, _⟩ => by simp [bare] at ethernet)⟩

/-- **It has it until Link takes a frame.** -/
theorem MtuTold.append (bound : c.configuredMtuBound = true) (told : MtuTold c log) {more : List LinkConfigEv}
    (quiet : ∀ b, .frame b ∉ more.flatMap (linkConfigRfc c).below) : MtuTold c (log ++ more) := by
  induction more using List.reverseRecOn with
  | nil => rwa [List.append_nil]
  | append_singleton more e ih =>
    rw [← List.append_assoc]
    intro q runs
    simp only [List.flatMap_append, List.flatMap_singleton, List.mem_append, not_or] at quiet
    obtain ⟨_, before, step⟩ := linkConfigRuns_last runs
    rw [toldMtu, List.flatMap_append, List.flatMap_singleton, mtuTold_append]
    exact parametersTold_step bound (ih (fun b => (quiet b).1) _ before) (fun _ b => (quiet b).2) step

/-- **All that it is told till then** gives the same MTU. -/
theorem MtuTold.same (bound : c.configuredMtuBound = true) (told : MtuTold c log) {more : List LinkConfigEv}
    (runs : Rfc.Runs (· = linkConfigInit c) (LinkConfigStep c) (log ++ more) q)
    (quiet : ∀ b, .frame b ∉ more.flatMap (linkConfigRfc c).below) :
    (∀ p, .parameters p ∈ more.flatMap (linkConfigRfc c).up → p.linkMtu = toldMtu c log) ∧
        toldMtu c (log ++ more) = toldMtu c log := by
  suffices each : ∀ p, .parameters p ∈ more.flatMap (linkConfigRfc c).up → p.linkMtu = toldMtu c log from
    ⟨each, by rw [toldMtu, List.flatMap_append, mtuTold_append]; exact mtuTold_same each⟩
  induction more using List.reverseRecOn generalizing q with
  | nil => exact fun _ => (nomatch ·)
  | append_singleton more e ih =>
    simp only [List.flatMap_append, List.flatMap_singleton, List.mem_append, not_or] at quiet
    rw [← List.append_assoc] at runs
    obtain ⟨_, before, step⟩ := linkConfigRuns_last runs
    have old := ih before fun b => (quiet b).1
    intro p here
    rw [List.flatMap_append, List.flatMap_singleton] at here
    refine (List.mem_append.mp here).elim (old p) fun here => ?_
    obtain ⟨has, owed⟩ := ((told.append bound fun b => (quiet b).1) _ before).mtu.resolve_right fun moved => moved.1 trivial
    rw [owed p (told_owed step here), ← has, toldMtu, List.flatMap_append, mtuTold_append]
    exact mtuTold_same old

/-- **Till then Link refuses as too large** only a packet longer than the device sends, or an IPv6 one longer than that MTU. -/
theorem MtuTold.takes (told : MtuTold c log) (runs : Rfc.Runs (· = linkConfigInit c) (LinkConfigStep c) log q)
    (refused : _root_.Link.Calls.SendRefusable (effectiveConfig c q) q.state hop bytes .tooLarge) :
    hop.length = 4 ∧ c.deviceMtu < bytes ∨ hop.length = 16 ∧ toldMtu c log < bytes := by
  rcases refused with ⟨-, four | six⟩ | other
  · exact .inl four
  · exact .inr ⟨six.1, ((told q runs).mtu.resolve_right fun moved => moved.1 trivial).1 ▸ six.2⟩
  · simp at other

/-- **A router in the parameters that Link hands up has a link-local address.** -/
theorem linkConfigRuns_router (bound : c.configuredMtuBound = true)
    (runs : Rfc.Runs (· = linkConfigInit c) (LinkConfigStep c) log q)
    (told : .parameters p ∈ log.flatMap (linkConfigRfc c).up) {router : List UInt8} (named : p.router = some router) :
    ∃ a : _root_.Link.Nd.Ip6, a.toList = router ∧ _root_.Link.Nd.isLinkLocal a = true :=
  (linkConfigRuns_parameters bound runs).2 p told router named

end LinkLayerForm
