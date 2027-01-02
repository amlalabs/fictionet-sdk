import IpLayer.Top.Runs.Places

/-! # An event that changes no address or route leaves the host's own addresses as they were -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {st st' : IpEvolvedState}

/-- The event sets something that decides which addresses are the host's own: an address, a route, the loopback setting, or the
default route in use. -/
def movesHost : IpNativeRoutedEv → Bool
  | .evolved (.normal ev) | .evolved (.routed ev _ _ _) | .evolved (.taken ev _ _ _ _) =>
    match ev with
    | .linkMtu _ | .linkAddress _ | .setGateway4 .. | .setLoopback _ | .setReassemblyTimeout .. | .linkUnreachable .. => true
    | _ => false
  | .evolved (.commit _) | .evolved (.setting _) | .evolved (.configuredReconfig6 ..) => true
  | _ => false

/-- After the event `e` the host is the same for the question which addresses are its own. Its clock stands, or is at the time of
`e`. -/
structure SameHost (c₀ : Config) (e : IpNativeRoutedEv) (st st' : IpEvolvedState) : Prop where
  loopback : st'.q.loopback = st.q.loopback
  self : ∀ now address, st'.ToSelf c₀ now address ↔ st.ToSelf c₀ now address
  clock : st'.q.aged = st.q.aged ∨ ipNativeRoutedTime c₀ e = some st'.q.aged

/-- What the answer reads of a state. -/
private theorem SameHost.of_fields {e : IpNativeRoutedEv} (settings : st'.anyIp = st.anyIp ∧ st'.groups4 = st.groups4 ∧ st'.groups6
    = st.groups6)
    (gateway : st'.gateway4 = st.gateway4) (addrs : st'.addrs4 = st.addrs4) (tried4 : st'.tried4 = st.tried4)
    (tried6 : st'.tried6 = st.tried6) (six : st'.q.six = st.q.six) (loopback : st'.q.loopback = st.q.loopback)
    (timeout : st'.q.timeout4 = st.q.timeout4) (router : st'.q.gateway4 = st.q.gateway4)
    (clock : st'.q.aged = st.q.aged ∨ ipNativeRoutedTime c₀ e = some st'.q.aged) : SameHost c₀ e st st' := by
  refine ⟨loopback, fun now address => ?_, clock⟩
  unfold IpEvolvedState.ToSelf IpEvolvedState.takes4 IpEvolvedState.takes6
  rw [ipEvolved_hostConfig_congr settings.2.1 settings.2.2 gateway addrs six loopback timeout router, addrs, six, settings.1,
    tried4, tried6]

/-- The event of the rules sets nothing of the host. -/
private theorem plain_event {ev : Whole.Ev} (quiet : movesHost (.evolved (.normal ev)) = false) :
    (∀ t, st.passed4 t ev = st.default4 ∧ st.passed6 t ev = st.default6) ∧ (∀ b, ev.loopbackAfter b = b) ∧
      (∀ t, ev.timeout4After t = t) ∧ ¬ ev.Reconfig ∧
      ∀ t, ev.agedAfter t = t ∨ ipNativeRoutedTime c₀ (.evolved (.normal ev)) = some (ev.agedAfter t) := by
  cases ev <;> first
    | exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl, id, fun _ => .inl rfl⟩
    | exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl, id, fun _ => .inr rfl⟩
    | cases quiet

/-- A step of the rules for such an event. -/
private theorem SameHost.after {e : IpNativeRoutedEv} {ev : Whole.Ev} {q' : Whole.State}
    (same : ipNativeRoutedTime c₀ e = ipNativeRoutedTime c₀ (.evolved (.normal ev)))
        (quiet : movesHost (.evolved (.normal ev)) = false)
    (six : q'.six = st.q.six) (loopback : q'.loopback = ev.loopbackAfter st.q.loopback)
    (timeout : q'.timeout4 = ev.timeout4After st.q.timeout4) (router : q'.gateway4 = st.q.gateway4)
    (aged : q'.aged = ev.agedAfter st.q.aged) : SameHost c₀ e st (st.after ev q') := by
  obtain ⟨passed, sameLoopback, sameTimeout, -, clock⟩ := plain_event (c₀ := c₀) (st := st) quiet
  exact .of_fields ⟨rfl, rfl, rfl⟩ rfl rfl (congrArg (triedOrder (·.prefix_len) · st.routes4) (passed _).1)
    (congrArg (triedOrder (·.prefix_len) · st.routes6) (passed _).2) six (loopback.trans (sameLoopback _))
        (timeout.trans (sameTimeout _)) router
    (by rw [same]; exact aged ▸ clock _)

/-- **Such a step leaves the host's own addresses as they were.** -/
theorem IpNativeRoutedStep.same_host {e : IpNativeRoutedEv} (step : IpNativeRoutedStep c₀ st e st') (quiet : movesHost e = false) :
    SameHost c₀ e st st' := by
  have same {q' : Whole.State} (six : q'.six = st.q.six) (loopback : q'.loopback = st.q.loopback)
      (timeout : q'.timeout4 = st.q.timeout4) (router : q'.gateway4 = st.q.gateway4) (aged : q'.aged = st.q.aged) :
      SameHost c₀ e st { st with q := q' } :=
    .of_fields ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl six loopback timeout router (.inl aged)
  cases e with
  | evolved ev =>
    replace step := step.1
    cases ev with
    | normal ev =>
      obtain ⟨⟨_, _, ⟨_, step, rfl⟩, rfl⟩, six⟩ := step
      have step := step.taken (plain_event (c₀ := c₀) (st := st) quiet).2.2.2.1
      obtain ⟨loopback, timeout⟩ := ipEvolved_takenStep_lbto step
      exact .after rfl quiet six loopback timeout (ipEvolved_takenStep_gateway4 step :) (takenStep_agedAfter step :)
    | routed ev =>
      obtain ⟨_, _, _, _, _, _, ⟨_, step, rfl⟩, rfl⟩ := step
      exact .after rfl quiet (Whole.step_six step :) (Whole.step_loopback step :) (Whole.step_timeout4 step :)
          (Whole.step_gateway4 step :) (Whole.step_agedAfter step :)
    | taken ev =>
      obtain ⟨_, _, _, _, _, _, _, ⟨_, step, rfl⟩, rfl⟩ := step
      obtain ⟨loopback, timeout⟩ := ipEvolved_takenStep_lbto step
      exact .after rfl quiet (takenStep_six step :) loopback timeout (ipEvolved_takenStep_gateway4 step :)
          (takenStep_agedAfter step :)
    | routedWrap4 =>
      obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _, _, ⟨_, ⟨_, step, rfl⟩, rfl⟩, rfl⟩ := step
      exact same (Whole.step_six step :) (Whole.step_loopback step :) (Whole.step_timeout4 step :) (Whole.step_gateway4 step :)
          (Whole.step_agedAfter step :)
    | routedWrap6 =>
      obtain ⟨_, _, _, _, rfl, _, _, _, ⟨_, step, rfl⟩, rfl⟩ := step
      exact same (Whole.step_six step :) (Whole.step_loopback step :) (Whole.step_timeout4 step :) (Whole.step_gateway4 step :)
          (Whole.step_agedAfter step :)
    | configuredOut => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact same rfl rfl rfl rfl rfl
    | configuredOutUnsent => obtain ⟨_, _, _, _, rfl⟩ := step; exact same rfl rfl rfl rfl rfl
    | groupOut => obtain ⟨_, _, _, rfl⟩ := step; exact .of_fields ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl (.inl rfl)
    | groupOutUnsent => obtain ⟨_, _, rfl⟩ := step; exact .of_fields ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl (.inl rfl)
    | configuredExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact same rfl rfl rfl rfl rfl
    | _ => cases quiet
  | orderedExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact same rfl rfl rfl rfl rfl
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := step; exact same rfl rfl rfl rfl rfl
    | some => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step; exact same rfl rfl rfl rfl rfl
  | inHost _ ev =>
    obtain ⟨_, _, move, rfl⟩ := step.inside
    obtain ⟨loopback, timeout⟩ := ipEvolved_takenStep_lbto move.step
    obtain ⟨plain, still⟩ : movesHost (.evolved (.normal ev)) = false ∧ ∀ t, ev.agedAfter t = t := by
      have about := move.about
      cases ev <;> first | exact ⟨rfl, fun _ => rfl⟩ | exact absurd about (by simp [sentTo, cameTo])
    obtain ⟨-, sameLoopback, sameTimeout, -⟩ := plain_event (c₀ := c₀) (st := st) plain
    exact same (takenStep_six move.step :) (loopback.trans (sameLoopback _)) (timeout.trans (sameTimeout _))
      (ipEvolved_takenStep_gateway4 move.step :) ((takenStep_agedAfter move.step :).trans (still _))

/-- **A step changes the loopback setting only by the call that sets it, or by a setting of the stack.** -/
theorem IpNativeRoutedStep.same_loopback {e : IpNativeRoutedEv} (step : IpNativeRoutedStep c₀ st e st')
    (setting : ∀ s, e ≠ .evolved (.setting s)) (commit : ∀ c, e ≠ .evolved (.commit c))
    (call : ∀ on, .setLoopback on ∉ ipNativeRoutedAbove c₀ e) : st'.q.loopback = st.q.loopback := by
  by_cases quiet : movesHost e = false
  · exact (step.same_host quiet).loopback
  have still {ev : Whole.Ev} (above : ∀ on, .setLoopback on ∉ ipNativeRoutedAbove c₀ (.evolved (.normal ev))) (b : Bool) :
      ev.loopbackAfter b = b := by
    cases ev <;> first | rfl | exact absurd (List.mem_singleton_self _) (above _)
  cases e with
  | evolved ev =>
    replace step := step.1
    cases ev with
    | normal ev =>
      obtain ⟨⟨_, _, ⟨_, step, rfl⟩, rfl⟩, -⟩ := step
      exact step.loopback_timeout4.1.trans (still call _)
    | routed ev =>
      obtain ⟨_, _, _, _, _, _, ⟨_, step, rfl⟩, rfl⟩ := step
      exact (Whole.step_loopback step :).trans (still call _)
    | taken ev =>
      obtain ⟨_, _, _, _, _, _, _, ⟨_, step, rfl⟩, rfl⟩ := step
      exact (ipEvolved_takenStep_lbto step).1.trans (still call _)
    | configuredReconfig6 => obtain ⟨-, -, -, -, ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩ := step <;> rfl
    | setting s => exact absurd rfl (setting s)
    | commit c => exact absurd rfl (commit c)
    | _ => exact absurd rfl quiet
  | _ => exact absurd rfl quiet

/-- So a run of events that move nothing of the host keeps the loopback setting. -/
theorem runs_same_loopback {es : List IpNativeRoutedEv} (run : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st')
    (quiet : es.any movesHost = false := by rfl) : st'.q.loopback = st.q.loopback := by
  induction run with
  | nil start => rw [start]
  | snoc _ step ih =>
    rw [List.any_append, Bool.or_eq_false_iff] at quiet
    exact (IpNativeRoutedStep.same_host step (by simpa using quiet.2)).loopback.trans (ih quiet.1)

#print axioms IpNativeRoutedStep.same_host
#print axioms IpNativeRoutedStep.same_loopback

end IpLayerTop
