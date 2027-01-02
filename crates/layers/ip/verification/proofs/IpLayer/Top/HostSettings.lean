import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import RfcFormIpHost

/-! # What an event does to the host's settings

Facts of the specification's own steps (`Step`, `HostStep`), with nothing of the
native code in them: which events may reconfigure the host (`Ev.Reconfig`), which
set its loopback setting or IPv4 reassembly timeout (`Ev.SetsHost`), what the two
settings are after an event (`HostStep.loopback_timeout4`), and that every other
event keeps the host's configuration (`step_now`). The stack reads them here. -/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole

/-- The link's parameters and address reports, and the IPv4 default gateway: the
events that may change the host's IPv6 addresses or default router, or its IPv4
default gateway. -/
def Ev.Reconfig : Ev → Prop
  | .linkMtu _ | .linkAddress _ | .setGateway4 .. => True
  | _ => False

/-- The event is not the loss of a message, which only a host whose memory grows has. -/
abbrev Hosts.Keeps (H : Hosts) (e : Ev) : Prop := H.grows₀ → ∀ lost no, e ≠ .refused lost no

/-- Closes `Hosts.Keeps` for a host whose memory does not grow, and for an event that is plainly another one. -/
macro "keeps_message" : tactic => `(tactic| first | exact False.elim | exact fun _ _ _ => nofun)

/-- Any other event is a `Step` under the configuration the host has now. -/
theorem hostStep_iff {H : Hosts} {ch : Choices} {q q' : State} {e : Ev} (he : ¬ e.Reconfig)
    (kept : H.Keeps e := by keeps_message) : HostStep H ch q e q' ↔ Step (H.now q) ch q e q' := by
  cases e with
  | refused lost no => exact iff_of_false (fun step => kept step.1 lost no rfl) id
  | _ => first | exact absurd trivial he | exact Iff.rfl

/-- No `Step` loses a message, so one is a step of the host whatever its memory. -/
theorem Step.host {H : Hosts} {ch : Choices} {q q' : State} {e : Ev} (step : Step (H.now q) ch q e q') (he : ¬ e.Reconfig) :
    HostStep H ch q e q' :=
  (hostStep_iff he fun _ lost no is => by subst is; exact step).2 step

/-- A step by any other event is such a `Step`, or the loss of a message. -/
theorem HostStep.step_or_loses {H : Hosts} {ch : Choices} {q q' : State} {e : Ev} (step : HostStep H ch q e q')
    (he : ¬ e.Reconfig) : Step (H.now q) ch q e q' ∨ ∃ lost no, e = .refused lost no ∧ Loses (H.now q) ch q no lost q' := by
  cases e with
  | refused lost no => exact .inr ⟨lost, no, rfl, step.2⟩
  | _ => exact .inl ((hostStep_iff he).1 step)

/-- A step under one configuration of a host whose memory grows if `grows`: a `Step`, or the loss of a message. -/
def LossyStep (grows : Prop) (cfg : HostConfig) (ch : Choices) (q : State) (e : Ev) (q' : State) : Prop :=
  Step cfg ch q e q' ∨ ∃ lost no, e = .refused lost no ∧ grows ∧ Loses cfg ch q no lost q'

section Lossy

variable {grows : Prop} {cfg : HostConfig} {ch : Choices} {q q' : State}

theorem LossyStep.host {H : Hosts} {e : Ev} (step : LossyStep grows (H.now q) ch q e q') (may : grows → H.grows₀)
    (he : ¬ e.Reconfig) : HostStep H ch q e q' := by
  obtain step | ⟨_, _, rfl, grown, loses⟩ := step
  · exact step.host he
  · exact ⟨may grown, loses⟩

/-- An event that loses no message is one of `Step`. -/
theorem LossyStep.kept {e : Ev} (step : LossyStep grows cfg ch q e q') (plain : e.refusal = none := by rfl) : Step cfg ch q e q' := by
  obtain step | ⟨_, _, rfl, _⟩ := step
  · exact step
  · cases plain

theorem LossyStep.loses {lost : Lost} {no : Machines.Storage.Refusal} (step : LossyStep grows cfg ch q (.refused lost no) q') :
    grows ∧ Loses cfg ch q no lost q' := by
  obtain step | ⟨_, _, ⟨⟩, loses⟩ := step
  · exact step.elim
  · exact loses

end Lossy

/-- A `Step` keeps the IPv6 addresses and router the host holds. -/
theorem step_six {cfg : HostConfig} {ch : Choices} {q q' : State} {e : Ev}
    (step : Step cfg ch q e q') : q'.six = q.six := by
  cases e
  all_goals
    simp only [Step, State.owe, Aged] at step
    repeat' (first | subst q' | (obtain ⟨_, step⟩ := step) | split at step |
      (rcases step with step | step))
    all_goals first | rfl | (rename_i branch; rw [branch.2])

/-- An IPv6 answer reads the held addresses. The rest of the address table can be replaced. -/
theorem step_set_six {cfg : HostConfig} {ch : Choices} {q q' : State} {e : Ev}
    (step : Step cfg ch q e q') (six : Six) (held : six.held = q.six.held) :
    Step cfg ch { q with six } e { q' with six } := by
  have same := step_six step
  cases q
  cases q'
  subst same
  dsimp only at held
  cases e
  case refused => exact step
  all_goals
    simp [held, Step, State.owe, State.cfg6, room6, Aged, FragDrop4, FragDrop6, Queued6, PathReported, HeldReleased,
      HeldReleasedCache4] at step ⊢
    exact step

/-- A step with other IPv6 addresses and router in the state is one with the state's own. -/
theorem step_of_set_six {cfg : HostConfig} {ch : Choices} {q q' : State} {e : Ev} {six : Six}
    (step : Step cfg ch { q with six } e { q' with six }) (same : q'.six = q.six)
    (held : six.held = q.six.held) : Step cfg ch q e q' := by
  cases q
  cases q'
  subst same
  exact step_set_six step _ held.symm

/-- The calls that set the host's loopback setting, IPv4 reassembly timeout and
IPv4 default gateway. -/
def Ev.SetsHost : Ev → Prop
  | .setLoopback _ | .setReassemblyTimeout _ _ | .setGateway4 .. => True
  | _ => False

/-- The events that the rules of IP with settings that change say by arms of their own (`IpLayerTop.IpEvolvedEv`): a call that
sets the host, and a SEND that went to the link, where one of the routes that the program set may be its way. -/
def Ev.OwnArm : Ev → Prop
  | .setLoopback _ | .setReassemblyTimeout _ _ | .setGateway4 .. | .send4 .. | .send4Unsent .. | .send6 .. | .send6Unsent .. => True
  | _ => False

theorem Ev.SetsHost.ownArm {e : Ev} (sets : e.SetsHost) : e.OwnArm := by
  cases e <;> trivial

/-- A `Step` keeps the IPv4 default gateway: only `HostStep` sets it. -/
theorem step_gateway4 {cfg : HostConfig} {ch : Choices} {q q' : State} {e : Ev}
    (step : Step cfg ch q e q') : q'.gateway4 = q.gateway4 := by
  cases e
  all_goals
    simp only [Step, State.owe, Aged] at step
    repeat' (first | subst q' | (obtain ⟨_, step⟩ := step) | split at step |
      (rcases step with step | step))
    all_goals first | rfl | (rename_i branch; rw [branch.2])

/-- The loopback setting after an event: the one it sets, or the one before. -/
def Ev.loopbackAfter : Ev → Bool → Bool
  | .setLoopback b, _ => b
  | _, b => b

/-- The IPv4 reassembly timeout after an event: the one it sets, or the one
before. -/
def Ev.timeout4After : Ev → Nat → Nat
  | .setReassemblyTimeout ms true, _ => ms
  | _, t => t

/-- The clock of the estimates after an event: only `age` moves it. -/
def Ev.agedAfter : Ev → Nat → Nat
  | .age now _ _, _ => now
  | _, t => t

theorem step_agedAfter {cfg : HostConfig} {ch : Choices} {q q' : State} {e : Ev}
    (step : Step cfg ch q e q') : q'.aged = e.agedAfter q.aged := by
  cases e
  all_goals
    simp only [Step, State.owe, Aged] at step
    repeat' (first | subst q' | (obtain ⟨_, step⟩ := step) | split at step |
      (rcases step with step | step))
    all_goals first | rfl | (rename_i branch; rw [branch.2]; rfl)

/-- A `Step` sets the loopback setting only by `setLoopback`. -/
theorem step_loopback {cfg : HostConfig} {ch : Choices} {q q' : State} {e : Ev}
    (step : Step cfg ch q e q') : q'.loopback = e.loopbackAfter q.loopback := by
  cases e
  all_goals
    simp only [Step, State.owe, Aged] at step
    repeat' (first | subst q' | (obtain ⟨_, step⟩ := step) | split at step |
      (rcases step with step | step))
    all_goals first | rfl | (rename_i branch; rw [branch.2]; rfl)

/-- A `Step` sets the IPv4 reassembly timeout only by `setReassemblyTimeout`. -/
theorem step_timeout4 {cfg : HostConfig} {ch : Choices} {q q' : State} {e : Ev}
    (step : Step cfg ch q e q') : q'.timeout4 = e.timeout4After q.timeout4 := by
  cases e
  case setReassemblyTimeout ms ok =>
    obtain ⟨rfl, ⟨taken, rfl⟩ | ⟨refused, rfl⟩⟩ := step
    · simp [Ev.timeout4After, taken]
    · simp [Ev.timeout4After, refused]
  all_goals
    simp only [Step, State.owe, Aged] at step
    repeat' (first | subst q' | (obtain ⟨_, step⟩ := step) | split at step |
      (rcases step with step | step))
    all_goals first | rfl | (rename_i branch; rw [branch.2]; rfl)

/-- A reassembly timeout call changes at most the timeout: to `ms` when the
host takes it, and not at all when it refuses it. -/
theorem step_setReassemblyTimeout {cfg : HostConfig} {ch : Choices} {q q' : State} {ms : Nat}
    {ok : Bool} (step : Step cfg ch q (.setReassemblyTimeout ms ok) q') :
    q' = { q with timeout4 := (Ev.setReassemblyTimeout ms ok).timeout4After q.timeout4 } := by
  obtain ⟨rfl, ⟨taken, rfl⟩ | ⟨refused, rfl⟩⟩ := step
  · simp [Ev.timeout4After, taken]
  · simp [Ev.timeout4After, refused]

/-- A `Step` by any event but the two setters keeps the host's configuration. -/
theorem step_now {H : Hosts} {cfg : HostConfig} {ch : Choices} {q q' : State} {e : Ev}
    (step : Step cfg ch q e q') (he : ¬ e.SetsHost) : H.now q' = H.now q := by
  simp only [Hosts.now, step_six step, step_gateway4 step, step_loopback step, step_timeout4 step]
  cases e <;> first | rfl | exact absurd trivial he

/-- The state after `Reconfigured`. -/
theorem reconfigured_eq {H : Hosts} {q q' : State} {v : Six} (h : Reconfigured H q v q') :
    ∃ owed', q' =
      { q with
        six := { v with held := v.assigned }
        paths := { q.paths with routes := q.paths.routes.filter (fun e => !e.key.ipv6) }
        owed := owed' } := by
  obtain ⟨owed', -, rfl⟩ := h
  exact ⟨owed', rfl⟩

/-- The loss of a message is on record, and changes the reassemblies at most. -/
theorem Loses.frame {cfg : HostConfig} {ch : Choices} {q q' : State} {no : Machines.Storage.Refusal} {lost : Lost}
    (h : Loses cfg ch q no lost q') :
    q' = { q with reasm := q'.reasm, held := q'.held, refused := q.refused ++ [no] } := by
  cases lost with
  | answer => obtain ⟨_, _, _, rfl⟩ := h; rfl
  | handedBack => obtain ⟨_, _, rfl⟩ := h; rfl
  | ended => obtain ⟨_, _, rfl⟩ := h; rfl
  | completed =>
    obtain ⟨⟨_, _, _, _, dropped⟩ | ⟨_, _, _, _, dropped⟩, ring, -, recorded⟩ := h <;>
    · cases q
      cases q'
      simp only [State.full, State.mk.injEq] at dropped ring recorded ⊢
      simp [dropped, ring, recorded]

/-- Any event sets the loopback setting and IPv4 reassembly timeout as a
`Step` does; the reconfiguring events keep them. -/
theorem HostStep.loopback_timeout4 {H : Hosts} {ch : Choices} {q q' : State} {e : Ev}
    (step : HostStep H ch q e q') :
    q'.loopback = e.loopbackAfter q.loopback ∧ q'.timeout4 = e.timeout4After q.timeout4 := by
  by_cases he : e.Reconfig
  · cases e with
    | linkMtu l =>
      rcases step with ⟨_, rfl⟩ | ⟨_, h⟩
      · exact ⟨rfl, rfl⟩
      · obtain ⟨_, rfl⟩ := reconfigured_eq h
        exact ⟨rfl, rfl⟩
    | linkAddress r =>
      rcases step with ⟨_, rfl⟩ | ⟨_, h⟩
      · exact ⟨rfl, rfl⟩
      · obtain ⟨_, rfl⟩ := reconfigured_eq h
        exact ⟨rfl, rfl⟩
    | setGateway4 g learned =>
      obtain ⟨_, _, -, -, rfl⟩ := step
      exact ⟨rfl, rfl⟩
    | _ => exact absurd he id
  · obtain s | ⟨_, _, rfl, lost⟩ := step.step_or_loses he
    · exact ⟨step_loopback s, step_timeout4 s⟩
    · rw [lost.frame]
      exact ⟨rfl, rfl⟩

/-- The IPv4 default gateway after an event: the one it sets, or the one before. -/
def Ev.gateway4After : Ev → Option (List UInt8) → Option (List UInt8)
  | .setGateway4 g _, _ => g
  | _, g => g

/-- Only `setGateway4` sets the IPv4 default gateway. -/
theorem HostStep.gateway4 {H : Hosts} {ch : Choices} {q q' : State} {e : Ev}
    (step : HostStep H ch q e q') : q'.gateway4 = e.gateway4After q.gateway4 := by
  by_cases he : e.Reconfig
  · cases e with
    | linkMtu l =>
      rcases step with ⟨_, rfl⟩ | ⟨_, h⟩
      · rfl
      · obtain ⟨_, rfl⟩ := reconfigured_eq h
        rfl
    | linkAddress r =>
      rcases step with ⟨_, rfl⟩ | ⟨_, h⟩
      · rfl
      · obtain ⟨_, rfl⟩ := reconfigured_eq h
        rfl
    | setGateway4 g learned =>
      obtain ⟨_, _, -, -, rfl⟩ := step
      rfl
    | _ => exact absurd he id
  · obtain s | ⟨_, _, rfl, lost⟩ := step.step_or_loses he
    · rw [step_gateway4 s]
      cases e <;> first | rfl | exact absurd trivial he
    · rw [lost.frame]
      rfl

/-- An event that takes nothing from above sets none of the loopback setting,
the IPv4 reassembly timeout and the IPv4 default gateway. -/
theorem not_setsHost_of_above_nil {H : Hosts} {ch : Choices} {e : Ev}
    (h : (wholeAnyIds4 H ch).above e = []) : ¬ e.SetsHost := by
  cases e with
  | setLoopback b => exact fun _ => List.cons_ne_nil _ _ h
  | setReassemblyTimeout ms _ => exact fun _ => List.cons_ne_nil _ _ h
  | setGateway4 g learned => exact fun _ => List.cons_ne_nil _ _ h
  | _ => exact id

/-- Nor has it an arm of its own. -/
theorem not_ownArm_of_above_nil {H : Hosts} {ch : Choices} {e : Ev}
    (h : (wholeAnyIds4 H ch).above e = []) : ¬ e.OwnArm := by
  cases e <;> first | exact id | exact fun _ => List.cons_ne_nil _ _ h

/-- Close `¬ e.SetsHost` or `¬ e.OwnArm` for an event that is not one of those. -/
macro "not_sets_host" : tactic =>
  `(tactic| first
    | exact id
    | (intro hs; cases hs)
    | exact FictionetSpec.Ip.Host.Whole.not_setsHost_of_above_nil (by assumption)
    | exact FictionetSpec.Ip.Host.Whole.not_ownArm_of_above_nil (by assumption)
    | (intro hs; simp_all [FictionetSpec.Ip.Host.Whole.Ev.SetsHost]))

end FictionetSpec.Ip.Host.Whole
