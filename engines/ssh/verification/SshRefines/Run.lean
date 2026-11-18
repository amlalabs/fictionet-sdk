import SshRefines.Start
import SshRefines.Ending
import SshRefines.World
import SshSatisfiable.Config

/-! # A concrete run meets the hypotheses

The hypotheses of the step theorems can be met by a run of the translated
engine. The world is `World.worldOf config`, the translated `World` trait
computed from the spec's example configuration `SshSpec.Satisfiable.config`
(which meets `Config.Valid` and the machine limits, `config_supported`);
bytes are `World.Octets`, and the account store is the configuration's.
`run_example` builds the translated engine with settings that
agree with that configuration and steps it through
identify, drainTransport, disconnect 11, drainTransport and drainNotice:
every step returns an observation, every hypothesis of its theorem holds,
and the views of the translated states form a spec run from
`SshSpec.initial config`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines.Run

open RingProofs View World
open SshSpec.Satisfiable (config config_valid)

/-- The example configuration's numbers. -/
def settings : engine.Settings :=
  { auth_timeout := 600000#u64, max_failures := 20#u64, receive_window := 65536#u32,
    receive_max_packet := 32755#u32, inbox_limit := 32#usize, notice_limit := 32#usize,
    transport_limit := 32#usize, output_limit := 32#usize, ready_limit := 64#usize,
    global_limit := 1#usize, request_limit := 1#usize, channel_limit := 1#usize,
    buffer_limit := 1#usize }

theorem agrees : Agrees settings config := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The example configuration is inside the machine limits: its strings are
far shorter than memory, and its payload limit is 32768. -/
theorem config_supported : World.Supported config := by
  have small : ∀ n : Nat, n ≤ 2 ^ 32 - 1 → n ≤ Usize.max := fun n h => by scalar_tac
  have lists : ∀ l ∈ [SshSpec.Satisfiable.offer.kexAlgs, SshSpec.Satisfiable.offer.hostKeyAlgs,
      SshSpec.Satisfiable.offer.encC2S, SshSpec.Satisfiable.offer.encS2C,
      SshSpec.Satisfiable.offer.macC2S, SshSpec.Satisfiable.offer.macS2C,
      SshSpec.Satisfiable.offer.compC2S, SshSpec.Satisfiable.offer.compS2C,
      SshSpec.Satisfiable.offer.langC2S, SshSpec.Satisfiable.offer.langS2C],
      l.length ≤ 2 ^ 32 - 1 ∧ ∀ x ∈ l, x.length ≤ 2 ^ 32 - 1 := by decide +kernel
  refine ⟨⟨small _ (by decide +kernel), small _ (by decide +kernel), fun x hx => by
      simp [config, SshSpec.Satisfiable.config] at hx⟩, fun e l member => ?_,
    fun _ => small _ (by change SshSpec.Satisfiable.offer.cookie.length ≤ 2 ^ 32 - 1; decide),
    fun _ => by change (32768 : Nat) < 2 ^ 64 - 1; decide,
    fun _ => small _ (by change (SshSpec.Satisfiable.crypto.fakeX11Cookie 0 0).length ≤ 2 ^ 32 - 1; decide)⟩
  obtain ⟨length, each⟩ := lists l member
  exact ⟨small _ length, fun x hx => small _ (each x hx)⟩

/-- The configuration's world meets the laws for the example configuration. -/
theorem laws : Laws octetsBytes (worldOf config) accountsOf (modelOf config) config () :=
  laws_worldOf config config_valid config_supported

/-- Identify is taken in a live, unidentified state with room. -/
theorem identify_enabled {B N M A W : Type} (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (ag : Agrees s.settings c)
    (laws : Laws bi wi ai m c s.world) (live : s.closed = false) (once : s.identification_sent = false)
    (room : (ringList s.output).length < c.outputLimit) :
    ∃ s', step.Ssh.step bi wi ai s .Identify = ok (some .None, s') := by
  obtain ⟨v, hv, _⟩ := laws.identification
  obtain ⟨r', hpush, _⟩ := push_spec s.output (ringList s.output) wf.output
    (types.TransportOutput.Identification v)
    (by have := wf.caps.output; rw [ag.outputLimit] at room; omega)
  exact ⟨{ s with identification_sent := true, output := r' }, by simp [step.Ssh.step, step.Ssh.on_identify, live, once,
    output_room_spec bi wi ai c s wf ag, room, hv, hpush]⟩

/-- A step that refines its spec input and returns an observation is a
transition between the views. -/
theorem advance {B N M A W : Type} {bi : world.Bytes B} {wi : world.World W B N M}
    {ai : world.Accounts A B} {m : Model B N M A} {c : SshSpec.Config} {i : step.Input B N}
    {si : SshSpec.Input} {s : engine.Ssh B W A N M} {a : SshSpec.State}
    (h : StepRefines bi wi ai m c i si s a)
    (returns : ∀ o s', step.Ssh.step bi wi ai s i = ok (o, s') → o.isSome) :
    ∃ obs s', step.Ssh.step bi wi ai s i = ok (some obs, s') ∧
      SshSpec.Transition c a si (observation m c obs) (view m c s') ∧
      Rel m c s' (view m c s') := by
  obtain ⟨o, s', hs, ho⟩ := h
  cases o with
  | none => exact absurd (returns _ _ hs) (by simp)
  | some obs =>
    obtain ⟨a', tr, r, _⟩ := ho
    have v := r.view
    subst v
    exact ⟨obs, s', hs, tr, r⟩

theorem drainTransport_returns (s : engine.Ssh Octets Unit Store Int SshSpec.Material) :
    ∀ o s', step.Ssh.step octetsBytes (worldOf config) accountsOf s .DrainTransport = ok (o, s') →
      o.isSome := by
  intro o s' h
  cases hp : ring.Ring.pop s.output
  all_goals simp only [step.Ssh.step, hp] at h
  all_goals try (simp at h; done)
  rename_i p
  obtain ⟨x, y⟩ := p
  simp at h
  rw [← h.1]; rfl

theorem drainNotice_returns (s : engine.Ssh Octets Unit Store Int SshSpec.Material) :
    ∀ o s', step.Ssh.step octetsBytes (worldOf config) accountsOf s .DrainNotice = ok (o, s') →
      o.isSome := by
  intro o s' h
  cases hp : ring.Ring.pop s.notices
  all_goals simp only [step.Ssh.step, hp] at h
  all_goals try (simp at h; done)
  rename_i p
  obtain ⟨x, y⟩ := p
  simp at h
  rw [← h.1]; rfl

theorem disconnect_returns (s : engine.Ssh Octets Unit Store Int SshSpec.Material) (r : Std.U32) :
    ∀ o s', step.Ssh.step octetsBytes (worldOf config) accountsOf s (.Disconnect r) = ok (o, s') →
      o.isSome := by
  intro o s' h
  cases hp : step.Ssh.on_disconnect octetsBytes (worldOf config) accountsOf s r
  all_goals simp only [step.Ssh.step, hp] at h
  all_goals try (simp at h; done)
  rename_i p
  obtain ⟨x, y⟩ := p
  simp at h
  rw [← h.1]; rfl

/-- A concrete run of the translated engine. Every step's hypotheses hold
(valid configuration, world laws, relation), every step returns an
observation, and the views of the translated states form a spec run from
`SshSpec.initial config`. -/
theorem run_example :
    ∃ (s₀ s₁ s₂ s₃ s₄ s₅ : engine.Ssh Octets Unit Store Int SshSpec.Material)
      (o₂ o₃ o₄ o₅ : step.Observation Octets Int SshSpec.Material),
      engine.Ssh.new octetsBytes (worldOf config) accountsOf settings () config.accounts = ok (some s₀) ∧
      step.Ssh.step octetsBytes (worldOf config) accountsOf s₀ .Identify = ok (some .None, s₁) ∧
      step.Ssh.step octetsBytes (worldOf config) accountsOf s₁ .DrainTransport = ok (some o₂, s₂) ∧
      step.Ssh.step octetsBytes (worldOf config) accountsOf s₂ (.Disconnect 11#u32) = ok (some o₃, s₃) ∧
      step.Ssh.step octetsBytes (worldOf config) accountsOf s₃ .DrainTransport = ok (some o₄, s₄) ∧
      step.Ssh.step octetsBytes (worldOf config) accountsOf s₄ .DrainNotice = ok (some o₅, s₅) ∧
      view (modelOf config) config s₀ = SshSpec.initial config ∧
      SshSpec.Transition config (view (modelOf config) config s₀) .identify .none (view (modelOf config) config s₁) ∧
      SshSpec.Transition config (view (modelOf config) config s₁) .drainTransport
        (SshRefines.observation (modelOf config) config o₂) (view (modelOf config) config s₂) ∧
      SshSpec.Transition config (view (modelOf config) config s₂) (.disconnect 11)
        (SshRefines.observation (modelOf config) config o₃) (view (modelOf config) config s₃) ∧
      SshSpec.Transition config (view (modelOf config) config s₃) .drainTransport
        (SshRefines.observation (modelOf config) config o₄) (view (modelOf config) config s₄) ∧
      SshSpec.Transition config (view (modelOf config) config s₄) .drainNotice
        (SshRefines.observation (modelOf config) config o₅) (view (modelOf config) config s₅) := by
  obtain ⟨s₀, hnew, r₀, _⟩ := new_builds octetsBytes (worldOf config) accountsOf (modelOf config) config config_valid
    settings () config.accounts laws agrees rfl
  have init := r₀.view
  -- identify
  obtain ⟨s₁', hid⟩ := identify_enabled octetsBytes (worldOf config) accountsOf (modelOf config) config s₀ r₀.wf
    r₀.agrees laws
    (by have := congrArg SshSpec.State.closed init; simpa [view, SshSpec.initial] using this)
    (by have := congrArg SshSpec.State.identificationSent init
        simpa [view, SshSpec.initial] using this)
    (by have := congrArg (fun a => a.output.length) init
        simp [view, SshSpec.initial] at this
        rw [this]; decide)
  obtain ⟨o₁, s₁, h₁, tr₁, r₁⟩ := advance
    (identify_refines octetsBytes (worldOf config) accountsOf (modelOf config) config config_valid s₀ _ r₀ laws)
    (fun o s' h => by rw [hid] at h; simp at h; rw [← h.1]; rfl)
  have e₁ := hid.symm.trans h₁
  simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at e₁
  obtain ⟨rfl, rfl⟩ := e₁
  -- drain the identification
  obtain ⟨o₂, s₂, h₂, tr₂, r₂⟩ := advance
    (drainTransport_refines octetsBytes (worldOf config) accountsOf (modelOf config) config config_valid s₁' _ r₁)
    (drainTransport_returns s₁')
  -- the application disconnects
  obtain ⟨o₃, s₃, h₃, tr₃, r₃⟩ := advance
    (disconnect_refines octetsBytes (worldOf config) accountsOf (modelOf config) config config_valid s₂ _ r₂ laws 11#u32)
    (disconnect_returns s₂ 11#u32)
  -- drain the farewell, then the notice
  obtain ⟨o₄, s₄, h₄, tr₄, r₄⟩ := advance
    (drainTransport_refines octetsBytes (worldOf config) accountsOf (modelOf config) config config_valid s₃ _ r₃)
    (drainTransport_returns s₃)
  obtain ⟨o₅, s₅, h₅, tr₅, _⟩ := advance
    (drainNotice_refines octetsBytes (worldOf config) accountsOf (modelOf config) config config_valid s₄ _ r₄)
    (drainNotice_returns s₄)
  exact ⟨s₀, s₁', s₂, s₃, s₄, s₅, o₂, o₃, o₄, o₅, hnew, hid, h₂, h₃, h₄, h₅, init,
    by rw [init]; simpa [observation] using tr₁, tr₂, by rw [show u32 11#u32 = 11 from rfl] at tr₃; exact tr₃, tr₄, tr₅⟩

#print axioms run_example

/-- A concrete run through both sides of `StepRefines`. A second Identify
finds the spec with no identify step and returns no observation, leaving
the state as it was. After a disconnect, a second Disconnect finds the spec
with no step for that application command and returns `Refused`, through
`Transition.refused`. -/
theorem refusal_example :
    ∃ (s₀ s₁ s₂ s₃ : engine.Ssh Octets Unit Store Int SshSpec.Material)
      (o₂ : step.Observation Octets Int SshSpec.Material),
      engine.Ssh.new octetsBytes (worldOf config) accountsOf settings () config.accounts = ok (some s₀) ∧
      step.Ssh.step octetsBytes (worldOf config) accountsOf s₀ .Identify = ok (some .None, s₁) ∧
      step.Ssh.step octetsBytes (worldOf config) accountsOf s₁ .Identify = ok (none, s₁) ∧
      ¬ (∃ t, SshSpec.EngineStep config (view (modelOf config) config s₁) .identify t) ∧
      step.Ssh.step octetsBytes (worldOf config) accountsOf s₁ (.Disconnect 11#u32) = ok (some o₂, s₂) ∧
      step.Ssh.step octetsBytes (worldOf config) accountsOf s₂ (.Disconnect 11#u32) =
        ok (some .Refused, s₃) ∧
      view (modelOf config) config s₀ = SshSpec.initial config ∧
      SshSpec.Transition config (view (modelOf config) config s₀) .identify .none (view (modelOf config) config s₁) ∧
      SshSpec.Transition config (view (modelOf config) config s₁) (.disconnect 11)
        (SshRefines.observation (modelOf config) config o₂) (view (modelOf config) config s₂) ∧
      ¬ (∃ t, SshSpec.EngineStep config (view (modelOf config) config s₂) (.disconnect 11) t) ∧
      SshSpec.Transition config (view (modelOf config) config s₂) (.disconnect 11) .refused
        (view (modelOf config) config s₂) ∧
      view (modelOf config) config s₃ = view (modelOf config) config s₂ := by
  obtain ⟨s₀, hnew, r₀, _⟩ := new_builds octetsBytes (worldOf config) accountsOf (modelOf config) config config_valid
    settings () config.accounts laws agrees rfl
  have init := r₀.view
  obtain ⟨s₁', hid⟩ := identify_enabled octetsBytes (worldOf config) accountsOf (modelOf config) config s₀ r₀.wf
    r₀.agrees laws
    (by have := congrArg SshSpec.State.closed init; simpa [view, SshSpec.initial] using this)
    (by have := congrArg SshSpec.State.identificationSent init
        simpa [view, SshSpec.initial] using this)
    (by have := congrArg (fun a => a.output.length) init
        simp [view, SshSpec.initial] at this
        rw [this]; decide)
  obtain ⟨o₁, s₁, h₁, tr₁, r₁⟩ := advance
    (identify_refines octetsBytes (worldOf config) accountsOf (modelOf config) config config_valid s₀ _ r₀ laws)
    (fun o s' h => by rw [hid] at h; simp at h; rw [← h.1]; rfl)
  have e₁ := hid.symm.trans h₁
  simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at e₁
  obtain ⟨rfl, rfl⟩ := e₁
  -- the second Identify: the identification is already sent
  have after₁ : (view (modelOf config) config s₁').identificationSent = true ∧
      (view (modelOf config) config s₁').closed = false := by
    have tr := tr₁
    generalize view (modelOf config) config s₁' = v at tr ⊢
    generalize SshRefines.observation (modelOf config) config step.Observation.None = ob at tr
    cases tr with
    | step => rename_i st; cases st; exact ⟨rfl, rfl⟩
    | refused => simp_all [SshSpec.applicationCommand]
    | silentFailure => simp_all
  have noIdentify : ¬ ∃ t, SshSpec.EngineStep config (view (modelOf config) config s₁') .identify t := by
    rintro ⟨t, st⟩
    cases st
    simp_all
  have again := waits
    (identify_refines octetsBytes (worldOf config) accountsOf (modelOf config) config config_valid s₁' _ r₁ laws)
    noIdentify rfl (by simp) (by simp)
  -- the application disconnects
  obtain ⟨o₂, s₂, h₂, tr₂, r₂⟩ := advance
    (disconnect_refines octetsBytes (worldOf config) accountsOf (modelOf config) config config_valid s₁' _ r₁ laws
      11#u32)
    (disconnect_returns s₁' 11#u32)
  rw [show u32 11#u32 = 11 from rfl] at tr₂
  -- and again: the spec state is closed, so the command is refused
  have closed : (view (modelOf config) config s₂).closed = true := by
    have tr := tr₂
    have live := after₁.2
    generalize view (modelOf config) config s₂ = v at tr ⊢
    generalize view (modelOf config) config s₁' = u at tr live
    generalize observation (modelOf config) config o₂ = ob at tr
    cases tr with
    | step =>
      rename_i st
      cases st
      unfold SshSpec.disconnect SshSpec.stop
      split <;> rfl
    | refused =>
      rename_i disabled
      exact absurd ⟨_, SshSpec.EngineStep.disconnect _ 11 live (fun _ => by decide)⟩ disabled
    | silentFailure => simp_all
  have noDisconnect : ¬ ∃ t, SshSpec.EngineStep config (view (modelOf config) config s₂) (.disconnect 11) t := by
    rintro ⟨t, st⟩
    cases st
    simp_all
  have twice := disconnect_refines octetsBytes (worldOf config) accountsOf (modelOf config) config config_valid s₂ _
    r₂ laws 11#u32
  rw [show u32 11#u32 = 11 from rfl] at twice
  obtain ⟨s₃, h₃, tr₃, r₃⟩ := refuses twice noDisconnect rfl (disconnect_returns s₂ 11#u32)
  exact ⟨s₀, s₁', s₂, s₃, o₂, hnew, hid, again, noIdentify, h₂, h₃, init,
    by rw [init]; simpa [observation] using tr₁, tr₂, noDisconnect, tr₃, r₃.view⟩

#print axioms refusal_example

end SshRefines.Run
