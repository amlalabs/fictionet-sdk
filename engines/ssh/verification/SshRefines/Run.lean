import SshRefines.Start
import SshRefines.Ending
import SshSatisfiable.Config

/-! # A concrete run meets the hypotheses

The hypotheses of the step theorems can be met by a run of the translated
engine. The world is `world`, a Lean instance of the translated `World`
trait whose methods compute the spec's example configuration
`SshSpec.Satisfiable.config` (which meets `Config.Valid`); bytes are
`List UInt8`. `run_example` builds the translated engine with settings that
agree with that configuration and steps it through
identify, drainTransport, disconnect 11, drainTransport and drainNotice:
every step returns an observation, every hypothesis of its theorem holds,
and the views of the translated states form a spec run from
`SshSpec.initial config`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines.Run

open RingProofs View
open SshSpec.Satisfiable (config config_valid)

abbrev Bt := Ssh.Bytes

/-- A list as a vector, when it fits. -/
def vecOf (l : List Bt) : alloc.vec.Vec Bt :=
  if h : l.length ≤ Usize.max then alloc.vec.Vec.from l h else alloc.vec.Vec.new Bt

theorem vecOf_val (l : List Bt) (h : l.length ≤ 2 ^ 32 - 1) : (vecOf l).val = l := by
  have : l.length ≤ Usize.max := by scalar_tac
  simp [vecOf, this]

def kexOf (k : Ssh.KexInit) : types.KexInit Bt :=
  { cookie := k.cookie, kex := vecOf k.kexAlgs, host_key := vecOf k.hostKeyAlgs,
    enc_c2s := vecOf k.encC2S, enc_s2c := vecOf k.encS2C, mac_c2s := vecOf k.macC2S,
    mac_s2c := vecOf k.macS2C, comp_c2s := vecOf k.compC2S, comp_s2c := vecOf k.compS2C,
    lang_c2s := vecOf k.langC2S, lang_s2c := vecOf k.langS2C,
    first_kex_follows := k.firstKexFollows, reserved := { bv := k.reserved.toBitVec } }

def bytesInst : world.Bytes Bt where
  corecloneCloneInst := { clone := fun b => ok b }
  coreconvertAsRefSelfSliceU8Inst :=
    { as_ref := fun b =>
        ok (Slice.from ((b.take Usize.max).map (fun x => ({ bv := x.toBitVec } : Std.U8)))
          (by simp only [List.length_map, List.length_take]; omega)) }
  empty := ok []
  part := fun b start stop => ok ((b.drop start.val).take (stop.val - start.val))

def emptyMaterial : SshSpec.Material :=
  ⟨⟨[], [], [], [], [], [], [], []⟩, ⟨[], [], []⟩, ⟨[], [], []⟩⟩

/-- Bytes are themselves, up to the most memory can hold (every value the
run uses is far shorter); numbers and materials are the spec's. -/
noncomputable def model : Model Bt Int SshSpec.Material Unit :=
  ⟨fun b => b.take Usize.max, id, id, fun _ => config.accounts⟩

theorem take_max {l : Bt} (h : l.length ≤ 4294967295) : l.take Usize.max = l :=
  List.take_of_length_le (by scalar_tac)

/-- A size as a u64, saturated at the largest one. -/
def saturate (n : Nat) : Std.U64 := { bv := BitVec.ofNat 64 (min n (2 ^ 64 - 1)) }

theorem saturate_val (n : Nat) : (saturate n).val = min n (2 ^ 64 - 1) := by
  have : min n (2 ^ 64 - 1) < 2 ^ 64 := by omega
  simp only [saturate, UScalar.val]
  exact Nat.mod_eq_of_lt this

/-- The example configuration's services, as an instance of the translated
`World` trait. Methods no proved step calls return fixed values. -/
noncomputable def worldInst : world.World Unit Bt Int SshSpec.Material where
  identification := fun _ => ok ⟨config.identification.proto, config.identification.software,
    config.identification.comments⟩
  ident_valid := fun _ v => ok (config.codec.identificationValid (ident model v))
  ident_body := fun _ v => ok (config.codec.identificationBody (ident model v))
  offer := fun _ e => ok (kexOf (config.offer e.val))
  cookie := fun _ i => ok (config.crypto.cookie i.val)
  kex_payload := fun _ _ => ok []
  host_key := fun _ e alg => ok (config.hostKey e.val alg)
  dh_public := fun _ _ _ => ok 2
  dh_shared := fun _ _ _ e => ok e
  dh_in_range := fun _ _ _ => ok true
  hash := fun _ _ => ok []
  sign := fun _ _ _ _ => ok []
  material := fun _ _ _ _ _ => ok emptyMaterial
  clone_num := fun _ n => ok n
  clone_material := fun _ x => ok x
  negotiated := fun _ _ => ok ⟨[], [], [], [], [], [], [], []⟩
  verify := fun _ _ _ _ _ => ok false
  service_available := fun _ _ => ok false
  plans := fun _ _ _ => ok (Slice.from [] (by simp))
  normalize_user := fun _ u => ok u
  normalize_password := fun _ p => ok p
  password_acceptable := fun _ _ => ok true
  password_change_supported := fun _ => ok true
  hostbased_supported := fun _ => ok false
  host_key_belongs := fun _ _ _ _ => ok false
  host_login_allowed := fun _ _ _ _ => ok false
  host_address_matches := fun _ _ => ok false
  host_address_check_possible := fun _ => ok false
  auth_algorithm := fun _ _ => ok false
  change_prompt := fun _ => ok config.changePrompt
  fake_x11_cookie := fun _ i => ok (config.crypto.fakeX11Cookie i.val)
  transport_service_permitted := fun _ _ => ok false
  supported_channel := fun _ _ => ok false
  authorize_open := fun _ _ _ => ok true
  authorize_request := fun _ _ _ => ok true
  environment_allowed := fun _ _ => ok false
  privileges_dropped := fun _ => ok false
  signals_supported := fun _ => ok true
  authorize_forward := fun _ _ _ _ => ok true
  listener_matches := fun _ _ _ => ok true
  port_available := fun _ _ _ _ => ok true
  send_valid := fun _ x => ok (config.codec.messageSendValid (msg model x))
  encoded_size := fun _ x => ok (saturate (config.codec.encodedSize (msg model x)))
  send_payload_limit := fun _ _ => ok 32768#u64
  bound_port_data := fun _ _ => ok []
  parse_bound_port := fun _ _ => ok none

def accountsInst : world.Accounts Unit Bt where
  known := fun _ _ => ok false
  expired := fun _ _ => ok false
  privileged := fun _ _ => ok false
  password_is := fun _ _ _ => ok false
  key_authorized := fun _ _ _ _ => ok false
  set_password := fun _ _ _ => ok ()

/-- The example configuration's numbers. -/
def settings : engine.Settings :=
  { auth_timeout := 600000#u64, max_failures := 20#u64, receive_window := 65536#u32,
    receive_max_packet := 32755#u32, inbox_limit := 32#usize, notice_limit := 32#usize,
    transport_limit := 32#usize, output_limit := 32#usize, ready_limit := 64#usize,
    global_limit := 32#usize, request_limit := 32#usize, channel_limit := 1#usize,
    buffer_limit := 1#usize }

theorem agrees : Agrees settings config := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem offer_lengths : (config.offer 0).kexAlgs.length ≤ 2 ^ 32 - 1 := by decide

/-- Every table limit is at most `engine.LIMIT_MAX`. -/
theorem limits : Limits settings := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [settings] <;> scalar_tac

theorem laws : Laws bytesInst worldInst model config () := by
  have cookie : ∀ i, (config.crypto.cookie i).length = 16 := config_valid.2.2.2.2.1
  refine ⟨⟨[], rfl, by simp [model]⟩, ⟨_, rfl, ?_⟩, fun v => by simp [worldInst],
    fun e => ⟨_, rfl, ?_⟩, fun i => ⟨_, rfl, take_max (by rw [cookie]; decide)⟩, fun x => rfl,
    fun b => rfl, fun b => ?_, fun x => rfl, fun x => ⟨_, rfl, saturate_val _⟩,
    fun k => ⟨32768#u64, rfl, by simp [config, SshSpec.Satisfiable.codec], by decide⟩⟩
  · simp only [ident, model, config, Option.map_none]
    rw [take_max (by decide), take_max (by decide)]
  · simp only [kexOf, kex, model]
    simp (disch := decide) [config, SshSpec.Satisfiable.offer, vecOf_val, u32, take_max]
  refine ⟨_, rfl, ?_⟩
  rw [Slice.from_val]
  simp only [List.map_map, model]
  conv => rhs; rw [← List.map_id (b.take Usize.max)]
  rfl

/-- Identify is taken in a live, unidentified state with room. -/
theorem identify_enabled {B N M A W : Type} (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (ag : Agrees s.settings c)
    (laws : Laws bi wi m c s.world) (live : s.closed = false) (once : s.identification_sent = false)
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

theorem drainTransport_returns (s : engine.Ssh Bt Unit Unit Int SshSpec.Material) :
    ∀ o s', step.Ssh.step bytesInst worldInst accountsInst s .DrainTransport = ok (o, s') →
      o.isSome := by
  intro o s' h
  cases hp : ring.Ring.pop s.output
  all_goals simp only [step.Ssh.step, hp] at h
  all_goals try (simp at h; done)
  rename_i p
  obtain ⟨x, y⟩ := p
  simp at h
  rw [← h.1]; rfl

theorem drainNotice_returns (s : engine.Ssh Bt Unit Unit Int SshSpec.Material) :
    ∀ o s', step.Ssh.step bytesInst worldInst accountsInst s .DrainNotice = ok (o, s') →
      o.isSome := by
  intro o s' h
  cases hp : ring.Ring.pop s.notices
  all_goals simp only [step.Ssh.step, hp] at h
  all_goals try (simp at h; done)
  rename_i p
  obtain ⟨x, y⟩ := p
  simp at h
  rw [← h.1]; rfl

theorem disconnect_returns (s : engine.Ssh Bt Unit Unit Int SshSpec.Material) (r : Std.U32) :
    ∀ o s', step.Ssh.step bytesInst worldInst accountsInst s (.Disconnect r) = ok (o, s') →
      o.isSome := by
  intro o s' h
  cases hp : step.Ssh.on_disconnect bytesInst worldInst accountsInst s r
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
    ∃ (s₀ s₁ s₂ s₃ s₄ s₅ : engine.Ssh Bt Unit Unit Int SshSpec.Material)
      (o₂ o₃ o₄ o₅ : step.Observation Bt Int SshSpec.Material),
      engine.Ssh.new bytesInst worldInst accountsInst settings () () = ok (some s₀) ∧
      step.Ssh.step bytesInst worldInst accountsInst s₀ .Identify = ok (some .None, s₁) ∧
      step.Ssh.step bytesInst worldInst accountsInst s₁ .DrainTransport = ok (some o₂, s₂) ∧
      step.Ssh.step bytesInst worldInst accountsInst s₂ (.Disconnect 11#u32) = ok (some o₃, s₃) ∧
      step.Ssh.step bytesInst worldInst accountsInst s₃ .DrainTransport = ok (some o₄, s₄) ∧
      step.Ssh.step bytesInst worldInst accountsInst s₄ .DrainNotice = ok (some o₅, s₅) ∧
      view model config s₀ = SshSpec.initial config ∧
      SshSpec.Transition config (view model config s₀) .identify .none (view model config s₁) ∧
      SshSpec.Transition config (view model config s₁) .drainTransport
        (SshRefines.observation model config o₂) (view model config s₂) ∧
      SshSpec.Transition config (view model config s₂) (.disconnect 11)
        (SshRefines.observation model config o₃) (view model config s₃) ∧
      SshSpec.Transition config (view model config s₃) .drainTransport
        (SshRefines.observation model config o₄) (view model config s₄) ∧
      SshSpec.Transition config (view model config s₄) .drainNotice
        (SshRefines.observation model config o₅) (view model config s₅) := by
  obtain ⟨s₀, hnew, r₀, _⟩ := new_builds bytesInst worldInst accountsInst model config config_valid
    settings () () laws agrees limits rfl
  have init := r₀.view
  -- identify
  obtain ⟨s₁', hid⟩ := identify_enabled bytesInst worldInst accountsInst model config s₀ r₀.wf
    r₀.agrees laws
    (by have := congrArg SshSpec.State.closed init; simpa [view, SshSpec.initial] using this)
    (by have := congrArg SshSpec.State.identificationSent init
        simpa [view, SshSpec.initial] using this)
    (by have := congrArg (fun a => a.output.length) init
        simp [view, SshSpec.initial] at this
        rw [this]; decide)
  obtain ⟨o₁, s₁, h₁, tr₁, r₁⟩ := advance
    (identify_refines bytesInst worldInst accountsInst model config config_valid s₀ _ r₀ laws)
    (fun o s' h => by rw [hid] at h; simp at h; rw [← h.1]; rfl)
  have e₁ := hid.symm.trans h₁
  simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at e₁
  obtain ⟨rfl, rfl⟩ := e₁
  -- drain the identification
  obtain ⟨o₂, s₂, h₂, tr₂, r₂⟩ := advance
    (drainTransport_refines bytesInst worldInst accountsInst model config config_valid s₁' _ r₁)
    (drainTransport_returns s₁')
  -- the application disconnects
  obtain ⟨o₃, s₃, h₃, tr₃, r₃⟩ := advance
    (disconnect_refines bytesInst worldInst accountsInst model config config_valid s₂ _ r₂ laws 11#u32)
    (disconnect_returns s₂ 11#u32)
  -- drain the farewell, then the notice
  obtain ⟨o₄, s₄, h₄, tr₄, r₄⟩ := advance
    (drainTransport_refines bytesInst worldInst accountsInst model config config_valid s₃ _ r₃)
    (drainTransport_returns s₃)
  obtain ⟨o₅, s₅, h₅, tr₅, _⟩ := advance
    (drainNotice_refines bytesInst worldInst accountsInst model config config_valid s₄ _ r₄)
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
    ∃ (s₀ s₁ s₂ s₃ : engine.Ssh Bt Unit Unit Int SshSpec.Material)
      (o₂ : step.Observation Bt Int SshSpec.Material),
      engine.Ssh.new bytesInst worldInst accountsInst settings () () = ok (some s₀) ∧
      step.Ssh.step bytesInst worldInst accountsInst s₀ .Identify = ok (some .None, s₁) ∧
      step.Ssh.step bytesInst worldInst accountsInst s₁ .Identify = ok (none, s₁) ∧
      ¬ (∃ t, SshSpec.EngineStep config (view model config s₁) .identify t) ∧
      step.Ssh.step bytesInst worldInst accountsInst s₁ (.Disconnect 11#u32) = ok (some o₂, s₂) ∧
      step.Ssh.step bytesInst worldInst accountsInst s₂ (.Disconnect 11#u32) =
        ok (some .Refused, s₃) ∧
      view model config s₀ = SshSpec.initial config ∧
      SshSpec.Transition config (view model config s₀) .identify .none (view model config s₁) ∧
      SshSpec.Transition config (view model config s₁) (.disconnect 11)
        (SshRefines.observation model config o₂) (view model config s₂) ∧
      ¬ (∃ t, SshSpec.EngineStep config (view model config s₂) (.disconnect 11) t) ∧
      SshSpec.Transition config (view model config s₂) (.disconnect 11) .refused
        (view model config s₂) ∧
      view model config s₃ = view model config s₂ := by
  obtain ⟨s₀, hnew, r₀, _⟩ := new_builds bytesInst worldInst accountsInst model config config_valid
    settings () () laws agrees limits rfl
  have init := r₀.view
  obtain ⟨s₁', hid⟩ := identify_enabled bytesInst worldInst accountsInst model config s₀ r₀.wf
    r₀.agrees laws
    (by have := congrArg SshSpec.State.closed init; simpa [view, SshSpec.initial] using this)
    (by have := congrArg SshSpec.State.identificationSent init
        simpa [view, SshSpec.initial] using this)
    (by have := congrArg (fun a => a.output.length) init
        simp [view, SshSpec.initial] at this
        rw [this]; decide)
  obtain ⟨o₁, s₁, h₁, tr₁, r₁⟩ := advance
    (identify_refines bytesInst worldInst accountsInst model config config_valid s₀ _ r₀ laws)
    (fun o s' h => by rw [hid] at h; simp at h; rw [← h.1]; rfl)
  have e₁ := hid.symm.trans h₁
  simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at e₁
  obtain ⟨rfl, rfl⟩ := e₁
  -- the second Identify: the identification is already sent
  have after₁ : (view model config s₁').identificationSent = true ∧
      (view model config s₁').closed = false := by
    have tr := tr₁
    generalize view model config s₁' = v at tr ⊢
    generalize SshRefines.observation model config step.Observation.None = ob at tr
    cases tr with
    | step => rename_i st; cases st; exact ⟨rfl, rfl⟩
    | refused => simp_all [SshSpec.applicationCommand]
    | silentFailure => simp_all
  have noIdentify : ¬ ∃ t, SshSpec.EngineStep config (view model config s₁') .identify t := by
    rintro ⟨t, st⟩
    cases st
    simp_all
  have again := waits
    (identify_refines bytesInst worldInst accountsInst model config config_valid s₁' _ r₁ laws)
    noIdentify rfl (by simp) (by simp)
  -- the application disconnects
  obtain ⟨o₂, s₂, h₂, tr₂, r₂⟩ := advance
    (disconnect_refines bytesInst worldInst accountsInst model config config_valid s₁' _ r₁ laws
      11#u32)
    (disconnect_returns s₁' 11#u32)
  rw [show u32 11#u32 = 11 from rfl] at tr₂
  -- and again: the spec state is closed, so the command is refused
  have closed : (view model config s₂).closed = true := by
    have tr := tr₂
    have live := after₁.2
    generalize view model config s₂ = v at tr ⊢
    generalize view model config s₁' = u at tr live
    generalize observation model config o₂ = ob at tr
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
  have noDisconnect : ¬ ∃ t, SshSpec.EngineStep config (view model config s₂) (.disconnect 11) t := by
    rintro ⟨t, st⟩
    cases st
    simp_all
  have twice := disconnect_refines bytesInst worldInst accountsInst model config config_valid s₂ _
    r₂ laws 11#u32
  rw [show u32 11#u32 = 11 from rfl] at twice
  obtain ⟨s₃, h₃, tr₃, r₃⟩ := refuses twice noDisconnect rfl (disconnect_returns s₂ 11#u32)
  exact ⟨s₀, s₁', s₂, s₃, o₂, hnew, hid, again, noIdentify, h₂, h₃, init,
    by rw [init]; simpa [observation] using tr₁, tr₂, noDisconnect, tr₃, r₃.view⟩

#print axioms refusal_example

end SshRefines.Run
