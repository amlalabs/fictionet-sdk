import SshRefines.View

/-! # Whole steps of the translated engine are spec transitions

For each input proved here: from any state related to a spec state, the
translated `step` returns normally. When it returns an observation, the spec
has a `Transition` with that observation to a state the new translated state
is related to; when it returns none (the spec has no step), the state is
unchanged. The world's methods are taken at their contracts (`Laws`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View

variable {B N M A W : Type}

/-- What each world method used by the proved steps computes: the
configuration's function, read through the model. -/
structure Laws (bi : world.Bytes B) (wi : world.World W B N M) (m : Model B N M A)
    (c : SshSpec.Config) (w : W) : Prop where
  empty : ∃ e, bi.empty = ok e ∧ m.bytes e = []
  identification : ∃ v, wi.identification w = ok v ∧ ident m v = c.identification
  identValid : ∀ v, wi.ident_valid w v = ok (c.codec.identificationValid (ident m v))
  offer : ∀ e : Std.U64, ∃ k, wi.offer w e = ok k ∧ kex m k = c.offer e.val
  cookie : ∀ i : Std.U64, ∃ b, wi.cookie w i = ok b ∧ m.bytes b = c.crypto.cookie i.val
  -- A clone is a second handle to the same value.
  cloneMaterial : ∀ x, wi.clone_material w x = ok x
  cloneBytes : ∀ b, bi.corecloneCloneInst.clone b = ok b
  -- A byte value that fits in memory is read as a slice of its bytes.
  asRef : ∀ b, (m.bytes b).length ≤ Usize.max →
    ∃ sl, bi.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok sl ∧ sl.val.map u8 = m.bytes b
  -- The codec's measurements (`Codec.messageSendValid`, `encodedSize`,
  -- `sendPayloadLimit`). A size reads as itself, saturated at the largest
  -- u64; a payload limit is below it.
  sendValid : ∀ x, wi.send_valid w x = ok (c.codec.messageSendValid (msg m x))
  encodedSize : ∀ x, ∃ n : Std.U64, wi.encoded_size w x = ok n ∧
    n.val = min (c.codec.encodedSize (msg m x)) (2 ^ 64 - 1)
  payloadLimit : ∀ k, ∃ n : Std.U64, wi.send_payload_limit w k = ok n ∧
    n.val = c.codec.sendPayloadLimit (k.map m.material) ∧ n.val < 2 ^ 64 - 1

/-- A translated observation as the spec's. -/
def observation (m : Model B N M A) (c : SshSpec.Config) :
    step.Observation B N M → SshSpec.Observation
  | .None => .none
  | .Transport o => .transport (o.map (output m))
  | .Notice n => .notice (n.map (notice m c))
  | .Refused => .refused

/-- The step of input `i` refines the spec's input `si` from every related
state: it returns normally; an observation is a spec transition to a related
state; no observation leaves the state as it was. -/
def StepRefines (bi : world.Bytes B) (wi : world.World W B N M) (ai : world.Accounts A B)
    (m : Model B N M A) (c : SshSpec.Config) (i : step.Input B N) (si : SshSpec.Input)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) : Prop :=
  ∃ o s', step.Ssh.step bi wi ai s i = ok (o, s') ∧
    match o with
    | some obs => ∃ a', SshSpec.Transition c a si (observation m c obs) a' ∧ Rel m c s' a' ∧
        s'.world = s.world
    | none => s' = s


/-! ## Draining -/

theorem drainTransport_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a) :
    StepRefines bi wi ai m c .DrainTransport .drainTransport s a := by
  obtain ⟨wf, ag, rfl⟩ := r
  obtain ⟨r', hpop, hheld, _⟩ := pop_spec s.output (ringList s.output) wf.output
  refine ⟨some (.Transport (ringList s.output).head?), { s with output := r' },
    by simp [step.Ssh.step, hpop], ?_⟩
  refine ⟨_, ?_, ⟨{ wf with output := ringWf_of_holds hheld }, ag, rfl⟩, rfl⟩
  have tail : view m c { s with output := r' } =
      { view m c s with output := (view m c s).output.tail } := by
    simp [view, ringList_of_holds hheld, List.map_tail]
  cases hxs : ringList s.output with
  | nil =>
    have empty : (view m c s).output = [] := by simp [view, hxs]
    have same : view m c { s with output := r' } = view m c s := by
      simp [view, ringList_of_holds hheld, hxs]
    rw [same]
    simpa [observation] using SshSpec.Transition.emptyTransport _ valid empty
  | cons x rest =>
    have head : (view m c s).output = output m x :: rest.map (output m) := by
      simp [view, hxs]
    rw [tail]
    have := SshSpec.Transition.step _ .drainTransport _ valid
      (SshSpec.EngineStep.drainTransport _ (output m x) (rest.map (output m)) head)
    simpa [observation, SshSpec.observe, head] using this

theorem drainNotice_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a) :
    StepRefines bi wi ai m c .DrainNotice .drainNotice s a := by
  obtain ⟨wf, ag, rfl⟩ := r
  obtain ⟨r', hpop, hheld, _⟩ := pop_spec s.notices (ringList s.notices) wf.notices
  refine ⟨some (.Notice (ringList s.notices).head?), { s with notices := r' },
    by simp [step.Ssh.step, hpop], ?_⟩
  refine ⟨_, ?_, ⟨{ wf with notices := ringWf_of_holds hheld }, ag, rfl⟩, rfl⟩
  have tail : view m c { s with notices := r' } =
      { view m c s with notices := (view m c s).notices.tail } := by
    simp [view, ringList_of_holds hheld, List.map_tail]
  cases hxs : ringList s.notices with
  | nil =>
    have empty : (view m c s).notices = [] := by simp [view, hxs]
    have same : view m c { s with notices := r' } = view m c s := by
      simp [view, ringList_of_holds hheld, hxs]
    rw [same]
    simpa [observation] using SshSpec.Transition.emptyNotice _ valid empty
  | cons x rest =>
    have head : (view m c s).notices = notice m c x :: rest.map (notice m c) := by
      simp [view, hxs]
    rw [tail]
    have := SshSpec.Transition.step _ .drainNotice _ valid
      (SshSpec.EngineStep.drainNotice _ (notice m c x) (rest.map (notice m c)) head)
    simpa [observation, SshSpec.observe, head] using this

/-! ## Identification -/

/-- `output_room` is `SshSpec.outputRoom`. -/
theorem output_room_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (c : SshSpec.Config) (s : engine.Ssh B W A N M)
    (wf : Wf s) (ag : Agrees s.settings c) :
    step.Ssh.output_room bi wi ai s =
      ok (decide ((ringList s.output).length < c.outputLimit)) := by
  have hlen := wf.output.1
  simp only [step.Ssh.output_room, ring.Ring.impl.len, bind_ok, ag.outputLimit]
  congr 1
  simp only [decide_eq_decide, ← hlen]
  exact ⟨fun h => by scalar_tac, fun h => by scalar_tac⟩

/-- A ring shorter than a `usize` setting can take one more item. -/
theorem below_setting {n : Nat} {limit : Usize} (h : n < limit.val) : n < Usize.max := by
  have : limit.val ≤ Usize.max := by scalar_tac
  omega

theorem identify_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi m c s.world) :
    StepRefines bi wi ai m c .Identify .identify s a := by
  obtain ⟨wf, ag, rfl⟩ := r
  by_cases hc : s.closed
  · exact ⟨none, s, by simp [step.Ssh.step, step.Ssh.on_identify, hc], rfl⟩
  by_cases hi : s.identification_sent
  · exact ⟨none, s, by simp [step.Ssh.step, step.Ssh.on_identify, hc, hi], rfl⟩
  have room_eq := output_room_spec bi wi ai c s wf ag
  by_cases room : (ringList s.output).length < c.outputLimit
  · obtain ⟨v, hv, hvv⟩ := laws.identification
    have fits : (ringList s.output).length < Usize.max :=
      below_setting (by rw [← ag.outputLimit]; exact room)
    obtain ⟨r', hpush, hheld⟩ := push_spec s.output (ringList s.output) wf.output
      (types.TransportOutput.Identification v) fits
    refine ⟨some .None, { s with identification_sent := true, output := r' },
      by simp [step.Ssh.step, step.Ssh.on_identify, hc, hi, room_eq, room, hv, hpush], ?_⟩
    refine ⟨_, ?_, ⟨{ wf with output := ringWf_of_holds hheld }, ag, rfl⟩, rfl⟩
    have live : (view m c s).closed = false := by simpa [view] using hc
    have once : (view m c s).identificationSent = false := by simpa [view] using hi
    have room' : SshSpec.outputRoom c (view m c s) := by
      simpa [SshSpec.outputRoom, view] using room
    have st := SshSpec.Transition.step _ .identify _ valid
      (SshSpec.EngineStep.identify _ live once room')
    have after : view m c { s with identification_sent := true, output := r' } =
        { view m c s with identificationSent := true, output := (view m c s).output ++ [.identification c.identification] } := by
      simp [view, ringList_of_holds hheld, output, hvv]
    rw [after]
    simpa [observation, SshSpec.observe] using st
  · exact ⟨none, s, by simp [step.Ssh.step, step.Ssh.on_identify, hc, hi, room_eq, room], rfl⟩

end SshRefines
