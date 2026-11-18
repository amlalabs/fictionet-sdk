import SshRefines.Steps
import SshRefines.Sending

/-! # A generic send and the peer's identification

`sendGeneric_refines` (RFC 4253 sections 11.2, 11.3): IGNORE or DEBUG joins
the transport queue exactly when the spec's `sendGeneric` guards hold;
otherwise the command is refused and the spec has no step.

`peerIdentification_refines` (RFC 4253 section 4.2): the peer's line is kept
once when it is valid and names protocol version 2.0; otherwise the input
waits, the state is unchanged, and the spec has no step. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View

variable {B N M A W : Type}

/-- `is_generic` is `SshSpec.genericSend`. -/
theorem is_generic_spec (m : Model B N M A) (x : types.Msg B N) :
    step.is_generic x = ok (SshSpec.genericSend (msg m x)) := by
  cases x <;> rfl

theorem sendGeneric_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi m c s.world) (x : types.Msg B N) :
    StepRefines bi wi ai m c (.SendGeneric x) (.sendGeneric (msg m x)) s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  have ag := r.agrees
  have no : (s.closed = true ∨ s.identification_sent = false ∨
      ¬ (ringList s.transport_ready).length < c.transportLimit ∨
      SshSpec.genericSend (msg m x) = false ∨
      (c.codec.messageSendValid (msg m x) &&
        c.codec.sendFits (view m c s).sendMaterial (msg m x)) = false) →
      ¬ ∃ t, SshSpec.EngineStep c (view m c s) (.sendGeneric (msg m x)) t := by
    rintro h ⟨t, st⟩
    cases st with
    | sendGeneric _ live identified room kind ok fits =>
      simp only [view] at live identified
      simp only [SshSpec.transportRoom, view, List.length_map] at room
      rcases h with h | h | h | h | h <;> simp_all
  by_cases hc : s.closed
  · exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_send_generic, hc]) rfl
      (no (Or.inl hc))
  by_cases hi : s.identification_sent
  case neg =>
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_send_generic, hc, hi]) rfl
      (no (Or.inr (Or.inl (by simpa using hi))))
  have room_eq := transport_room_spec bi wi ai c s wf ag
  by_cases room : (ringList s.transport_ready).length < c.transportLimit
  case neg =>
    exact refused valid r
      (by simp [step.Ssh.step, step.Ssh.on_send_generic, hc, hi, room_eq, room]) rfl
      (no (Or.inr (Or.inr (Or.inl room))))
  have gen := is_generic_spec m x
  cases hg : SshSpec.genericSend (msg m x)
  · exact refused valid r
      (by simp [step.Ssh.step, step.Ssh.on_send_generic, hc, hi, room_eq, room, gen, hg]) rfl
      (no (Or.inr (Or.inr (Or.inr (Or.inl hg)))))
  have sd := sendable_spec bi wi ai m c s laws x
  cases hsd : (c.codec.messageSendValid (msg m x) &&
      c.codec.sendFits (view m c s).sendMaterial (msg m x))
  · exact refused valid r
      (by simp [step.Ssh.step, step.Ssh.on_send_generic, hc, hi, room_eq, room, gen, hg, sd,
        hsd]) rfl
      (no (Or.inr (Or.inr (Or.inr (Or.inr hsd)))))
  have fits : (ringList s.transport_ready).length < s.transport_ready.slots.val.length := by
    have := wf.caps.transportReady; rw [← ag.transportLimit] at this; omega
  obtain ⟨r', hpush, hheld, hlen⟩ :=
    push_spec s.transport_ready (ringList s.transport_ready) wf.transportReady x fits
  refine taken (s' := { s with transport_ready := r' }) (obs := .None) r
    (by simp [step.Ssh.step, step.Ssh.on_send_generic, hc, hi, room_eq, room, gen, hg, sd, hsd,
      hpush])
    { wf with transportReady := ringWf_of_holds hheld,
              caps := wf.caps.keep rfl rfl rfl hlen rfl rfl rfl rfl } rfl rfl ?_
  obtain ⟨sendValid, sendFits⟩ := Bool.and_eq_true_iff.mp hsd
  have st := SshSpec.Transition.step _ (.sendGeneric (msg m x)) _ valid
    (SshSpec.EngineStep.sendGeneric (view m c s) (msg m x) (by simpa [view] using hc)
      (by simpa [view] using hi) (by simpa [SshSpec.transportRoom, view] using room) hg
      sendValid sendFits)
  have after : view m c { s with transport_ready := r' } =
      { view m c s with transportReady := (view m c s).transportReady ++ [msg m x] } := by
    simp [view, ringList_of_holds hheld]
  rw [after]
  simpa [observation, SshSpec.observe] using st

theorem version_bytes : sliceBytes names.PROTO_2_0.to_slice = SshSpec.«name» "2.0" := by
  unfold names.PROTO_2_0
  decide

theorem is_version_2_spec (sl : Slice Std.U8) :
    names.is_version_2 sl = ok (decide (sliceBytes sl = SshSpec.«name» "2.0")) := by
  simp only [names.is_version_2, index_full, bind_ok, slice_eq_spec, version_bytes]

theorem peerIdentification_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi m c s.world) (v : types.Ident B) :
    StepRefines bi wi ai m c (.PeerIdentification v) (.peerIdentification (ident m v)) s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  have no : (s.closed = true ∨ s.peer_identification.isSome = true ∨
      c.codec.identificationValid (ident m v) = false ∨
      m.bytes v.proto ≠ SshSpec.«name» "2.0") →
      ¬ ∃ t, SshSpec.EngineStep c (view m c s) (.peerIdentification (ident m v)) t := by
    rintro h ⟨t, st⟩
    cases st with
    | peerIdentification _ live once ok version =>
      simp only [view] at live once
      simp only [ident] at version
      rcases h with h | h | h | h <;> simp_all
  by_cases hc : s.closed
  · exact not_taken (by simp [step.Ssh.step, step.Ssh.on_peer_identification, hc])
      (no (Or.inl hc))
  cases hp : s.peer_identification with
  | some p =>
    exact not_taken (by simp [step.Ssh.step, step.Ssh.on_peer_identification, hc, hp,
      core.option.Option.is_some]) (no (Or.inr (Or.inl (by simp [hp]))))
  | none =>
  have iv := laws.identValid v
  cases hiv : c.codec.identificationValid (ident m v)
  · exact not_taken (by simp [step.Ssh.step, step.Ssh.on_peer_identification, hc, hp,
      core.option.Option.is_some, iv, hiv]) (no (Or.inr (Or.inr (Or.inl hiv))))
  obtain ⟨sl, hsl, hslv⟩ := laws.asRef v.proto
  have sb : sliceBytes sl = m.bytes v.proto := hslv
  by_cases hver : m.bytes v.proto = SshSpec.«name» "2.0"
  case neg =>
    exact not_taken (by simp [step.Ssh.step, step.Ssh.on_peer_identification, hc, hp,
      core.option.Option.is_some, iv, hiv, hsl, is_version_2_spec, sb, hver])
      (no (Or.inr (Or.inr (Or.inr hver))))
  refine taken (s' := { s with peer_identification := some v }) (obs := .None) r
    (by simp [step.Ssh.step, step.Ssh.on_peer_identification, hc, hp,
      core.option.Option.is_some, iv, hiv, hsl, is_version_2_spec, sb, hver])
    { wf with caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl } rfl rfl ?_
  have st := SshSpec.Transition.step _ (.peerIdentification (ident m v)) _ valid
    (SshSpec.EngineStep.peerIdentification (view m c s) (ident m v) (by simpa [view] using hc)
      (by simp [view, hp]) hiv (by simpa [ident] using hver))
  have after : view m c { s with peer_identification := some v } =
      { view m c s with peerIdentification := some (ident m v) } := by
    simp [view]
  rw [after]
  simpa [observation, SshSpec.observe] using st

#print axioms sendGeneric_refines
#print axioms peerIdentification_refines

end SshRefines
