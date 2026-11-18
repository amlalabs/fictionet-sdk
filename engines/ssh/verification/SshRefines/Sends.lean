import SshRefines.Steps
import SshRefines.Sending

/-! # A generic send, the banner, and the peer's identification

`sendGeneric_refines` (RFC 4253 sections 11.2, 11.3): IGNORE or DEBUG joins
the transport queue exactly when the spec's `sendGeneric` guards hold;
otherwise the command is refused and the spec has no step.

`peerIdentification_refines` (RFC 4253 section 4.2): the peer's line is kept
once when it is valid and names protocol version 2.0; otherwise the input
waits, the state is unchanged, and the spec has no step.

`banner_refines` (RFC 4252 section 5.4): a USERAUTH_BANNER joins the service
queue while "ssh-userauth" runs, before authentication succeeds and while no
USERAUTH_SUCCESS waits to be sent (`success_waiting_spec`); otherwise the
command is refused and the spec has no step. -/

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
    (laws : Laws bi wi ai m c s.world) (x : types.Msg B N) :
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
    (laws : Laws bi wi ai m c s.world) (v : types.Ident B) :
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

/-! ## The banner -/

/-- Whether a spec message is USERAUTH_SUCCESS. -/
def successMsg : Ssh.Msg → Bool
  | .userauthSuccess => true
  | _ => false

theorem successMsg_iff (y : Ssh.Msg) : successMsg y = true ↔ y = .userauthSuccess := by
  cases y <;> simp [successMsg]

theorem is_success_spec (m : Model B N M A) (x : types.Msg B N) :
    step.is_success x = ok (successMsg (msg m x)) := by
  cases x <;> rfl

/-- `success_waiting` scans the service queue from `k` for USERAUTH_SUCCESS. -/
theorem success_waiting_loop_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (s : engine.Ssh B W A N M)
    (xs : List (types.Msg B N)) (h : Holds s.ready xs) :
    ∀ (n : Nat) (k : Usize), xs.length - k.val = n →
      step.Ssh.success_waiting_loop bi wi ai s k =
        ok ((xs.drop k.val).any (fun x => successMsg (msg m x))) := by
  have hlen : s.ready.len.val = xs.length := h.1
  intro n
  induction n with
  | zero =>
    intro k hn
    rw [step.Ssh.success_waiting_loop]
    have stop : ¬ k < s.ready.len := by scalar_tac
    have empty : xs.drop k.val = [] := List.drop_eq_nil_of_le (by omega)
    simp only [ring.Ring.impl.len, bind_ok, stop, ↓reduceIte, empty, List.any_nil]
  | succ n ih =>
    intro k hn
    rw [step.Ssh.success_waiting_loop]
    have hk : k.val < xs.length := by omega
    have go : k < s.ready.len := by scalar_tac
    have at_k : step.Ssh.success_at bi wi ai s k = ok (successMsg (msg m xs[k.val])) := by
      simp only [step.Ssh.success_at, get_spec s.ready xs h k hk, bind_ok, is_success_spec m]
    have split : xs.drop k.val = xs[k.val] :: xs.drop (k.val + 1) := List.drop_eq_getElem_cons hk
    obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize)
      (by have := s.ready.slots.property; have := h.2.1; scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at hk1v
    have rest := ih k1 (by omega)
    rw [hk1v] at rest
    rw [split, List.any_cons]
    cases hs : successMsg (msg m xs[k.val])
    · simp only [ring.Ring.impl.len, bind_ok, go, ↓reduceIte, at_k, hs, Bool.false_eq_true,
        hk1, rest, Bool.false_or]
    · simp only [ring.Ring.impl.len, bind_ok, go, ↓reduceIte, at_k, hs, Bool.true_or]

/-- `success_waiting` is a USERAUTH_SUCCESS in the spec's service queue. -/
theorem success_waiting_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) :
    step.Ssh.success_waiting bi wi ai s =
      ok (decide (Ssh.Msg.userauthSuccess ∈ (view m c s).ready)) := by
  have loop := success_waiting_loop_spec bi wi ai m s (ringList s.ready) wf.ready _ 0#usize rfl
  have z : (0#usize : Usize).val = 0 := rfl
  rw [z, List.drop_zero] at loop
  simp only [step.Ssh.success_waiting, loop]
  congr 1
  simp only [view]
  rw [Bool.eq_iff_iff, List.any_eq_true]
  simp only [decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨x, hx, hs⟩
    exact ⟨x, hx, ((successMsg_iff _).mp hs)⟩
  · rintro ⟨x, hx, hs⟩
    exact ⟨x, hx, ((successMsg_iff _).mpr hs)⟩

/-- `in_userauth` is the started service being "ssh-userauth". -/
theorem in_userauth_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi ai m c s.world) :
    step.Ssh.in_userauth bi wi ai s =
      ok (decide ((view m c s).service = some (SshSpec.«name» "ssh-userauth"))) := by
  cases hs : s.service with
  | none => simp [step.Ssh.in_userauth, hs, view]
  | some x =>
    obtain ⟨sl, hsl, hv⟩ := laws.asRef x
    have sb : sliceBytes sl = m.bytes x := hv
    simp [step.Ssh.in_userauth, hs, view, hsl, is_userauth_spec, sb]

theorem banner_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi ai m c s.world) (text lang : B) :
    StepRefines bi wi ai m c (.Banner text lang) (.banner (m.bytes text) (m.bytes lang)) s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  have ag := r.agrees
  let x : types.Msg B N := .UserauthBanner text lang
  have hx : msg m x = .userauthBanner (m.bytes text) (m.bytes lang) := rfl
  have no : (s.closed = true ∨ ¬ (ringList s.ready).length < c.readyLimit ∨
      s.auth.accepted = true ∨ (view m c s).service ≠ some (SshSpec.«name» "ssh-userauth") ∨
      Ssh.Msg.userauthSuccess ∈ (view m c s).ready ∨
      (c.codec.messageSendValid (msg m x) &&
        c.codec.sendFits (view m c s).sendMaterial (msg m x)) = false) →
      ¬ ∃ t, SshSpec.EngineStep c (view m c s) (.banner (m.bytes text) (m.bytes lang)) t := by
    rintro h ⟨t, st⟩
    cases st with
    | banner _ _ live room started before noSuccess ok fits =>
      simp only [view] at live
      simp only [SshSpec.readyRoom, view, List.length_map] at room
      simp only [view, authentication] at before
      rw [hx] at h
      rcases h with h | h | h | h | h | h <;> simp_all
  by_cases hc : s.closed
  · exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_banner, hc]) rfl (no (Or.inl hc))
  have room_eq := ready_room_spec bi wi ai c s wf ag
  by_cases room : (ringList s.ready).length < c.readyLimit
  case neg =>
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_banner, hc, room_eq, room]) rfl
      (no (Or.inr (Or.inl room)))
  by_cases ha : s.auth.accepted
  · exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_banner, hc, room_eq, room, ha])
      rfl (no (Or.inr (Or.inr (Or.inl ha))))
  have iu := in_userauth_spec bi wi ai m c s laws
  by_cases hu : (view m c s).service = some (SshSpec.«name» "ssh-userauth")
  case neg =>
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_banner, hc, room_eq, room, ha, iu,
      hu]) rfl (no (Or.inr (Or.inr (Or.inr (Or.inl hu)))))
  have sw := success_waiting_spec bi wi ai m c s wf
  by_cases waiting : Ssh.Msg.userauthSuccess ∈ (view m c s).ready
  · exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_banner, hc, room_eq, room, ha, iu,
      hu, sw, waiting]) rfl (no (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl waiting))))))
  have sd := sendable_spec bi wi ai m c s laws x
  cases hsd : (c.codec.messageSendValid (msg m x) &&
      c.codec.sendFits (view m c s).sendMaterial (msg m x))
  · exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_banner, hc, room_eq, room, ha, iu,
      hu, sw, waiting, x, sd, hsd]) rfl (no (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hsd))))))
  have fits : (ringList s.ready).length < s.ready.slots.val.length := by
    have := wf.caps.ready; rw [← ag.readyLimit] at this; omega
  obtain ⟨r', hpush, hheld, hlen⟩ := push_spec s.ready (ringList s.ready) wf.ready x fits
  refine taken (s' := { s with ready := r' }) (obs := .None) r
    (by simp [step.Ssh.step, step.Ssh.on_banner, hc, room_eq, room, ha, iu, hu, sw, waiting, x,
      sd, hsd, hpush])
    { wf with ready := ringWf_of_holds hheld,
              caps := wf.caps.keep rfl rfl rfl rfl hlen rfl rfl rfl } rfl rfl ?_
  obtain ⟨sendValid, sendFits⟩ := Bool.and_eq_true_iff.mp hsd
  have st := SshSpec.Transition.step _ (.banner (m.bytes text) (m.bytes lang)) _ valid
    (SshSpec.EngineStep.banner (view m c s) (m.bytes text) (m.bytes lang)
      (by simpa [view] using hc) (by simpa [SshSpec.readyRoom, view] using room) hu
      (by simpa [view, authentication] using ha) waiting
      (by rw [← hx]; exact sendValid) (by rw [← hx]; exact sendFits))
  have after : view m c { s with ready := r' } =
      { view m c s with ready := (view m c s).ready ++
          [.userauthBanner (m.bytes text) (m.bytes lang)] } := by
    simp [view, ringList_of_holds hheld, x, msg]
  rw [after]
  simpa [observation, SshSpec.observe] using st

#print axioms banner_refines
#print axioms sendGeneric_refines
#print axioms peerIdentification_refines

end SshRefines
