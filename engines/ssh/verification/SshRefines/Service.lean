import SshRefines.Authenticate
import SshRefines.Transport

/-! # A service request (RFC 4253 section 10)

`service_request_spec`: `service_request` is the SERVICE_REQUEST arm of
`SshSpec.process` (`serviceArm`): a request outside the transport's
permission, or a second one, disconnects with PROTOCOL_ERROR; a permitted
service is accepted and started (with a notice unless it is
"ssh-userauth"); any other is refused with SERVICE_NOT_AVAILABLE.
`userauth_started_spec`: whether the started service is "ssh-userauth". -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View

variable {B N M A W : Type}

theorem service_not_available : u32 engine.SERVICE_NOT_AVAILABLE = 7 := by
  simp only [engine.SERVICE_NOT_AVAILABLE]; rfl

/-- RFC 4253 section 10: the SERVICE_REQUEST arm of `SshSpec.process`. -/
def serviceArm (c : SshSpec.Config) (s : SshSpec.State) (n : Ssh.Bytes) (allowed : Bool) :
    SshSpec.State :=
  if !allowed || s.service.isSome then SshSpec.disconnect s 2
  else if c.transportServicePermitted n then
    { s with
      service := some n,
      ready := s.ready ++ [.serviceAccept n],
      notices := if n = SshSpec.«name» "ssh-userauth" then s.notices
        else s.notices ++ [.serviceStarted n] }
  else SshSpec.disconnect s 7

/-- RFC 4253 section 10: `service_request` is `serviceArm` of the view. -/
theorem service_request_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (output : (ringList s.output).length + 1 < s.output.slots.val.length)
    (notices : (ringList s.notices).length < s.notices.slots.val.length)
    (ready : (ringList s.ready).length < s.ready.slots.val.length)
    (label : B) (allowed : Bool) :
    ∃ s', auth.Ssh.service_request bi wi ai s label allowed = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = serviceArm c (view m c s) (m.bytes label) allowed := by
  have bye := fun (reason : Std.U32) =>
    disconnect_spec bi wi ai m c s wf laws output notices reason
  unfold auth.Ssh.service_request serviceArm
  cases allowed
  · obtain ⟨s', h, w, k, v⟩ := bye engine.PROTOCOL_ERROR
    exact ⟨s', by simpa using h, w, k, by rw [v, protocol_error]; rfl⟩
  · cases hs : s.service with
    | some x =>
      obtain ⟨s', h, w, k, v⟩ := bye engine.PROTOCOL_ERROR
      refine ⟨s', by simpa [hs, core.option.Option.is_some] using h, w, k, ?_⟩
      rw [v, protocol_error]
      simp [view, hs]
    | none =>
      have vs : (view m c s).service = none := by simp [view, hs]
      simp only [core.option.Option.is_some, Bool.false_eq_true, ↓reduceIte,
        laws.transportServicePermitted, bind_ok, vs, Option.isSome_none, Bool.not_true,
        Bool.or_false]
      cases hp : c.transportServicePermitted (m.bytes label)
      · obtain ⟨s', h, w, k, v⟩ := bye engine.SERVICE_NOT_AVAILABLE
        exact ⟨s', by simpa using h, w, k, by rw [v, service_not_available]; rfl⟩
      · obtain ⟨sl, hsl, hslv⟩ := laws.asRef label
        have named : sliceBytes sl = m.bytes label := hslv
        obtain ⟨r1, hp1, hh1, hl1⟩ := push_spec s.ready _ wf.ready
          (types.Msg.ServiceAccept label) ready
        simp only [↓reduceIte, hsl, bind_ok, is_userauth_spec, named, laws.cloneBytes, hp1]
        by_cases hu : m.bytes label = SshSpec.«name» "ssh-userauth"
        · refine ⟨{ s with ready := r1, service := some label }, by simp [hu],
            { wf with ready := ringWf_of_holds hh1,
                      caps := wf.caps.keep rfl rfl rfl rfl hl1 rfl rfl rfl }, ⟨rfl, rfl⟩, ?_⟩
          simp [view, ringList_of_holds hh1, hu, msg]
        · obtain ⟨r2, hp2, hh2, hl2⟩ := push_spec s.notices _ wf.notices
            (types.Notice.ServiceStarted label) notices
          refine ⟨{ s with ready := r1, notices := r2, service := some label },
            by simp [hu, hp2],
            { wf with ready := ringWf_of_holds hh1, notices := ringWf_of_holds hh2,
                      caps := wf.caps.keep rfl rfl hl2 rfl hl1 rfl rfl rfl }, ⟨rfl, rfl⟩, ?_⟩
          simp [view, ringList_of_holds hh1, ringList_of_holds hh2, hu, msg, notice]

/-- Whether the started service is "ssh-userauth". -/
theorem userauth_started_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi ai m c s.world) :
    auth.Ssh.userauth_started bi wi ai s =
      ok (decide ((view m c s).service = some (SshSpec.«name» "ssh-userauth"))) := by
  unfold auth.Ssh.userauth_started
  cases hs : s.service with
  | none => simp [view, hs]
  | some x =>
    obtain ⟨sl, hsl, hslv⟩ := laws.asRef x
    have named : sliceBytes sl = m.bytes x := hslv
    simp [hsl, is_userauth_spec, named, view, hs]

end SshRefines

#print axioms SshRefines.service_request_spec
#print axioms SshRefines.userauth_started_spec
