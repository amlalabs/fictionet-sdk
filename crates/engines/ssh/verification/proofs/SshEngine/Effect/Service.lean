import SshEngine.Effect.Connection
import FictionetEngineSsh.Groups.step_is_unsupported

/-! # Processing service packets during the first exchange -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine.StrictRun

variable {B W A N M : Type}
variable {read : B → Slice U8} {peer own msg : types.KexInit B}
  {chosen first : Option (types.KexInit B)} {sent outs xs : List (types.Msg B N)}
  {s next : engine.Server B W A N M} {buf : world.Bytes B} {w : world.World W B N M}
  {a : world.Accounts A B}


open ReceiveBufferProofs (bind_ok_inv)

theorem service_request {label allowed}
    (h : auth.Server.service_request buf w a s label allowed = ok next) : Service s next := by
  rw [auth.Server.service_request] at h
  service_cases h
  all_goals
    have kept := frame_hold (by assumption)
    apply Frame.service
    exact kept

theorem service_auth {request allowed}
    (h : auth.Server.userauth_request buf w a s request allowed = ok next) : Service s next := by
  rw [auth.Server.userauth_request] at h
  service_cases h
  exact (frame_authenticate h).service

/-- Only UNIMPLEMENTED goes to the transport queue. -/
theorem served {p number} (run : auth.Server.process_message buf w a s p number = ok next) :
    Service s next ∨ (step.is_unsupported p.message = ok true ∧
      ∃ seq, auth.Server.unimplemented buf w a s seq = ok next) := by
  rw [auth.Server.process_message.eq_def] at run
  split at run
  all_goals
    rename_i kind
    local_frame run
    all_goals first
      | exact .inl (Frame.service ⟨rfl, rfl, rfl⟩)
      | exact .inl (.close run)
      | exact .inl (service_connection_message run)
      | exact .inl (service_request run)
      | exact .inl (service_auth run)
      | exact .inr ⟨by rw [kind]; rfl, _, run⟩

variable (hr : ∀ b, buf.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok (read b))

include hr in
theorem Seen.unimplemented (h : Seen read peer chosen first s outs) (known : chosen ≠ none)
    (allowed : engine.Server.strict_sending buf w a s = ok false)
    {seq} (run : auth.Server.unimplemented buf w a s seq = ok next) :
    Seen read peer chosen first next outs := by
  rw [auth.Server.unimplemented] at run
  obtain ⟨added, q, push, done⟩ := pair_ok run
  cases Result.ok.injEq.mp done
  by_cases id : s.identification_sent = true
  · exact h.generic hr id allowed (by trivial) push
  obtain ⟨_, out, stage⟩ := h
  refine ⟨_, out.frame rfl rfl, ?_⟩
  cases stage with
  | cold => contradiction
  | lists _ got => exact absurd got id
  | talking _ talk => exact absurd talk.identified id
  | free safe => exact .free safe
  | stopped closed safe => exact .stopped closed safe

end SshEngine.StrictRun
