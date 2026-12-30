import SshEngine.Effect.Connection

/-! # Processing service packets during the first exchange -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine.StrictRun

variable {B W A N M : Type}
variable {read : B → Slice U8} {peer own msg : types.KexInit B}
  {chosen first : Option (types.KexInit B)} {sent outs xs : List (types.Msg B N)}
  {s next : engine.Ssh B W A N M} {buf : world.Bytes B} {w : world.World W B N M}
  {a : world.Accounts A B}


open ReceiveBufferProofs (bind_ok_inv)

theorem service_request {label allowed}
    (h : auth.Ssh.service_request buf w a s label allowed = ok next) : Service s next := by
  rw [auth.Ssh.service_request] at h
  service_cases h
  all_goals
    have kept := frame_hold (by assumption)
    apply Frame.service
    exact kept

theorem service_auth {request allowed}
    (h : auth.Ssh.userauth_request buf w a s request allowed = ok next) : Service s next := by
  rw [auth.Ssh.userauth_request] at h
  service_cases h
  exact (frame_authenticate h).service

variable (hr : ∀ b, buf.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok (read b))

include hr in
theorem Seen.unimplemented (h : Seen read peer chosen first s outs) (known : chosen ≠ none)
    {seq} (run : auth.Ssh.unimplemented buf w a s seq = ok next) :
    Seen read peer chosen first next outs := by
  rw [auth.Ssh.unimplemented] at run
  obtain ⟨guard, checked, act⟩ := bind_ok_inv run
  cases guard with
  | true => exact (frame_hold (buf := buf) (w := w) (a := a) act).keep h
  | false =>
    obtain ⟨added, q, push, done⟩ := pair_ok act
    cases Result.ok.injEq.mp done
    by_cases id : s.identification_sent = true
    · exact h.generic hr id checked (by trivial) push
    obtain ⟨_, out, stage⟩ := h
    refine ⟨_, out.frame rfl rfl, ?_⟩
    cases stage with
    | cold => contradiction
    | lists _ got => exact absurd got id
    | talking _ talk => exact absurd talk.identified id
    | free safe => exact .free safe
    | stopped closed safe => exact .stopped closed safe

include hr in
theorem Seen.process_message (h : Seen read peer chosen first s outs)
    (live : s.closed = false) (known : chosen ≠ none) {p number}
    (run : auth.Ssh.process_message buf w a s p number = ok next) :
    Seen read peer chosen first next outs := by
  rw [auth.Ssh.process_message.eq_def] at run
  split at run
  all_goals
    local_frame run
    all_goals first
      | exact h.frame rfl rfl rfl
      | exact h.disconnect live run
      | exact service_connection_message run live h
      | exact h.unimplemented hr known run
      | exact service_request run live h
      | exact service_auth run live h

end SshEngine.StrictRun
