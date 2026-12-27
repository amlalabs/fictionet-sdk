import SshProofs.Lemmas.AuthWrite
import SshProofs.Top.RfcCheck

/-! # Witness and mutant for the user authentication writer theorem

SSH_MSG_USERAUTH_SUCCESS written at the start of a one-byte buffer, and a
`Message::write` that refuses every message: the message fits, so
`auth_write_rfc` is false of the broken writer. `ProtoSshAcceptance.lean` hands
both to `#rfc_acceptance`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshAuthWriteCheck

open SshRfcCheck

theorem auth_witness :
    ∃ (_ : ssh.authentication.Message) (_ : Slice U8) (_ : Slice U8) (_ : Usize), True := by
  refine ⟨.Success, sl [], ?_⟩
  exact ⟨sl [0#u8], 0#usize, trivial⟩

/-- A writer that refuses every message. -/
def authNever (_ : ssh.authentication.Message) (_ out : Slice U8) (_ : Usize) :
    Result ((core.result.Result Usize ssh.Error) × (Slice U8)) :=
  ok (.Err .Room, out)

/-- Any statement that makes a refusal of SSH_MSG_USERAUTH_SUCCESS claim the
message does not fit is false of `authNever`, which refuses it with room
for it. -/
theorem never_refuted
    (P : ssh.authentication.Message → Slice U8 → Slice U8 → Usize →
      core.result.Result Usize ssh.Error → Slice U8 → Prop)
    (hP : ∀ i o, P .Success i o 0#usize (.Err .Room) o →
      ¬ ((0#usize : Usize).val + (Ssh.encodeMsg .userauthSuccess).length ≤ o.length))
    (claim : ∀ m i o a, authNever m i o a ⦃ r o' => P m i o a r o' ⦄) : False := by
  have h := claim .Success (sl []) (sl [0#u8]) 0#usize
  simp only [authNever, WP.spec_ok, WP.uncurry'_pair] at h
  exact hP _ _ h (by simp [Ssh.encodeMsg, Slice.length, sl_val])

end SshAuthWriteCheck
