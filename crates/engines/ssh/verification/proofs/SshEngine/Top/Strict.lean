import SshEngine.Effect.Process
import SshEngine.Effect.Transport

/-! Outbound strict key exchange in the server. The first offer fixes
what can still be negotiated. After the client replies, the negotiated
mode controls this direction until we send NEWKEYS. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshEngine

variable {B W A N M : Type} (buf : world.Bytes B) (w : world.World W B N M)
  (a : world.Accounts A B) (s : engine.Server B W A N M)

inductive StrictOffer (read : B → Slice U8) : Prop where
  | waiting (own : types.KexInit B) (client : List Ssh.Bytes) (ho : pending s own)
      (hc : Ssh.strictOf client (algorithms read own) = .on)
  | agreed (x : engine.Exchange B N M) (hx : s.exchange = some x)
      (hp : x.peer ≠ none) (hon : s.strict = .On)

/-- A generic command cannot change the engine. Processing a received packet
gives the transport queue nothing, unless it ends the connection, and an
unknown transport message stays in the inbox until it can be answered. Every
packet selected for output, apart from a terminal disconnect, is KEXINIT first
and then a server exchange message. -/
theorem strict_send (read : B → Slice U8)
    (hr : ∀ b, buf.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok (read b))
    (hm : s.send_material = none) (hs : StrictOffer s read) :
    (∀ m now, step.Server.take_above buf w a s now (.SendGeneric m) =
      ok (.Err (if s.transport_ready.len < s.settings.transport_messages then .Refused
        else .Busy (.SendGeneric m)), s)) ∧
    (∀ did next, step.Server.process_one buf w a s = ok (did, next) →
      next.transport_ready = s.transport_ready ∨ next.closed = true) ∧
    (∀ p n body, engine.Server.oldest_kept buf w a s = ok (some p) →
      p.message = .Unrecognized n body → n.val < 80 →
      ∀ did next, step.Server.process_one buf w a s = ok (did, next) → did = false ∧ next = s) ∧
    (∀ plan, step.Server.flush_plan buf w a s = ok (some plan) → ¬ aborts plan →
      plan = .Transport ∧ ∃ n, frontNumber s n ∧ allowed (sent s) n.val = true) := by
  have guard : engine.Server.strict_sending buf w a s = ok true := by
    cases hs with
    | waiting own client ho hc => exact before_peer buf w a s read hr hm own ho client hc
    | agreed x hx hp hon => rw [after_peer buf w a s hm x hx hp, hon]
  refine ⟨generic buf w a s guard, fun _ _ => StrictRun.process_quiet guard,
    fun _ _ _ oldest kind low _ _ => StrictRun.process_waits guard oldest kind low, ?_⟩
  intro plan h live
  obtain ⟨ht, -⟩ := transport_only buf w a s hm plan live h
  have selection := selected buf w a s true plan live ht
  have hp := selection.transport
  obtain ⟨n, front, permit⟩ := selection.allowed
  rw [sending buf w a s guard, Result.ok.injEq] at permit
  exact ⟨hp, n, front, permit⟩

end SshEngine
