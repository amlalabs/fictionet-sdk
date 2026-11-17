import ByteStream.Service
import SshProgress

/-!
The stream carries SSH identification and binary packets, not channel
data directly. EOF on that transport cannot stand for SSH_MSG_CHANNEL_EOF.
A failed write cannot carry an SSH disconnect packet.
-/

namespace SshSpec.ByteStream

open _root_.ByteStream.Service

/-- Data is handled by identification and packet framing. The common
stream's local write completion and disposal do not create peer messages. -/
def controlInput : Event → Option Input
  | .data _ => none
  | .ended _ | .readFailed _ | .writeFailed _ | .failed _ => some .transportLost
  | .writeFinished | .closed => none

theorem control_is_loss {event : Event} {input : Input}
    (mapped : controlInput event = some input) : input = .transportLost := by
  cases event <;> simp_all [controlInput]

/-- Every transport loss is an actual engine transition, even when receive
admission is exhausted. Committed but undeliverable wire output is canceled.
The application observes a disconnection, never manufactured channel EOF. -/
theorem control_taken (c : Config) (valid : c.Valid) (s : State)
    (live : s.closed = false) {event : Event} {input : Input}
    (mapped : controlInput event = some input) :
    ∃ t, Transition c s input .none t ∧ t.closed = true ∧
      t.output = [.close] ∧ t.unaccounted = none ∧
      t.notices = s.notices ++ [.disconnected Ssh.SSH_DISCONNECT_CONNECTION_LOST] := by
  obtain rfl := control_is_loss mapped
  exact ⟨_, .step _ _ _ valid (.transportLost s live), rfl, rfl, rfl, rfl⟩

theorem no_farewell {c : Config} {s t : State}
    (step : EngineStep c s .transportLost t) :
    (∀ packet, .packet packet ∉ t.output) ∧ t.output = [.close] := by
  cases step <;> exact ⟨by intro packet; simp [stop], rfl⟩

/-- A loss after local closure still cancels wire output, without another
application disconnection notice. -/
theorem closed_loss_taken (c : Config) (valid : c.Valid) (s : State)
    (closed : s.closed = true) :
    ∃ t, Transition c s .transportLost .none t ∧ t.closed = true ∧
      t.output = [.close] ∧ t.unaccounted = none ∧ t.notices = s.notices :=
  ⟨_, .step _ _ _ valid (.transportLostClosed s closed), closed, rfl, rfl, rfl⟩

theorem closed_loss_notices {c : Config} {s t : State} (closed : s.closed = true)
    (step : EngineStep c s .transportLost t) : t.notices = s.notices := by
  cases step <;> simp_all

theorem local_completion_is_not_eof :
    controlInput .writeFinished = none ∧ controlInput .closed = none := ⟨rfl, rfl⟩

#print axioms control_taken
#print axioms no_farewell
#print axioms closed_loss_taken
#print axioms closed_loss_notices

end SshSpec.ByteStream
