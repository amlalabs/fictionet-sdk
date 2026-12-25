import TcpLayer.Inv.TopInv.SynAckHeldReads

/-! # A SYN,ACK due again goes, or R2 keeps it back (`ResendKept`)

In SYN-RECEIVED a retransmission timeout, and a repeated SYN of the peer, move SND.NXT back to ISS:
the SYN,ACK is due again. Until it goes the row owes it, or the layer below put it off, or the
retransmission limit R2 has passed and it can't go any more (`R2Blocked`, RFC 9293 section 3.8.3).

`DueInv.resend_kept` reads this. The user timeout of a listener's half-open connection waits for
the resend (`TcpEffect.resendUntil`), and by this clause it waits for nothing else.

* `ResendKept.of_ready`, `of_state`, `of_next`, `of_acked`, `of_blocked`: rows that keep the clause.
* `ResendKept.of_frame`: a step that keeps what the clause reads keeps it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopStreamResendGate (R2Blocked)
set_option autoImplicit false

namespace TcpLayerTopInv

variable {Bf Rn : Type}

/-- In SYN-RECEIVED, with the SYN,ACK sent and SND.NXT back at ISS, the row owes a segment, or was put
off by the layer below, or R2 has passed for the SYN,ACK. -/
def ResendKept (row : conn.Conn Bf Rn) (clock : U64) : Prop :=
  row.state = .SynReceived → row.send.una = row.send.iss → row.send.next = row.send.iss →
    row.send.iss.val < row.send.max.val → RowReadyOrDeferred row ∨ R2Blocked row clock

/-- A row that owes a segment, or was put off, keeps the clause. -/
theorem ResendKept.of_ready {row : conn.Conn Bf Rn} {clock : U64} (ready : RowReadyOrDeferred row) :
    ResendKept row clock :=
  fun _ _ _ _ => .inl ready

/-- A row in any other state keeps the clause. -/
theorem ResendKept.of_state {row : conn.Conn Bf Rn} {clock : U64} (other : row.state ≠ .SynReceived) :
    ResendKept row clock :=
  fun state => absurd state other

/-- A row with SND.NXT past ISS keeps the clause. -/
theorem ResendKept.of_next {row : conn.Conn Bf Rn} {clock : U64} (past : row.send.next ≠ row.send.iss) :
    ResendKept row clock :=
  fun _ _ next => absurd next past

/-- A row whose SYN is acknowledged keeps the clause. -/
theorem ResendKept.of_acked {row : conn.Conn Bf Rn} {clock : U64} (acked : row.send.una ≠ row.send.iss) :
    ResendKept row clock :=
  fun _ una => absurd una acked

/-- A row that R2 keeps back keeps the clause. -/
theorem ResendKept.of_blocked {row : conn.Conn Bf Rn} {clock : U64} (blocked : R2Blocked row clock) :
    ResendKept row clock :=
  fun _ _ _ _ => .inr blocked

/-- Frame: the clause reads the state, the send positions, the retry clock, the R2 time of the SYN, the
count of retransmissions, whether the row owes a segment, and the clock from below. -/
theorem ResendKept.of_frame {before after : conn.Conn Bf Rn} {clock later : U64}
    (kept : ResendKept before clock)
    (ready : RowReadyOrDeferred before → RowReadyOrDeferred after)
    (le : clock.val ≤ later.val := by first | exact le_rfl | assumption | omega)
    (state : after.state = .SynReceived → before.state = .SynReceived := by first | exact id | assumption)
    (iss : after.send.iss = before.send.iss := by rfl) (una : after.send.una = before.send.una := by rfl)
    (next : after.send.next = before.send.next := by rfl) (max : after.send.max = before.send.max := by rfl)
    (since : after.incarnation.retrans.retry_since = before.incarnation.retrans.retry_since := by rfl)
    (r2 : after.incarnation.retrans.r2_syn_ms = before.incarnation.retrans.r2_syn_ms := by rfl)
    (count : after.incarnation.retrans.retransmissions = before.incarnation.retrans.retransmissions := by rfl) :
    ResendKept after later := by
  intro received syn back sent
  rw [iss, una] at syn
  rw [iss, next] at back
  rw [iss, max] at sent
  exact (kept (state received) syn back sent).imp ready
    fun blocked => (blocked.frame_syn syn una iss since r2 count).mono le

/-- The same row at a later clock. -/
theorem ResendKept.mono {row : conn.Conn Bf Rn} {clock later : U64} (kept : ResendKept row clock)
    (le : clock.val ≤ later.val) : ResendKept row later :=
  kept.of_frame id le

end TcpLayerTopInv
