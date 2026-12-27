import TcpLayer.Inv.TopInv.OfFrame

/-! # Text that may go is owed: the row clause and its frame

RFC 9293 3.8.6.2.1 lets text go, with nothing in flight, by one of three rules. `TextKept` says that a row
whose text may go owes a segment or was put off below (`RowReadyOrDeferred`). `plan_new_text` and
`sendable_unsent` (output.rs) follow the rules, and three native checks hold the text back:

* `ecn.timer_hold` (`plan_ecn_hold`): RFC 3168 6.1.2;
* the window takes no octet (`WindowShut`, `sendable_unsent` gives none): the persist timer probes it;
* `ts_byte_room` is zero: RFC 7323 5.4, under 2^31 octets in one millisecond (`StampFull`).

The clause reads the row alone, so a step that keeps what it reads takes it by `TextKept.of_frame`, and a step
that leaves the row owing a segment by `TextKept.of_ready`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Bf Rn : Type}

/-- The row has sent all the octets that one millisecond allows with Timestamps, and wakes in the next one
(`hold`, output.rs). -/
structure StampFull (row : conn.Conn Bf Rn) : Prop where
  stamps : row.agreed.stamps = .On
  full : 2147483647 ≤ row.send_cold.ts_bytes.val
  wakes : row.timers.persist.val ≤ row.send_cold.ts_bytes_at.val + 1

/-- The window of the peer takes no octet at SND.UNA: SND.WND is zero, or no edge it offered lies past
SND.UNA (RFC 9293 3.10.7.4, RFC 7323 2.4). -/
def WindowShut (send : conn.Sending) : Prop :=
  send.taken.val = 0 ∨ send.edge.val ≤ send.una.val

/-- One of the three rules of RFC 9293 3.8.6.2.1 lets text go with SND.WND, nothing in flight. -/
def TextMayGo (row : conn.Conn Bf Rn) : Prop :=
  row.agreed.send_mss.val ≤ min row.send_buffer.len.val row.send.taken.val ∨
    row.send_buffer.len.val ≤ row.send.taken.val ∨
    row.send.max_window.val ≤ 2 * min row.send_buffer.len.val row.send.taken.val

/-- A synchronized row with nothing in flight whose text may go owes a segment, or was put off below, or has
sent all that this millisecond allows. -/
def TextKept (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state → row.send.iss.val < row.send.una.val → row.send.una = row.send.max → 0 < row.send_buffer.len.val →
    ¬ WindowShut row.send → row.ecn.timer_hold = false → TextMayGo row →
      RowReadyOrDeferred row ∨ StampFull row

/-- A row that owes a segment, or was put off, keeps the clause. -/
theorem TextKept.of_ready {row : conn.Conn Bf Rn} (ready : RowReadyOrDeferred row) : TextKept row :=
  fun _ _ _ _ _ _ _ => .inl ready

/-- A row with something in flight keeps the clause. -/
theorem TextKept.of_flight {row : conn.Conn Bf Rn} (flight : row.send.una ≠ row.send.max) : TextKept row :=
  fun _ _ same => absurd same flight

/-- A row with no text keeps the clause. -/
theorem TextKept.of_empty {row : conn.Conn Bf Rn} (empty : row.send_buffer.len.val = 0) : TextKept row :=
  fun _ _ _ some_ => absurd some_ (by omega)

/-- A row whose SYN is not acknowledged keeps the clause. -/
theorem TextKept.of_syn {row : conn.Conn Bf Rn} (syn : row.send.una.val ≤ row.send.iss.val) : TextKept row :=
  fun _ past => absurd past (by omega)

/-- A row in CLOSED or LISTEN keeps the clause. -/
theorem TextKept.of_no_peer {row : conn.Conn Bf Rn} (none_ : ¬ HasFourTuple row.state) : TextKept row :=
  fun four => absurd four none_

/-- Frame: the clause reads the state, the send record, the length of the text, the terms agreed, the octets of this
millisecond, the ECN hold and the persist timer, and whether the row owes a segment. -/
theorem TextKept.of_frame {before after : conn.Conn Bf Rn} (kept : TextKept before)
    (ready : RowReadyOrDeferred before → RowReadyOrDeferred after)
    (iss : after.send.iss = before.send.iss := by rfl) (una : after.send.una = before.send.una := by rfl)
    (max : after.send.max = before.send.max := by rfl) (taken : after.send.taken = before.send.taken := by rfl)
    (edge : after.send.edge = before.send.edge := by rfl)
    (most : before.send.max_window.val ≤ after.send.max_window.val := by exact le_rfl)
    (len : after.send_buffer.len = before.send_buffer.len := by rfl)
    (mss : before.agreed.send_mss.val ≤ after.agreed.send_mss.val := by exact le_rfl)
    (stamps : after.agreed.stamps = before.agreed.stamps := by rfl)
    (octets : after.send_cold.ts_bytes = before.send_cold.ts_bytes := by rfl)
    (counted : after.send_cold.ts_bytes_at = before.send_cold.ts_bytes_at := by rfl)
    (hold : before.ecn.timer_hold = true → after.ecn.timer_hold = true := by exact id)
    (persist : after.timers.persist.val ≤ before.timers.persist.val := by exact le_rfl)
    (four : HasFourTuple after.state → HasFourTuple before.state := by
      first | exact id | assumption | exact fun _ => by assumption) : TextKept after := by
  intro peer past same some_ room free rule
  have free : before.ecn.timer_hold = false := by
    cases state : before.ecn.timer_hold with
    | false => rfl
    | true => rw [hold state] at free; cases free
  unfold TextMayGo at rule
  rw [len, taken] at rule
  refine (kept (four peer) (by rw [← iss, ← una]; exact past) (by rw [← una, ← max]; exact same) (by rw [← len]; exact some_)
    (by unfold WindowShut at room ⊢; rw [← taken, ← edge, ← una]; exact room) free ?_).imp ready fun full =>
      ⟨stamps.trans full.stamps, by rw [octets]; exact full.full, by rw [counted]; exact persist.trans full.wakes⟩
  exact rule.imp mss.trans (.imp_right most.trans)

end TcpLayerTopInv
