import FictionetLayerTcp.Groups.arrive_Conn_resend_into_closed
import TcpLayer.Effect.Conn.Unsent
import Library

/-! # `Conn::resend_into_closed`, the one place proofs read it

The retransmission timer expired and SND.NXT went back to SND.UNA. When the window closes before the
segment at SND.UNA went again, `accept_ack` marks its first octet to go again (RFC 9293
section 3.10.8, "send the segment at the front of the retransmission queue again").

`resendIntoClosed row` is the row after that step. It writes only `resend`, so every other field of
it is the field of `row` by definition. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What goes again after the step: the first octet, when the window is closed, an expired timer
took SND.NXT back to SND.UNA, and the buffer holds text there. -/
def closedResend (row : conn.Conn B E) : conn.Resend :=
  if row.incarnation.send.window = 0#u64 ∧ 0#u8 < row.incarnation.retrans.retransmissions ∧
      row.incarnation.send.next = row.incarnation.send.una ∧
      row.incarnation.send.una < row.incarnation.send.max ∧ 0 < row.send_buffer.len.val then
    .First
  else row.incarnation.resend

/-- The row after the step. -/
def resendIntoClosed (row : conn.Conn B E) : conn.Conn B E :=
  { row with incarnation := { row.incarnation with resend := closedResend row } }

/-- The step kept what goes again, or marked the first octet. -/
theorem closedResend_cases (row : conn.Conn B E) :
    closedResend row = row.incarnation.resend ∨
      (closedResend row = .First ∧ row.incarnation.send.window = 0#u64 ∧
        0#u8 < row.incarnation.retrans.retransmissions ∧
        row.incarnation.send.next = row.incarnation.send.una ∧
        row.incarnation.send.una < row.incarnation.send.max ∧ 0 < row.send_buffer.len.val) := by
  unfold closedResend
  split
  · rename_i marked
    exact .inr ⟨rfl, marked⟩
  · exact .inl rfl

/-- With an open window nothing goes again. -/
theorem resendIntoClosed_open {row : conn.Conn B E} (open_ : row.incarnation.send.window ≠ 0#u64) :
    resendIntoClosed row = row := by
  unfold resendIntoClosed closedResend
  rw [ite_eq_right fun closed => open_ closed.1]

/-- With no retransmission since the last ACK nothing goes again. -/
theorem resendIntoClosed_fresh {row : conn.Conn B E}
    (fresh : row.incarnation.send.una < row.incarnation.send.max → row.incarnation.retrans.retransmissions = 0#u8) :
    resendIntoClosed row = row := by
  unfold resendIntoClosed closedResend
  rw [ite_eq_right]
  rintro ⟨-, again, -, below, -⟩
  rw [fresh below] at again
  exact Nat.lt_irrefl _ again

/-- The step of the translated `accept_ack` gives `resendIntoClosed`. -/
theorem resend_into_closed_eq (row : conn.Conn B E) :
    (if row.incarnation.send.window = 0#u64 then arrive.Conn.resend_into_closed iR iM eR eM row
      else ok row) = ok (resendIntoClosed row) := by
  unfold arrive.Conn.resend_into_closed resendIntoClosed closedResend
  rw [conn.Conn.unsent_eq, bind_ok]
  by_cases closed : row.incarnation.send.window = 0#u64
  · by_cases back : row.incarnation.send.next = row.incarnation.send.una
    · have text : (0#u64 < core.num.U64.saturating_sub (UScalar.cast .U64 row.send_buffer.len)
          (core.num.U64.saturating_sub row.incarnation.send.una row.incarnation.send.una)) ↔
          0 < row.send_buffer.len.val := by
        have octets := unsent_val row
        rw [back, Nat.sub_self, Nat.sub_zero] at octets
        rw [← octets]
        exact Iff.rfl
      simp only [closed, ↓reduceIte, gt_iff_lt, back, text, Bool.and_eq_true, decide_eq_true_eq,
        and_assoc, true_and, decide_true]
      split <;> rfl
    · simp [closed, back]
  · simp [closed]

end TcpEffect
