import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Arrive.AcceptAck
import TcpLayer.Effect.Arrive.AfterAck
import TcpLayer.Top.Answers.WindowTaken

/-! # An ACK of nothing new, when nothing waits to go out

Everything sent is acknowledged. A segment that acknowledges it again and offers the window there is, such as the
peer's FIN, is accepted and moves only what the row keeps of the windows offered (RFC 9293 3.10.7.4). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect

set_option autoImplicit false

namespace TcpLayerAnswers

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- As `Conn::accept_ack` answers for a segment without SYN and without SACK blocks. -/
theorem accept_ack_nothing_new {row : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {position offered : U64}
    (state : row.incarnation.state = .Established ∨ row.incarnation.state = .FinWait2)
    (acked : row.incarnation.send.max = row.incarnation.send.una)
    (ecn : row.incarnation.agreed.ecn = .Off) (idle : row.incarnation.idle = .Off)
    (text : row.send_buffer.len = 0#usize) (fin : FinSent row)
    (noSyn : seg.flags &&& arrive.SYN = 0#u8)
    (scaled : UScalar.cast .U64 seg.window <<< row.incarnation.agreed.send_shift = ok offered)
    (same : row.incarnation.send.window = offered) (opened : offered ≠ 0#u64)
    (room : row.incarnation.send.una.val + offered.val ≤ row.incarnation.send.edge.val)
    (lifted : seq.lift_seq row.incarnation.recv.next seg.seq = ok position) :
    arrive.Conn.accept_ack iR iM eR eM row seg sack 0#u8 row.incarnation.send.una =
      ok (.Go, windowTaken (acceptAckRxWindow (acceptAckStart row offered) seg.window) position
        row.incarnation.send.una offered) := by
  let before := acceptAckRxWindow (acceptAckStart row offered) seg.window
  have window : (windowTaken before position row.incarnation.send.una offered).incarnation.send.window = offered := by
    unfold windowTaken; dsimp only; split <;> rfl
  have take : arrive.Conn.take_window iR iM eR eM before position row.incarnation.send.una
      row.incarnation.send.una offered = ok (windowTaken before position row.incarnation.send.una offered) :=
    take_window_rest iR iM eR eM (row := before) (by rw [Nat.sub_self]; exact congrArg UScalar.val same)
      (Nat.le_refl _) opened room text fin
  have offer : offeredBy row seg = ok offered := by
    unfold offeredBy; rw [noSyn]; exact scaled
  have other {left : conn.State} (first : left ≠ .Established) (second : left ≠ .FinWait2) :
      row.incarnation.state ≠ left := by
    rcases state with now | now <;> rw [now]
    exacts [first.symm, second.symm]
  exact (accept_ack_effect iR iM eR eM _ _ _ _ _ _).mpr
    (.active offer (other nofun nofun) (.skip (.inl rfl)) (.plain (.inl ecn))
      (.keep (.inl (Nat.le_refl _)) (.inr (.inr (.inr (.inl (Nat.le_of_eq (congrArg UScalar.val acked)))))))
      (.keep (.inl rfl))
      (.take (Nat.le_refl _) (Nat.le_of_eq (congrArg UScalar.val acked.symm)) lifted take)
      (.of_open iR iM eR eM (by change row.incarnation.send.window ≠ _; rwa [same]) (by rwa [window]))
      (.off (TcpLayerIdleOn.idle_on_of_off iR iM eR eM idle))
      (after_ack_other_state_eq iR iM eR eM (other nofun nofun) (other nofun nofun) (other nofun nofun)))

#print axioms accept_ack_nothing_new

end TcpLayerAnswers
