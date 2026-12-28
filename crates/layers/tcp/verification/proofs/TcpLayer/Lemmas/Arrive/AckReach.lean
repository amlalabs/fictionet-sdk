import RfcFormTcpReading
import TcpLayer.Effect.Arrive.ArriveAckWith
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame

/-! # The fifth check's range, spec and row

`rfc/tcp`'s fifth check accepts an ACK down to `ackCheckUna` less `ackReach`: MAX.SND.WND below
SND.UNA, and past SYN-RECEIVED never below the number after our SYN (`boundAckByAcknowledged`).
The row's check accepts one down to `TcpEffect.ackLow`. `Matches.ackAction_row` says the two agree past
SYN-RECEIVED for the layer's configuration (`tcpLocalConfigOf`) when the log's send state matches
the row. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerAckReach

variable {B E : Type}

/-- What the row and the log share for the fifth check. -/
structure Matches (a : Agreed) (p : List Event) (row : conn.Conn B E) : Prop where
  synchronized : phase a p = .synchronized
  state : row.incarnation.state ≠ .SynReceived
  una : (sndState a p).una = UInt32.ofNat row.incarnation.send.una.val
  nxt : (sndState a p).nxt = UInt32.ofNat row.incarnation.send.max.val
  maxWnd : (sndState a p).maxWnd = row.incarnation.send.max_window.val
  synAcked : (sndState a p).synAcked = decide (row.incarnation.send.iss.val < row.incarnation.send.una.val)
  acked : ackedStreamOffset a p = row.incarnation.send.una.val - (row.incarnation.send.iss.val + 1)
  iss_lo : seq.CYCLE.val ≤ row.incarnation.send.iss.val
  iss_le_una : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val
  una_le_max : row.incarnation.send.una.val ≤ row.incarnation.send.max.val
  flight : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826
  una_lim : row.incarnation.send.una.val < 2 ^ 62
  max_window : row.incarnation.send.max_window.val ≤ 1073725440

/-- Past SYN-RECEIVED `rfc/tcp`'s fifth check processes the ACKs in the row's range, and answers
every other one with an ACK. -/
theorem Matches.ackAction_row {a : Agreed} {p : List Event} {row : conn.Conn B E} (same : Matches a p row)
    (rb : Usize) (key : Std.Array U8 32#usize) {w : U32} {ack : U64}
    (lift : seq.lift_seq row.incarnation.send.una w = ok ack) :
    ackAction true false (ackCheckUna (tcpLocalConfigOf rb deviceMtu key) a p) (sndState a p).nxt
        (ackReach (tcpLocalConfigOf rb deviceMtu key) a p) (UInt32.ofNat w.val) =
      if TcpEffect.ackLow row ≤ ack.val ∧ ack.val ≤ row.incarnation.send.max.val
      then .process else .replyAck := by
  obtain ⟨_, lifted, value⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec row.incarnation.send.una w same.una_lim)
  obtain rfl := Library.ok_inj (lift.symm.trans lifted)
  have cycle := same.iss_lo
  rw [seq.CYCLE_val] at cycle
  have := same.iss_le_una; have := same.una_le_max; have := same.flight; have := same.max_window
  have low : TcpEffect.ackLow row = max (row.incarnation.send.una.val - row.incarnation.send.max_window.val)
      (row.incarnation.send.iss.val + 1) := by
    simp only [TcpEffect.ackLow, TcpEffect.isSynReceived_iff, same.state, ↓reduceIte]
  rw [value, same.nxt]
  refine TcpLayerArrive.ackAction_sync _ _ _ _ _ _ ?_ (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by scalar_tac)
  apply UInt32.toNat_inj.mp
  simp only [ackCheckUna, ackReach, tcpLocalConfigOf, Option.getD_none, same.synchronized, same.synAcked, same.una,
    same.maxWnd, same.acked, beq_self_eq_true, Bool.true_and, Bool.or_true, Bool.and_true, ↓reduceIte, low]
  by_cases synAcked : row.incarnation.send.iss.val < row.incarnation.send.una.val
  · simp only [synAcked, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, UInt32.toNat_sub,
      TcpLayerArrive.ofNat32]
    omega
  · simp only [synAcked, decide_false, Bool.not_false, ↓reduceIte, UInt32.toNat_sub, UInt32.toNat_add,
      TcpLayerArrive.ofNat32, UInt32.toNat_one]
    omega

end TcpLayerAckReach
