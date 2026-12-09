import FictionetLayerTcp.Groups.output_Plan
import FictionetLayerTcp.Groups.arrive_ACK
import FictionetLayerTcp.Groups.arrive_FIN
import TcpLayer.Effect.Arrive.RetransmissionAllowed
import TcpLayer.Effect.Conn.SendingDataEnd
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}

/-- `SYN` and `FIN` flag bits present in `plan.flags`. -/
def sentSynFin (plan : output.Plan) : U8 := plan.flags &&& (arrive.SYN ||| arrive.FIN)

/-- Congestion and ECN fields committed when a SYN-ACK goes on the wire.
The first crossed SYN-ACK can reuse the sequence of our original SYN. -/
def sentSynAckFields {B E : Type} (row : conn.Conn B E) (seqNo prevMax : U64) :
    U64 × U64 :=
  let inc := row.incarnation
  if seqNo < prevMax ∧ inc.send_cold.first_syn_ack ≠ .Owed then
    (lesser inc.congestion.cwnd inc.congestion.mss, greater inc.ecn.reduced_until (TcpLayerTier1.eceDataEnd inc.send))
  else (inc.congestion.cwnd, inc.ecn.reduced_until)

/-- Read the actual send branch after the sequence fields have advanced and before
the first SYN-ACK flag is cleared. -/
theorem sentSynAckFields_eq {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (seqNo prevMax : U64) :
    (if seqNo < prevMax then do
      let first ← arrive.Conn.first_syn_ack_owed bR bM eR eM row
      if first then ok (row.incarnation.congestion, row.incarnation.ecn) else
        let cwnd ← seq.min64 row.incarnation.congestion.cwnd row.incarnation.congestion.mss
        let dataEnd ← conn.Sending.data_end row.incarnation.send
        let reduced ← seq.max64 row.incarnation.ecn.reduced_until dataEnd
        ok ({ row.incarnation.congestion with cwnd }, { row.incarnation.ecn with reduced_until := reduced })
     else ok (row.incarnation.congestion, row.incarnation.ecn)) =
        ok ({ row.incarnation.congestion with cwnd := (sentSynAckFields row seqNo prevMax).1 },
          { row.incarnation.ecn with reduced_until := (sentSynAckFields row seqNo prevMax).2 }) := by
  by_cases rewind : seqNo < prevMax
  · by_cases first : row.incarnation.send_cold.first_syn_ack = .Owed <;>
      simp [sentSynAckFields, rewind, first, TcpLayerRetransAllowed.first_syn_ack_owed_eq,
        min64_eq, TcpLayerTier1.eceDataEnd_read, max64_eq, bind_ok]
  · simp [sentSynAckFields, rewind]

/-- Congestion window and ECN boundary at the ACK stage for this plan.
The translated data end uses the send row after its maximum and FIN have advanced. -/
def sentHandshakeFields (row : conn.Conn B E) (plan : output.Plan) (prevMax : U64) (sent : conn.Sending) :
    U64 × U64 :=
  if (plan.flags &&& arrive.ACK) ≠ 0#u8 ∧ (sentSynFin plan &&& arrive.SYN) ≠ 0#u8 then
    sentSynAckFields { row with incarnation := { row.incarnation with send := sent } } plan.seq prevMax
  else (row.incarnation.congestion.cwnd, row.incarnation.ecn.reduced_until)

/-- Both congestion fields change on the same committed handshake retransmission. -/
theorem sentHandshakeFields_eq (row : conn.Conn B E) (plan : output.Plan) (prevMax : U64)
    (sent : conn.Sending) :
    sentHandshakeFields row plan prevMax sent =
      if (plan.flags &&& arrive.ACK) ≠ 0#u8 ∧ (sentSynFin plan &&& arrive.SYN) ≠ 0#u8 ∧
        plan.seq < prevMax ∧ row.incarnation.send_cold.first_syn_ack ≠ .Owed then
        (lesser row.incarnation.congestion.cwnd row.incarnation.congestion.mss,
         greater row.incarnation.ecn.reduced_until (TcpLayerTier1.eceDataEnd sent))
      else (row.incarnation.congestion.cwnd, row.incarnation.ecn.reduced_until) := by
  unfold sentHandshakeFields
  by_cases bits : (plan.flags &&& arrive.ACK) ≠ 0#u8 ∧ (sentSynFin plan &&& arrive.SYN) ≠ 0#u8
  · simp [bits, sentSynAckFields]
  · rw [ite_eq_right bits, ite_eq_right (fun h => bits ⟨h.1, h.2.1⟩)]

theorem sentHandshakeFields_cases (row : conn.Conn B E) (plan : output.Plan) (prevMax : U64)
    (sent : conn.Sending) :
    sentHandshakeFields row plan prevMax sent = (row.incarnation.congestion.cwnd, row.incarnation.ecn.reduced_until) ∨
    ((plan.flags &&& arrive.ACK) ≠ 0#u8 ∧ (sentSynFin plan &&& arrive.SYN) ≠ 0#u8 ∧ plan.seq < prevMax ∧
      sentHandshakeFields row plan prevMax sent = (lesser row.incarnation.congestion.cwnd row.incarnation.congestion.mss,
        greater row.incarnation.ecn.reduced_until (TcpLayerTier1.eceDataEnd sent))) := by
  rw [sentHandshakeFields_eq]
  split
  · rename_i cap
    exact .inr ⟨cap.1, cap.2.1, cap.2.2.1, rfl⟩
  · exact .inl rfl

theorem sentHandshakeFields_cwnd_le (row : conn.Conn B E) (plan : output.Plan) (prevMax : U64)
    (sent : conn.Sending) : (sentHandshakeFields row plan prevMax sent).1.val ≤ row.incarnation.congestion.cwnd.val := by
  rcases sentHandshakeFields_cases row plan prevMax sent with same | ⟨_, _, _, cap⟩
  · rw [same]
  · rw [cap, lesser_val]; exact Nat.min_le_left _ _

theorem sentHandshakeFields_retry (row : conn.Conn B E) (plan : output.Plan) (prevMax : U64)
    (sent : conn.Sending) (ack : (plan.flags &&& arrive.ACK) ≠ 0#u8)
    (syn : (sentSynFin plan &&& arrive.SYN) ≠ 0#u8) (below : plan.seq < prevMax)
    (prior : row.incarnation.send_cold.first_syn_ack ≠ .Owed) :
    (sentHandshakeFields row plan prevMax sent).1.val ≤ row.incarnation.congestion.mss.val := by
  simp [sentHandshakeFields_eq, ack, syn, below, prior, lesser_val]

/-- A window of at least one SMSS stays at least one SMSS: the cap is one SMSS. -/
theorem sentHandshakeFields_mss_le (row : conn.Conn B E) (plan : output.Plan) (prevMax : U64)
    (sent : conn.Sending)
    (floor : row.incarnation.congestion.mss.val ≤ row.incarnation.congestion.cwnd.val) :
    row.incarnation.congestion.mss.val ≤ (sentHandshakeFields row plan prevMax sent).1.val := by
  rcases sentHandshakeFields_cases row plan prevMax sent with same | ⟨_, _, _, cap⟩
  · rw [same]; exact floor
  · rw [cap, lesser_val]; exact Nat.le_min.mpr ⟨floor, Nat.le_refl _⟩

/-- The handshake fields read the row's congestion window and SMSS, its ECN
boundary and its first-SYN,ACK mark, and the send row passed in. -/
theorem sentHandshakeFields_congr {row row' : conn.Conn B E} (plan : output.Plan) (prevMax : U64)
    {sent sent' : conn.Sending}
    (cong : row'.incarnation.congestion = row.incarnation.congestion)
    (ecn : row'.incarnation.ecn = row.incarnation.ecn)
    (first : row'.incarnation.send_cold.first_syn_ack = row.incarnation.send_cold.first_syn_ack)
    (same : sent' = sent) :
    sentHandshakeFields row' plan prevMax sent' = sentHandshakeFields row plan prevMax sent := by
  subst same
  rw [sentHandshakeFields_eq, sentHandshakeFields_eq, cong, ecn, first]

/-- A segment that is not a repeated SYN,ACK keeps the congestion window and the
ECN boundary. -/
theorem sentHandshakeFields_ordinary (row : conn.Conn B E) (plan : output.Plan) (prevMax : U64)
    (sent : conn.Sending)
    (ordinary : ¬ ((plan.flags &&& arrive.ACK) ≠ 0#u8 ∧ (sentSynFin plan &&& arrive.SYN) ≠ 0#u8 ∧
      plan.seq < prevMax ∧ row.incarnation.send_cold.first_syn_ack ≠ .Owed)) :
    sentHandshakeFields row plan prevMax sent =
      (row.incarnation.congestion.cwnd, row.incarnation.ecn.reduced_until) := by
  rw [sentHandshakeFields_eq, ite_eq_right ordinary]

end TcpEffect
