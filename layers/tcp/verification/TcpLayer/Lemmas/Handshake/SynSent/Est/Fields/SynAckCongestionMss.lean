import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Effect.Congestion.Opened

/-! # The SMSS of the row a `<SYN,ACK>` establishes

SYN-SENT opens the congestion state with the send MSS it agrees
(`Congestion::opened(send_mss, …)`, arrive.rs), and neither the RTO's one-segment
window nor HyStart++'s state changes the SMSS: the row's SMSS is its send MSS.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentEstFields

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

theorem synAck_congestion_mss {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg : congestion.Congestion}
    {rtt : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn Bf Rn}
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg rtt kact row) :
    row.congestion.mss = row.agreed.send_mss := by
  have hsm : row.incarnation.agreed.send_mss = smss := by
    rw [h.agreed]; exact (synAckAgreed_fields _ _ _).1
  obtain ⟨iw, -, hcg⟩ := TcpEffect.Congestion.opened_state h.opened
  have hcm : row.incarnation.congestion.mss = cg.mss := by
    rw [h.congestion]; split <;> rfl
  show row.incarnation.congestion.mss = row.incarnation.agreed.send_mss
  rw [hcm, hsm, hcg] <;> rfl

end

end TcpLayerTopHandshakeSynSentEstFields
