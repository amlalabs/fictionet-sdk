import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.Step
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # SYN-SENT `<SYN,ACK>` to ESTABLISHED: the row match through the step frame

`TcpLayerTopHandshakeSynSentEstStep.synAck_rowMatchesInc` takes the parts of
the row the SYN,ACK steps keep (every part outside `synAckTextChanged`), the
log reads the swapped `Agreed` keeps, our acknowledged SYN, and the 31 fields
`synAckNeeds_bare` lists.

* `synAck_parts_kept`: the kept parts, from `SynAckRowFacts`.
* `synAck_acked`: ISS < SND.UNA <= SND.MAX for the row an acceptable ACK
  leaves (RFC 9293 section 3.10.7.3: SND.UNA advances to SEG.ACK, which is
  above ISS and at most SND.NXT).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopHandshakeSynSentEstFacts

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstMatch

/-- Every part outside `synAckTextChanged` is the SYN-SENT row's. -/
theorem synAck_parts_kept {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg : congestion.Congestion}
    {rtt : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn B E}
    (h : SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack irs nxt ours smss cg rtt kact row) :
    ∀ p, p ∉ TcpLayerTopHandshakeSynSentEstStep.synAckTextChanged → p.Same c row := by
  intro p hp
  cases p <;> try (exact absurd (by decide) hp)
  case probeAt =>
    show row.incarnation.retrans.probe_at = c.incarnation.retrans.probe_at
    rw [h.retrans]
  case listenerPort => exact h.listener_port
  case recvColdInvalidAck =>
    show row.incarnation.recv_cold.invalid_ack_at = c.incarnation.recv_cold.invalid_ack_at
    simpa using congrArg conn.RecvCold.invalid_ack_at h.recv_cold_rest
  all_goals
    simp only [Part.Same, conn.Conn.ends, conn.Conn.opened, conn.Conn.ecn, conn.Conn.send,
      conn.Conn.send_cold, conn.Conn.nagle, conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms,
      conn.Conn.cc, conn.Conn.tos, conn.Conn.hop_limit, conn.Conn.idle, conn.Conn.probe_answered,
      conn.Conn.outstanding_since, conn.Conn.offer_timestamps, TcpLayerUser.connSynTimestampOffer,
      h.ends, h.bound, h.orphaned, h.ended, h.now, h.opened_by, h.reopen, h.ecn, h.send, h.send_buffer, h.send_cold,
      h.settings, h.cc, h.idle, h.probe_answered, h.outstanding_since, h.resend, Nat.le_refl, and_self]

/-- The acceptable ACK of a SYN-SENT row whose SYN is the only octet sent
acknowledges it: ISS < SND.UNA <= SND.MAX. -/
theorem synAck_acked {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg : congestion.Congestion}
    {rtt : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn B E}
    (h : SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack irs nxt ours smss cg rtt kact row)
    (good : ((ack <= c.incarnation.send.iss) || (ack > c.incarnation.send.max)) = false) :
    row.send.iss.val < row.send.una.val ∧ row.send.una.val ≤ row.send.max.val := by
  have hs := h.send
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at good
  have h1 : c.incarnation.send.iss.val < ack.val := Nat.lt_of_not_le good.1
  have h2 : ack.val ≤ c.incarnation.send.max.val := Nat.le_of_not_lt good.2
  show row.incarnation.send.iss.val < row.incarnation.send.una.val ∧
    row.incarnation.send.una.val ≤ row.incarnation.send.max.val
  rw [hs]
  exact ⟨h1, h2⟩

end TcpLayerTopHandshakeSynSentEstMatch

#print axioms TcpLayerTopHandshakeSynSentEstMatch.synAck_parts_kept
#print axioms TcpLayerTopHandshakeSynSentEstMatch.synAck_acked
