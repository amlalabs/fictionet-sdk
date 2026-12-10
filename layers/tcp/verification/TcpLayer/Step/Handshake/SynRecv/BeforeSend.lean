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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Ack
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeSynRecvClassifyAck

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvBeforeSend

variable {cookieKey : Option TcpCookieKey}

/-- Before the local SYN is sent, an ACK outside the native range is dropped
with an ACK owed. An ACK inside the range produces the native reset reply. -/
def beforeSendAck {B E : Type} (row : conn.Conn B E) (segment : arrive.Seg) (ack : U64) :
    arrive.Step × conn.Conn B E :=
  if row.incarnation.send.una.val - row.incarnation.send.max_window.val ≤ ack.val ∧ ack.val ≤ row.incarnation.send.una.val then
    (.Reset (.Reset segment.ack), row)
  else
    (.Drop, TcpEffect.dropBadAckRow row segment)

/-- The ACK stage completes before any local SYN was sent, using the actual
lifted wire ACK. No ACK can advance SND.UNA while SND.MAX equals SND.ISS. -/
theorem arrive_ack_before_send_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (segment : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8)
    (state : row.incarnation.state = .SynReceived) (una : row.incarnation.send.una = row.incarnation.send.iss)
    (unsent : row.incarnation.send.max.val = row.incarnation.send.iss.val)
    (sendLimit : row.incarnation.send.una.val < 2 ^ 62) (recvLimit : row.incarnation.recv.next.val < 2 ^ 62)
    (shift : row.incarnation.agreed.send_shift.val ≤ 14) :
    ∃ ack, seq.lift_seq row.incarnation.send.una segment.ack = ok ack ∧
      arrive.Conn.arrive_ack_with bR bM eR eM row segment sack sackLen =
        ok (beforeSendAck row segment ack) := by
  have edge : row.incarnation.send.max.val = row.incarnation.send.una.val := by rw [una, unsent]
  obtain ⟨ack, lifted, drop, reset, _⟩ :=
    arrive_ack_with_syn_recv_spec bR bM eR eM row segment sack sackLen
      state sendLimit recvLimit shift
  refine ⟨ack, lifted, ?_⟩
  unfold beforeSendAck
  split
  · rename_i inside
    exact reset (TcpEffect.AckInside.of_window_unacked una inside.1 (by rw [edge]; exact inside.2))
      inside.2
  · rename_i outside
    exact drop (fun h => outside ⟨h.window_low, by have := h.high; omega⟩)

theorem beforeSendAck_ne_go {B E : Type} (row final : conn.Conn B E)
    (segment : arrive.Seg) (ack : U64) :
    beforeSendAck row segment ack ≠ (.Go, final) := by
  unfold beforeSendAck
  split <;> intro same <;> cases same

variable {M Bf Rn Rw Ow : Type}

/-- Partition the selected SYN-RECEIVED slot by the sender edge. The unsent
case returns the concrete ACK equation at the stepped row clock. -/
theorem syn_received_slot_ack_partition
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (TcpProtoSpec.HostForm.Inc Msg)}
    {log : List (CallsEv Msg)} {slot : Usize} {row : conn.Conn Bf Rn}
    (rows : RowsInv mem laws config key cookieKey s cs log) (selected : SlotSome mem s slot row)
    (state : row.incarnation.state = .SynReceived) (now : U64) (segment : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) :
    row.incarnation.send.iss.val < row.incarnation.send.max.val ∨
      row.incarnation.send.max.val = row.incarnation.send.iss.val ∧
      ∃ ack, seq.lift_seq row.incarnation.send.una segment.ack = ok ack ∧
        arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := now } segment sack sackLen =
            ok (beforeSendAck { row with now := now } segment ack) := by
  have fourTuple : HasFourTuple row.incarnation.state := by rw [state]; trivial
  have una := (rows.syn_una_iss_sync slot row selected fourTuple).1 (Or.inr state)
  have bounds := (rows.slot_wf slot row selected).connected
  obtain ⟨_, issUna, unaNext, nextMax, maxLimit, _, _, _, shift, _, _, _, nextEdge,
    _, _, edgeLimit, _⟩ := bounds fourTuple
  change row.incarnation.send.iss.val ≤ row.incarnation.send.una.val at issUna
  change row.incarnation.send.una.val ≤ row.incarnation.send.next.val at unaNext
  change row.incarnation.send.next.val ≤ row.incarnation.send.max.val at nextMax
  change row.incarnation.send.max.val < seq.LIMIT.val at maxLimit
  change row.incarnation.recv.next.val ≤ row.incarnation.recv.edge.val at nextEdge
  change row.incarnation.recv.edge.val < seq.LIMIT.val - 1 at edgeLimit
  by_cases sent : row.incarnation.send.iss.val < row.incarnation.send.max.val
  · exact Or.inl sent
  · have unsent : row.incarnation.send.max.val = row.incarnation.send.iss.val := by omega
    have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
    rw [limit] at maxLimit edgeLimit
    exact Or.inr ⟨unsent, arrive_ack_before_send_spec _ _ _ _
      { row with now := now } segment sack sackLen state una unsent
      (by change row.incarnation.send.una.val < 2 ^ 62; omega)
      (by change row.incarnation.recv.next.val < 2 ^ 62; omega) shift⟩

#print axioms arrive_ack_before_send_spec
#print axioms beforeSendAck_ne_go
#print axioms syn_received_slot_ack_partition

end TcpLayerTopHandshakeSynRecvBeforeSend
