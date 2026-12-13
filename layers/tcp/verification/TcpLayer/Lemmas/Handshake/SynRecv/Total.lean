import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants

/-! # Total receive on a SYN-RECEIVED slot -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvEndNextDefs
open TcpLayerTopHandshakeSynRecvOpen
open TcpLayerTopHandshakeSynRecvClassifyAck (synAckedRow synAckedRow_state)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvTotal

/-- The connected slot and the selected segment supply the native receive
bounds. The in-range advancing ACK runs on the row that completed the SYN. -/
theorem arrive_open_with_syn_received_total_spec {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (ce twOffers : Bool)
    (state : c.incarnation.state = .SynReceived)
    (wf : SlotWf deviceMtu laws config last l nm c)
    (fit : seg.at.val + seg.text.val ≤ bytes.length) (text : seg.text.val ≤ 65535) :
    ∃ reply next, arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c decoded seg bytes ce twOffers = ok (reply, next) := by
  have connected : HasFourTuple c.state := by rw [show c.state = .SynReceived from state]; trivial
  unfold SlotWf at wf
  have ring := wf.recv_ring
  have sendRing := wf.send_ring
  have board := wf.sack_board
  have early := wf.early_runs
  have hConnected := wf.connected
  obtain ⟨issCycle, issUna, unaNxt, nxtMax, maxLimit, span, _, _, shift, _, recvCycle, irsNxt,
    nxtEdge, window, _, edgeLimit, rttConfig, rtt, _, _, _, _, _, _, _, congestion, _⟩ :=
    hConnected connected
  have cycle : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have lower : 4294967296 ≤ c.recv.next.val := by
    rw [← cycle]
    exact recvCycle.trans irsNxt
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  have unaLimit := unaNxt.trans_lt (nxtMax.trans_lt maxLimit)
  have issLimit := issUna.trans_lt unaLimit
  have earlyBuf := TcpLayerSackInv.runsInv_mono early (Nat.le_refl _) (Nat.min_le_right _ _)
  apply arrive_open_syn_received_returns_of_accept_ack
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) (runsLaw laws)
    c decoded seg bytes ce twOffers state lower recvLimit issLimit unaLimit shift window edge
    nxtEdge ring earlyBuf fit text
  intro sack sackLen w mw wl1 ack cm _ _ advancing ackMax mask
  let opened := synAckedRow c w mw wl1 ack cm
  have openedState : opened.state = .Established ∨ opened.state = .FinWait1 :=
    synAckedRow_state c w mw wl1 ack cm
  have flight : opened.send.max.val - opened.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    change c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits
    apply (span_of_room span).trans_lt
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  exact TcpLayerTopCloseArriveAckSyncSpec.accept_ack_after_syn_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) (runsLaw laws) opened seg sack sackLen ack advancing ackMax openedState mask
    sendRing (FlightSlotWf.planning (row := opened) wf.flight) board issCycle issUna maxLimit recvLimit shift congestion rttConfig rtt flight

#print axioms arrive_open_with_syn_received_total_spec

end TcpLayerTopHandshakeSynRecvTotal
