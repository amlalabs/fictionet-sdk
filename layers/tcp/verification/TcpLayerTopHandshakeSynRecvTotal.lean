import TcpLayerTopHandshakeSynRecvOpen
import TcpLayerTopHandshakeSynRecvEndNextDefs

/-! # Total receive on a SYN-RECEIVED slot -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvEndNextDefs
open TcpLayerTopHandshakeSynRecvOpen
open TcpLayerTopHandshakeSynRecvClassifyAck (synAckedRow)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvTotal

/-- The connected slot and the selected segment supply the native receive
bounds. The in-range advancing ACK runs on the row that completed the SYN. -/
theorem arrive_open_with_syn_received_total_spec {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now : U64)
    (state : c.incarnation.state = .SynReceived)
    (wf : SlotWf laws config last l nm c)
    (fit : seg.at.val + seg.text.val ≤ bytes.length) (text : seg.text.val ≤ 65535)
    (accept :
      ∀ (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8)
        (w mw wl1 ack : U64) (cm : U8),
        w.val = seg.window.val * 2 ^ c.incarnation.agreed.send_shift.val →
        mw.val = max c.incarnation.send.max_window.val w.val →
        c.incarnation.send.una.val < ack.val → ack.val ≤ c.incarnation.send.max.val →
        ColdMaskSound (synAckedRow c w mw wl1 ack cm) →
        ∃ step next,
          arrive.Conn.accept_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst (synAckedRow c w mw wl1 ack cm) seg sack len ack =
              ok (step, next) ∧
          (step = .Go → ColdMaskSound next ∧
            next.incarnation.recv = c.incarnation.recv ∧ next.incarnation.state ≠ .SynReceived)) :
    ∃ reply next, arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c decoded seg bytes ends ce now = ok (reply, next) := by
  have connected : HasFourTuple c.state := by rw [show c.state = .SynReceived from state]; trivial
  unfold SlotWf at wf
  obtain ⟨ring, _, _, _, _, _, _, early, _, _, _, _, _, _, _, hConnected⟩ := wf
  obtain ⟨_, issUna, unaNxt, nxtMax, maxLimit, _, _, _, shift, _, recvCycle, irsNxt, nxtEdge, window,
    _, edgeLimit, _⟩ := hConnected connected
  have cycle : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; decide
  have lower : 4294967296 ≤ c.recv.next.val := by
    rw [← cycle]
    exact recvCycle.trans irsNxt
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  have unaLimit := unaNxt.trans_lt (nxtMax.trans_lt maxLimit)
  have issLimit := issUna.trans_lt unaLimit
  have earlyBuf := TcpLayerSackInv.runsInv_mono early (Nat.le_refl _) (Nat.min_le_right _ _)
  exact arrive_open_syn_received_returns_of_accept_ack
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) (runsLaw laws)
    c decoded seg bytes ends ce now state lower recvLimit issLimit unaLimit shift window edge
    nxtEdge ring earlyBuf fit text accept

#print axioms arrive_open_with_syn_received_total_spec

end TcpLayerTopHandshakeSynRecvTotal
