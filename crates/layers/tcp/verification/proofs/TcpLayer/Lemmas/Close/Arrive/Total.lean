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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveTextReturnsWithHeldFin
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSyncSpec
open TcpLayerTopHandshakeSynRecvEndNextDefs TcpLayerTopDataArriveText

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveTotal

variable {M B E Rw Ow : Type} {mem : memory.Memory M B E Rw Ow}
  {laws : TcpStorageLaws mem} {config : RowPlaces} {last : Option (Inc Msg)}
  {l : List (CallsEv Msg)} {nm : Nat}

/-- States routed through the ordinary synchronized ACK stage. -/
def SyncState (state : conn.State) : Prop :=
  state = .Established ∨ state = .FinWait1 ∨ state = .FinWait2 ∨
  state = .CloseWait ∨ state = .Closing ∨ state = .LastAck

theorem SyncState.connected {state : conn.State} (sync : SyncState state) : HasFourTuple state := by
  rcases sync with h | h | h | h | h | h <;> simp [HasFourTuple, h]

theorem SyncState.not_syn {state : conn.State} (sync : SyncState state) : state ≠ .SynReceived := by
  rcases sync with h | h | h | h | h | h <;> simp [h]

theorem SyncState.held {row : conn.Conn B E} (sync : SyncState row.state) : ¬ LetGo row := by
  rcases sync with is | is | is | is | is | is <;> exact LetGo.not_of_state is

/-- On Go the ACK step preserves the receive sequence state and stays past the handshake. -/
theorem sync_ack_text_input
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8)
    (state : SyncState c.state)
    (wf : SlotWf deviceMtu laws config last l nm c)
    (sound : ColdMaskSound c) :
    ∃ step next, arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c seg sack sackLen = ok (step, next) ∧
      (∀ reply, step ≠ .Reset reply) ∧
      (step = .Go → next.recv = c.recv ∧ next.state ≠ .SynReceived) := by
  unfold SlotWf at wf
  have ring := wf.send_wf state.held
  have board := wf.sack_board
  have bounds := wf.connected
  obtain ⟨iss, issUna, unaNext, nextMax, maxLimit, span, _, _, shift, _, _, _, recvEdge,
    _, _, edgeLimit, rttConfig, rtt, _, _, _, _, _, _, _, congestion, _⟩ := bounds state.connected
  have unaMax := unaNext.trans nextMax
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have unaLim := unaMax.trans_lt maxLimit
  have issLim := issUna.trans_lt unaLim
  have recvLim : c.recv.next.val < seq.LIMIT.val := by omega
  obtain ⟨ack, step, next, run, _, outside, inside⟩ :=
    arrive_ack_with_sync_total_spec _ _ _ _ (bufLaw laws) (runsLaw laws) c seg sack sackLen state
      sound ring wf.flight.planning board iss issLim issUna unaMax
      (Nat.le_of_lt maxLimit) unaLim recvLim shift congestion rttConfig rtt flight
  refine ⟨step, next, run, ?_⟩
  by_cases range : TcpEffect.AckInside c ack
  · have recv := (inside range).recv_kept
    have transition := (inside range).fin_transition
    cases fin : (match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false)
    · obtain ⟨go, same, _⟩ := transition.1 fin
      rw [go]
      refine ⟨fun _ => arrive.Step.noConfusion, fun _ => ⟨recv, ?_⟩⟩
      rw [same]
      rcases state with st | st | st | st | st | st <;> simp [st]
    · obtain ⟨wait, closing, last, other⟩ := transition.2 fin
      have stay := fun (notWait : c.state ≠ .FinWait1) (notClosing : c.state ≠ .Closing)
          (notLast : c.state ≠ .LastAck) =>
        let result := other notWait notClosing notLast
        And.intro result.1 result.2.1
      rcases state with st | st | st | st | st | st
      · obtain ⟨go, same⟩ := stay (by simp [st]) (by simp [st]) (by simp [st])
        rw [go]
        exact ⟨fun _ => arrive.Step.noConfusion,
          fun _ => ⟨recv, by simp [st, same]⟩⟩
      · obtain ⟨go, nextState, _⟩ := wait st
        rw [go]
        exact ⟨fun _ => arrive.Step.noConfusion,
          fun _ => ⟨recv, by simp [nextState]⟩⟩
      · obtain ⟨go, same⟩ := stay (by simp [st]) (by simp [st]) (by simp [st])
        rw [go]
        exact ⟨fun _ => arrive.Step.noConfusion,
          fun _ => ⟨recv, by simp [st, same]⟩⟩
      · obtain ⟨go, same⟩ := stay (by simp [st]) (by simp [st]) (by simp [st])
        rw [go]
        exact ⟨fun _ => arrive.Step.noConfusion,
          fun _ => ⟨recv, by simp [st, same]⟩⟩
      · obtain ⟨go, nextState, _⟩ := closing st
        rw [go]
        exact ⟨fun _ => arrive.Step.noConfusion, fun _ => ⟨recv, by simp [nextState]⟩⟩
      · rw [(last st).1]
        exact ⟨fun _ => arrive.Step.noConfusion, fun h => arrive.Step.noConfusion h⟩
  · have drop := (outside range).1
    constructor
    · intro reply reset
      rw [drop] at reset
      cases reset
    · intro go
      rw [drop] at go
      cases go

/-- The general receive path completes on a synchronized row, including queued FINs. -/
theorem arrive_open_general_with_sync_total_spec
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) (ce : Bool)
    (state : SyncState c.state) (wf : SlotWf deviceMtu laws config last l nm c) (sound : ColdMaskSound c)
    (fit : seg.at.val + seg.text.val ≤ bytes.length) (text : seg.text.val ≤ 65535) :
    ∃ next, arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c seg bytes sack sackLen ce = ok (.None, next) := by
  have slots := wf
  unfold SlotWf at slots
  have ring := slots.recv_wf state.held
  have held := slots.early_runs
  have connected := slots.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, irsFloor, irsNext, nextEdge, window, _, edgeLimit, _⟩ :=
    connected state.connected
  have cyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have recvFloor : 4294967296 ≤ c.recv.next.val := by rw [← cyc]; exact irsFloor.trans irsNext
  have recvLimit : c.recv.next.val < seq.LIMIT.val := by omega
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have early := TcpLayerSackInv.runsInv_mono held (Nat.le_refl _) (Nat.min_le_right _ _)
  obtain ⟨_, _, next, receive, _⟩ :=
    arrive_open_general_with_sync_spec _ _ _ _ c seg bytes sack sackLen ce
      state.not_syn recvFloor recvLimit window text (by
        intro _ _ _
        obtain ⟨step, ackRow, ack, noReset, onGo⟩ := sync_ack_text_input c seg sack sackLen state wf sound
        refine ⟨step, ackRow, ack, noReset _, noReset, ?_⟩
        intro go
        obtain ⟨ackRecv, ackState⟩ := onGo go
        have ackLimit : ackRow.incarnation.recv.next.val < seq.LIMIT.val :=
          (congrArg (fun r : conn.Receiving => r.next.val) ackRecv).symm ▸ recvLimit
        refine ⟨ackLimit, ?_⟩
        intro row rowState rowRecv _ _ _ _ rowBuffer rowEarly _
        have recv : row.recv = c.recv := rowRecv.trans ackRecv
        have accepted : arrive.Conn.arrive_ack_with _ _ _ _ c seg sack sackLen = ok (.Go, ackRow) :=
          go ▸ ack
        obtain ⟨ackBuffer, ackEarly⟩ :=
          TcpLayerArrive.arrive_ack_with_go_receive_storage
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            c ackRow seg sack sackLen accepted
        exact arrive_text_returns_with_held_fin (bufLaw laws) (runsLaw laws) row seg bytes
          (fun bad => ackState (rowState.symm.trans bad))
          (by rw [recv]; exact edge)
          (by rw [rowBuffer, ackBuffer]; exact ring)
          (by rw [rowEarly, ackEarly, rowBuffer, ackBuffer, recv]; exact early)
          (by rw [recv]; exact nextEdge) fit (by omega))
  exact ⟨next, receive⟩

/-- Synchronized open receive through the general path when header prediction is inapplicable. -/
theorem arrive_open_with_sync_general_total_spec
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (ce twOffers : Bool)
    (state : SyncState c.state) (wf : SlotWf deviceMtu laws config last l nm c) (sound : ColdMaskSound c)
    (general : c.state ≠ .Established ∨ ((seg.flags &&& arrive.FIN) != 0#u8) = true)
    (fit : seg.at.val + seg.text.val ≤ bytes.length) (text : seg.text.val ≤ 65535) :
    ∃ next, arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c decoded seg bytes ce twOffers = ok (.None, next) := by
  have notTimeWait : c.state ≠ .TimeWait := by
    rcases state with st | st | st | st | st | st <;> simp [st]
  have noReopen := TcpLayerTier1.timeWaitDonorDiscards_of_scope_false (offers := twOffers)
    (TcpLayerTopCloseArriveSpec.reopenTwScope_false_of_state c seg notTimeWait)
  have route := arrive_open_with_reduce_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c decoded seg bytes ce twOffers noReopen general state.not_syn
  dsimp only at route
  rw [route]
  exact arrive_open_general_with_sync_total_spec c seg bytes _ _ _ state wf sound fit text

#print axioms sync_ack_text_input
#print axioms arrive_open_general_with_sync_total_spec
#print axioms arrive_open_with_sync_general_total_spec

end TcpLayerTopCloseArriveTotal
