import TcpLayerTopCloseArriveTotal
import TcpLayerTopCloseArriveWalk
import TcpLayerTopHandshakeSynRecvClassifyEnv
import TcpLayerTopHandshakeSynRecvOpen

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopCloseArriveTotal
open TcpLayerTopHandshakeSynRecvClassifyAck TcpLayerTopHandshakeSynRecvClassifyEnv

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvTotal

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The SYN-RECEIVED ACK stage is total. Only the advancing ACK can enter
the text stage, and its actual row is ready for the ordinary receive bounds. -/
theorem syn_received_ack_text_input
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8)
    (state : c.state = .SynReceived)
    (wf : TcpLayerTopDataTake.OpenRowWf lwB lwE { c with state := .Established }) :
    ∃ step next,
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sackLen = ok (step, next) ∧
      (step = .Go → ColdMaskSound next ∧ next.recv = c.recv ∧
        (TextReceiving next.state ∨ next.state = .CloseWait ∨ next.state = .Closing ∨
          next.state = .LastAck ∨ next.state = .TimeWait)) := by
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  have unaBound : c.send.una.val < 2 ^ 62 := by
    rw [← limit]
    exact Nat.lt_of_le_of_lt (Nat.le_trans wf.send_una_nxt wf.send_nxt_max) wf.send_max_lim
  have recvBound : c.recv.next.val < 2 ^ 62 := by rw [← limit]; exact wf.recv_nxt_lim
  obtain ⟨ack, _, outside, replyReset, advance⟩ :=
    arrive_ack_with_syn_recv_spec iR iM eR eM c seg sack sackLen state
      unaBound recvBound wf.send_shift
  by_cases range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val
  · by_cases newAck : c.send.una.val < ack.val
    · obtain ⟨w, mw, wl1, cm, window, maxWindow, _, _, sound, run⟩ :=
        advance range.1 range.2 newAck
      let opened := synAckedRow c w mw wl1 ack cm
      have sndShift : c.agreed.send_shift.val ≤ 14 := wf.send_shift
      have wn : seg.window.val ≤ 65535 := by scalar_tac
      have power : 2 ^ c.agreed.send_shift.val ≤ 2 ^ (14 : Nat) :=
        Nat.pow_le_pow_right (by decide) sndShift
      have wBound : w.val ≤ 1073725440 := by
        rw [window]
        exact Nat.mul_le_mul wn power
      have mwBound : mw.val ≤ 1073725440 := by
        rw [maxWindow]
        exact max_le wf.send_max_win wBound
      have openedWf := openRowWf_synAcked wf w mw wl1 ack cm wBound mwBound sound
      have openedPhase : SyncState opened.state := by
        rcases synAckedRow_state c w mw wl1 ack cm with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      have shape : TcpLayerTopDataTake.OpenRowWf lwB lwE { opened with state := .Established } :=
        { openedWf with open_state := True.intro }
      obtain ⟨step, next, ackRun, _, onGo⟩ :=
        sync_ack_text_input lwB lwE opened seg sack sackLen openedPhase shape sound
      refine ⟨step, next, run.trans ackRun, ?_⟩
      intro go
      obtain ⟨soundNext, recv, phase⟩ := onGo go
      exact ⟨soundNext, recv, phase.imp And.left id⟩
    · refine ⟨.Reset (.Reset seg.ack), c, replyReset range.1 range.2 (by omega), ?_⟩
      intro go
      cases go
  · refine ⟨.Drop, { c with ack_owed := true }, outside (by omega), ?_⟩
    intro go
    cases go

#print axioms syn_received_ack_text_input

private theorem syn_received_syn_input (c : conn.Conn B E) (seg : arrive.Seg)
    (state : c.state = .SynReceived) (bounded : c.recv.next.val < 2 ^ 62) :
    ∃ handled row, arrive.Conn.arrive_open_syn iR iM eR eM c seg = ok (handled, row) ∧
      (handled = false → row = c) := by
  obtain ⟨pos, _, saved, passive, active⟩ :=
    arrive_open_syn_syn_recv_spec iR iM eR eM c seg state bounded
  by_cases restored : c.reopen.from_tw = true ∧ c.reopen.saved.active = true
  · obtain ⟨handled, ignored⟩ := saved restored.1 restored.2
    by_cases forward : c.recv.next.val ≤ pos.val
    · obtain ⟨row, _, run⟩ := handled forward
      exact ⟨true, row, run, fun h => by cases h⟩
    · exact ⟨false, c, ignored (by omega), fun _ => rfl⟩
  · cases opened : c.opened
    · obtain ⟨row, _, run⟩ := active restored opened
      exact ⟨true, _, run, fun h => by cases h⟩
    · obtain ⟨handled, ignored⟩ := passive restored opened
      by_cases forward : c.recv.next.val ≤ pos.val
      · obtain ⟨_, run, _⟩ := handled forward
        exact ⟨true, _, run, fun h => by cases h⟩
      · exact ⟨false, c, ignored (by omega), fun _ => rfl⟩

/-- The open receive entry point returns on a well-formed SYN-RECEIVED row,
including an in-range ACK that advances into the ordinary text stage. -/
theorem arrive_open_with_syn_received_total_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now : U64)
    (state : c.state = .SynReceived)
    (wf : TcpLayerTopDataTake.OpenRowWf lwB lwE { c with state := .Established })
    (edge : c.recv.edge.val < seq.LIMIT.val)
    (fit : seg.at.val + seg.text.val ≤ bytes.length) (text : seg.text.val ≤ 65535) :
    ∃ reply next, arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ends ce now =
      ok (reply, next) := by
  obtain ⟨sack, sackLen, mark, route, _⟩ :=
    TcpLayerTopHandshakeSynRecvOpen.arrive_open_with_synReceived_spec iR iM eR eM
      c decoded seg bytes ends ce now state
  rw [route]
  have cycle : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; decide
  have lower : 4294967296 ≤ c.recv.next.val := by
    rw [← cycle]
    exact Nat.le_trans wf.recv_cycle wf.recv_irs_nxt
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  have bounded : c.recv.next.val < 2 ^ 62 := by rw [← limit]; exact wf.recv_nxt_lim
  obtain ⟨_, _, reset, _, _, resetRun, _⟩ := TcpLayerTopHandshakeSynRecvSpecs.arrive_reset_syn_recv_spec
    iR iM eR eM c seg.seq state bounded
  have sendIssBound : c.send.iss.val < seq.LIMIT.val :=
    (wf.send_iss_una.trans (wf.send_una_nxt.trans wf.send_nxt_max)).trans_lt wf.send_max_lim
  apply TcpLayerTopCloseArriveWalk.arrive_open_general_with_total_of_branches
    iR iM eR eM c seg bytes sack sackLen mark lower wf.recv_nxt_lim wf.recv_win text sendIssBound
    ⟨reset, resetRun⟩ (syn_received_syn_input c seg state bounded)
  obtain ⟨step, ackRow, ack, onGo⟩ :=
    syn_received_ack_text_input lwB lwE c seg sack sackLen state wf
  refine ⟨step, ackRow, ack, ?_⟩
  intro go
  obtain ⟨ackSound, ackRecv, phase⟩ := onGo go
  refine ⟨by rw [ackRecv]; exact wf.recv_nxt_lim, ackSound, ?_⟩
  intro row rowState rowRecv rowSound
  have recv : row.recv = c.recv := rowRecv.trans ackRecv
  rcases phase with receiving | quiet
  · have textState : TextReceiving row.state := by rw [rowState]; exact receiving
    cases fin : row.recv.fin
    · obtain ⟨final, finished, _⟩ := TcpLayerTopCloseArriveTextSpec.arrive_text_open_total_spec
        iR iM eR eM lwB lwE row seg bytes textState fin rowSound
        (by rw [recv]; exact wf.wf_rx) (by rw [recv]; exact wf.early_inv)
        (by rw [recv]; exact wf.recv_nxt_edge) (by rw [recv]; exact wf.recv_nxt_lim)
        (by rw [recv]; exact edge) fit (fun pos run =>
          lift_skip_fits row.recv.next seg.seq pos (by rw [recv]; exact wf.recv_nxt_lim) run)
      exact ⟨final, finished⟩
    · exact arrive_text_after_peer_fin_total lwB lwE row seg bytes textState fin rowSound
        (by rw [recv]; exact wf.wf_rx) (by rw [recv]; exact wf.early_inv)
        (by rw [recv]; exact wf.recv_nxt_edge) (by rw [recv]; exact edge) fit
  · obtain ⟨final, finished, _⟩ := TcpLayerTopCloseArriveTextSpec.arrive_text_nonreceiving_frame_spec
      iR iM eR eM row seg bytes (by rw [rowState]; exact quiet) (by rw [recv]; exact wf.recv_nxt_lim)
    exact ⟨final, finished⟩

#print axioms arrive_open_with_syn_received_total_spec

/-- Read the text bounds from the successful decoder and use the exact
segment and clock-stamped row passed to the native open receive call. -/
theorem arrive_open_with_syn_received_decoded_total_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (net : fictionet_proto_tcp.segment.Network)
    (decoded : fictionet_proto_tcp.segment.Decoded) (bytes : Slice U8) (ce : Bool)
    (state : row.state = .SynReceived)
    (wf : TcpLayerTopDataTake.OpenRowWf lwB lwE { row with state := .Established })
    (edge : row.recv.edge.val < seq.LIMIT.val)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded)) :
    ∀ (eff : U64) (seg : arrive.Seg) (ends : conn.Ends),
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ∃ reply next, arrive.Conn.arrive_open_with iR iM eR eM
        { row with now := eff } decoded seg bytes ends ce eff = ok (reply, next) := by
  intro eff seg ends supplied
  obtain ⟨_, maxBytes, _, headerFits, _⟩ :=
    TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨actual, fromBytes, _, _, _, _, _, _, _, fit⟩ :=
    TcpLayerTopDataTake.arrive_seg_of_spec decoded bytes headerFits maxBytes
  rw [supplied] at fromBytes
  obtain rfl := TcpLayerArrive.ok_inj fromBytes
  have clockWf : TcpLayerTopDataTake.OpenRowWf lwB lwE
      { { row with now := eff } with state := .Established } :=
    { wf with open_state := True.intro }
  exact arrive_open_with_syn_received_total_spec lwB lwE { row with now := eff } decoded
    seg bytes ends ce eff state clockWf edge (by omega) (by omega)

#print axioms arrive_open_with_syn_received_decoded_total_spec

end TcpLayerTopHandshakeSynRecvTotal
