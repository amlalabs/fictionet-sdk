import TcpLayerTopCloseArriveTotal
import TcpLayerTopHandshakeSynRecvClassifyEnv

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

end TcpLayerTopHandshakeSynRecvTotal
