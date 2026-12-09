import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Effect.Arrive.ArriveSynSent
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Effect.Arrive.ArriveSynSent

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopCloseSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveSpec

section conn
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem enter_time_wait_timers_of_ok (c next : conn.Conn B E) (now : U64)
    (run : conn.Conn.enter_time_wait iR iM eR eM c now = ok next) :
    next.incarnation.state = .TimeWait ∧
    next.incarnation.timers.time_wait.val = min (now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
    next.incarnation.tw_at_far = decide (now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) ∧
    next.incarnation.timers.retransmit = seq.FAR := by
  obtain ⟨timers, result, retransmit, _, _, _, deadline, _⟩ := enter_time_wait_spec iR iM eR eM c now
  rw [run] at result
  obtain rfl := Result.ok_injective result
  exact ⟨rfl, deadline, rfl, retransmit⟩

/-- Restarting TIME-WAIT on a duplicate FIN preserves the probe state. -/
theorem time_wait_again_probe {c next : conn.Conn B E} {flags : U8} {sequence : U32} {text : Usize}
    (bounded : c.incarnation.recv.next.val < seq.LIMIT.val) (textFits : text.val ≤ 65535)
    (run : arrive.Conn.time_wait_again iR iM eR eM c flags sequence text = ok next) :
    next.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed := by
  obtain ⟨actual, executed, restart, unchanged⟩ :=
    time_wait_again_spec iR iM eR eM c flags sequence text bounded textFits
  rw [run] at executed
  obtain rfl := Result.ok_injective executed
  by_cases fires : c.incarnation.state = conn.State.TimeWait ∧
      ((flags &&& arrive.FIN) != 0#u8) = true ∧
      ((flags &&& arrive.SYN) != 0#u8) = false ∧ c.incarnation.recv.fin = true ∧
      ∃ lifted : U64, seq.lift_seq c.incarnation.recv.next sequence = ok lifted ∧
        lifted.val + text.val + 1 = c.incarnation.recv.next.val
  · obtain ⟨_, shape, _⟩ := restart fires
    rw [shape]
  · rw [unchanged fires]

theorem time_wait_again_rto_far (c next : conn.Conn B E) (flags : U8) (sequence : U32)
    (text : Usize) (seqBound : c.incarnation.recv.next.val < seq.LIMIT.val) (textBound : text.val ≤ 65535)
    (retransmit : c.incarnation.timers.retransmit = seq.FAR)
    (run : arrive.Conn.time_wait_again iR iM eR eM c flags sequence text = ok next) :
    next.incarnation.timers.retransmit = seq.FAR := by
  obtain ⟨actual, read, restart, unchanged⟩ :=
    time_wait_again_spec iR iM eR eM c flags sequence text seqBound textBound
  rw [run] at read
  obtain rfl := Result.ok_injective read
  classical
  by_cases fires : c.incarnation.state = conn.State.TimeWait ∧
      ((flags &&& arrive.FIN) != 0#u8) = true ∧
      ((flags &&& arrive.SYN) != 0#u8) = false ∧
      c.incarnation.recv.fin = true ∧
      ∃ lifted : U64, seq.lift_seq c.incarnation.recv.next sequence = ok lifted ∧
        lifted.val + text.val + 1 = c.incarnation.recv.next.val
  · obtain ⟨timers, frame, far, _⟩ := restart fires
    rw [frame]
    exact far
  · rw [unchanged fires]
    exact retransmit

/-- A passive SYN starts a new receive stream with no queued FIN. -/
theorem accept_syn_no_early_fin (c d : conn.Conn B E) (mss : Option U16)
    (scale : Option U8) (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg)
    (ends : conn.Ends) (now : U64)
    (run : user.Conn.accept_syn iR iM eR eM c mss scale sack seg ends now = ok d) :
    d.incarnation.recv_cold.early_fin = seq.FAR :=
  (reopen_accept_syn_settings iR iM eR eM c d mss scale sack seg ends now run).2

/-- A SYN without ACK can take the simultaneous-open path without writing
the receive FIN marker. This reads the actual native result, including drops. -/
theorem arrive_syn_sent_without_ack_early_fin (c d : conn.Conn B E) (mss : Option U16)
    (scale : Option U8) (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg)
    (bytes : Slice U8) (shift : U8) (reply : arrive.Reply)
    (noAck : arrive.has seg.flags arrive.ACK = ok false)
    (run : arrive.Conn.arrive_syn_sent iR iM eR eM c mss scale sack seg bytes shift = ok (reply, d)) :
    d.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin := by
  have hno_ack : (seg.flags &&& arrive.ACK) = 0#u8 := by
    have heq := (TcpLayerHas.has_eq seg.flags arrive.ACK).symm.trans noAck
    simpa [bne_eq_false_iff_eq] using heq
  have ack_absurd : TcpEffect.SynSentAckStatus c seg.flags seg.ack seg.stamps true → False := by
    intro hs
    suffices h' : ∀ b, TcpEffect.SynSentAckStatus c seg.flags seg.ack seg.stamps b → b = true → False from
      h' true hs rfl
    intro b hs hb
    cases hs with
    | no_ack => cases hb
    | ack is_ack _ _ _ _ => exact is_ack hno_ack
  match (TcpEffect.arrive_syn_sent_effect iR iM eR eM c mss scale sack seg bytes shift (reply, d)).mp
      run with
  | .unacceptable_ack (is_ack := is_ack) .. => exact absurd hno_ack is_ack
  | .unsent_echo (is_ack := is_ack) .. => exact absurd hno_ack is_ack
  | .rst_reset (ack_status := ack_status) .. => exact (ack_absurd ack_status).elim
  | .rst_ignored .. => rfl
  | .no_syn .. => rfl
  | .zero_mss_reset (ack_status := ack_status) .. => exact (ack_absurd ack_status).elim
  | .zero_mss_keep .. => rfl
  | .established (ack_status := ack_status) .. => exact (ack_absurd ack_status).elim
  | .established_text (ack_status := ack_status) .. => exact (ack_absurd ack_status).elim
  | .syn_received (handshake := handshake) (refresh2_ok := refresh2_ok) .. =>
    match handshake with
    | .intro (self1 := self1) (self2 := self2)
        (heard_ok := heard_ok) (agree_ok := agree_ok) (refresh_ok := refresh_ok) .. =>
      obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ refresh2_ok
      obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ refresh_ok
      have hfin' :
          (TcpEffect.synSentAfterAgree self1 self2 false).incarnation.recv_cold.early_fin =
            self2.incarnation.recv_cold.early_fin := by
        unfold TcpEffect.synSentAfterAgree
        split <;> rfl
      exact (hfin'.trans
        ((reopen_agree_settings iR iM eR eM _ _ mss scale seg.stamps sack shift agree_ok).2)).trans
        (TcpLayerArrive.heard_ef iR iM eR eM { c with owes := true } self1 c.now heard_ok)

#print axioms arrive_syn_sent_without_ack_early_fin
#print axioms accept_syn_no_early_fin

end conn

end TcpLayerTopCloseArriveSpec
