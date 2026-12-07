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

theorem restore_time_wait_timers_of_ok (c next : conn.Conn B E) (saved : conn.Incarnation)
    (present : c.reopen.saved = some saved)
    (run : arrive.Conn.restore_time_wait iR iM eR eM c = ok next) :
    next.incarnation.state = .TimeWait ∧
    next.incarnation.timers.time_wait = saved.timers.time_wait ∧
    next.incarnation.tw_at_far = saved.tw_at_far ∧
    next.incarnation.timers.retransmit = seq.FAR ∧
    next.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val =
      c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val := by
  obtain ⟨mask, result, deferred⟩ :=
    TcpLayerTopTimersTickRto.restore_time_wait_spec iR iM eR eM c saved present
  rw [run] at result
  obtain rfl := Result.ok_injective result
  exact ⟨rfl, rfl, rfl, by simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow, conn.Timers.NONE_eq],
    deferred⟩

theorem can_reopen_time_wait_spec (c : conn.Conn B E) (seg : arrive.Seg) :
    arrive.Conn.can_reopen_time_wait iR iM eR eM c seg = ok (canReopenTw c seg) := by
  unfold canReopenTw
  rw [reopenTwScope_eq]
  exact TcpLayerTier1.can_reopen_time_wait_rfc iR iM eR eM c seg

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
  unfold arrive.Conn.arrive_syn_sent at run
  simp only [noAck, bind_ok, Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
  split at run
  · rw [← (Prod.mk.inj (TcpLayerArrive.ok_inj run)).2]
  · obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
    split at run
    · obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
      split at run
      · obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
        rw [← (Prod.mk.inj (TcpLayerArrive.ok_inj run)).2]
      · obtain ⟨heard, heardRun, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain ⟨⟨_, _⟩, -, run⟩ := TcpLayerArrive.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        obtain ⟨agreed, agreeRun, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain ⟨agreed', agreeRun', run⟩ := TcpLayerArrive.bind_ok_inv run
        have hfin' : agreed'.incarnation.recv_cold.early_fin = agreed.incarnation.recv_cold.early_fin := by
          split at agreeRun' <;> rw [← TcpLayerArrive.ok_inj agreeRun']
        obtain ⟨⟨_, _⟩, -, run⟩ := TcpLayerArrive.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain ⟨prepared, prepareRun, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain ⟨masked, maskRun, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
        obtain rfl := (Prod.mk.inj (TcpLayerArrive.ok_inj run)).2
        obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ masked maskRun
        obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ prepared prepareRun
        change agreed'.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin
        rw [hfin']
        have retained : agreed.incarnation.recv_cold.early_fin = heard.incarnation.recv_cold.early_fin :=
          (reopen_agree_settings iR iM eR eM _ agreed mss scale seg.stamps sack shift agreeRun).2
        exact retained.trans (TcpLayerArrive.heard_ef iR iM eR eM { c with owes := true } heard c.now heardRun)
    · rw [← (Prod.mk.inj (TcpLayerArrive.ok_inj run)).2]

#print axioms arrive_syn_sent_without_ack_early_fin
#print axioms accept_syn_no_early_fin

/-- Reopening saves the previous incarnation and retains its actual RTT estimator. -/
theorem reopen_saved_rtt
    {c c' : conn.Conn B E} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (run : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c') :
    c'.reopen.saved.map conn.Incarnation.rtt = some c.rtt := by
  rw [(reopen_from_time_wait_settings_saved iR iM eR eM c c' decoded seg ends now run).2.1]
  rfl

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls in
/-- The saved estimator keeps the previous owner's prefix up to the new SYN. -/
theorem reopen_saved_estimate_containment
    {c c' : conn.Conn B E} {inc prev : Inc Msg}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (ownerPrefix : entries prev.log.dropLast = entries inc.log)
    (prior : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate)
    (agreed : prev.agreed = inc.agreed)
    (run : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c') :
    ∃ saved, c'.reopen.saved = some saved ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp saved.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto prev.agreed (entries prev.log.dropLast)).estimate := by
  refine ⟨c.incarnation,
    (reopen_from_time_wait_settings_saved iR iM eR eM c c' decoded seg ends now run).2.1, ?_⟩
  rwa [ownerPrefix, agreed]

#print axioms reopen_saved_rtt
#print axioms reopen_saved_estimate_containment

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls in
theorem reopen_saved_path_room
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn B E}
    {inc prev : Inc Msg} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (matched : RowMatchesInc lwB lwE l nm c inc)
    (protoPrefix : prev.proto.dropLast = inc.proto)
    (run : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c') :
    c'.reopen.from_tw = true ∧ c'.reopen.saved = some c.incarnation ∧
      ∀ e ∈ prev.proto.dropLast, ∀ t n,
        (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) →
          fixedHeaderLen + 12 ≤ n := by
  obtain ⟨_, saved, reopened, _⟩ :=
    reopen_from_time_wait_settings_saved iR iM eR eM c c' decoded seg ends now run
  refine ⟨reopened, saved, ?_⟩
  rw [protoPrefix]
  exact matched.path_room

end conn

#print axioms TcpLayerTopCloseArriveSpec.reopen_saved_path_room
end TcpLayerTopCloseArriveSpec
