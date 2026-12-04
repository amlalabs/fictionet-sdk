import TcpSegment
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpProtoSpec.SackRecovery
import Pool
import RttProofs
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Arrive.UnaStepReceiveStorage

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerArrive

open TcpLayerAcceptable (lifted dist at_next in_win layerOk layerOk_eq and_low sub0_spec
  lift_seq_spec acceptable_spec ok_of_spec)

/-- Octets of the translation as the spec's octets. -/
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

/-- The IP layer of the translation as the spec's. -/
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

section ackcheck
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
variable (full : Bool)

private theorem accept_ack_go_storage (x d : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8)
    (ack : U64)
    (h : arrive.Conn.accept_ack iR iM eR eM x seg sack len ack = ok (.Go, d))
    (hfull : full = false → ack.val < x.incarnation.send.max.val) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.accept_ack at h
  simp only [lift, bind_ok] at h
  iterate 2 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
    rfl
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨recorded, learned⟩, recordedRun, h⟩ := bind_ok_inv h
    have recordedStorage : ackReceiveStorage full recorded = ackReceiveStorage full x := by
      split at recordedRun
      · obtain ⟨⟨_, _⟩, ingestRun, recordedRun⟩ := bind_ok_inv recordedRun
        simp only [uncurry_apply_pair] at recordedRun
        obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj recordedRun)
        have storage := ingest_sack_ack_storage iR iM eR eM full _ _ _ _ _ _ ingestRun
        exact storage
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj recordedRun)
        rfl
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨eceRow, eceRun, h⟩ := bind_ok_inv h
    have eceStorage : ackReceiveStorage full eceRow = ackReceiveStorage full x := by
      split at eceRun
      · exact (handle_ece_ack_storage iR iM eR eM full _ _ eceRun).trans recordedStorage
      · rw [← ok_inj eceRun]; exact recordedStorage
    obtain ⟨advanced, advanceRun, h⟩ := bind_ok_inv h
    have advanceStorage : ackReceiveStorage full advanced = ackReceiveStorage full x :=
      (una_step_ack_storage iR iM eR eM full eceRow seg ack _ _ _ learned advanced advanceRun
        (fun hf _ => by
          have hm : eceRow.incarnation.send.max = x.incarnation.send.max :=
            congrArg (fun t => t.2.2.2.2.2.2.1) eceStorage
          rw [hm]
          exact hfull hf)).trans eceStorage
    obtain ⟨entered, enterRun, h⟩ := bind_ok_inv h
    have enterStorage : ackReceiveStorage full entered = ackReceiveStorage full x := by
      split at enterRun
      · split at enterRun
        · split at enterRun
          · exact (enter_sack_ack_storage iR iM eR eM full _ _ _ _ enterRun).trans advanceStorage
          · rw [← ok_inj enterRun]; exact advanceStorage
        · rw [← ok_inj enterRun]; exact advanceStorage
      · rw [← ok_inj enterRun]; exact advanceStorage
    obtain ⟨window, windowRun, h⟩ := bind_ok_inv h
    have windowStorage : ackReceiveStorage full window = ackReceiveStorage full x := by
      split at windowRun
      · obtain ⟨_, _, windowRun⟩ := bind_ok_inv windowRun
        exact (take_window_ack_storage iR iM eR eM full _ _ _ _ _ _ windowRun).trans enterStorage
      · rw [← ok_inj windowRun]; exact enterStorage
    obtain ⟨probe, probeRun, h⟩ := bind_ok_inv h
    have probeStorage : ackReceiveStorage full probe = ackReceiveStorage full x := by
      split at probeRun
      · exact (zwp_acked_ack_storage iR iM eR eM full _ _ probeRun).trans windowStorage
      · rw [← ok_inj probeRun]; exact windowStorage
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨idle, idleRun, h⟩ := bind_ok_inv h
    have idleStorage : ackReceiveStorage full idle = ackReceiveStorage full x := by
      split at idleRun
      · exact (arm_idle_ack_storage iR iM eR eM full _ _ idleRun).trans probeStorage
      · rw [← ok_inj idleRun]; exact probeStorage
    exact (after_ack_go_storage iR iM eR eM full _ _ h).trans idleStorage

private theorem arrive_ack_with_go_storage (x d : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8)
    (h : arrive.Conn.arrive_ack_with iR iM eR eM x seg sack len = ok (.Go, d))
    (hfull : full = false → ∀ ack, seq.lift_seq x.incarnation.send.una seg.ack = ok ack →
      ack.val < x.incarnation.send.max.val) :
    ackReceiveStorage full d = ackReceiveStorage full x := by
  unfold arrive.Conn.arrive_ack_with at h
  obtain ⟨ack, hackRun, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · exact arrive.Step.noConfusion (Prod.mk.inj (ok_inj h)).1
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · exact arrive.Step.noConfusion (Prod.mk.inj (ok_inj h)).1
    · obtain ⟨opened, openedRun, h⟩ := bind_ok_inv h
      have openedStorage : ackReceiveStorage full opened = ackReceiveStorage full x := by
        split at openedRun
        · have storage := ack_of_syn_ack_storage iR iM eR eM full _ _ _ _ _ openedRun
          exact storage
        · rw [← ok_inj openedRun]
      exact (accept_ack_go_storage iR iM eR eM full _ _ seg sack len ack h (fun hf => by
        have hm : opened.incarnation.send.max = x.incarnation.send.max :=
          congrArg (fun t => t.2.2.2.2.2.2.1) openedStorage
        rw [hm]
        exact hfull hf ack hackRun)).trans openedStorage

/-- The accepted ACK path preserves the backing receive ring and early runs,
including when the ACK completes the local close and enters TIME-WAIT. -/
theorem arrive_ack_with_go_receive_storage (x d : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8)
    (h : arrive.Conn.arrive_ack_with iR iM eR eM x seg sack len = ok (.Go, d)) :
    d.recv_buffer = x.recv_buffer ∧ d.early = x.early :=
  have e := Prod.mk.inj (Prod.mk.inj (arrive_ack_with_go_storage iR iM eR eM true x d seg sack len h
    (fun h => Bool.noConfusion h))).2
  ⟨e.1, (Prod.mk.inj e.2).1⟩

/-- An accepted ACK also leaves the position of a kept receive FIN unchanged. -/
theorem arrive_ack_with_go_early_fin (x d : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8)
    (h : arrive.Conn.arrive_ack_with iR iM eR eM x seg sack len = ok (.Go, d)) :
    d.incarnation.recv_cold.early_fin = x.incarnation.recv_cold.early_fin :=
  (Prod.mk.inj (arrive_ack_with_go_storage iR iM eR eM true x d seg sack len h
    (fun h => Bool.noConfusion h))).1

/-- **What the accepted ACK keeps of the sender's records** (a `Go` step: LAST-ACK's close,
which clears the hand-off, returns `Drop`). Nothing on the ACK path writes the first-segment
hand-off, the timer-resent end (only `output.rs` writes them), our FIN or SND.MAX; the largest flight
segment is cleared only by an ACK of everything sent (`advance_una_inner`, `ack >= SND.MAX`),
so an ACK below SND.MAX keeps it. -/
theorem arrive_ack_with_go_sender_kept (x d : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8)
    (h : arrive.Conn.arrive_ack_with iR iM eR eM x seg sack len = ok (.Go, d)) :
    d.incarnation.retrans.first_handoff = x.incarnation.retrans.first_handoff ∧
      d.incarnation.send_cold.timer_resent_end = x.incarnation.send_cold.timer_resent_end ∧
      d.incarnation.send.fin = x.incarnation.send.fin ∧
      d.incarnation.send.max = x.incarnation.send.max ∧
      (∀ ack, seq.lift_seq x.incarnation.send.una seg.ack = ok ack →
        ack.val < x.incarnation.send.max.val →
        d.incarnation.send_cold.largest_flight_segment =
          x.incarnation.send_cold.largest_flight_segment) := by
  have kept := arrive_ack_with_go_storage iR iM eR eM true x d seg sack len h
    (fun h => Bool.noConfusion h)
  refine ⟨congrArg (fun t => t.2.2.2.1.1) kept, congrArg (fun t => t.2.2.2.2.1) kept,
    congrArg (fun t => t.2.2.2.2.2.1) kept, congrArg (fun t => t.2.2.2.2.2.2.1) kept,
    fun ack lifted below => ?_⟩
  have largest := arrive_ack_with_go_storage iR iM eR eM false x d seg sack len h
    (fun _ ack' lifted' => by
      rw [lifted] at lifted'
      rw [← ok_inj lifted']
      exact below)
  exact congrArg (fun t => t.2.2.2.2.2.2.2) largest

/-- **An accepted ACK keeps the recorded persist probe** (`retrans.probe_at`, a `Go` step).
Only `sent_zwp` (`output.rs`) writes it; every step of the ACK path (`ack_of_syn`, `accept_ack`
with its SACK, ECE, `advance_una_inner`, duplicate, window, zero-window and idle steps,
`after_ack`) leaves it as it was, also when SND.UNA moves past it. -/
theorem arrive_ack_with_go_probe_at (x d : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8)
    (h : arrive.Conn.arrive_ack_with iR iM eR eM x seg sack len = ok (.Go, d)) :
    d.incarnation.retrans.probe_at = x.incarnation.retrans.probe_at :=
  congrArg (fun t => t.2.2.2.1.2.1) (arrive_ack_with_go_storage iR iM eR eM true x d seg sack len h
    (fun h => Bool.noConfusion h))

/-- **An accepted ACK keeps the first <SYN,ACK> owed after a crossing SYN**
(`send_cold.first_syn_ack`, a `Go` step). Only `arrive_syn_sent` (the crossing SYN) and
`Conn::sent` (`output.rs`) write it; every step of the ACK path reads it at most. -/
theorem arrive_ack_with_go_first_syn_ack (x d : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8)
    (h : arrive.Conn.arrive_ack_with iR iM eR eM x seg sack len = ok (.Go, d)) :
    d.incarnation.send_cold.first_syn_ack = x.incarnation.send_cold.first_syn_ack :=
  congrArg (fun t => t.2.2.2.1.2.2) (arrive_ack_with_go_storage iR iM eR eM true x d seg sack len h
    (fun h => Bool.noConfusion h))

#print axioms arrive_ack_with_go_first_syn_ack

#print axioms arrive_ack_with_go_sender_kept

#print axioms arrive_ack_with_go_early_fin

#print axioms arrive_ack_with_go_receive_storage

end ackcheck
end TcpLayerArrive
