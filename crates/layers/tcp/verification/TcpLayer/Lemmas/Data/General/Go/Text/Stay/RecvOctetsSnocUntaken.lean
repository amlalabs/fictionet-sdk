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
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Lists.RecvOctetsHeldSubsetQueued
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.SackRecovery
open TcpLayerTopDataArriveRfcCore
open TcpLayerTopDataRfcRx (withPrefix_snoc)
open TcpLayerAcceptable (lifted)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoTextStay

/-! # The text stage when RCV.NXT stays (`TcpLayerTopDataGeneralGoTextStay`)

Two processed arrivals take no text:

* `text_after_fin`: on a row in CLOSE-WAIT, CLOSING or LAST-ACK the peer's
  FIN was taken, and RFC 9293 section 3.10.7.4's seventh check says "Ignore
  the segment text"; `arrive_text` leaves the row as it was
  (`arrive_text_nofin_after_fin_spec`) and the log's receive state is kept
  (`receive_snoc_process_after_fin`);
* `text_open_zero_window`: on a row before the peer's FIN with RCV.WND
  zero, a segment let through by the zero-window allowance (RFC 9293 section
  3.10.7.4: "special allowance should be made to accept valid ACKs, URGs,
  and RSTs") is not taken (`Rx.taken`, its verdict is not `.accept`):
  `arrive_text` moves no octet and the log's receive state is kept.

Both conclude, for the row `arrive_text` leaves, the receive-side clauses
against the log with the arrival appended, as `text_open_accept` does.

The untaken-arrival lemmas (`receiveState_snoc_untaken` and the rest) are
the receive state's step for a segment that is processed but not taken.
-/

/-! ## A processed segment that is not taken -/

theorem receiveState_snoc_untaken (a : Agreed) (p : List Event) (x : Rx) (rs : ReceiveState)
    (htk : x.taken = false) (hrs : receiveState a p = some rs) (hq : x.d.queued = rs.queued) :
    receiveState a (p ++ [.received x]) = some rs := by
  unfold receiveState
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change receiveStep a (receiveState a p) (p, .received x) = some rs
  rw [hrs]
  simp only [receiveStep, receiveArrival, htk, Bool.not_false, ↓reduceIte, Option.map_some, hq]
  congr 1
  cases rs with
  | mk next queued fin finDone =>
    simp only [ReceiveState.mk.injEq, true_and, and_true]
    cases fin with
    | none => rfl
    | some f =>
      have hcon := receiveState_fin_contained a p ⟨next, queued, some f, finDone⟩ hrs f rfl
      rcases hcon with hfd | hqc
      · dsimp only at hfd; simp only [Option.filter_some, hfd, Bool.true_or, ↓reduceIte]
      · dsimp only at hqc; simp only [Option.filter_some, hqc, Bool.or_true, ↓reduceIte]

theorem receiveQueueOk_untaken (a : Agreed) (p : List Event) (x : Rx) (rs : ReceiveState)
    (htk : x.taken = false) (hrs : receiveState a p = some rs) (hq : x.d.queued = rs.queued) :
    ReceiveQueueOk a p x := by
  unfold ReceiveQueueOk receiveArrival
  rw [htk, hrs]
  simp only [Bool.not_false, ↓reduceIte]
  intro y hy; rw [hq] at hy; exact hy

theorem rcvdData_snoc_untaken (a : Agreed) (p : List Event) (x : Rx) (rs : ReceiveState)
    (htk : x.taken = false) (hrs : receiveState a p = some rs) (hq : x.d.queued = rs.queued) :
    rcvdData a (p ++ [.received x]) = rcvdData a p := by
  unfold rcvdData
  rw [withPrefix_snoc, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [hrs, receiveState_snoc_untaken a p x rs htk hrs hq]
  have hsub : (rs.next - rs.next).toNat = 0 := by
    change (rs.next.toBitVec - rs.next.toBitVec).toNat = 0; simp
  simp [hsub]

theorem acceptedBytes_snoc_untaken (a : Agreed) (p : List Event) (x : Rx)
    (htk : x.taken = false) :
    acceptedBytes a (p ++ [.received x]) = acceptedBytes a p := by
  unfold acceptedBytes
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [htk, Bool.not_false, ↓reduceIte, List.append_nil]

theorem recvOctets_snoc_untaken (a : Agreed) (p : List Event) (x : Rx) (rs : ReceiveState)
    (htk : x.taken = false) (hrs : receiveState a p = some rs) (hq : x.d.queued = rs.queued) :
    recvOctets a (p ++ [.received x]) = recvOctets a p := by
  unfold recvOctets
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change recvOctetStep a (recvOctets a p) (p, .received x) = recvOctets a p
  simp only [recvOctetStep, receiveState_snoc_untaken a p x rs htk hrs hq, hrs,
    Option.getD_some, htk, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  have hsub : (rs.next - rs.next).toNat = 0 := by
    change (rs.next.toBitVec - rs.next.toBitVec).toNat = 0; simp
  rw [hsub]
  simp only [List.range_zero, List.filterMap_nil, List.append_nil]
  cases ho : recvOctets a p with
  | mk held stream =>
    simp only [RecvOctets.mk.injEq, and_true]
    apply List.filter_eq_self.mpr
    intro h hh
    exact recvOctets_held_subset_queued a p rs hrs h (by rw [ho]; exact hh)

end TcpLayerTopDataGeneralGoTextStay
