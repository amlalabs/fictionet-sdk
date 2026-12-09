import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.AgreedSame.Base
import TcpLayer.Lemmas.Data.AgreedIndep
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common

/-! # The log's derived state under two `Agreed` values that read it the same

On a log `p` with `Same a a' p` every value the per-entry rules (`EventOk`) and
`AckCountOk` read is the same under `a` and under `a'`: the receive and FIN
state (`peerFinSeq`, `timeWait`, `closing`, `lastAck`, `activeClose`), the
values read from the timestamp state (`missingTs`, `lastTsVal`), the send
octets and what reads them, the owed replies, and the ACK-count folds. Each
proof unfolds the `rfc/tcp` definition and rewrites its callees
(`TcpLayerTopAgreedSameBase`); `phase`, `synced`, `established` and
`ourFinAcked` do not read the `Agreed` value at all
(`TcpLayerTopDataAgreedIndep`).
-/

open TcpProtoSpec TcpLayerTopAgreedSameBase

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopAgreedSameEventCommon

/-! ## Prefixes of a log `a` and `a'` read the same -/

export TcpLayerTopHandshakeSynSentAgreedEventCommon (mem_withPrefixAux_split mem_withPrefix_split
  foldl_congr_mem)

theorem same_of_mem_withPrefix {a a' : Agreed} {tr : List Event} (hp : Same a a' tr)
    {pe : List Event × Event} (h : pe ∈ withPrefix tr) : Same a a' (pe.1 ++ [pe.2]) :=
  same_of_mem_withPrefix_base hp h

theorem same_fst_of_mem_withPrefix {a a' : Agreed} {tr : List Event} (hp : Same a a' tr)
    {pe : List Event × Event} (h : pe ∈ withPrefix tr) : Same a a' pe.1 :=
  same_fst_of_mem_withPrefix_base hp h

theorem same_take {a a' : Agreed} {tr : List Event} (hp : Same a a' tr) (n : Nat) :
    Same a a' (tr.take n) :=
  same_take_base hp n

theorem same_dropLast {a a' : Agreed} {tr : List Event} (hp : Same a a' tr) :
    Same a a' tr.dropLast :=
  same_dropLast_base hp

/-- The congruence every log fold below uses: the steps agree on each entry
of a log `a` and `a'` read the same. -/
theorem foldl_withPrefix_congr {a a' : Agreed} {β : Type} {tr : List Event} (hp : Same a a' tr)
    {f g : β → List Event × Event → β}
    (h : ∀ b pe, Same a a' (pe.1 ++ [pe.2]) → f b pe = g b pe) (init : β) :
    (withPrefix tr).foldl f init = (withPrefix tr).foldl g init :=
  foldl_withPrefix_congr_base hp h init

/-! ## Values that do not read the `Agreed` value -/

theorem phase_agreed (a a' : Agreed) {p : List Event} (_h : Same a a' p) :
    phase a p = phase a' p :=
  TcpLayerTopDataAgreedIndep.phase_agreed_indep a a' p

theorem synced_agreed (a a' : Agreed) {p : List Event} (_h : Same a a' p) :
    synced a p = synced a' p :=
  TcpLayerTopDataAgreedIndep.synced_agreed_indep a a' p

theorem established_agreed (a a' : Agreed) {p : List Event} (_h : Same a a' p) :
    established a p = established a' p :=
  TcpLayerTopDataAgreedIndep.established_agreed_indep a a' p

theorem ourFinAcked_agreed (a a' : Agreed) {p : List Event} (_h : Same a a' p) :
    ourFinAcked a p = ourFinAcked a' p :=
  TcpLayerTopDataAgreedIndep.ourFinAcked_agreed_indep a a' p

theorem demandedReply_agreed (a a' : Agreed) {p : List Event} (_h : Same a a' p) (x : Rx) :
    demandedReply a p x = demandedReply a' p x :=
  TcpLayerTopDataAgreedIndep.demandedReply_agreed_indep a a' p x

theorem retryAckForm_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p)
    (s : Segment) (owed : List Reply) : retryAckForm a p s owed = retryAckForm a' p s owed := by
  cases owed with
  | nil => rfl
  | cons head rest =>
    cases head <;> simp only [retryAckForm, bareAck, sndState_agreed_same a a' p h,
      receiveState_agreed_same a a' p h]

theorem owedReplies_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    owedReplies a p = owedReplies a' p := by
  unfold owedReplies
  apply foldl_withPrefix_congr_base h (init := [])
  intro owed pe throughEvent
  obtain ⟨q, event⟩ := pe
  have prior := same_append_left throughEvent
  cases event with
  | received x =>
    simp only [owedStep, TcpLayerTopDataAgreedIndep.demandedReply_agreed_indep a a',
      settleOwed, entersEstablished, TcpLayerTopDataAgreedIndep.phase_agreed_indep a a',
      TcpLayerTopDataAgreedIndep.established_agreed_indep a a']
    cases demandedReply a' q x <;> rfl
  | sent tx =>
    cases owed <;> simp only [owedStep, retryAckForm_agreed a a' prior]
  | _ => rfl

theorem pendingAbort_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    pendingAbort a p = pendingAbort a' p := by
  unfold pendingAbort; simp only [owedReplies_agreed a a' (same_dropLast h)]

/-! ## What is in force, the send, receive and timestamp state -/

theorem rcvShiftNow_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    rcvShiftNow a p = rcvShiftNow a' p := rcvShiftNow_same a a' h

theorem sndShiftNow_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    sndShiftNow a p = sndShiftNow a' p := sndShiftNow_same a a' h

theorem tsOkNow_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    tsOkNow a p = tsOkNow a' p := tsOkNow_same a a' h

theorem tsState_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    tsState a p = tsState a' p := tsState_agreed_same a a' p h

theorem receiveState_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    receiveState a p = receiveState a' p := receiveState_agreed_same a a' p h

theorem receiveArrival_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p)
    (st : Option ReceiveState) (x : Rx) : receiveArrival a p st x = receiveArrival a' p st x :=
  receiveArrival_agreed_same a a' h st x

theorem receivePositions_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) (r : Rx) :
    receivePositions a p r = receivePositions a' p r := receivePositions_agreed_same a a' h r

theorem sentAcks_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    sentAcks a p = sentAcks a' p := sentAcks_agreed_same a a' p h

/-! ## The receive side and the FIN states -/

theorem peerFinSeq_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    peerFinSeq a p = peerFinSeq a' p := by
  unfold peerFinSeq; rw [receiveState_agreed_same a a' p h]

theorem activeClose_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    activeClose a p = activeClose a' p := by
  unfold activeClose
  cases hf : (withPrefix p).find? (fun pe =>
      match pe.2 with
      | .closeRequested _ => true
      | .sent t => t.seg.header.flags.fin && !t.seg.header.flags.rst
      | _ => false) with
  | none => rfl
  | some pe =>
    have hm := List.mem_of_find?_eq_some hf
    simp only [peerFinSeq_agreed a a' (same_fst_of_mem_withPrefix h hm)]

theorem finWait2_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    finWait2 a p = finWait2 a' p := by
  unfold finWait2
  rw [activeClose_agreed a a' h, ourFinAcked_agreed a a' h, peerFinSeq_agreed a a' h]

theorem timeWait_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    timeWait a p = timeWait a' p := by
  unfold timeWait
  rw [activeClose_agreed a a' h, ourFinAcked_agreed a a' h, peerFinSeq_agreed a a' h]

theorem closing_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    closing a p = closing a' p := by
  unfold closing
  rw [activeClose_agreed a a' h, ourFinAcked_agreed a a' h, peerFinSeq_agreed a a' h]

theorem lastAck_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    lastAck a p = lastAck a' p := by
  unfold lastAck; rw [activeClose_agreed a a' h, peerFinSeq_agreed a a' h]

theorem abortMayRst_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    abortMayRst a p = abortMayRst a' p := by
  unfold abortMayRst
  rw [synced_agreed a a' h, closing_agreed a a' h, lastAck_agreed a a' h, timeWait_agreed a a' h]

theorem missingTs_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) (x : Rx) :
    missingTs a p x = missingTs a' p x := by
  unfold missingTs; rw [synced_agreed a a' h, tsOkNow_same a a' h]

theorem lastTsVal_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    lastTsVal a p = lastTsVal a' p := by
  unfold lastTsVal; rw [tsState_agreed_same a a' p h]

theorem rcvNxtOk_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) (n : UInt32) :
    RcvNxtOk a p n = RcvNxtOk a' p n := by
  unfold RcvNxtOk; rw [receiveState_agreed_same a a' p h]

theorem restartsTimeWait_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) (r : Rx) :
    restartsTimeWait a p r = restartsTimeWait a' p r := by
  unfold restartsTimeWait; rw [peerFinSeq_agreed a a' h]

theorem twAnchor_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    twAnchor a p = twAnchor a' p := by
  unfold twAnchor
  refine foldl_withPrefix_congr h (fun acc pe hpe => ?_) 0
  have h1 := same_append_left hpe
  simp only [timeWait_agreed a a' hpe, timeWait_agreed a a' h1, restartsTimeWait_agreed a a' h1]

/-! ## The send octets -/

theorem peerAckWindow_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    peerAckWindow a p = peerAckWindow a' p := by
  unfold peerAckWindow; rw [sndState_agreed_same a a' p h]

theorem sentOctets_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    sentOctets a p = sentOctets a' p := by
  unfold sentOctets
  refine foldl_withPrefix_congr h (fun held pe hpe => ?_) []
  have h1 := same_append_left hpe
  simp only [sndState_agreed_same a a' pe.1 h1, sndState_agreed_same a a' _ hpe,
    peerAckWindow_agreed a a' h1]

theorem sentBefore_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) (y : UInt32) :
    sentBefore a p y = sentBefore a' p y := by
  unfold sentBefore; simp only [sentOctets_agreed a a' h]

theorem sendCount_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) (y : UInt32) :
    sendCount a p y = sendCount a' p y := by
  unfold sendCount; simp only [sentOctets_agreed a a' h]

theorem origInWindow_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) (y : UInt32) :
    OrigInWindow a p y = OrigInWindow a' p y := by
  unfold OrigInWindow; simp only [sentOctets_agreed a a' h]

theorem newData_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) (s : Segment) :
    newData a p s = newData a' p s := by
  unfold newData
  simp only [sndState_agreed_same a a' p h, sentBefore_agreed a a' h]

theorem isProbe_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) (s : Segment) :
    isProbe a p s = isProbe a' p s := by
  unfold isProbe effectiveWindow; rw [sndState_agreed_same a a' p h]

theorem cwrPending_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    cwrPending a p = cwrPending a' p := by
  unfold cwrPending
  refine foldl_withPrefix_congr h (fun pend pe hpe => ?_) false
  have h1 := same_append_left hpe
  simp only [newData_agreed a a' h1, isProbe_agreed a a' h1]

/-! ## SACK and the windows -/

/-- The last received entry of a log, with the log before it: a prefix. -/
theorem same_of_lastRx {a a' : Agreed} {tr : List Event} (hp : Same a a' tr) {q : List Event}
    {r : Rx}
    (hl : ((withPrefix tr).filterMap (fun pe => pe.2.rx?.map (pe.1, ·))).getLast? = some (q, r)) :
    Same a a' q := by
  have hm := List.mem_of_getLast? hl
  obtain ⟨pe, hpe, he⟩ := List.mem_filterMap.1 hm
  cases h2 : pe.2.rx? with
  | none => simp [h2] at he
  | some y =>
    simp only [h2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
    rw [← he.1]
    exact same_fst_of_mem_withPrefix hp hpe

theorem sackTrigger_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    sackTrigger a p = sackTrigger a' p := by
  unfold sackTrigger
  cases hl : ((withPrefix p).filterMap (fun pe => pe.2.rx?.map (pe.1, ·))).getLast? with
  | none => rfl
  | some qr =>
    obtain ⟨q, r⟩ := qr
    have hq := same_of_lastRx h hl
    simp only [receivePositions_agreed_same a a' hq, receiveState_agreed_same a a' q hq]

theorem sackPriorQueued_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) (y : UInt32) :
    sackPriorQueued a p y = sackPriorQueued a' p y := by
  unfold sackPriorQueued
  cases hl : ((withPrefix p).filterMap (fun pe => pe.2.rx?.map (pe.1, ·))).getLast? with
  | none => rfl
  | some qr =>
    obtain ⟨q, r⟩ := qr
    simp only [receiveState_agreed_same a a' q (same_of_lastRx h hl)]

/-- `sackPriorQueued` as a function, the form `SendRules` passes it in. -/
theorem sackPriorQueued_agreed_fun (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    sackPriorQueued a p = sackPriorQueued a' p :=
  funext (sackPriorQueued_agreed a a' h)

theorem synInWindow_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) (x : Rx) :
    synInWindow a p x = synInWindow a' p x := by
  unfold synInWindow; simp only [sentAcks_agreed_same a a' p h]

theorem effectiveRcvWnd_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) (x : Rx) :
    effectiveRcvWnd a p x = effectiveRcvWnd a' p x := by
  unfold effectiveRcvWnd; simp only [sentAcks_agreed_same a a' p h]

/-! ## The ACK-count folds (`AckCountOk`) -/

theorem announcedWindow_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) (s : Segment) :
    announcedWindow a p s = announcedWindow a' p s := by
  unfold announcedWindow; simp only [rcvShiftNow_same a a' h]

theorem bareAck_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) (s : Segment) :
    bareAck a p s = bareAck a' p s := by
  unfold bareAck; simp only [sndState_agreed_same a a' p h]

theorem windowUpdate_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) (s : Segment) :
    windowUpdate a p s = windowUpdate a' p s := by
  unfold windowUpdate
  simp only [announcedWindow_agreed a a' h, sentAcks_agreed_same a a' p h]

theorem acksSpent_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    acksSpent a p = acksSpent a' p := by
  unfold acksSpent
  congr 1
  apply List.filter_congr
  intro pe hpe
  have h1 := same_fst_of_mem_withPrefix h hpe
  simp only [bareAck_agreed a a' h1, windowUpdate_agreed a a' h1]

theorem ackAllowance_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    ackAllowance a p = ackAllowance a' p := by
  unfold ackAllowance
  refine foldl_withPrefix_congr h (fun st pe hpe => ?_) (0, false)
  have h1 := same_append_left hpe
  simp only [bareAck_agreed a a' h1, sndState_agreed_same a a' pe.1 h1]

end TcpLayerTopAgreedSameEventCommon
