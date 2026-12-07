import TcpProtoSpec.Progress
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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Call.Lists
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.User.Rfc.ValidTraceUntimedSnocAbortRst
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose

/-! # TcpLayerTopCloseCall: the Entry observers a .user t .close entry keeps -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopCloseUserRfc
open TcpLayerTopCloseHelpers
open TcpLayerTopHandshakeReclaim
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseCall

/-! ## Pure `Entry` invariance lemmas across `.user t .close` -/

theorem sendStream_snoc_close {M : Type} (tr : List (Entry M)) (t : Nat) :
    sendStream (tr ++ [Entry.user t .close]) = sendStream tr := by
  unfold sendStream
  simp [List.filterMap_append]

theorem receivedStream_snoc_close {M : Type} (tr : List (Entry M)) (t : Nat) :
    receivedStream (tr ++ [Entry.user t .close]) = receivedStream tr := by
  unfold receivedStream
  simp [List.filterMap_append]

theorem prefixesAux_snoc {α : Type} (acc xs : List α) (x : α) :
    prefixesAux acc (xs ++ [x]) = prefixesAux acc xs ++ [(acc ++ xs, x)] := by
  induction xs generalizing acc with
  | nil => simp [prefixesAux]
  | cons a rest ih =>
    simp only [List.cons_append, prefixesAux, List.cons_append]
    rw [ih (acc ++ [a]), List.append_assoc]
    rfl

theorem sentNew_snoc_close {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) :
    sentNew a (tr ++ [Entry.user t .close]) = sentNew a tr := by
  unfold sentNew prefixes
  rw [prefixesAux_snoc, List.map_append, List.sum_append]
  simp

private theorem lastCall_snoc_close {M α : Type} (tr : List (Entry M)) (t : Nat)
    (f : UserCall → Option α) (hf : f .close = none) :
    lastCall (tr ++ [Entry.user t .close]) f = lastCall tr f := by
  unfold lastCall
  rw [List.reverse_append, List.filterMap_append]
  simp [hf]

private theorem settings_read_snoc_close {M : Type} (d : Settings) (tr : List (Entry M)) (t : Nat) :
    d.read (tr ++ [Entry.user t .close]) = d.read tr := by
  rw [Settings.read_append]; rfl

private theorem settingsNow_snoc_close {M : Type} (cfg : EndpointConfig) (tr : List (Entry M)) (t : Nat) :
    settingsNow cfg (tr ++ [Entry.user t .close]) = settingsNow cfg tr :=
  settings_read_snoc_close _ tr t

theorem nagleOn_snoc_close {M : Type} (cfg : EndpointConfig) (tr : List (Entry M)) (t : Nat) :
    nagleOn cfg (tr ++ [Entry.user t .close]) = nagleOn cfg tr := by
  unfold nagleOn; rw [settingsNow_snoc_close]

theorem cubicOn_snoc_close {M : Type} (tr : List (Entry M)) (t : Nat) :
    cubicOn (tr ++ [Entry.user t .close]) = cubicOn tr := by
  unfold cubicOn; rw [settings_read_snoc_close]

theorem r2Now_snoc_close {M : Type} (cfg : EndpointConfig) (tr : List (Entry M)) (t : Nat) :
    r2Now cfg (tr ++ [Entry.user t .close]) = r2Now cfg tr := by
  unfold r2Now; rw [settingsNow_snoc_close]

theorem userTimeoutNow_snoc_close {M : Type} (tr : List (Entry M)) (t : Nat) :
    userTimeoutNow (tr ++ [Entry.user t .close]) = userTimeoutNow tr := by
  unfold userTimeoutNow; rw [settings_read_snoc_close]

theorem keepAliveNow_snoc_close {M : Type} (cfg : EndpointConfig) (tr : List (Entry M)) (t : Nat) :
    keepAliveNow cfg (tr ++ [Entry.user t .close]) = keepAliveNow cfg tr := by
  unfold keepAliveNow; rw [settingsNow_snoc_close]

theorem congestionNow_snoc_close {M : Type} (tr : List (Entry M)) (t : Nat) :
    congestionNow (tr ++ [Entry.user t .close]) = congestionNow tr := by
  unfold congestionNow; rw [List.reverse_append, List.filterMap_append]; rfl

theorem dupAcks_snoc_close {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) :
    dupAcks a (tr ++ [Entry.user t .close]) = dupAcks a tr := by
  unfold dupAcks prefixes; rw [prefixesAux_snoc, List.foldl_append]; rfl

theorem inRecovery_snoc_close {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) :
    inRecovery a (tr ++ [Entry.user t .close]) = inRecovery a tr := by
  unfold inRecovery prefixes; rw [prefixesAux_snoc, List.foldl_append]; rfl

theorem lossEpisode_snoc_close {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) :
    lossEpisode a (tr ++ [Entry.user t .close]) = lossEpisode a tr := by
  unfold lossEpisode prefixes; rw [prefixesAux_snoc, List.foldl_append]; rfl

theorem lastReductionOffset_snoc_close {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) :
    lastReductionOffset a (tr ++ [Entry.user t .close]) = lastReductionOffset a tr := by
  unfold lastReductionOffset prefixes; rw [prefixesAux_snoc, List.foldl_append]; rfl

theorem ended_snoc_closeRequested (p : List Event) (t : Nat) :
    ended (p ++ [Event.closeRequested t]) = ended p := by
  unfold ended; rw [withPrefix_snoc, List.any_append]; simp

theorem awaitingRstClose_snoc_closeRequested (p : List Event) (t : Nat) :
    awaitingRstClose (p ++ [Event.closeRequested t]) = awaitingRstClose p := by
  unfold awaitingRstClose lastRxTx; rw [List.filter_append]; simp

theorem pendingAbort_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    pendingAbort a (p ++ [Event.closeRequested t]) = false := by
  unfold pendingAbort; rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl

theorem owedReplies_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    owedReplies a (p ++ [Event.closeRequested t]) = owedReplies a p := by
  unfold owedReplies; rw [withPrefix_snoc, List.foldl_append]; rfl

theorem peerSyn_snoc_closeRequested (p : List Event) (t : Nat) :
    peerSyn (p ++ [Event.closeRequested t]) = peerSyn p := by
  unfold peerSyn; rw [rxs_snoc_closeRequested]

theorem peerSyns_snoc_closeRequested (p : List Event) (t : Nat) :
    peerSyns (p ++ [Event.closeRequested t]) = peerSyns p :=
  peerSyns_snoc_nonrx p (.closeRequested t) (fun _ h => by cases h)

theorem established_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    established a (p ++ [Event.closeRequested t]) = established a p := by
  unfold established; rw [peerSyn_snoc_closeRequested, sndState_snoc_closeRequested]

theorem ourFinSeq_snoc_closeRequested (p : List Event) (t : Nat) :
    ourFinSeq (p ++ [Event.closeRequested t]) = ourFinSeq p := by
  unfold ourFinSeq; rw [txs_snoc_closeRequested]

theorem ourFinAcked_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    ourFinAcked a (p ++ [Event.closeRequested t]) = ourFinAcked a p := by
  unfold ourFinAcked; rw [ourFinSeq_snoc_closeRequested, sndState_snoc_closeRequested]

theorem receiveState_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    receiveState a (p ++ [Event.closeRequested t]) = receiveState a p := by
  unfold receiveState; rw [withPrefix_snoc, List.foldl_append]; rfl

theorem peerFinSeq_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    peerFinSeq a (p ++ [Event.closeRequested t]) = peerFinSeq a p := by
  unfold peerFinSeq; rw [receiveState_snoc_closeRequested]

theorem timeWait_snoc_closeRequested_of_not_ourFinAcked (a : Agreed) (p : List Event) (t : Nat)
    (hnfa : ourFinAcked a p = false) :
    timeWait a (p ++ [Event.closeRequested t]) = false := by
  unfold timeWait; rw [ourFinAcked_snoc_closeRequested, hnfa]; simp

theorem phase_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    phase a (p ++ [Event.closeRequested t]) = phase a p := by
  unfold phase
  rw [established_snoc_closeRequested, peerSyn_snoc_closeRequested,
    ourSyns_snoc_closeRequested, ourFinSeq_snoc_closeRequested]

theorem sentAcks_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    sentAcks a (p ++ [Event.closeRequested t]) = sentAcks a p := by
  unfold sentAcks; rw [withPrefix_snoc, List.foldl_append]; rfl

theorem tsState_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    tsState a (p ++ [Event.closeRequested t]) = tsState a p := by
  unfold tsState; rw [withPrefix_snoc, List.foldl_append]; rfl

theorem crossingSyns_snoc_closeRequested (p : List Event) (t : Nat) :
    crossingSyns (p ++ [Event.closeRequested t]) = crossingSyns p := by
  unfold crossingSyns; rw [ourSyns_snoc_closeRequested, rxs_snoc_closeRequested]

theorem crossingOptionsSettled_snoc_closeRequested (p : List Event) (t : Nat) :
    crossingOptionsSettled (p ++ [Event.closeRequested t]) = crossingOptionsSettled p := by
  unfold crossingOptionsSettled
  rw [TcpProtoSpec.Progress.crossingAckSeen_snoc_other p _ rfl rfl, ourSyns_snoc_closeRequested,
    peerSyns_snoc_closeRequested]

theorem passiveOpen_snoc_closeRequested (p : List Event) (t : Nat) :
    passiveOpen (p ++ [Event.closeRequested t]) = passiveOpen p := by
  unfold passiveOpen; rw [peerSyn_snoc_closeRequested]

theorem reopenedLog_snoc_closeRequested (p : List Event) (t : Nat) :
    reopenedLog (p ++ [Event.closeRequested t]) = reopenedLog p := by
  unfold reopenedLog; rw [peerSyn_snoc_closeRequested]

theorem rcvUpOffset_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    rcvUpOffset a (p ++ [Event.closeRequested t]) = rcvUpOffset a p := by
  unfold rcvUpOffset; rw [withPrefix_snoc, List.foldl_append]; rfl

theorem ackedStreamOffset_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    ackedStreamOffset a (p ++ [Event.closeRequested t]) = ackedStreamOffset a p := by
  unfold ackedStreamOffset
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  have hstep : sndStep a (sndState a p) (p, Event.closeRequested t) = sndState a p := rfl
  rw [hstep]
  have hltf : lt32 (sndState a p).una (sndState a p).una = false := by
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]; simp [TcpProtoSpec.Before.lt32, UInt32.sub_self]
  simp [hltf]

theorem keepAlivesUnanswered_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    keepAlivesUnanswered a (p ++ [Event.closeRequested t]) = keepAlivesUnanswered a p := by
  unfold keepAlivesUnanswered; rw [withPrefix_snoc, List.foldl_append]; rfl

theorem lastKeepAliveTime_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    lastKeepAliveTime a (p ++ [Event.closeRequested t]) = lastKeepAliveTime a p := by
  unfold lastKeepAliveTime; rw [withPrefix_snoc, List.foldl_append]; rfl

private theorem peerAckWindow_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    peerAckWindow a (p ++ [Event.closeRequested t]) = peerAckWindow a p := by
  unfold peerAckWindow; rw [sndState_snoc_closeRequested]

theorem probesAnswered_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    probesAnswered a (p ++ [Event.closeRequested t]) = probesAnswered a p :=
  TcpLayerTopTimersUserTimeout.probesAnswered_snoc_nonTxRx a p _ (fun _ h => by cases h)
    (fun _ h => by cases h)

theorem ackAllowance_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    ackAllowance a (p ++ [Event.closeRequested t]) = ackAllowance a p := by
  unfold ackAllowance; rw [withPrefix_snoc, List.foldl_append]; rfl

theorem eceOn_snoc_closeRequested (p : List Event) (t : Nat) :
    eceOn (p ++ [Event.closeRequested t]) = eceOn p := by
  unfold eceOn; rw [rxs_snoc_closeRequested]

theorem cwrPending_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    cwrPending a (p ++ [Event.closeRequested t]) = cwrPending a p := by
  unfold cwrPending; rw [withPrefix_snoc, List.foldl_append]; rfl

theorem ectEver_snoc_closeRequested (p : List Event) (t : Nat) :
    ectEver (p ++ [Event.closeRequested t]) = ectEver p := by
  unfold ectEver; rw [txs_snoc_closeRequested]

theorem ecnMayMark_snoc_closeRequested (p : List Event) (t : Nat) :
    ecnMayMark (p ++ [Event.closeRequested t]) = ecnMayMark p := by
  unfold ecnMayMark; rw [txs_snoc_closeRequested, peerSyns_snoc_closeRequested]

theorem ecnRequired_snoc_closeRequested (p : List Event) (t : Nat) :
    ecnRequired (p ++ [Event.closeRequested t]) = ecnRequired p := by
  unfold ecnRequired; rw [txs_snoc_closeRequested, peerSyns_snoc_closeRequested]

theorem sentBefore_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) (y : UInt32) :
    sentBefore a (p ++ [Event.closeRequested t]) y = sentBefore a p y := by
  unfold sentBefore sentOctets; rw [withPrefix_snoc, List.foldl_append]; rfl

theorem rcvdData_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    rcvdData a (p ++ [Event.closeRequested t]) = rcvdData a p := by
  unfold rcvdData; rw [withPrefix_snoc, List.map_append, List.sum_append]; simp

theorem recvOctets_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    recvOctets a (p ++ [Event.closeRequested t]) = recvOctets a p := by
  unfold recvOctets; rw [withPrefix_snoc, List.foldl_append]; rfl

theorem acceptedBytes_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    acceptedBytes a (p ++ [Event.closeRequested t]) = acceptedBytes a p := by
  unfold acceptedBytes; rw [withPrefix_snoc, List.foldl_append]; rfl

theorem earliestOutstanding_snoc_closeRequested (a : Agreed) (p : List Event) (t : Nat) :
    earliestOutstanding a (p ++ [Event.closeRequested t]) = earliestOutstanding a p := by
  unfold earliestOutstanding; rw [sndState_snoc_closeRequested]

theorem closing_snoc_closeRequested_of_not_closing (a : Agreed) (p : List Event) (t : Nat)
    (hcl : closing a p = false) (hnfa : ourFinAcked a p = false) :
    closing a (p ++ [Event.closeRequested t]) = false := by
  unfold closing
  rw [peerFinSeq_snoc_closeRequested, ourFinAcked_snoc_closeRequested, hnfa]
  cases hpfs : peerFinSeq a p with
  | none => simp
  | some _ =>
    have hac0 : activeClose a p = false := by
      unfold closing at hcl; rw [hpfs, hnfa] at hcl; simpa using hcl
    unfold activeClose at hac0 ⊢
    rw [withPrefix_snoc, List.find?_append]
    cases hf : (withPrefix p).find? _ with
    | some pe => rw [hf] at hac0; simpa using hac0
    | none => simp [hpfs]

theorem rtoRecoveryPoint_snoc_close {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) :
    rtoRecoveryPoint a (tr ++ [Entry.user t .close]) = rtoRecoveryPoint a tr := by
  unfold rtoRecoveryPoint prefixes; rw [prefixesAux_snoc, List.foldl_append]; rfl

theorem urgentEndOffset_snoc_close {M : Type} (tr : List (Entry M)) (t : Nat) :
    urgentEndOffset (tr ++ [Entry.user t .close]) = urgentEndOffset tr := by
  unfold urgentEndOffset prefixes; rw [prefixesAux_snoc, List.foldl_append]; rfl

theorem rtoAfter_snoc_close {M : Type} (prof : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) :
    rtoAfter prof a (tr ++ [Entry.user t .close]) = rtoAfter prof a tr := by
  unfold rtoAfter prefixes
  rw [prefixesAux_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold rtoStep
  rw [List.nil_append, proj_snoc_close_user, established_snoc_closeRequested]
  cases established a (proj tr) <;> simp

theorem lastSend_snoc_close {M : Type} (prof : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (y : UInt32) :
    lastSend prof a (tr ++ [Entry.user t .close]) y = lastSend prof a tr y := by
  unfold lastSend prefixes; rw [prefixesAux_snoc, List.foldl_append]; rfl

theorem stalledSince_snoc_close {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (y : UInt32) (hout : outstanding (sndState a (proj tr)) y = true) :
    stalledSince a (tr ++ [Entry.user t .close]) y = stalledSince a tr y := by
  unfold stalledSince prefixes
  rw [prefixesAux_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  rw [List.nil_append, proj_snoc_close_user, sndState_snoc_closeRequested, hout]; rfl

theorem probeTransmissions_snoc_close {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (y : UInt32) (hout : outstanding (sndState a (proj tr)) y = true) :
    probeTransmissions a (tr ++ [Entry.user t .close]) y = probeTransmissions a tr y := by
  unfold probeTransmissions prefixes
  rw [prefixesAux_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  rw [List.nil_append, proj_snoc_close_user, sndState_snoc_closeRequested, hout]; rfl

theorem sameStall_snoc_close {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (y : UInt32) (k : Nat) (h : sameStall a tr y k tr.length) :
    sameStall a (tr ++ [Entry.user t .close]) y k (tr ++ [Entry.user t .close]).length := by
  obtain ⟨hkl, hmid, hzw⟩ := h
  have hlen : (tr ++ [Entry.user t .close]).length = tr.length + 1 := by simp
  have hst_end : sndState a (proj ((tr ++ [Entry.user t .close]).take (tr.length + 1))) =
      sndState a (proj (tr.take tr.length)) := by
    rw [← hlen, List.take_length, List.take_length, proj_snoc_close_user, sndState_snoc_closeRequested]
  refine ⟨by omega, fun l hl1 hl2 => ?_, fun l r m hl1 hl2 hget hack hproc => ?_⟩
  · rw [hlen] at hl2 ⊢
    by_cases hle : l ≤ tr.length
    · rw [List.take_append_of_le_length hle, hst_end]
      exact hmid l hl1 hle
    · have hleq : l = tr.length + 1 := by omega
      subst hleq
      rw [hst_end]
      exact hmid tr.length (by omega) (Nat.le_refl _)
  · rw [hlen] at hl2
    by_cases hlt : l < tr.length
    · rw [List.getElem?_append_left hlt] at hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt),
        List.take_append_of_le_length (by omega)]
      exact hzw l r m hl1 hlt hget hack hproc
    · have hleq : l = tr.length := by omega
      subst hleq; simp at hget

theorem outstanding_una_of_lt {a : Agreed} {p : List Event} {una max : Nat}
    (hiss : (sndState a p).iss.isSome = true)
    (huna : (sndState a p).una = UInt32.ofNat una)
    (hnxt : (sndState a p).nxt = UInt32.ofNat max)
    (hlt : una < max) (hspan : max - una ≤ 1073741826) :
    outstanding (sndState a p) (UInt32.ofNat una) = true := by
  have hsub : (UInt32.ofNat max - UInt32.ofNat una).toNat = max - una := by
    have h1 : UInt32.ofNat max - UInt32.ofNat una = UInt32.ofNat (max - una) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_ofNat']
      have hsz : UInt32.size = 4294967296 := rfl
      omega
    rw [h1, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hne : UInt32.ofNat una ≠ UInt32.ofNat max := by
    intro heq
    have h0 : (UInt32.ofNat max - UInt32.ofNat una).toNat = 0 := by rw [← heq]; simp
    omega
  unfold outstanding
  rw [← TcpProtoSpec.SerialEquivalence.inRange32_eq]
  unfold TcpProtoSpec.Before.inRange32
  rw [hiss, huna, hnxt, hsub]
  simp
  omega

theorem reducedThisWindow_snoc_close {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) :
    reducedThisWindow a (tr ++ [Entry.user t .close]) = reducedThisWindow a tr := by
  unfold reducedThisWindow
  rw [lastReductionOffset_snoc_close, proj_snoc_close_user, ackedStreamOffset_snoc_closeRequested,
    sentNew_snoc_close]

theorem sentOnce_snoc_close_iff {M : Type} (a : Agreed) (tr : List (Entry M)) (t i : Nat)
    (hi : i < tr.length) (s : Tx) :
    sentOnce a (tr ++ [Entry.user t .close]) i s ↔ sentOnce a tr i s := by
  constructor
  · intro h j hj hji z m hzj hss y hocc hout
    apply h j (by simp; omega) hji z m (by rwa [List.getElem?_append_left hj])
      (by rwa [List.take_append_of_le_length (Nat.le_of_lt hj)]) y hocc
    intro l hl1 hl2
    have hle : l ≤ tr.length := by omega
    rw [List.take_append_of_le_length hle]
    exact hout l hl1 hl2
  · intro h j hj hji z m hzj hss y hocc hout
    have hjlt : j < tr.length := by
      simp only [List.length_append, List.length_singleton] at hj
      by_contra hge
      have hjeq : j = tr.length := by omega
      subst hjeq; simp at hzj
    rw [List.getElem?_append_left hjlt] at hzj
    rw [List.take_append_of_le_length (Nat.le_of_lt hjlt)] at hss
    apply h j hjlt hji z m hzj hss y hocc
    intro l hl1 hl2
    have hle : l ≤ tr.length := by omega
    have h0 := hout l hl1 hl2
    rwa [List.take_append_of_le_length hle] at h0

theorem reportsOn_snoc_close {M : Type} (cfg : EndpointConfig) (tr : List (Entry M)) (t : Nat) :
    reportsOn cfg (tr ++ [Entry.user t .close]) = reportsOn cfg tr := by
  unfold reportsOn; rw [settingsNow_snoc_close]

theorem diffservNow_snoc_close {M : Type} (cfg : EndpointConfig) (tr : List (Entry M)) (t : Nat) :
    diffservNow cfg (tr ++ [Entry.user t .close]) = diffservNow cfg tr := by
  unfold diffservNow; rw [settingsNow_snoc_close]

theorem ttlNow_snoc_close {M : Type} (cfg : EndpointConfig) (tr : List (Entry M)) (t : Nat) :
    ttlNow cfg (tr ++ [Entry.user t .close]) = ttlNow cfg tr := by
  unfold ttlNow; rw [settingsNow_snoc_close]

/-- A CLOSE call changes no setting the saved TIME-WAIT body reads from the live trace. -/
theorem reopenBody_snoc_close {config : memory.Config} {key : Std.Array U8 32#usize}
    {inc inc' prev : Inc Msg} {sv : conn.Incarnation} {settings : conn.Settings}
    {prevMax : U64} {ends : conn.Ends} {stored now t : Nat}
    (body : TcpLayerTopTimersTickSlot.ReopenBody config key inc prev sv settings prevMax ends
      stored now)
    (pair : inc'.pair = inc.pair) (ent : entries inc'.log = entries inc.log ++ [.user t .close]) :
    TcpLayerTopTimersTickSlot.ReopenBody config key inc' prev sv settings prevMax ends
      stored now := by
  unfold TcpLayerTopTimersTickSlot.ReopenBody at body ⊢
  dsimp only at body ⊢
  rw [pair, ent, nagleOn_snoc_close, cubicOn_snoc_close, r2Now_snoc_close,
    userTimeoutNow_snoc_close, keepAliveNow_snoc_close, reportsOn_snoc_close,
    diffservNow_snoc_close, ttlNow_snoc_close]
  exact body

theorem openedPassively_snoc_close {M : Type} (tr : List (Entry M)) (t : Nat) :
    openedPassively (tr ++ [Entry.user t .close]) = openedPassively tr := by
  unfold openedPassively; rw [lastCall_snoc_close _ _ _ rfl]

theorem listening_snoc_close {M : Type} (tr : List (Entry M)) (t : Nat) :
    listening (tr ++ [Entry.user t .close]) = listening tr := by
  unfold listening
  rw [lastCall_snoc_close _ _ _ rfl, proj_snoc_close_user, ended_snoc_closeRequested,
    peerSyn_snoc_closeRequested, ourSyns_snoc_closeRequested]

theorem connectionLive_snoc_close {M : Type} (a : Agreed) (tr : List (Entry M))
    (reopened : Bool) (t : Nat) :
    connectionLive a (tr ++ [Entry.user t .close]) reopened = connectionLive a tr reopened := by
  unfold connectionLive
  rw [List.any_append, proj_snoc_close_user, ended_snoc_closeRequested, phase_snoc_closeRequested]
  simp [Entry.openCall]

private theorem listens_extendLast_close {M : Type} (inc : Inc M) (t : Nat) :
    listens (TcpLayerTopRecoverable.extendLast inc (.entry (.user t .close))).log =
      listens inc.log := by
  unfold listens
  rw [entries_extendLast_entry, lastCall_snoc_close _ _ _ rfl]

theorem userCallsStateOk_of_endpoint {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry M)} {reopened : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened) :
    UserCallsStateOk a tr reopened :=
  htr.user_calls_state

end TcpLayerTopCloseCall
