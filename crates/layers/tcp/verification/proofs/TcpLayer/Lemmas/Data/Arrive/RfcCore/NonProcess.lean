import TcpLayer.Lemmas.Data.EcnRefused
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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Lists.RecvOctetsHeldSubsetQueued
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived

/-! # TcpLayerTopDataArriveRfcCore: observers unchanged by a non-process arrival (IsNonProcessReply) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveRfcCore
open TcpLayerAcceptable (lifted dist)
open TcpLayerArrive (ofNat32 ok_inj le32_nat lt32_nat)

/-! ## Non-process arrival invariance (`IsNonProcessReply`) -/

/-- A non-ending, non-processing receive action: `.replyAck` or `.dropSilent`. -/
def IsNonProcessReply (act : RxAction) : Prop :=
  act = .replyAck ∨ act = .dropSilent

theorem isNonProcessReply_ne_process {act : RxAction} (h : IsNonProcessReply act) :
    act ≠ .process := by rcases h with rfl | rfl <;> decide

theorem rx_taken_false_of_ne_process {x : Rx} (h : x.d.action ≠ .process) :
    x.taken = false := by
  unfold Rx.taken
  have h1 : (x.d.action == .process) = false := beq_false_of_ne h
  simp [h1]

theorem sndStep_nonProcess (a : Agreed) (st : SndState) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) :
    sndStep a st (p, .received x) = st := by
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  simp [sndStep, h1]

theorem sndState_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) :
    sndState a (p ++ [.received x]) = sndState a p := by
  unfold sndState
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact sndStep_nonProcess a _ p x hne

theorem receiveState_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx) (rs : ReceiveState)
    (hne : x.d.action ≠ .process)
    (hrs : receiveState a p = some rs)
    (hq : x.d.queued = rs.queued) :
    receiveState a (p ++ [.received x]) = some rs := by
  unfold receiveState
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change receiveStep a (receiveState a p) (p, .received x) = some rs
  rw [hrs]
  simp only [receiveStep, receiveArrival, rx_taken_false_of_ne_process hne, Bool.not_false, ↓reduceIte,
    Option.map_some, hq]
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

theorem receiveState_snoc_nonProcess_none (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process)
    (hrs : receiveState a p = none) :
    receiveState a (p ++ [.received x]) = none := by
  unfold receiveState
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change receiveStep a (receiveState a p) (p, .received x) = none
  rw [hrs]
  simp [receiveStep, receiveArrival, rx_taken_false_of_ne_process hne]

theorem peerFinSeq_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx) (rs : ReceiveState)
    (hne : x.d.action ≠ .process) (hrs : receiveState a p = some rs) (hq : x.d.queued = rs.queued) :
    peerFinSeq a (p ++ [.received x]) = peerFinSeq a p := by
  unfold peerFinSeq
  rw [receiveState_snoc_nonProcess a p x rs hne hrs hq, hrs]

theorem peerFinSeq_snoc_nonProcess_gen (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process)
    (hq : ∀ rs, receiveState a p = some rs → x.d.queued = rs.queued) :
    peerFinSeq a (p ++ [.received x]) = peerFinSeq a p := by
  unfold peerFinSeq
  cases hrs : receiveState a p with
  | none => rw [receiveState_snoc_nonProcess_none a p x hne hrs]
  | some rs => rw [receiveState_snoc_nonProcess a p x rs hne hrs (hq rs hrs)]

theorem tsState_isSome_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) (hs : (tsState a p).isSome = true) :
    (tsState a (p ++ [.received x])).isSome = true := by
  conv_lhs => unfold tsState
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (tsStep a (tsState a p) (p, .received x)).isSome = true
  cases hc : tsState a p with
  | none => rw [hc] at hs; cases hs
  | some tc =>
    unfold tsStep rxEffect
    have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
    by_cases hps : (peerSyn p).isNone = true
    · simp [hps, h1]
    · simp only [hps, Bool.false_eq_true, ↓reduceIte]
      by_cases ht : tsOkNow a p = true <;> simp [ht]

theorem sentAcks_snoc_rx (a : Agreed) (p : List Event) (x : Rx) :
    sentAcks a (p ++ [.received x]) =
      if (peerSyn p).isSome then (sentAcks a p).filterMap (remainingWindow x.d.rcvNxt)
      else sentAcks a p := by
  unfold sentAcks
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem bytesSent_snoc_rx (p : List Event) (x : Rx) (t : Nat) :
    bytesSent (p ++ [.received x]) t = bytesSent p t := by
  unfold bytesSent; rw [txs_snoc_received]

theorem rxs_process_ack_snoc_nonProcess (p : List Event) (x : Rx) (hne : x.d.action ≠ .process) :
    (rxs (p ++ [.received x])).filter (fun r => r.d.action == .process && r.seg.header.flags.ack) =
      (rxs p).filter (fun r => r.d.action == .process && r.seg.header.flags.ack) := by
  rw [rxs_snoc_received, List.filter_append]
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  simp [h1]

theorem rxs_process_snoc_nonProcess (p : List Event) (x : Rx) (hne : x.d.action ≠ .process) :
    (rxs (p ++ [.received x])).filter (fun r => r.d.action == .process) =
      (rxs p).filter (fun r => r.d.action == .process) := by
  rw [rxs_snoc_received, List.filter_append]
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  simp [h1]

theorem rcvUpOffset_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx) (hne : x.d.action ≠ .process) :
    rcvUpOffset a (p ++ [.received x]) = rcvUpOffset a p := by
  unfold rcvUpOffset
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  simp [h1]

theorem keepAlivesUnanswered_snoc_nonProcess {Message : Type} (a : Agreed) (tr : List (Entry Message))
    (x : Rx) {m : RecvMore} (hne : x.d.action ≠ .process) :
    keepAlivesUnanswered a (tr ++ [.received x m]) = keepAlivesUnanswered a tr := by
  unfold keepAlivesUnanswered
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  simp [h1]

theorem lastKeepAliveTime_snoc_nonProcess {Message : Type} (a : Agreed) (tr : List (Entry Message))
    (x : Rx) {m : RecvMore} (hne : x.d.action ≠ .process) :
    lastKeepAliveTime a (tr ++ [.received x m]) = lastKeepAliveTime a tr := by
  unfold lastKeepAliveTime
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  simp [h1]

theorem probesAnswered_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx) (hne : x.d.action ≠ .process) :
    probesAnswered a (p ++ [.received x]) = probesAnswered a p := by
  unfold probesAnswered
  have hzero : adoptedZero a (p ++ [.received x]) = adoptedZero a p := by
    unfold adoptedZero effectiveWindow; rw [sndState_snoc_nonProcess a p x hne]
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  rw [hzero, withPrefix_snoc, List.filter_append]
  simp only [List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  cases hgl : ((withPrefix p).filter fun pe => match pe.2 with
      | .sent x => isEffProbe a pe.1 x.seg | _ => false).getLast? with
  | none => rfl
  | some last =>
    have hmem := List.mem_of_getLast? hgl
    have hmem_wp := (List.mem_filter.mp hmem).1
    have hlen_le : last.1.length + 1 ≤ (withPrefix p).length := by
      have hsub : ∀ acc l (pe : List Event × Event), pe ∈ withPrefixAux acc l →
          pe.1.length + 1 ≤ acc.length + l.length := by
        intro acc l
        induction l generalizing acc with
        | nil => intro pe h; simp [withPrefixAux] at h
        | cons hd tl ih =>
          intro pe h; simp only [withPrefixAux, List.mem_cons] at h
          rcases h with rfl | h
          · simp
          · have := ih (acc ++ [hd]) pe h; simp at this ⊢; omega
      have h1' := hsub [] p last hmem_wp
      have hlen_wp : (withPrefix p).length = p.length := by
        have hlen_aux : ∀ acc l, (withPrefixAux acc l).length = l.length := by
          intro acc l; induction l generalizing acc with
          | nil => rfl
          | cons hd tl ih => simp [withPrefixAux, ih]
        exact hlen_aux [] p
      rw [hlen_wp]; simpa using h1'
    dsimp only
    rw [List.drop_append_of_le_length hlen_le, List.any_append, List.any_append]
    simp [h1, opensWindow]

theorem urgentEndOffset_snoc_rx {Message : Type} (tr : List (Entry Message)) (x : Rx) (m : RecvMore) :
    urgentEndOffset (tr ++ [.received x m]) = urgentEndOffset tr := by
  unfold urgentEndOffset
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem rtoRecoveryPoint_snoc_nonProcess {Message : Type} (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) (hne : x.d.action ≠ .process) :
    rtoRecoveryPoint a (tr ++ [.received x m]) = rtoRecoveryPoint a tr := by
  conv_lhs => unfold rtoRecoveryPoint
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have han : acksNew a (proj tr) x = false := by
    unfold acksNew; rw [sndState_snoc_nonProcess a (proj tr) x hne]; exact lt32_self_false _
  change (match rtoRecoveryPoint a tr with
    | none => none
    | some rp => if (acksNew a (proj tr) x && le32 rp (sndState a (proj (tr ++ [.received x m]))).una) = true
        then none else rtoRecoveryPoint a tr) = rtoRecoveryPoint a tr
  cases h : rtoRecoveryPoint a tr <;> simp [han, h]

theorem ackedStreamOffset_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) :
    ackedStreamOffset a (p ++ [.received x]) = ackedStreamOffset a p := by
  unfold ackedStreamOffset
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [sndStep_nonProcess a _ p x hne, lt32_self_false]

theorem outstanding_una_true_rfc (st : SndState) (u m : Nat)
    (hiss : st.iss.isSome = true) (huna : st.una = UInt32.ofNat u) (hnxt : st.nxt = UInt32.ofNat m)
    (hlt : u < m) (hdiff : m - u ≤ 1073741826) :
    outstanding st (UInt32.ofNat u) = true := by
  unfold outstanding
  rw [hiss, Bool.true_and, ← TcpProtoSpec.SerialEquivalence.inRange32_eq, huna, hnxt]
  have hzero : (UInt32.ofNat u - UInt32.ofNat u).toNat = 0 := by
    change ((UInt32.ofNat u).toBitVec - (UInt32.ofNat u).toBitVec).toNat = 0; simp
  have hsub : (UInt32.ofNat m - UInt32.ofNat u).toNat = m - u := by
    rw [UInt32.toNat_sub, ofNat32, ofNat32]
    have h1 : m % 4294967296 = (u + (m - u)) % 4294967296 := by congr 1; omega
    omega
  change decide ((UInt32.ofNat u - UInt32.ofNat u).toNat < (UInt32.ofNat m - UInt32.ofNat u).toNat) = true
  rw [hzero, hsub]; simp [hlt]

theorem retrans_rto_snoc_nonProcess {Message : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry Message)) (x : Rx) (m : RecvMore) (hne : x.d.action ≠ .process) :
    (∀ y, outstanding (sndState a (proj tr)) y = true →
      stalledSince a (tr ++ [Entry.received x m]) y = stalledSince a tr y) ∧
    (∀ y, outstanding (sndState a (proj tr)) y = true →
      probeTransmissions a (tr ++ [Entry.received x m]) y = probeTransmissions a tr y) ∧
    (∀ y k, outstanding (sndState a (proj tr)) y = true →
      sameStall a tr y k tr.length → sameStall a (tr ++ [Entry.received x m]) y k (tr ++ [Entry.received x m]).length) ∧
    rtoAfter p a (tr ++ [Entry.received x m]) = rtoAfter p a tr ∧
    (∀ y, lastSend p a (tr ++ [Entry.received x m]) y = lastSend p a tr y) := by
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  have hsnd : sndState a (proj (tr ++ [Entry.received x m])) = sndState a (proj tr) := by
    rw [proj_snoc_received]; exact sndState_snoc_nonProcess a (proj tr) x hne
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hout
    unfold stalledSince
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only; rw [hsnd, hout, h1]; simp
  · intro y hout
    unfold probeTransmissions
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only; rw [hsnd, hout, h1]; simp
  · intro y k hout ⟨hk, hmid, hrx⟩
    have hlen : (tr ++ [Entry.received x m]).length = tr.length + 1 := by simp
    refine ⟨by omega, fun l hl1 hl2 => ?_, fun l r m0 hl1 hl2 hl => ?_⟩
    · have htake_end : sndState a (proj ((tr ++ [Entry.received x m]).take (tr ++ [Entry.received x m]).length)) =
          sndState a (proj tr) := by
        rw [List.take_length]; exact hsnd
      rw [htake_end]
      rcases Nat.lt_or_eq_of_le (show l ≤ tr.length + 1 by omega) with hlt | heq
      · have hle : l ≤ tr.length := by omega
        rw [List.take_append_of_le_length hle]
        have := hmid l hl1 hle
        rw [List.take_length] at this; exact this
      · rw [heq, ← hlen, List.take_length, hsnd]; exact ⟨hout, rfl⟩
    · intro hack hproc
      have hlt : l < tr.length := by
        by_contra hge
        have heq : l = tr.length := by omega
        subst heq; simp at hl; obtain ⟨rfl, rfl⟩ := hl
        exact absurd hproc hne
      rw [List.getElem?_append_left hlt] at hl
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt), List.take_append_of_le_length (by omega)]
      exact hrx l r m0 hl1 hlt hl hack hproc
  · unfold rtoAfter
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    unfold rtoStep; dsimp only
    rw [proj_snoc_received]
    have hest : established a (proj tr ++ [Event.received x]) = established a (proj tr) := by
      unfold established
      rw [sndState_snoc_nonProcess a (proj tr) x hne]
      have hps : peerSyn (proj tr ++ [Event.received x]) = peerSyn (proj tr) := by
        unfold peerSyn; rw [rxs_snoc_received, List.find?_append]
        cases (rxs (proj tr)).find? (fun r => r.seg.isSyn && (r.d.action == .process)) <;> simp [h1]
      rw [hps]
    rw [hest]
    cases established a (proj tr) <;> simp
  · intro y
    have hest : established a (proj (tr ++ [Entry.received x m])) = established a (proj tr) := by
      rw [proj_snoc_received]
      unfold established
      rw [sndState_snoc_nonProcess a (proj tr) x hne]
      have hps : peerSyn (proj tr ++ [Event.received x]) = peerSyn (proj tr) := by
        unfold peerSyn; rw [rxs_snoc_received, List.find?_append]
        cases (rxs (proj tr)).find? (fun r => r.seg.isSyn && (r.d.action == .process)) <;> simp [h1]
      rw [hps]
    have hno : synRtoReinit p a tr (Entry.received x m) = false := by
      unfold synRtoReinit; rw [hest]; cases established a (proj tr) <;> simp
    unfold lastSend
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [hno]
    all_goals rfl

theorem ended_snoc_nonProcessReply (p : List Event) (x : Rx) (h : IsNonProcessReply x.d.action) :
    ended (p ++ [.received x]) = ended p := by
  unfold ended
  rw [withPrefix_snoc, List.any_append, List.any_cons, List.any_nil]
  rcases h with h | h <;> simp [h]

theorem awaitingRstClose_snoc_nonProcessReply (p : List Event) (x : Rx)
    (h : IsNonProcessReply x.d.action) :
    awaitingRstClose (p ++ [.received x]) = false := by
  unfold awaitingRstClose lastRxTx
  rw [List.filter_append]
  simp only [List.filter_cons, List.filter_nil, ↓reduceIte,
    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
  rcases h with h | h <;> simp [h]

theorem pendingAbort_snoc_rx (a : Agreed) (p : List Event) (x : Rx) :
    pendingAbort a (p ++ [.received x]) = false := by
  unfold pendingAbort
  simp

theorem owedReplies_snoc_dropSilent (a : Agreed) (p : List Event) (x : Rx)
    (h : x.d.action = .dropSilent) :
    owedReplies a (p ++ [.received x]) = owedReplies a p := by
  unfold owedReplies
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [TcpProtoSpec.owedStep, demandedReply, h, settleOwed_of_not_process]

theorem owedReplies_snoc_replyAck (a : Agreed) (p : List Event) (x : Rx)
    (h : x.d.action = .replyAck) :
    owedReplies a (p ++ [.received x]) = queueDemand (owedReplies a p)
      (if passiveSynRetry a p x then .synAck else .ack x.d.rcvNxt) true := by
  unfold owedReplies
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases retry : passiveSynRetry a p x with
  | false => simp [TcpProtoSpec.owedStep, demandedReply_ordinary h retry, h, settleOwed_of_not_process]
  | true => simp [TcpProtoSpec.owedStep, demandedReply_retry h retry, h, settleOwed_of_not_process]

theorem owedReplies_snoc_ordinaryAck (a : Agreed) (p : List Event) (x : Rx)
    (h : x.d.action = .replyAck) (ordinary : passiveSynRetry a p x = false) :
    owedReplies a (p ++ [.received x]) = owedReplies a p ++ [.ack x.d.rcvNxt] := by
  rw [owedReplies_snoc_replyAck a p x h, ordinary]
  exact queueDemand_ordinary (by simp)

theorem no_owed_rst_snoc_nonProcessReply (a : Agreed) (p : List Event) (x : Rx)
    (h : IsNonProcessReply x.d.action)
    (hno : ∀ o, Reply.rst o ∉ owedReplies a p) :
    ∀ o, Reply.rst o ∉ owedReplies a (p ++ [.received x]) := by
  rcases h with h | h
  · rw [owedReplies_snoc_replyAck a p x h]
    intro o
    cases retry : passiveSynRetry a p x <;> simp [hno]
  · rw [owedReplies_snoc_dropSilent a p x h]
    exact hno

theorem peerSyn_snoc_nonProcess (p : List Event) (x : Rx) (hne : x.d.action ≠ .process) :
    peerSyn (p ++ [.received x]) = peerSyn p := by
  unfold peerSyn
  rw [rxs_snoc_received, List.find?_append]
  cases h : (rxs p).find? (fun r => r.seg.isSyn && (r.d.action == .process)) with
  | some _ => rfl
  | none =>
    have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
    simp [h1]

theorem passiveOpen_snoc_nonProcess (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) :
    passiveOpen (p ++ [.received x]) = passiveOpen p := by
  unfold passiveOpen
  rw [peerSyn_snoc_nonProcess p x hne]

theorem reopenedLog_snoc_nonProcess (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) :
    reopenedLog (p ++ [.received x]) = reopenedLog p := by
  unfold reopenedLog
  rw [peerSyn_snoc_nonProcess p x hne]

theorem peerSyns_snoc_nonProcess (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) (hnc : crossingSynAck p x = false) :
    peerSyns (p ++ [.received x]) = peerSyns p := by
  unfold peerSyns
  rw [rxs_snoc_received, withPrefix_snoc, List.find?_append, List.findSome?_append]
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  simp only [List.find?_cons, List.find?_nil, List.findSome?_cons, List.findSome?_nil,
    h1, hnc, Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.or_none]

theorem crossingAckSeen_snoc_nonProcess (p : List Event) (x : Rx) (hne : x.d.action ≠ .process) :
    crossingAckSeen (p ++ [.received x]) = crossingAckSeen p :=
  TcpProtoSpec.Progress.crossingAckSeen_snoc_np p x hne

theorem crossingSyns_snoc_nonProcess (p : List Event) (x : Rx) (hne : x.d.action ≠ .process) :
    crossingSyns (p ++ [.received x]) = crossingSyns p := by
  unfold crossingSyns
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  rw [ourSyns_snoc_received, rxs_snoc_received, List.any_append]
  simp [h1]

theorem established_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) :
    established a (p ++ [.received x]) = established a p := by
  unfold established
  rw [peerSyn_snoc_nonProcess p x hne, sndState_snoc_nonProcess a p x hne]

theorem ourFinSeq_snoc_rx (p : List Event) (x : Rx) :
    ourFinSeq (p ++ [.received x]) = ourFinSeq p := by
  unfold ourFinSeq; rw [txs_snoc_received]

theorem phase_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) :
    phase a (p ++ [.received x]) = phase a p := by
  unfold phase
  rw [established_snoc_nonProcess a p x hne, peerSyn_snoc_nonProcess p x hne,
      ourFinSeq_snoc_rx p x, ourSyns_snoc_received p x]

theorem activeClose_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx) :
    activeClose a (p ++ [.received x]) = activeClose a p := by
  unfold activeClose
  rw [withPrefix_snoc, List.find?_append]
  cases (withPrefix p).find? (fun pe => match pe.2 with
    | .sent t => t.seg.header.flags.fin && !t.seg.header.flags.rst | _ => false) <;> simp

theorem state_flags_snoc_nonProcess_gen (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process)
    (hq : ∀ rs, receiveState a p = some rs → x.d.queued = rs.queued) :
    timeWait a (p ++ [.received x]) = timeWait a p ∧
    closing a (p ++ [.received x]) = closing a p ∧
    lastAck a (p ++ [.received x]) = lastAck a p ∧
    ourFinAcked a (p ++ [.received x]) = ourFinAcked a p := by
  have hsnd := sndState_snoc_nonProcess a p x hne
  have hfin := ourFinSeq_snoc_rx p x
  have hpfin := peerFinSeq_snoc_nonProcess_gen a p x hne hq
  have hac := activeClose_snoc_nonProcess a p x
  have hofa : ourFinAcked a (p ++ [.received x]) = ourFinAcked a p := by
    unfold ourFinAcked; rw [hfin, hsnd]
  refine ⟨?_, ?_, ?_, hofa⟩
  · unfold timeWait; rw [hac, hofa, hpfin]
  · unfold closing; rw [hac, hpfin, hofa]
  · unfold lastAck; rw [hac, hfin, hpfin]

theorem state_flags_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx) (rs : ReceiveState)
    (hne : x.d.action ≠ .process) (hrs : receiveState a p = some rs) (hq : x.d.queued = rs.queued) :
    timeWait a (p ++ [.received x]) = timeWait a p ∧
    closing a (p ++ [.received x]) = closing a p ∧
    lastAck a (p ++ [.received x]) = lastAck a p ∧
    ourFinAcked a (p ++ [.received x]) = ourFinAcked a p :=
  state_flags_snoc_nonProcess_gen a p x hne (fun rs' hrs' => by rw [hrs] at hrs'; obtain rfl := Option.some.inj hrs'; exact hq)

theorem agreedOk_snoc_nonProcess (v : IpVersion) (r : Nat) (p : List Event) (x : Rx) (a : Agreed)
    (hne : x.d.action ≠ .process) (hnc : crossingSynAck p x = false)
    (hag : AgreedOk v r p a) :
    AgreedOk v r (p ++ [.received x]) a := by
  have hps := peerSyn_snoc_nonProcess p x hne
  have hpss := peerSyns_snoc_nonProcess p x hne hnc
  have hos := ourSyns_snoc_received p x
  have hcas := crossingAckSeen_snoc_nonProcess p x hne
  have hhs : handshakeSeen (p ++ [.received x]) = handshakeSeen p := by
    unfold handshakeSeen; rw [hps, hos]
  have hcs := crossingSyns_snoc_nonProcess p x hne
  have hws : windowScaleSeen (p ++ [.received x]) = windowScaleSeen p := by
    unfold windowScaleSeen; rw [hos, hpss]
  have hco : crossingOptionsSettled (p ++ [.received x]) = crossingOptionsSettled p := by
    unfold crossingOptionsSettled; rw [hcas, hos, hpss]
  unfold AgreedOk at hag ⊢
  rw [hps, hhs, hpss, hos, hcs, hws, hco]
  exact hag

theorem ecn_observers_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) (hnc : crossingSynAck p x = false) :
    ectEver (p ++ [.received x]) = ectEver p ∧
    (ecnMayMark (p ++ [.received x]) = true → ecnMayMark p = true) ∧
    (ecnRequired (p ++ [.received x]) = true → ecnRequired p = true) ∧
    cwrPending a (p ++ [.received x]) = cwrPending a p := by
  have peers := peerSyns_snoc_nonProcess p x hne hnc
  refine ⟨?_, TcpLayerEcnRefused.ecnMayMark_of_snoc peers, TcpLayerEcnRefused.ecnRequired_of_snoc peers, ?_⟩
  · unfold ectEver; rw [txs_snoc_received]
  · unfold cwrPending; rw [withPrefix_snoc, List.foldl_append]; rfl

theorem sentBefore_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx) (y : UInt32)
    (hne : x.d.action ≠ .process) :
    sentBefore a (p ++ [.received x]) y = sentBefore a p y := by
  unfold sentBefore sentOctets
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [sndState_snoc_nonProcess a p x hne, lt32_self_false, Bool.false_eq_true, ↓reduceIte]

theorem rcvdData_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx) (rs : ReceiveState)
    (hne : x.d.action ≠ .process) (hrs : receiveState a p = some rs) (hq : x.d.queued = rs.queued) :
    rcvdData a (p ++ [.received x]) = rcvdData a p := by
  unfold rcvdData
  rw [withPrefix_snoc, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [hrs, receiveState_snoc_nonProcess a p x rs hne hrs hq]
  have hsub : (rs.next - rs.next).toNat = 0 := by
    change (rs.next.toBitVec - rs.next.toBitVec).toNat = 0; simp
  simp [hsub]

theorem acceptedBytes_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) :
    acceptedBytes a (p ++ [.received x]) = acceptedBytes a p := by
  unfold acceptedBytes
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [rx_taken_false_of_ne_process hne, Bool.not_false, ↓reduceIte, List.append_nil]

theorem recvOctets_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx) (rs : ReceiveState)
    (hne : x.d.action ≠ .process) (hrs : receiveState a p = some rs) (hq : x.d.queued = rs.queued) :
    recvOctets a (p ++ [.received x]) = recvOctets a p := by
  unfold recvOctets
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change recvOctetStep a (recvOctets a p) (p, .received x) = recvOctets a p
  simp only [recvOctetStep, receiveState_snoc_nonProcess a p x rs hne hrs hq, hrs,
    Option.getD_some, rx_taken_false_of_ne_process hne, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, List.append_nil]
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

theorem peerOctets_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx) (rs : ReceiveState)
    (hne : x.d.action ≠ .process) (hrs : receiveState a p = some rs) (hq : x.d.queued = rs.queued) :
    peerOctets a (p ++ [.received x]) = peerOctets a p := by
  unfold peerOctets
  rw [recvOctets_snoc_nonProcess a p x rs hne hrs hq]

end TcpLayerTopDataArriveRfcCore
