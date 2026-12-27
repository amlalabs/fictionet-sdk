import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Close.Arrive.Rfc.ActiveCloseOfOurFinSeqSomePeerFinSeqNone
import TcpLayer.Lemmas.Close.Arrive.Rfc.ArriveFinToTimeWait
import TcpLayer.Lemmas.Close.Arrive.Rfc.SnocReceivedCloseReads
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.SentAcks.SentAcksSnocReceived
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # TcpLayerTopCloseArriveTwRfc: the protocol state a non-reopen TIME-WAIT arrival keeps -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopCloseArriveRfc
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwRfc

/-! ## Section 2: Protocol state preservation on non-reopen `TIME-WAIT` arrivals -/

theorem receiveState_snoc_tw {a : Agreed} {p : List Event} {rs : ReceiveState} {x : Rx}
    (hrs : receiveState a p = some rs) (hdone : rs.finDone = true) (hq : x.d.queued = rs.queued) :
    receiveState a (p ++ [.received x]) = some rs := by
  cases rs with
  | mk rn rq rf rfd =>
    simp only at hdone hq
    subst hdone
    unfold receiveState at hrs ⊢
    rw [withPrefix_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil, hrs]
    unfold receiveStep receiveArrival
    have hf : rf.filter (fun _ => true) = rf := by cases rf <;> rfl
    cases ht : x.taken <;> simp [ht, hq, hf]

theorem needsAck_tw_false {a : Agreed} {p : List Event} {rs : ReceiveState} {x : Rx}
    (hrs : receiveState a p = some rs) (hdone : rs.finDone = true) :
    needsAck a p x = false := by
  unfold needsAck receiveArrival
  rw [hrs]
  cases ht : x.taken
  · rfl
  · simp [ht, hdone, lt32_irrefl]

theorem rcvdData_snoc_tw {a : Agreed} {p : List Event} {rs : ReceiveState} {x : Rx}
    (hrs : receiveState a p = some rs) (hdone : rs.finDone = true) (hq : x.d.queued = rs.queued) :
    rcvdData a (p ++ [.received x]) = rcvdData a p := by
  unfold rcvdData
  rw [withPrefix_snoc_tw, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [hrs, receiveState_snoc_tw hrs hdone hq]
  dsimp only
  rw [hdone, UInt32.sub_self]
  simp

theorem recvOctets_snoc_tw_stream {a : Agreed} {p : List Event} {rs : ReceiveState} {x : Rx}
    (hrs : receiveState a p = some rs) (hdone : rs.finDone = true) (hq : x.d.queued = rs.queued) :
    (recvOctets a (p ++ [.received x])).stream = (recvOctets a p).stream := by
  unfold recvOctets
  rw [withPrefix_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold recvOctetStep
  rw [receiveState_snoc_tw hrs hdone hq, hrs]
  simp [hdone, UInt32.sub_self]

theorem recvOctets_snoc_tw_held_lookup {a : Agreed} {p : List Event} {rs : ReceiveState} {x : Rx}
    (hrs : receiveState a p = some rs) (hdone : rs.finDone = true) (hq : x.d.queued = rs.queued)
    {y : UInt32} (hmem : rs.queued.contains y = true) :
    (recvOctets a (p ++ [.received x])).held.lookup y = (recvOctets a p).held.lookup y := by
  unfold recvOctets
  rw [withPrefix_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold recvOctetStep
  rw [receiveState_snoc_tw hrs hdone hq, hrs]
  simp only [Option.getD_some, hdone, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    List.append_nil]
  suffices ∀ (xs : List (UInt32 × UInt8)),
      (xs.filter (fun h => rs.queued.contains h.1)).lookup y = xs.lookup y from this _
  intro xs; induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    by_cases hky : y = k
    · subst hky
      simp only [List.filter_cons, hmem, ↓reduceIte, List.lookup_cons, beq_self_eq_true]
    · have hbeq : (y == k) = false := beq_eq_false_iff_ne.mpr hky
      cases hck : rs.queued.contains k <;>
        simp only [List.filter_cons, hck, ↓reduceIte, Bool.false_eq_true, List.lookup_cons, hbeq, ih]

theorem acceptedBytes_snoc_sub {a : Agreed} {p : List Event} {x : Rx}
    {pair : Nat × UInt8} (h : pair ∈ acceptedBytes a p) :
    pair ∈ acceptedBytes a (p ++ [.received x]) := by
  unfold acceptedBytes at h ⊢
  rw [withPrefix_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  exact List.mem_append_left _ h

theorem sndState_snoc_tw {a : Agreed} {p : List Event} {x : Rx}
    (hiss : (sndState a p).iss.isSome = true)
    (huna_nxt : (sndState a p).una = (sndState a p).nxt)
    (hnsyn : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process) :
    let st := sndState a p
    let st' := sndState a (p ++ [.received x])
    st'.iss = st.iss ∧ st'.una = st.una ∧ st'.nxt = st.nxt ∧ st'.synAcked = st.synAcked ∧
    st'.maxWnd =
      if x.d.action == .process && x.seg.header.flags.ack then
        max st.maxWnd (peerWindow x.seg (sndShiftNow a p))
      else st.maxWnd := by
  have hstep : sndState a (p ++ [.received x]) = sndStep a (sndState a p) (p, .received x) := by
    unfold sndState; rw [withPrefix_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  rw [hstep]
  set st := sndState a p
  have hno_adv : ∀ ak, (lt32 st.una ak && le32 ak st.nxt) = false := fun ak => by
    rw [huna_nxt]
    cases h1 : lt32 st.nxt ak
    · rfl
    · cases h2 : le32 ak st.nxt
      · rfl
      · exfalso
        have hlt := (lt32_iff_sub_pos_lt st.nxt ak).mp h1
        have hle := (le32_iff_sub_lt ak st.nxt).mp h2
        have hsum : (ak - st.nxt) + (st.nxt - ak) = 0 := by
          apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          simp only [UInt32.toBitVec_add, UInt32.toBitVec_sub, BitVec.toNat_add, BitVec.toNat_sub]
          have h0 : (0 : UInt32).toBitVec.toNat = 0 := by decide
          rw [h0]
          have := ak.toBitVec.isLt; have := st.nxt.toBitVec.isLt; omega
        have htn := congrArg UInt32.toNat hsum
        rw [UInt32.toNat_add] at htn
        change ((ak - st.nxt).toNat + (st.nxt - ak).toNat) % 2 ^ 32 = 0 at htn
        omega
  unfold sndStep
  by_cases hpa : (x.d.action == .process && x.seg.header.flags.ack) = true
  · simp only [hpa, hiss, Bool.true_and, ↓reduceIte, hno_adv, Bool.false_eq_true, Bool.and_false, Bool.or_false]
    exact ⟨trivial, trivial, trivial, trivial, trivial⟩
  · have hpaf : (x.d.action == .process && x.seg.header.flags.ack) = false := by
      cases h0 : (x.d.action == .process && x.seg.header.flags.ack) <;> simp_all
    have h2f : (x.d.action == .process && x.seg.isInitialSyn && st.iss.isSome && st.wnd.isNone) = false := by
      rcases hnsyn with hns | hnp
      · simp [hns]
      · have : (x.d.action == .process) = false := beq_eq_false_iff_ne.mpr hnp
        simp [this]
    simp only [hpaf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, h2f]
    exact ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem acksNew_tw_false {a : Agreed} {p : List Event} {x : Rx}
    (hiss : (sndState a p).iss.isSome = true)
    (huna_nxt : (sndState a p).una = (sndState a p).nxt)
    (hnsyn : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process) :
    acksNew a p x = false := by
  unfold acksNew
  have hst := sndState_snoc_tw hiss huna_nxt hnsyn
  rw [hst.2.1, lt32_irrefl]

theorem isDuplicateAck_tw_false {a : Agreed} {p : List Event} {x : Rx}
    (huna_nxt : (sndState a p).una = (sndState a p).nxt) :
    isDuplicateAck a p x = false := by
  unfold isDuplicateAck; simp [huna_nxt]

theorem repairs_tw_false {M : Type} {a : Agreed} {tr : List (Entry M)} {x : Rx}
    (hiss : (sndState a (proj tr)).iss.isSome = true)
    (huna_nxt : (sndState a (proj tr)).una = (sndState a (proj tr)).nxt)
    (hnsyn : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process) :
    repairs a tr x = false := by
  unfold repairs
  have h := acksNew_tw_false hiss huna_nxt hnsyn
  cases (lossEpisode a tr).1 <;> simp [h]

theorem prefixes_snoc_tw {M : Type} (tr : List (Entry M)) (e : Entry M) :
    prefixes (tr ++ [e]) = prefixes tr ++ [(tr, e)] :=
  TcpLayerUser.prefixes_snoc tr e

theorem dupAcks_snoc_tw {M : Type} {a : Agreed} {tr : List (Entry M)} {x : Rx} {m : RecvMore}
    (hiss : (sndState a (proj tr)).iss.isSome = true)
    (huna_nxt : (sndState a (proj tr)).una = (sndState a (proj tr)).nxt)
    (hnsyn : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process) :
    dupAcks a (tr ++ [.received x m]) = dupAcks a tr := by
  unfold dupAcks
  rw [prefixes_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [acksNew_tw_false hiss huna_nxt hnsyn, isDuplicateAck_tw_false huna_nxt]

theorem inRecovery_snoc_tw {M : Type} {a : Agreed} {tr : List (Entry M)} {x : Rx} {m : RecvMore}
    (hiss : (sndState a (proj tr)).iss.isSome = true)
    (huna_nxt : (sndState a (proj tr)).una = (sndState a (proj tr)).nxt)
    (hnsyn : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process) :
    inRecovery a (tr ++ [.received x m]) = inRecovery a tr := by
  unfold inRecovery
  rw [prefixes_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [acksNew_tw_false hiss huna_nxt hnsyn]

theorem lossEpisode_snoc_tw {M : Type} {a : Agreed} {tr : List (Entry M)} {x : Rx} {m : RecvMore}
    (hiss : (sndState a (proj tr)).iss.isSome = true)
    (huna_nxt : (sndState a (proj tr)).una = (sndState a (proj tr)).nxt)
    (hnsyn : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process) :
    lossEpisode a (tr ++ [.received x m]) = lossEpisode a tr := by
  unfold lossEpisode
  rw [prefixes_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have han : acksNew a (proj tr) x = false := acksNew_tw_false hiss huna_nxt hnsyn
  cases h : (prefixes tr).foldl _ (none, none) with
  | mk ep pw =>
    dsimp only
    cases ep with
    | none =>
      cases pw with
      | none => rfl
      | some w => simp [han]
    | some e => simp [han]

theorem congestionNow_snoc_received {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore) :
    congestionNow (tr ++ [.received x m]) = congestionNow tr := by
  unfold congestionNow
  simp

theorem ourSyns_snoc_received_tw (p : List Event) (x : Rx) :
    ourSyns (p ++ [.received x]) = ourSyns p := by
  unfold ourSyns txs; rw [List.filterMap_append]; simp [Event.tx?]

theorem peerSyn_snoc_tw {p : List Event} {x : Rx}
    (hnsyn : x.seg.isSyn = false ∨ x.d.action ≠ .process) :
    peerSyn (p ++ [.received x]) = peerSyn p := by
  unfold peerSyn
  rw [show rxs (p ++ [.received x]) = rxs p ++ [x] by simp [rxs, List.filterMap_append, Event.rx?]]
  rw [List.find?_append]
  cases (rxs p).find? (fun r => r.seg.isSyn && r.d.action == .process) with
  | some _ => rfl
  | none =>
    rcases hnsyn with h | h
    · simp [h]
    · have : (x.d.action == .process) = false := beq_eq_false_iff_ne.mpr h
      simp [this]

theorem peerSyns_snoc_tw {p : List Event} {x : Rx}
    (hnsyn : x.seg.isSyn = false ∨ x.d.action ≠ .process)
    (hncsa : crossingSynAck p x = false) :
    peerSyns (p ++ [.received x]) = peerSyns p := by
  unfold peerSyns
  have hrxs : rxs (p ++ [.received x]) = rxs p ++ [x] := by
    simp [rxs, List.filterMap_append, Event.rx?]
  have h1 : (rxs (p ++ [.received x])).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) =
      (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) := by
    rw [hrxs, List.find?_append]
    cases (rxs p).find? _ with
    | some _ => rfl
    | none =>
      rcases hnsyn with h | h
      · unfold Segment.isSyn at h
        have hni : x.seg.isInitialSyn = false := by unfold Segment.isInitialSyn; simp [h]
        simp [hni]
      · have hbf : (x.d.action == .process) = false := beq_eq_false_iff_ne.mpr h
        simp [hbf]
  have h2 : (withPrefix (p ++ [.received x])).findSome? (fun pe =>
      match pe.2 with
      | .received r => if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none
      | _ => none) =
      (withPrefix p).findSome? (fun pe =>
      match pe.2 with
      | .received r => if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none
      | _ => none) := by
    rw [withPrefix_snoc_tw, List.findSome?_append]
    cases (withPrefix p).findSome? _ with
    | some _ => rfl
    | none =>
      rcases hnsyn with h | h
      · unfold Segment.isSyn at h
        have hnsa : x.seg.isSynAck = false := by unfold Segment.isSynAck; simp [h]
        simp only [List.findSome?_cons, List.findSome?_nil, hnsa, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rfl
      · have hbf : (x.d.action == .process) = false := beq_eq_false_iff_ne.mpr h
        simp only [List.findSome?_cons, List.findSome?_nil, hbf, hncsa, Bool.false_or, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte]
        rfl
  dsimp only
  rw [h1]
  exact congrArg (fun o => List.filterMap id
    [Option.map (fun x => x.seg) (List.find? (fun r => r.seg.isInitialSyn && r.d.action == .process) (rxs p)), o]) h2

theorem crossingSyns_snoc_tw {p : List Event} {x : Rx}
    (hnsyn : x.seg.isSyn = false ∨ x.d.action ≠ .process) :
    crossingSyns (p ++ [.received x]) = crossingSyns p := by
  unfold crossingSyns
  rw [ourSyns_snoc_received_tw,
    show rxs (p ++ [.received x]) = rxs p ++ [x] by simp [rxs, List.filterMap_append, Event.rx?],
    List.any_append]
  rcases hnsyn with h | h
  · unfold Segment.isSyn at h
    have hni : x.seg.isInitialSyn = false := by unfold Segment.isInitialSyn; simp [h]
    simp [hni]
  · have hbf : (x.d.action == .process) = false := beq_eq_false_iff_ne.mpr h
    simp [hbf]

theorem eceOn_snoc_received (p : List Event) (x : Rx) :
    eceOn (p ++ [.received x]) =
      if x.d.ceHonored then true
      else if x.seg.header.flags.cwr && x.d.action == .process then false
      else eceOn p := by
  unfold eceOn
  rw [show rxs (p ++ [.received x]) = rxs p ++ [x] by simp [rxs, List.filterMap_append, Event.rx?],
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A silent receive keeps the recorded timestamp and can only age its validity. -/
theorem timeWait_silent_timestamp {a : Agreed} {p : List Event} {x : Rx} {c : TsConn}
    (silent : x.d.action = .dropSilent) (read : tsState a p = some c)
    (allowed : InvalidateOk a p x)
    (past : c.st.tsRecentValid = false → tsIdleLimitMs < x.t - c.lastRecordMs) :
    ∃ after, tsState a (p ++ [.received x]) = some after ∧
      after.st.tsRecent = c.st.tsRecent ∧
      after.st.lastAckSent = c.st.lastAckSent ∧
      after.lastRecordMs = c.lastRecordMs ∧
      (after.st.tsRecentValid = false → tsIdleLimitMs < x.t - after.lastRecordMs) := by
  have append : tsState a (p ++ [.received x]) = (rxEffect a (some c) p x).2 := by
    unfold tsState at read ⊢
    rw [withPrefix_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil, read]
    rfl
  rw [append]
  have notProcess : (x.d.action == .process) = false := by rw [silent]; rfl
  unfold rxEffect
  simp only [notProcess, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  by_cases peer : (peerSyn p).isNone = true
  · simp only [peer, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl, rfl, past⟩
  · simp only [peer, ↓reduceIte]
    cases stamps : tsOkNow a p
    · simp only [stamps, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, rfl, rfl, rfl, past⟩
    · simp only [stamps, ↓reduceIte]
      cases invalid : x.d.invalidate
      · simp only [invalid, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, rfl, rfl, rfl, rfl, past⟩
      · simp only [invalid, ↓reduceIte]
        refine ⟨_, rfl, rfl, rfl, rfl, fun _ => ?_⟩
        unfold InvalidateOk at allowed
        rw [read] at allowed
        by_cases enabled : (a.pawsEnabled && tsOkNow a p && !x.seg.header.flags.rst) = true
        · simp only [enabled, ↓reduceIte] at allowed
          exact allowed.2 invalid
        · simp [enabled, invalid] at allowed

theorem cwrPending_snoc_received (a : Agreed) (p : List Event) (x : Rx) :
    cwrPending a (p ++ [.received x]) = cwrPending a p := by
  unfold cwrPending
  rw [withPrefix_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem ectEver_snoc_received (p : List Event) (x : Rx) :
    ectEver (p ++ [.received x]) = ectEver p := by
  unfold ectEver txs; rw [List.filterMap_append]; simp [Event.tx?]

theorem ecnMayMark_snoc_tw {p : List Event} {x : Rx}
    (hnsyn : x.seg.isSyn = false ∨ x.d.action ≠ .process)
    (hncsa : crossingSynAck p x = false) :
    ecnMayMark (p ++ [.received x]) = ecnMayMark p := by
  unfold ecnMayMark
  rw [show txs (p ++ [.received x]) = txs p by unfold txs; rw [List.filterMap_append]; simp [Event.tx?],
    peerSyns_snoc_tw hnsyn hncsa]

theorem ackedStreamOffset_snoc_tw {a : Agreed} {p : List Event} {x : Rx}
    (hiss : (sndState a p).iss.isSome = true)
    (huna_nxt : (sndState a p).una = (sndState a p).nxt)
    (hnsyn : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process) :
    ackedStreamOffset a (p ++ [.received x]) = ackedStreamOffset a p := by
  unfold ackedStreamOffset
  rw [withPrefix_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hst := sndState_snoc_tw hiss huna_nxt hnsyn
  have hstep : sndStep a (sndState a p) (p, .received x) = sndState a (p ++ [.received x]) := by
    unfold sndState; rw [withPrefix_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  rw [hstep, hst.2.1, lt32_irrefl]
  simp

theorem sentNew_snoc_received {M : Type} (a : Agreed) (tr : List (Entry M)) (x : Rx) (m : RecvMore) :
    sentNew a (tr ++ [.received x m]) = sentNew a tr := by
  unfold sentNew
  rw [prefixes_snoc_tw, List.map_append, List.sum_append]
  simp

theorem lastReductionOffset_snoc_received {M : Type} (a : Agreed) (tr : List (Entry M))
    (x : Rx) (m : RecvMore) :
    lastReductionOffset a (tr ++ [.received x m]) = lastReductionOffset a tr := by
  unfold lastReductionOffset
  rw [prefixes_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem reducedThisWindow_snoc_tw {M : Type} {a : Agreed} {tr : List (Entry M)} {x : Rx} {m : RecvMore}
    (hiss : (sndState a (proj tr)).iss.isSome = true)
    (huna_nxt : (sndState a (proj tr)).una = (sndState a (proj tr)).nxt)
    (hnsyn : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process) :
    reducedThisWindow a (tr ++ [.received x m]) = reducedThisWindow a tr := by
  unfold reducedThisWindow
  rw [lastReductionOffset_snoc_received, sentNew_snoc_received,
    show proj (tr ++ [.received x m]) = proj tr ++ [.received x] by simp [proj, List.filterMap_append, Entry.event?],
    ackedStreamOffset_snoc_tw hiss huna_nxt hnsyn]

theorem owedReplies_snoc_tw {a : Agreed} {p : List Event} {x : Rx}
    (hph : phase a p = .synchronized) :
    owedReplies a (p ++ [.received x]) =
      match x.d.action with
      | .reset | .toListen | .reopen => []
      | .replyAck => owedReplies a p ++ [.ack x.d.rcvNxt]
      | .replyRst => owedReplies a p ++ [.rst x.seg]
      | .rstClose => [.rst x.seg]
      | .process => if x.d.verdict == .outsideWindow && !x.replyWithheld then
          owedReplies a p ++ [.ack x.d.rcvNxt] else owedReplies a p
      | .dropSilent => owedReplies a p := by
  have ordinary : passiveSynRetry a p x = false := by
    simp [passiveSynRetry, relistens, hph,
      show (Phase.synchronized == Phase.synReceived) = false from rfl]
  unfold owedReplies
  rw [withPrefix_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold TcpProtoSpec.owedStep demandedReply
  cases ha : x.d.action <;> simp [ha, hph, ordinary, settleOwed_of_phase, queueDemand]
  cases x.d.verdict <;> cases x.replyWithheld <;> simp

theorem ended_snoc_tw_stay {p : List Event} {x : Rx}
    (hne : ended p = false)
    (hact : x.d.action = .dropSilent ∨ x.d.action = .replyAck ∨ x.d.action = .process) :
    ended (p ++ [.received x]) = false := by
  unfold ended at hne ⊢
  rw [withPrefix_snoc_tw, List.any_append, hne]
  rcases hact with h | h | h <;> simp [h]

theorem ended_snoc_tw_reset {p : List Event} {x : Rx} (hact : x.d.action = .reset) :
    ended (p ++ [.received x]) = true := by
  unfold ended
  rw [withPrefix_snoc_tw, List.any_append]
  simp [hact]

theorem awaitingRstClose_snoc_tw {p : List Event} {x : Rx}
    (hact : x.d.action ≠ .rstClose) :
    awaitingRstClose (p ++ [.received x]) = false := by
  unfold awaitingRstClose lastRxTx
  rw [List.filter_append]
  have hbf : (x.d.action == .rstClose) = false := beq_eq_false_iff_ne.mpr hact
  simp only [List.filter_cons, List.filter_nil, ↓reduceIte]
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  simp [hbf]

theorem pendingAbort_snoc_tw (a : Agreed) (p : List Event) (x : Rx) :
    pendingAbort a (p ++ [.received x]) = false := by
  unfold pendingAbort
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  rfl

theorem state_snoc_tw {a : Agreed} {p : List Event} {x : Rx}
    (htw : timeWait a p = true)
    (hph : phase a p = .synchronized)
    (hiss : (sndState a p).iss.isSome = true)
    (huna_nxt : (sndState a p).una = (sndState a p).nxt)
    (hnsyn : x.seg.isSyn = false ∨ x.d.action ≠ .process) :
    timeWait a (p ++ [.received x]) = true ∧
    closing a (p ++ [.received x]) = false ∧
    lastAck a (p ++ [.received x]) = false ∧
    ourFinAcked a (p ++ [.received x]) = true ∧
    established a (p ++ [.received x]) = established a p ∧
    phase a (p ++ [.received x]) = .synchronized := by
  have hnsyn_i : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process :=
    hnsyn.imp (fun h => by unfold Segment.isSyn at h; unfold Segment.isInitialSyn; simp [h]) id
  have hst := sndState_snoc_tw hiss huna_nxt hnsyn_i
  have htw0 := htw
  unfold timeWait at htw0
  simp only [Bool.and_eq_true] at htw0
  obtain ⟨⟨hac, hofa⟩, _⟩ := htw0
  have hofa' : ourFinAcked a (p ++ [.received x]) = true := by
    unfold ourFinAcked at hofa ⊢
    rw [ourFinSeq_snoc_received, hst.2.1]; exact hofa
  have htw' : timeWait a (p ++ [.received x]) = true :=
    timeWait_snoc_received_of_timeWait a p x htw hofa'
  have hac' : activeClose a (p ++ [.received x]) = true := by
    rw [activeClose_snoc_received]; exact hac
  have hest' : established a (p ++ [.received x]) = established a p := by
    unfold established; rw [hst.2.2.2.1, peerSyn_snoc_tw hnsyn]
  have hph' : phase a (p ++ [.received x]) = .synchronized := by
    unfold phase at hph ⊢
    rw [hest', peerSyn_snoc_tw hnsyn, ourFinSeq_snoc_received, ourSyns_snoc_received_tw]
    exact hph
  exact ⟨htw', by unfold closing; simp [hofa'], by unfold lastAck; simp [hac'], hofa', hest', hph'⟩

end TcpLayerTopCloseArriveTwRfc
