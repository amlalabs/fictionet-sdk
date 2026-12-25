import TcpLayer.Inv.TopInv.FirstValues
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Data.Recv.SameReceived
import TcpLayer.Top.Calls.ResetEnds
import TcpProtoSpec.ZeroWindow

/-! # What the log of a connection holds after the answer to its SYN

`answer_taken`: the `<SYN,ACK>` that acknowledges the SYN of a connection in SYN-SENT is processed, and the connection
is established. While nothing else came, `answered_receives`: RCV.NXT is the octet after the peer's SYN and nothing is
queued; `answered_una`: SND.UNA is the answer's acknowledgment. `accepted_after_answer`: once one more segment came,
each octet that the connection accepted is the segment's, at its place. -/

open TcpProtoSpec TcpProtoSpec.ZeroWindow TcpLayerTopInv

set_option autoImplicit false

namespace TcpTop

variable {net : Network} {cfg : LocalConfig} {a : Agreed} {p q : List Event} {x y : Rx} {iss : UInt32}

/-- The number behind the ISS advances SND.UNA while the SYN is in flight. -/
private theorem advances_of_flight {nxt : UInt32} (positive : 0 < (nxt - iss).toNat)
    (upper : (nxt - iss).toNat < 2 ^ 31) : lt32 iss (iss + 1) = true ∧ le32 (iss + 1) nxt = true := by
  have h1 := iss.toNat_lt
  have h2 := nxt.toNat_lt
  simp only [le32, SendStream.lt32_toNat, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    ← UInt32.toNat_inj, UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_one, Nat.reducePow] at *
  omega

/-- RFC 9293 3.10.7.3: "If SND.UNA > ISS (our SYN has been ACKed), change the connection state to ESTABLISHED". -/
theorem answer_taken (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) (recv : RecvOk net cfg a p x)
    (waits : phase a p = .synSent) (selected : (sndState a p).iss = some iss)
    (enters : (discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup)) = false)
    (room : 20 < pathLimit (cfg.pathVersion net.version) p)
    (rst : x.seg.header.flags.rst = false) (ack : x.seg.header.flags.ack = true)
    (syn : x.seg.header.flags.syn = true) (acks : x.seg.header.ack = iss + 1) (plain : x.seg.options = []) :
    x.taken = true ∧ established a (p ++ [.received x]) = true ∧
      (sndState a (p ++ [.received x])).iss = some iss ∧ (sndState a (p ++ [.received x])).una = iss + 1 := by
  obtain ⟨_, same, una, positive, upper⟩ := SendStream.synSentFlight_of_eventOk events waits
  cases selected.symm.trans same
  obtain ⟨low, high⟩ := acceptable_of_flight positive upper
  have advances := advances_of_flight positive upper
  have none_ : peerSyn p = none := by
    unfold phase at waits; split at waits <;> [cases waits; (split at waits <;> [cases waits; simp_all])]
  have stamps : x.seg.tsValues = [] := by simp [Segment.tsValues, plain]
  have unsent : synSentUnsentEcho cfg p x = false := by
    unfold synSentUnsentEcho
    split <;> [rfl; (rw [stamps]; split <;> simp_all)]
  have action := recv.action
  have roomy : ∀ used, noSendRoom (pathLimit (cfg.pathVersion net.version) p) (tsUsedWith used x.seg) x.seg = false :=
    fun used => noSendRoom_false _ _ _ (by simpa [tsUsedWith, stamps, synHdrSize] using room)
  have processed : x.d.action = .process := by
    rw [enters] at action
    simpa [ActionOk, waits, unsent, ack, rst, syn, acks, selected, low, high, roomy] using action
  have verdict : x.d.verdict = .accept := by
    obtain ⟨-, -, -, verdict, -⟩ := recv
    simpa [rxEffect, none_, processed, Segment.isSyn, syn, rst, missingTs, synced, waits] using verdict
  refine ⟨by simp [Rx.taken, verdict, processed], ?_, ?_, ?_⟩
  · rw [established, sndState_append, peerSyn_taken none_ (by simp [Segment.isSyn, syn]) processed]
    simp [sndStep, processed, ack, selected, una, acks, advances]
  all_goals
    rw [sndState_append]
    simp [sndStep, processed, ack, selected, una, acks, advances]

/-- An event that brought no segment leaves the receive state as it was, when nothing is queued. -/
private theorem received_still {e : Event} {n : UInt32} (quiet : e.rx? = none)
    (before : receiveState a p = some ⟨n, [], none, false⟩) :
    receiveState a (p ++ [e]) = some ⟨n, [], none, false⟩ := by
  rw [receiveState_snoc_inv, before]
  cases e with
  | received => cases quiet
  | _ => rfl

theorem received_of_unheard (unheard : rxs p = []) : receiveState a p = none ∧ peerSyn p = none := by
  refine ⟨?_, by unfold peerSyn; rw [unheard]; rfl⟩
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p e ih =>
    simp only [rxs, List.filterMap_append, List.append_eq_nil_iff] at unheard
    rw [receiveState_snoc_inv, ih unheard.1]
    cases e <;> first | rfl | simp [Event.rx?] at unheard

/-- **After the answer alone** RCV.NXT is the octet after the peer's SYN, and nothing is queued. -/
theorem answered_receives (unheard : rxs p = []) (taken : x.taken = true) (syn : x.seg.header.flags.syn = true)
    (fin : x.seg.header.flags.fin = false) (bare : x.seg.data = []) (queue : ReceiveQueueOk a p x)
    (quiet : rxs q = []) :
    receiveState a (p ++ .received x :: q) = some ⟨x.seg.header.seq + 1, [], none, false⟩ := by
  induction q using List.reverseRecOn with
  | nil =>
    obtain ⟨none_, first⟩ := received_of_unheard (a := a) unheard
    rw [receiveState_snoc_inv, none_]
    have long : x.seg.segLen = 1 := by simp [Segment.segLen, syn, fin, bare]
    have empty : receivePositions a p x = [] := by simp [receivePositions, long, first]
    have arrives : receiveArrival a p none x = some ⟨x.seg.header.seq + 1, [], none, false⟩ := by
      simp [receiveArrival, taken, empty, fin, consumePositions]
    rw [ReceiveQueueOk, none_, arrives] at queue
    simp [receiveStep, arrives, List.eq_nil_iff_forall_not_mem.mpr fun y inside => List.not_mem_nil (queue y inside)]
  | append_singleton q e ih =>
    simp only [rxs, List.filterMap_append, List.append_eq_nil_iff] at quiet
    rw [← List.cons_append, ← List.append_assoc]
    exact received_still (by simpa using quiet.2) (ih quiet.1)

/-- **After the answer alone** SND.UNA is what the answer acknowledged. -/
theorem answered_una {n : UInt32} (selected : (sndState a p).iss.isSome) (una : (sndState a p).una = n)
    (quiet : rxs q = []) : (sndState a (p ++ q)).una = n := by
  suffices (sndState a (p ++ q)).iss.isSome ∧ (sndState a (p ++ q)).una = n from this.2
  induction q using List.reverseRecOn with
  | nil => simpa using ⟨selected, una⟩
  | append_singleton q e ih =>
    simp only [rxs, List.filterMap_append, List.append_eq_nil_iff] at quiet
    obtain ⟨some_, same⟩ := ih quiet.1
    rw [← List.append_assoc, sndState_append]
    obtain ⟨iss, is⟩ := Option.isSome_iff_exists.mp some_
    cases e with
    | received => simp [Event.rx?] at quiet
    | sent => simp only [sndStep, is]; split <;> simp [is, same]
    | _ => exact ⟨some_, same⟩

/-- Events that brought no segment brought no octet and no FIN. -/
private theorem reads_still (quiet : rxs q = []) : rcvdData a (p ++ q) = rcvdData a p ∧
    acceptedBytes a (p ++ q) = acceptedBytes a p ∧ peerFinSeq a (p ++ q) = peerFinSeq a p := by
  have reads := TcpLayerTopDataRecv.reads_append_local a p q fun e inside x is => by
    have := List.filterMap_eq_nil_iff.mp quiet e inside
    rw [is] at this; cases this
  simp only [TcpLayerTopDataRecv.reads, Prod.mk.injEq] at reads
  exact ⟨reads.1, reads.2.2.1, reads.2.2.2⟩

/-- **After the answer alone** the connection took no octet and no FIN. -/
theorem answered_reads (unheard : rxs p = []) (taken : x.taken = true) (syn : x.seg.header.flags.syn = true)
    (fin : x.seg.header.flags.fin = false) (bare : x.seg.data = []) (queue : ReceiveQueueOk a p x)
    (quiet : rxs q = []) :
    rcvdData a (p ++ .received x :: q) = 0 ∧ acceptedBytes a (p ++ .received x :: q) = [] ∧
      peerFinSeq a (p ++ .received x :: q) = none := by
  obtain ⟨data, octets, -⟩ := reads_still (a := a) (p := []) unheard
  have state := answered_receives (q := []) unheard taken syn fin bare queue rfl
  obtain ⟨data', octets', fin'⟩ := reads_still (a := a) (p := p ++ [.received x]) quiet
  rw [List.append_cons, data', octets', fin']
  rw [List.nil_append] at data octets
  refine ⟨?_, ?_, by simp [peerFinSeq, state]⟩
  · rw [rcvdData, withPrefix_snoc_inv, List.map_append, List.sum_append, ← rcvdData, data]
    simp [(received_of_unheard unheard).1, state, rcvdData, withPrefix, withPrefixAux]
  · rw [acceptedBytes, withPrefix_snoc_inv, List.foldl_append]
    refine (congrArg₂ (· ++ ·) octets ?_).trans (List.append_nil _)
    simp [bare]

/-- **The first text after the answer**: each octet that the connection accepted is the text's, at its place. -/
theorem accepted_next {n : UInt32} (state : receiveState a p = some ⟨n, [], none, false⟩) (data : rcvdData a p = 0)
    (none_ : acceptedBytes a p = []) (starts : y.seg.firstDataSeq = n) (short : y.seg.data.length < 2 ^ 32)
    (quiet : rxs q = []) {k : Nat} {b : UInt8} (took : (k, b) ∈ acceptedBytes a (p ++ .received y :: q)) :
    y.seg.data[k]? = some b := by
  have base := (TcpLayerTopDataProcRfc.acceptedBytes_fst_eq_rcvdData a p).trans data
  rw [List.append_cons, (reads_still quiet).2.1, acceptedBytes, withPrefix_snoc_inv, List.foldl_append] at took
  generalize start : List.foldl _ (0, []) (withPrefix p) = before at took
  replace base : before.1 = 0 := start ▸ base
  replace took := (List.mem_append.mp took).resolve_left fun old => by
    rw [← start, show Prod.snd _ = [] from none_] at old
    cases old
  split at took
  · cases took
  simp only [state, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap, List.mem_range, starts] at took
  obtain ⟨j, inside, took⟩ := took
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Option.ite_none_right_eq_some.mp took).2)
  have offset : (n + UInt32.ofNat j - n).toNat = j := by
    rw [UInt32.add_comm, UInt32.add_sub_cancel, UInt32.toNat_ofNat_of_lt' (inside.trans short)]
  rw [offset, base, Nat.zero_add, List.getD_eq_getElem _ _ inside, List.getElem?_eq_getElem inside]

end TcpTop
