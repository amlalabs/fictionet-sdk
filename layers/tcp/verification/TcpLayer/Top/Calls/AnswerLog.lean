import TcpLayer.Inv.TopInv.FirstValues
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Data.Align.RecReadsPrefixProtoAlign
import TcpLayer.Lemmas.Data.Recv.SameReceived
import TcpLayer.Top.Calls.ResetEnds
import TcpProtoSpec.ZeroWindow

/-! # What the log of a connection holds after the answer to its SYN

`answer_taken`: the `<SYN,ACK>` that acknowledges the SYN of a connection in SYN-SENT is processed, and the connection
is established. While nothing else came, `answered_receives`: RCV.NXT is the octet after the peer's SYN and nothing is
queued; `answered_una`: SND.UNA is the answer's acknowledgment. `accepted_next`: once one more segment came,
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
    (opens : (peerSyn (p ++ [.received x])).isSome) (ack : x.seg.header.flags.ack = true)
    (acks : x.seg.header.ack = iss + 1) :
    x.taken = true ∧ (sndState a (p ++ [.received x])).iss = some iss ∧
      (sndState a (p ++ [.received x])).una = iss + 1 := by
  obtain ⟨_, same, una, positive, upper⟩ := SendStream.synSentFlight_of_eventOk events waits
  cases selected.symm.trans same
  have advances := advances_of_flight positive upper
  have none_ : peerSyn p = none := by
    unfold phase at waits; split at waits <;> [cases waits; (split at waits <;> [cases waits; simp_all])]
  obtain ⟨syn, processed⟩ : x.seg.isSyn = true ∧ x.d.action = .process := by
    rw [peerSyn, rxs, List.filterMap_append, List.find?_append, ← rxs, ← peerSyn, none_] at opens
    simpa [Event.rx?] using opens
  have verdict : x.d.verdict = .accept := by
    obtain ⟨-, -, -, verdict, -⟩ := recv
    simpa [rxEffect, none_, processed, syn, missingTs, synced, waits] using verdict
  refine ⟨by simp [Rx.taken, verdict, processed], ?_, ?_⟩ <;>
    simp [sndState_append, sndStep, processed, ack, selected, una, acks, advances]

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

/-- What the log says of SND.UNA does not depend on the options. -/
theorem una_agreed (a b : Agreed) (p : List Event) :
    let read a := ((sndState a p).iss, (sndState a p).nxt, (sndState a p).una, (sndState a p).synAcked)
    read a = read b := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p e ih =>
    simp only [Prod.mk.injEq] at ih ⊢
    obtain ⟨iss, nxt, una, acked⟩ := ih
    simp only [sndState_append]
    cases e with
    | sent t => simp only [sndStep, keepAliveForm, iss, nxt, una, acked]; repeat' split <;> simp_all
    | received r => simp only [sndStep, iss, nxt, una, acked]; repeat' split <;> simp_all
    | _ => exact ⟨iss, nxt, una, acked⟩

/-- `x` is the one segment that the connection received, and it brought no octet that the connection took. -/
structure AnswerIn (p : List Event) (x : Rx) : Prop where
  split : ∃ before later, p = before ++ .received x :: later ∧ rxs before = [] ∧ rxs later = [] ∧
    ∀ a, receivePositions a before x = []
  taken : x.taken = true
  queued : x.d.queued = []

/-- Events that bring no segment leave SND.UNA. -/
theorem una_still {iss n : UInt32} (selected : (sndState a p).iss = some iss) (una : (sndState a p).una = n)
    (quiet : rxs q = []) : (sndState a (p ++ q)).iss = some iss ∧ (sndState a (p ++ q)).una = n := by
  induction q using List.reverseRecOn with
  | nil => simpa using ⟨selected, una⟩
  | append_singleton q e ih =>
    simp only [rxs, List.filterMap_append, List.append_eq_nil_iff] at quiet
    obtain ⟨is, same⟩ := ih quiet.1
    rw [← List.append_assoc, sndState_append]
    cases e with
    | received => simp [Event.rx?] at quiet
    | sent => simp only [sndStep, is]; split <;> simp [is, same]
    | _ => exact ⟨is, same⟩

theorem AnswerIn.still (answer : AnswerIn p x) (quiet : rxs q = []) : AnswerIn (p ++ q) x := by
  obtain ⟨⟨before, later, rfl, unheard, silent, none_⟩, taken, queued⟩ := answer
  exact ⟨⟨before, later ++ q, by simp, unheard, by rw [rxs, List.filterMap_append, ← rxs, ← rxs, silent, quiet]; rfl,
    none_⟩, taken, queued⟩

/-- Without a timestamp from the peer there is no TS.Recent. -/
theorem tsState_none (plain : ∀ r ∈ rxs p, r.d.tsVal = none) : tsState a p = none := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p e ih =>
    have before := ih fun r inside => plain r (by
      rw [rxs, List.filterMap_append]; exact List.mem_append_left _ inside)
    rw [tsState, withPrefix_snoc_inv, List.foldl_append, ← tsState, before]
    cases e with
    | received r =>
      have none_ := plain r (by simp [rxs, Event.rx?])
      show (rxEffect a none p r).2 = none
      rw [rxEffect, tsInitFrom, none_]
      split <;> split <;> first | rfl | exact ite_self _
    | _ => rfl

/-- **After the answer alone** RCV.NXT is the octet after the peer's SYN, and nothing is queued. -/
theorem AnswerIn.receives (answer : AnswerIn p x) (a : Agreed) :
    receiveState a p = some ⟨x.seg.header.seq + 1, [], none, false⟩ := by
  obtain ⟨⟨before, later, rfl, unheard, quiet, none_⟩, taken, queued⟩ := answer
  induction later using List.reverseRecOn with
  | nil =>
    rw [receiveState_snoc_inv, (received_of_unheard unheard).1]
    simp [receiveStep, receiveArrival, taken, none_, consumePositions, queued]
  | append_singleton later e ih =>
    simp only [rxs, List.filterMap_append, List.append_eq_nil_iff] at quiet
    rw [← List.cons_append, ← List.append_assoc]
    exact received_still (by simpa using quiet.2) (ih quiet.1)

/-- Events that brought no segment brought no octet and no FIN. -/
private theorem reads_still (quiet : rxs q = []) : rcvdData a (p ++ q) = rcvdData a p ∧
    acceptedBytes a (p ++ q) = acceptedBytes a p ∧ peerFinSeq a (p ++ q) = peerFinSeq a p := by
  have reads := TcpLayerTopDataRecv.reads_append_local a p q fun e inside x is => by
    have := List.filterMap_eq_nil_iff.mp quiet e inside
    rw [is] at this; cases this
  simp only [TcpLayerTopDataRecv.reads, Prod.mk.injEq] at reads
  exact ⟨reads.1, reads.2.2.1, reads.2.2.2⟩

/-- A connection that received no segment took no octet. -/
theorem nothing_of_unheard (unheard : rxs p = []) : rcvdData a p = 0 := (reads_still (p := []) unheard).1

/-- **After the answer alone** the connection took no octet and no FIN. -/
theorem AnswerIn.reads (answer : AnswerIn p x) (a : Agreed) :
    rcvdData a p = 0 ∧ acceptedBytes a p = [] ∧ peerFinSeq a p = none := by
  refine ⟨?_, ?_, by simp [peerFinSeq, answer.receives]⟩
  all_goals
    obtain ⟨⟨before, later, rfl, unheard, quiet, none_⟩, taken, queued⟩ := answer
    have state := AnswerIn.receives ⟨⟨before, [], rfl, unheard, rfl, none_⟩, taken, queued⟩ a
    obtain ⟨data, octets, -⟩ := reads_still (a := a) (p := []) unheard
    obtain ⟨data', octets', -⟩ := reads_still (a := a) (p := before ++ [.received x]) quiet
    rw [List.append_cons]
    rw [List.nil_append] at data octets
  · rw [data', rcvdData, withPrefix_snoc_inv, List.map_append, List.sum_append, ← rcvdData, data]
    simp [(received_of_unheard unheard).1, state, rcvdData, withPrefix, withPrefixAux]
  · rw [octets', acceptedBytes, withPrefix_snoc_inv, List.foldl_append]
    refine (congrArg₂ (· ++ ·) octets ?_).trans (List.append_nil _)
    simp [none_]

private theorem established_still (quiet : rxs q = []) : established a (p ++ q) = established a p := by
  induction q using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton q e ih =>
    simp only [rxs, List.filterMap_append, List.append_eq_nil_iff] at quiet
    rw [← ih quiet.1, ← List.append_assoc]
    simp only [established, sndState_append, peerSyn, rxs, List.filterMap_append, quiet.2, List.append_nil]
    cases e with
    | received => simp [Event.rx?] at quiet
    | sent =>
      refine congrArg (_ && ·) ?_
      simp only [sndStep]
      split <;> [rfl; split] <;> [split <;> rfl; rfl]
    | _ => rfl

/-- An octet that the first segment brings into the window comes behind the octet after its SYN, also in the window. -/
private theorem first_position (unheard : rxs p = []) (short : x.seg.segLen < 2 ^ 31) {y : UInt32}
    (inside : y ∈ receivePositions a p x) : x.seg.header.seq + 1 ∈ receivePositions a p x ∧
      le32 (x.seg.header.seq + 1) (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1)) = true := by
  have first := (received_of_unheard (a := a) unheard).2
  simp only [receivePositions, first, Option.isNone_none, ↓reduceIte, List.mem_filter, List.mem_map, List.mem_range,
    Bool.and_eq_true, bne_iff_ne, ne_eq] at inside ⊢
  obtain ⟨⟨i, low, rfl⟩, other, window⟩ := inside
  have := x.seg.header.seq.toNat_lt
  have positive : i ≠ 0 := fun zero => other (by simp [zero])
  have place : x.seg.header.seq + UInt32.ofNat i = x.seg.header.seq + 1 + UInt32.ofNat (i - 1) := by
    rw [UInt32.add_assoc, ← UInt32.toNat_inj]; simp [UInt32.toNat_add]; omega
  refine ⟨⟨⟨1, by omega, rfl⟩, fun same => ?_, ?_⟩, ?_⟩
  · simp [← UInt32.toNat_inj, UInt32.toNat_add] at same
    omega
  · split at window <;> [skip; rfl]
    rw [TcpLayerTopDataProcPos.inRange32_iff_nat] at window ⊢
    rw [place, UInt32.add_comm, UInt32.add_sub_cancel, UInt32.toNat_ofNat_of_lt' (by
      change _ < 2 ^ 32; omega)] at window
    simp; omega
  · have last : x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1) =
        x.seg.header.seq + 1 + UInt32.ofNat (x.seg.segLen - 2) := by
      rw [UInt32.add_assoc, ← UInt32.toNat_inj]; simp [UInt32.toNat_add]; omega
    rw [last, TcpLayerArrive.le32_nat]
    simp only [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_one, decide_eq_true_eq]
    omega

/-- The first segment moves RCV.NXT over the octet after its SYN, when it brought that octet and opened the
connection. -/
private theorem arrival_moves (taken : x.taken = true) (short : x.seg.segLen < 2 ^ 31)
    (opened : established a (p ++ [.received x]) = true)
    (start : x.seg.header.seq + 1 ∈ receivePositions a p x)
    (last : le32 (x.seg.header.seq + 1) (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1)) = true) :
    ∃ q, receiveArrival a p none x = some q ∧ lt32 (x.seg.header.seq + 1) q.next = true ∧
      (q.finDone = true → q.fin.isSome) := by
  simp only [receiveArrival, taken, opened, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_none,
    Bool.true_or, List.nil_append]
  refine ⟨_, rfl, ?_, fun done => ?_⟩
  · refine TcpLayerTopDataAlign.consumePositions_lt32_of_mem (bound := receivePositions a p x) ?_
      (fun y inside => (List.mem_filter.mp inside).1) ?_
    · refine List.mem_filter.mpr ⟨start, ?_⟩
      rw [show le32 (x.seg.header.seq + 1) (x.seg.header.seq + 1) = true by simp [le32], Bool.true_and]
      split <;> [rfl; rename_i is]
      split at is <;> cases is
      exact last
    · exact ((List.length_filter_le _ _).trans (by simp)).trans_lt short
  · dsimp only at done ⊢
    simp only [done, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact Option.isSome_iff_ne_none.mpr fun none_ => by rw [none_] at done; cases done

/-- A first segment that brought nothing left nothing queued. -/
private theorem queued_of_nothing (unheard : rxs p = []) (queue : ReceiveQueueOk a p x) (taken : x.taken = true)
    (nothing : receivePositions a p x = []) : x.d.queued = [] := by
  rw [ReceiveQueueOk, (received_of_unheard unheard).1] at queue
  simp only [receiveArrival, taken, nothing] at queue
  exact List.eq_nil_iff_forall_not_mem.mpr fun y inside => by simpa using queue y inside

/-- A first segment that is a SYN and nothing else brings nothing. -/
theorem answerIn_of_syn (unheard : rxs p = []) (quiet : rxs q = []) (queue : ReceiveQueueOk a p x)
    (taken : x.taken = true) (bare : x.seg.segLen = 1) : AnswerIn (p ++ .received x :: q) x := by
  have first := (received_of_unheard (a := a) unheard).2
  have nothing (b : Agreed) : receivePositions b p x = [] := by simp [receivePositions, bare, first]
  refine ⟨⟨p, q, rfl, unheard, quiet, nothing⟩, taken, ?_⟩
  exact queued_of_nothing unheard queue taken (nothing a)

/-- A segment that opened the connection, was the only one, and left nothing to receive brought nothing. -/
theorem answerIn_of_reads (unheard : rxs p = []) (quiet : rxs q = []) (queue : ReceiveQueueOk a p x)
    (short : x.seg.segLen < 2 ^ 31) (opened : established a (p ++ .received x :: q) = true)
    (some_ : (receiveState a (p ++ .received x :: q)).isSome) (data : rcvdData a (p ++ .received x :: q) = 0)
    (fin : peerFinSeq a (p ++ .received x :: q) = none) : AnswerIn (p ++ .received x :: q) x := by
  rw [List.append_cons] at data fin some_ opened ⊢
  refine AnswerIn.still ?_ quiet
  obtain ⟨same, -, sameFin⟩ := reads_still (a := a) (p := p ++ [.received x]) quiet
  have next := congrArg Option.isSome (receiveState_next_append_nonrx a (p ++ [.received x]) q fun r inside => by
    cases List.filterMap_eq_nil_iff.mp quiet _ inside)
  rw [same] at data
  rw [sameFin] at fin
  rw [established_still quiet] at opened
  simp only [Option.isSome_map, some_] at next
  obtain ⟨none_, first⟩ := received_of_unheard (a := a) unheard
  have before : rcvdData a p = 0 := (reads_still (p := []) unheard).1
  rw [rcvdData, withPrefix_snoc_inv, List.map_append, List.sum_append, ← rcvdData, before] at data
  rw [peerFinSeq] at fin
  rw [receiveState_snoc_inv, none_] at next
  have taken : x.taken = true := by
    by_contra no
    simp [receiveStep, receiveArrival, no] at next
  have nothing : receivePositions a p x = [] := by
    by_contra some_
    obtain ⟨y, inside⟩ := List.exists_mem_of_ne_nil _ some_
    obtain ⟨start, last⟩ := first_position unheard short inside
    obtain ⟨q, is, moved, ended_⟩ := arrival_moves taken short opened start last
    have after := receiveState_snoc_inv a p (.received x)
    simp only [none_, receiveStep, is, Option.map_some] at after
    rw [after] at fin
    simp only [List.map_cons, List.map_nil, none_, after] at data
    have ahead : 0 < (q.next - (x.seg.header.seq + 1)).toNat := by
      rw [SendStream.lt32_toNat] at moved
      simp at moved; omega
    cases done : q.finDone with
    | false => simp [done] at data; omega
    | true =>
      obtain ⟨f, some_⟩ := Option.isSome_iff_exists.mp (ended_ done)
      simp [done, some_] at fin
  refine ⟨⟨p, [], rfl, unheard, rfl, fun b => ?_⟩, taken, ?_⟩
  · simpa [receivePositions, first] using nothing
  · exact queued_of_nothing unheard queue taken nothing

/-- After the first text without a FIN there is no FIN to take. -/
theorem peerFinSeq_next {n : UInt32} (state : receiveState a p = some ⟨n, [], none, false⟩)
    (none_ : y.seg.header.flags.fin = false) (quiet : rxs q = []) : peerFinSeq a (p ++ .received y :: q) = none := by
  rw [List.append_cons, (reads_still quiet).2.2, peerFinSeq, receiveState_snoc_inv, state]
  simp only [receiveStep, receiveArrival, none_, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.getD_some]
  split <;> simp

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
