import TcpTwoEnds.Receiver.Arrival

/-! # The places a segment offers are in the window

The windows this side announced are less than 2 ^ 30 wide, and a SYN in the window is never taken. -/

set_option autoImplicit false

namespace TcpProtoSpec.TwoEnds.Receiver

open TcpProtoSpec.SendStream

variable {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event} {base : UInt32} {n : Nat} {r : Rx}

/-- Each window this side announced began at a place that RCV.NXT, now at `n`, has not left by more than a window. -/
def Announced (a : Agreed) (p : List Event) (base : UInt32) (n : Nat) : Prop :=
  ∀ w ∈ sentAcks a p, w.2 < 2 ^ 30 ∧ ∃ m, w.1 = base + .ofNat m ∧ m ≤ n ∧ n ≤ m + 2 ^ 30

theorem sentAcks_snoc (a : Agreed) (p : List Event) (e : Event) :
    sentAcks a (p ++ [e]) = match e with
      | .sent t => if (t.seg.header.flags.ack && !t.seg.header.flags.rst) = true then
          (sentAcks a p).filterMap (remainingWindow t.seg.header.ack) ++ [(t.seg.header.ack,
            if t.seg.isSyn = true then t.seg.header.window.toNat
            else t.seg.header.window.toNat * 2 ^ rcvShiftNow a p)]
        else sentAcks a p
      | .received r => if (peerSyn p).isSome = true then (sentAcks a p).filterMap (remainingWindow r.d.rcvNxt)
        else sentAcks a p
      | _ => sentAcks a p := by
  unfold sentAcks
  rw [Progress.withPrefix_append, List.foldl_append]
  rfl

/-- What is left of them begins at RCV.NXT. -/
theorem Announced.left (announced : Announced a p base n) :
    ∀ w ∈ (sentAcks a p).filterMap (remainingWindow (base + .ofNat n)), w.2 < 2 ^ 30 ∧ w.1 = base + .ofNat n := by
  intro w member
  obtain ⟨old, there, is⟩ := List.mem_filterMap.mp member
  obtain ⟨small, m, at_, le, near⟩ := announced old there
  unfold remainingWindow at is
  rw [at_, le32_pos base le (by omega), ite_eq_left rfl] at is
  dsimp only at is
  split at is <;> cases is
  exact ⟨by dsimp only; omega, rfl⟩

/-- The positions an arrival offers are in the window. -/
theorem Announced.positions (announced : Announced a p base n) (syn : (peerSyn p).isSome = true)
    (next : r.d.rcvNxt = base + .ofNat n) (small : r.d.rcvWnd < 2 ^ 30) :
    ∀ y ∈ receivePositions a p r, (∃ k, Near base n y k) ∧ (synInWindow a p r = false → y ≠ r.seg.header.seq) := by
  intro y member
  have := (List.mem_filter.mp member).2
  rw [Option.isNone_eq_false_iff.mpr syn, next] at this
  simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, inRange32_toNat,
    decide_eq_true_eq] at this
  obtain ⟨ahead, inside⟩ := this
  have place := pos_of (base + .ofNat n) y
  rcases inside with inside | ⟨w, there, inside⟩
  · refine ⟨⟨_, by rw [← pos_add]; exact place, Nat.le_add_right _ _, by omega⟩, fun none_ same => ?_⟩
    unfold synInWindow at none_
    rw [← same, next, inRange32_toNat, decide_eq_true inside] at none_
    cases none_
  · obtain ⟨width, m, at_, le, near⟩ := announced w there
    rw [le32_iff] at ahead
    rw [pos_add] at place
    have other := pos_of w.1 y
    rw [at_, pos_add] at other
    rw [at_] at inside
    have := same_of_near (place.symm.trans other) (by omega) (by omega)
    refine ⟨⟨_, place, Nat.le_add_right _ _, by omega⟩, fun none_ same => ?_⟩
    unfold synInWindow at none_
    have used : (r.d.rcvNxt - w.1).toNat = n - m := by rw [next, at_, SendStream.sub_pos]; omega
    have rest : remainingWindow r.d.rcvNxt w = some (r.d.rcvNxt, w.2 - (n - m)) := by
      unfold remainingWindow
      dsimp only
      rw [used, next, at_, le32_pos base le (by omega), ite_eq_left rfl, ite_eq_left (by omega)]
    have not := List.any_eq_false.mp (Bool.or_eq_false_iff.mp none_).2 w there
    rw [rest] at not
    dsimp only at not
    rw [← same, inRange32_toNat, decide_eq_true_eq, next] at not
    omega

/-- A window scale in force is at most 14: this side offered it (RFC 7323 2.3). -/
private theorem scale_le (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) : rcvShiftNow a p ≤ 14 := by
  have offered : ∀ p : List Event, (∀ pe ∈ withPrefix p, EventOk net cfg a pe) →
      ∀ s ∈ ourSyns p, s.wsValues ≠ [] → cfg.rcvShiftWanted ≤ 14 := by
    refine snoc_induct (fun _ s member => by cases member) fun p e ih events s member some_ => ?_
    have ⟨before, now_⟩ := allOk_snoc events
    simp only [ourSyns, txs, List.filterMap_append, List.map_append, List.filter_append, List.mem_append] at member
    rcases member with old | member
    · exact ih before s old some_
    cases e with
    | sent x =>
      have rules := now_.sent_rules
      unfold SendRules at rules
      obtain ⟨-, -, -, -, -, -, -, -, scale, -⟩ := rules
      obtain ⟨v, offers⟩ := List.exists_mem_of_ne_nil _ some_
      obtain rfl : s = x.seg := by simpa [Event.tx?] using (List.mem_filter.mp member).1
      exact (scale v offers).2.2.2
    | _ => simp [Event.tx?] at member
  revert events
  refine snoc_induct (P := fun p => (∀ pe ∈ withPrefix p, EventOk net cfg a pe) → rcvShiftNow a p ≤ 14)
    (fun _ => Nat.zero_le _) (fun p e _ events => ?_) p
  unfold rcvShiftNow
  split
  · next seen =>
    have ⟨both, scaled⟩ := (Bool.and_eq_true _ _).mp seen
    have agreed := ((allOk_snoc events).2.1.2 both).1
    have wanted : cfg.rcvShiftWanted ≤ 14 := by
      obtain ⟨s, member, some_⟩ := List.any_eq_true.mp ((Bool.and_eq_true _ _).mp scaled).1
      exact offered _ events s member (by simpa using some_)
    simp only [scaled, ite_true] at agreed
    split at agreed
    · split at agreed <;> omega
    · rcases agreed with ⟨⟨none_, _⟩, _⟩ | ⟨is, _⟩ <;> omega
  · exact Nat.zero_le _

theorem window_lt (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) {w : Nat} (small : w < 65536 * 2 ^ rcvShiftNow a p) :
    w < 2 ^ 30 :=
  small.trans_le (Nat.mul_le_mul_left 65536 (Nat.pow_le_pow_right (by decide) (scale_le events)))

theorem synced_of_syn (syn : (peerSyn p).isSome = true) : synced a p = true := by
  unfold synced phase
  cases established a p <;> cases (ourFinSeq p).isSome <;> simp [syn]

theorem segLen_lt (ok : RecvOk net cfg a p r) : r.seg.segLen < 2 ^ 30 := by
  obtain ⟨-, short, -, -, -, -, data, -⟩ := ok.1
  have most : maxSegmentLen net ≤ 65535 := by cases net <;> simp [maxSegmentLen]
  unfold Segment.segLen
  rw [data, payload, List.length_drop]
  split <;> split <;> omega

/-- A position of a segment, but for its SYN's, has an octet or is the FIN's. -/
theorem octet_or_fin {y : UInt32} (ok : RecvOk net cfg a p r) (here : y ∈ receivePositions a p r)
    (other : r.seg.header.flags.syn = true → y ≠ r.seg.header.seq) :
    (∃ v, octetAt r.seg y = some v) ∨ r.seg.header.flags.fin = true ∧ finSeqOf r.seg = y := by
  obtain ⟨i, inside, rfl⟩ := List.mem_map.mp (List.mem_filter.mp here).1
  have inside := List.mem_range.mp inside
  have short := segLen_lt ok
  have first : r.seg.firstDataSeq = r.seg.header.seq + .ofNat r.seg.header.flags.syn.toNat := by
    unfold Segment.firstDataSeq
    cases r.seg.header.flags.syn
    · exact (UInt32.add_zero _).symm
    · rfl
  have length : r.seg.segLen = r.seg.data.length + r.seg.header.flags.syn.toNat + r.seg.header.flags.fin.toNat := by
    unfold Segment.segLen
    cases r.seg.header.flags.syn <;> cases r.seg.header.flags.fin <;> rfl
  have late : r.seg.header.flags.syn.toNat ≤ i := by
    cases syn : r.seg.header.flags.syn with
    | false => exact Nat.zero_le _
    | true => exact Nat.pos_of_ne_zero fun zero => other syn (by rw [zero]; exact UInt32.add_zero _)
  rcases Nat.lt_or_ge (i - r.seg.header.flags.syn.toNat) r.seg.data.length with lt | ge
  · refine .inl ⟨r.seg.data[i - r.seg.header.flags.syn.toNat], ?_⟩
    have at_ : (r.seg.header.seq + .ofNat i - r.seg.firstDataSeq).toNat = i - r.seg.header.flags.syn.toNat := by
      rw [first, SendStream.sub_pos]; omega
    unfold octetAt
    rw [at_]
    exact List.getElem?_eq_getElem lt
  · have flag : r.seg.header.flags.fin = true := by
      cases fin : r.seg.header.flags.fin with
      | true => rfl
      | false => rw [fin, Bool.toNat_false] at length; omega
    rw [flag, Bool.toNat_true] at length
    exact .inr ⟨flag, by unfold finSeqOf; congr 2; omega⟩

/-- A segment taken after the peer's SYN has no SYN in the window (RFC 9293 3.10.7.4, fourth check). -/
theorem no_syn_inside (ok : RecvOk net cfg a p r) (syn : (peerSyn p).isSome = true) (process : r.d.action = .process)
    (flag : r.seg.header.flags.syn = true) : synInWindow a p r = false := by
  by_contra inside
  have checked : ¬SyncedActionOk cfg a p r .process := by
    unfold SyncedActionOk
    rw [Bool.not_eq_false] at inside
    simp only [flag, inside, true_and, ite_true, ChallengeOk, reduceCtorEq, and_false, or_false,
      apply_ite (RxAction.process = ·), ite_self, not_false_eq_true]
  have act := ok.action
  rw [process] at act
  split at act
  · cases act
  unfold ActionOk ChallengeOk twReopenOk at act
  rw [process] at act
  have phase_ : phase a p = .synReceived ∨ phase a p = .synchronized := by
    unfold phase
    rw [syn]
    split <;> simp
  rcases phase_ with phase_ | phase_ <;> rw [phase_] at act <;>
    simp only [flag, checked, reduceCtorEq, apply_ite (RxAction.process = ·), ite_self, false_and, and_false, or_false,
      Bool.true_eq_false] at act

/-- The positions of the first segment taken follow its SYN. -/
theorem positions_first (none_ : peerSyn p = none) (ok : RecvOk net cfg a p r) :
    ∀ y ∈ receivePositions a p r, ∃ k, Near (r.seg.header.seq + 1) 0 y k := by
  intro y member
  obtain ⟨there, other⟩ := List.mem_filter.mp member
  obtain ⟨i, inside, rfl⟩ := List.mem_map.mp there
  simp only [none_, Option.isNone_none, ite_true, Bool.and_eq_true, bne_iff_ne] at other
  have short := segLen_lt ok
  have := List.mem_range.mp inside
  cases i with
  | zero => exact absurd (UInt32.add_zero _) other.1
  | succ i => exact ⟨i, by rw [pos_one, Nat.add_comm], Nat.zero_le _, by omega⟩

end TcpProtoSpec.TwoEnds.Receiver
