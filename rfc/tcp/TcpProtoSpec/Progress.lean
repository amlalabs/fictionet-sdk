import TcpProtoSpec.ZeroWindow

/-!
# Progress: the rules never leave a connection stuck, and ACKs arrive in time

* **Never stuck** (`never_stuck`): after every correct log of a connection
  that has not ended and does not owe the reset of `RxAction.rstClose`, this
  side may delete the connection next, and that ends it: RFC 9293 lets it in
  every state, by the user's ABORT (§3.10.5) or the user timeout (§3.10.8,
  "For any state if the user timeout expires ... delete the TCB"). Where a
  reset of this side's own is pending (§3.10.5), the deletion is the ABORT
  that must follow it. A log that owes the closing reset of `rstClose`,
  whose only allowed next entry is that reset, is
  `ResetProgress.reset_never_stuck`; both together are
  `ResetProgress.never_stuck_all`.
* **Liveness of MUST-40** (`acked_in_time`): in an endless run whose every
  prefix is a correct log and whose clock grows without bound (timers fire),
  every arrival that must be acknowledged is acknowledged within 500 ms.
  `idleRun` is such a run, with such an arrival (`idleRun_valid`,
  `idleRun_time`, `idleRun_needs`).
-/

namespace TcpProtoSpec.Progress

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.Satisfiable

/-! ## Appending an entry that is not a segment -/

/-- Flags events that send a segment or request an active close. -/
def txOrClose : Event → Option Unit
  | .sent _ | .closeRequested _ => some ()
  | _ => none

/-- An entry that is neither a segment sent, a segment received, nor a close request. -/
def Quiet (e : Event) : Prop := txOrClose e = none ∧ e.rx? = none

theorem withPrefix_append (tr : List Event) (e : Event) :
    withPrefix (tr ++ [e]) = withPrefix tr ++ [(tr, e)] := by
  simp [withPrefix, ZeroWindow.withPrefixAux_append]

/-! ## The acknowledged-SYN latch and `crossingAckSeen` after one more event -/

/-- Any agreement: `ourSynAcked` reads none of it (`ourSynAcked_eq`). -/
private def anyAgreed : Agreed := ⟨0, 0, 0, false, true⟩

theorem ourSynAcked_snoc_sent (tr : List Event) (t : Tx) :
    ourSynAcked (tr ++ [.sent t]) = ourSynAcked tr := by
  rw [ourSynAcked_eq anyAgreed, ourSynAcked_eq anyAgreed, ZeroWindow.sndState_append]
  generalize sndState anyAgreed tr = st
  simp only [sndStep]
  by_cases h1 : (t.seg.header.flags.rst || keepAliveForm st t.seg) = true
  · simp only [h1, ↓reduceIte]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    cases st.iss with
    | none => dsimp only; split_ifs <;> rfl
    | some _ => rfl

/-- A received segment that is not processed leaves the latch. -/
theorem ourSynAcked_snoc_np (tr : List Event) (x : Rx) (hne : x.d.action ≠ .process) :
    ourSynAcked (tr ++ [.received x]) = ourSynAcked tr := by
  rw [ourSynAcked_eq anyAgreed, ourSynAcked_eq anyAgreed, ZeroWindow.sndState_append]
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  simp [sndStep, h1]

/-- An event that is neither a segment sent nor one received leaves the latch. -/
theorem ourSynAcked_snoc_other (tr : List Event) (e : Event) (ht : e.tx? = none)
    (hr : e.rx? = none) : ourSynAcked (tr ++ [e]) = ourSynAcked tr := by
  rw [ourSynAcked_eq anyAgreed, ourSynAcked_eq anyAgreed, ZeroWindow.sndState_append]
  cases e <;> simp_all [sndStep, Event.tx?, Event.rx?]

/-- The latch stays set. -/
theorem ourSynAcked_snoc_of (tr : List Event) (e : Event) (h : ourSynAcked tr = true) :
    ourSynAcked (tr ++ [e]) = true := by
  cases e with
  | sent t => rw [ourSynAcked_snoc_sent]; exact h
  | received x =>
    rw [ourSynAcked_eq anyAgreed] at h ⊢
    rw [ZeroWindow.sndState_append]
    simp only [sndStep]
    split_ifs <;> simp_all
  | _ => rw [ourSynAcked_snoc_other _ _ rfl rfl]; exact h

/-- No processed ACK, no acknowledged SYN. -/
theorem ourSynAcked_false_of (tr : List Event)
    (h : ∀ r ∈ rxs tr, r.d.action = .process → r.seg.header.flags.ack = false) :
    ourSynAcked tr = false := by
  induction tr using List.reverseRecOn with
  | nil => rfl
  | append_singleton pre e ih =>
    have ih' := ih (fun r hr => h r (by
      unfold rxs at hr ⊢; rw [List.filterMap_append]; exact List.mem_append_left _ hr))
    cases e with
    | sent t => rw [ourSynAcked_snoc_sent]; exact ih'
    | received x =>
      by_cases hp : x.d.action = .process
      · have hack := h x (by simp [rxs, List.filterMap_append, Event.rx?]) hp
        rw [ourSynAcked_eq anyAgreed] at ih' ⊢
        rw [ZeroWindow.sndState_append]
        simp only [sndStep]
        split_ifs <;> simp_all
      · rw [ourSynAcked_snoc_np _ _ hp]; exact ih'
    | _ => rw [ourSynAcked_snoc_other _ _ rfl rfl]; exact ih'

/-- No processed ACK, no `crossingAckSeen`. -/
theorem crossingAckSeen_false_of (tr : List Event)
    (h : ∀ r ∈ rxs tr, r.d.action = .process → r.seg.header.flags.ack = false) :
    crossingAckSeen tr = false := by
  unfold crossingAckSeen; rw [ourSynAcked_false_of tr h]; simp

/-- `crossingAckSeen` after an event that sends no initial SYN and leaves the
latch. -/
theorem crossingAckSeen_snoc_of (tr : List Event) (e : Event)
    (htx : (txs (tr ++ [e])).any (·.seg.isInitialSyn) = (txs tr).any (·.seg.isInitialSyn))
    (hs : ourSynAcked (tr ++ [e]) = ourSynAcked tr) :
    crossingAckSeen (tr ++ [e]) = crossingAckSeen tr := by
  unfold crossingAckSeen; rw [htx, hs]

/-- `crossingAckSeen` stays true. -/
theorem crossingAckSeen_mono_snoc (tr : List Event) (e : Event) (h : crossingAckSeen tr = true) :
    crossingAckSeen (tr ++ [e]) = true := by
  unfold crossingAckSeen at h ⊢
  rw [Bool.and_eq_true] at h ⊢
  refine ⟨?_, ourSynAcked_snoc_of tr e h.2⟩
  have htx : txs (tr ++ [e]) = txs tr ++ (e.tx?).toList := by
    cases e <;> simp [txs, List.filterMap_append, Event.tx?]
  rw [htx, List.any_append, h.1]; rfl

/-- `crossingAckSeen` after an event that is neither sent nor received. -/
theorem crossingAckSeen_snoc_other (tr : List Event) (e : Event) (ht : e.tx? = none)
    (hr : e.rx? = none) : crossingAckSeen (tr ++ [e]) = crossingAckSeen tr := by
  apply crossingAckSeen_snoc_of _ _ _ (ourSynAcked_snoc_other tr e ht hr)
  simp [txs, List.filterMap_append, ht]

/-- `crossingAckSeen` after a sent segment that is not an initial SYN. -/
theorem crossingAckSeen_snoc_sent (tr : List Event) (t : Tx) (h : t.seg.isInitialSyn = false) :
    crossingAckSeen (tr ++ [.sent t]) = crossingAckSeen tr := by
  apply crossingAckSeen_snoc_of _ _ _ (ourSynAcked_snoc_sent tr t)
  simp [txs, List.filterMap_append, Event.tx?, h]

/-- `crossingAckSeen` after a received segment that is not processed. -/
theorem crossingAckSeen_snoc_np (tr : List Event) (x : Rx) (hne : x.d.action ≠ .process) :
    crossingAckSeen (tr ++ [.received x]) = crossingAckSeen tr := by
  apply crossingAckSeen_snoc_of _ _ _ (ourSynAcked_snoc_np tr x hne)
  simp [txs, List.filterMap_append, Event.tx?]

/-! ## The first crossing SYN,ACK -/

/-- The entry `peerSyns` reads as the peer's handshake <SYN,ACK>. -/
private def peerSynAckOf (pe : List Event × Event) : Option Segment :=
  match pe.2 with
  | .received r =>
    if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none
  | _ => none

/-- Counting a prefix's handshake <SYN,ACK> by `crossingSynAck` (as
`peerSyns` does) or by its tests alone gives the same answer: the earliest
one that meets the tests has no earlier one before it. -/
private theorem any_crossing_eq_any_tests (p : List Event) :
    (withPrefix p).any (fun pe => (peerSynAckOf pe).isSome) =
      (withPrefix p).any handshakeSynAckTest := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton q e ih =>
    rw [withPrefix_append, List.any_append, List.any_append, ih]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    cases hA : (withPrefix q).any handshakeSynAckTest with
    | true => rfl
    | false =>
      cases e with
      | received r =>
        simp only [Bool.false_or, peerSynAckOf, handshakeSynAckTest, crossingSynAck, hA,
          Bool.not_false, Bool.and_true]
        split <;> simp_all
      | _ => rfl

private theorem findSome_peerSynAckOf (l : List (List Event × Event)) :
    (l.findSome? peerSynAckOf).toList.any (·.isSynAck) =
      l.any (fun pe => (peerSynAckOf pe).isSome) := by
  induction l with
  | nil => rfl
  | cons pe rest ih =>
    simp only [List.findSome?_cons, List.any_cons]
    cases hc : peerSynAckOf pe with
    | none => simpa using ih
    | some sg =>
      have hsa : sg.isSynAck = true := by
        rcases pe with ⟨q, e⟩
        cases e <;> simp only [peerSynAckOf, reduceCtorEq] at hc
        split at hc
        · rename_i hcond
          simp only [Option.some.injEq] at hc
          subst hc
          exact ((Bool.and_eq_true _ _).mp hcond).1
        · cases hc
      simp [hsa]

/-- `crossingSynAck` is its tests and that `peerSyns p` holds no <SYN,ACK>
yet: only the first crossing SYN,ACK counts. -/
theorem crossingSynAck_eq_peerSyns (p : List Event) (x : Rx) :
    crossingSynAck p x = (crossingSynAckTests p x && !(peerSyns p).any (·.isSynAck)) := by
  have hpeer : (peerSyns p).any (·.isSynAck) = (withPrefix p).any handshakeSynAckTest := by
    rw [← any_crossing_eq_any_tests, ← findSome_peerSynAckOf]
    have hs : (((rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process)).map
        (·.seg)).toList.any (·.isSynAck) = false := by
      cases hf : (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) with
      | none => rfl
      | some r =>
        have h := List.find?_some hf
        simp only [Bool.and_eq_true, Segment.isInitialSyn, Bool.not_eq_true'] at h
        simp [Segment.isSynAck, h.1.2]
    change ([((rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process)).map (·.seg),
      (withPrefix p).findSome? peerSynAckOf].filterMap id).any (·.isSynAck) = _
    revert hs
    cases ((rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process)).map (·.seg) <;>
      cases (withPrefix p).findSome? peerSynAckOf <;> intro hs <;> simp_all
  unfold crossingSynAck
  rw [hpeer]

#print axioms crossingSynAck_eq_peerSyns


section
variable {e : Event} (he : Quiet e) (tr : List Event)
include he

theorem txs_quiet : txs (tr ++ [e]) = txs tr := by
  have htx : e.tx? = none := by cases e <;> simp_all [Quiet, txOrClose, Event.tx?]
  simp [txs, List.filterMap_append, htx]

theorem rxs_quiet : rxs (tr ++ [e]) = rxs tr := by
  simp [rxs, List.filterMap_append, he.2]

theorem peerSyn_quiet : peerSyn (tr ++ [e]) = peerSyn tr := by
  simp [peerSyn, rxs_quiet he]

theorem ourSyns_quiet : ourSyns (tr ++ [e]) = ourSyns tr := by
  simp [ourSyns, txs_quiet he]

theorem peerSyns_quiet : peerSyns (tr ++ [e]) = peerSyns tr := by
  unfold peerSyns
  rw [rxs_quiet he, withPrefix_append, List.findSome?_append]
  cases e <;> simp_all [Quiet, txOrClose, Event.rx?]

theorem crossingAckSeen_quiet : crossingAckSeen (tr ++ [e]) = crossingAckSeen tr :=
  crossingAckSeen_snoc_other tr e (by cases e <;> simp_all [Quiet, txOrClose, Event.tx?])
    (by cases e <;> simp_all [Quiet, txOrClose, Event.rx?])

theorem agreedOk_quiet (v : IpVersion) (r : Nat) (a : Agreed) :
    AgreedOk v r (tr ++ [e]) a ↔ AgreedOk v r tr a := by
  unfold AgreedOk handshakeSeen crossingSyns windowScaleSeen crossingOptionsSettled
  rw [peerSyn_quiet he, peerSyns_quiet he, ourSyns_quiet he, crossingAckSeen_quiet he, rxs_quiet he]

theorem sndState_quiet (a : Agreed) : sndState a (tr ++ [e]) = sndState a tr := by
  rw [ZeroWindow.sndState_append]
  unfold sndStep
  cases e <;> simp_all [Quiet, txOrClose, Event.rx?]

theorem acksSpent_quiet (a : Agreed) : acksSpent a (tr ++ [e]) = acksSpent a tr := by
  unfold acksSpent
  rw [withPrefix_append, List.filter_append]
  cases e <;> simp_all [Quiet, txOrClose, Event.rx?]

theorem portsOk_quiet : ConnectionPortsOk (tr ++ [e]) ↔ ConnectionPortsOk tr := by
  unfold ConnectionPortsOk
  rw [List.filterMap_append]
  cases e <;> simp_all [Quiet, txOrClose, Event.rx?]

theorem bytesSent_quiet : bytesSent (tr ++ [e]) = bytesSent tr := by
  funext t
  simp [bytesSent, txs_quiet he]

theorem receiveState_quiet (a : Agreed) : receiveState a (tr ++ [e]) = receiveState a tr := by
  simp only [receiveState, withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold receiveStep
  cases e <;> simp_all [Quiet, txOrClose, Event.rx?]

theorem ourFinSeq_quiet : ourFinSeq (tr ++ [e]) = ourFinSeq tr := by
  simp [ourFinSeq, txs_quiet he]

theorem peerFinSeq_quiet (a : Agreed) : peerFinSeq a (tr ++ [e]) = peerFinSeq a tr := by
  simp [peerFinSeq, receiveState_quiet he]

theorem ourFinAcked_quiet (a : Agreed) : ourFinAcked a (tr ++ [e]) = ourFinAcked a tr := by
  simp [ourFinAcked, ourFinSeq_quiet he, sndState_quiet he]

theorem activeClose_quiet (a : Agreed) : activeClose a (tr ++ [e]) = activeClose a tr := by
  unfold activeClose
  rw [withPrefix_append, List.find?_append]
  cases h : (withPrefix tr).find? _ with
  | some pe => rfl
  | none => cases e <;> simp_all [Quiet, txOrClose, Event.rx?]

theorem lastAck_quiet (a : Agreed) : lastAck a (tr ++ [e]) = lastAck a tr := by
  simp [lastAck, activeClose_quiet he, ourFinSeq_quiet he, peerFinSeq_quiet he]

theorem timeWait_quiet (a : Agreed) : timeWait a (tr ++ [e]) = timeWait a tr := by
  simp [timeWait, activeClose_quiet he, ourFinAcked_quiet he, peerFinSeq_quiet he]

end

theorem timesOk_append : ∀ (tr : List Event) (e : Event), TimesOk tr →
    (∀ x, tr.getLast? = some x → x.time ≤ e.time) → TimesOk (tr ++ [e])
  | [], _, _, _ => trivial
  | [x], e, _, h => ⟨h x rfl, trivial⟩
  | x :: y :: rest, e, ⟨hxy, hrest⟩, h =>
    ⟨hxy, timesOk_append (y :: rest) e hrest (fun z hz => h z (by simpa using hz))⟩

/-- In a log whose times never go back, an earlier entry is no later. -/
theorem timesOk_le : ∀ (tr : List Event), TimesOk tr → ∀ (i j : Nat) (x y : Event), i ≤ j →
    tr[i]? = some x → tr[j]? = some y → x.time ≤ y.time
  | [], _, _, _, _, _, _, hx, _ => by simp at hx
  | [a], _, i, j, x, y, _, hx, hy => by
    cases i <;> cases j <;> simp_all
  | a :: b :: rest, ⟨hab, hrest⟩, i, j, x, y, hij, hx, hy => by
    cases j with
    | zero =>
      cases i with
      | zero => simp_all
      | succ i => omega
    | succ j =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        have hb : (b :: rest)[0]? = some b := rfl
        exact Nat.le_trans hab (timesOk_le (b :: rest) hrest 0 j b y (Nat.zero_le _) hb hy)
      | succ i =>
        exact timesOk_le (b :: rest) hrest i j x y (by omega) hx hy

/-- Appending an entry that is not a segment keeps MUST-40, provided every
arrival still owed an acknowledgment more than 500 ms before it was
acknowledged in time. -/
theorem ackDeadlinesOk_quiet {e : Event} (he : Quiet e) (a : Agreed) (tr : List Event)
    (h : AckDeadlinesOk a tr)
    (hnew : ∀ i r, tr[i]? = some (.received r) → needsAck a (tr.take i) r = true →
      r.t + ackDelayMs ≤ e.time →
      ∃ k t, i < k ∧ k < tr.length ∧ tr[k]? = some (.sent t) ∧ t.t < r.t + ackDelayMs ∧
        acksRx a (tr.take i) r t = true) :
    AckDeadlinesOk a (tr ++ [e]) := by
  intro i j r hij hi hn ⟨x, hx, hlate⟩
  have hilen : i < tr.length := by
    have := (List.getElem?_eq_some_iff.1 hi).1
    simp at this
    rcases Nat.lt_or_ge i tr.length with h' | h'
    · exact h'
    · exfalso
      have hi' : i = tr.length := by omega
      subst hi'
      simp at hi
      cases e <;> simp_all [Quiet, Event.rx?]
  have hi' : tr[i]? = some (.received r) := by
    rwa [List.getElem?_append_left hilen] at hi
  have htake : (tr ++ [e]).take i = tr.take i := List.take_append_of_le_length (by omega)
  rw [htake] at hn ⊢
  rcases Nat.lt_or_ge j tr.length with hj | hj
  · rw [List.getElem?_append_left hj] at hx
    obtain ⟨k, t, hik, hkj, hk, htime, hacks⟩ := h i j r hij hi' hn ⟨x, hx, hlate⟩
    exact ⟨k, t, hik, hkj, by rw [List.getElem?_append_left (by omega)]; exact hk, htime, hacks⟩
  · have hjl : j = tr.length := by
      have := (List.getElem?_eq_some_iff.1 hx).1
      simp at this
      omega
    subst hjl
    rw [List.getElem?_append_right (Nat.le_refl _)] at hx
    simp at hx
    subst hx
    obtain ⟨k, t, hik, hkl, hk, htime, hacks⟩ := hnew i r hi' hn hlate
    exact ⟨k, t, hik, hkl, by rw [List.getElem?_append_left hkl]; exact hk, htime, hacks⟩

/-- Appending an entry that is not a segment, at a time no earlier than the
last entry, keeps a log correct when that entry is itself allowed after the
log and no arrival is left past its 500 ms without an acknowledgment. -/
theorem validTrace_quiet {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat} {a : Agreed} {tr : List Event} {e : Event}
    (he : Quiet e) (hv : ValidTrace cfgOf secret net tolPpm a tr)
    (htime : ∀ x, tr.getLast? = some x → x.time ≤ e.time)
    (hnew : ∀ i r, tr[i]? = some (.received r) → needsAck a (tr.take i) r = true →
      r.t + ackDelayMs ≤ e.time →
      ∃ k t, i < k ∧ k < tr.length ∧ tr[k]? = some (.sent t) ∧ t.t < r.t + ackDelayMs ∧
        acksRx a (tr.take i) r t = true)
    (hev : EventOk net (cfgOf secret) a (tr, e)) :
    ValidTrace cfgOf secret net tolPpm a (tr ++ [e]) := by
  obtain ⟨hports, h1, h2, hcap, h3, h4, htimes, hts, hisn, hdead, hcount, hevs⟩ := hv
  refine ⟨(portsOk_quiet he tr).2 hports, h1, h2, ?_, h3, h4, timesOk_append tr e htimes htime, ?_, ?_,
    ackDeadlinesOk_quiet he a tr hdead hnew, ?_, ?_⟩
  · intro cap hc
    rw [sndState_quiet he]
    exact hcap cap hc
  · rw [txs_quiet he, bytesSent_quiet he]
    exact hts
  · rw [ourSyns_quiet he]
    exact hisn
  · constructor
    · intro n
      rcases Nat.lt_or_ge tr.length n with hn | hn
      · rw [List.take_of_length_le (by simp; omega), acksSpent_quiet he, rxs_quiet he]
        have := hcount.1 tr.length
        rwa [List.take_length] at this
      · rw [List.take_append_of_le_length hn]
        exact hcount.1 n
    · intro pe hpe
      rw [withPrefix_append, List.mem_append] at hpe
      rcases hpe with hpe | hpe
      · exact hcount.2 pe hpe
      · simp at hpe
        subst hpe
        cases e <;> simp [Quiet, txOrClose] at he ⊢
  · intro pe hpe
    rw [withPrefix_append, List.mem_append] at hpe
    rcases hpe with hpe | hpe
    · exact hevs pe hpe
    · simp at hpe
      subst hpe
      exact hev

/-- `AgreedOk` holds of every correct log. -/
theorem agreedOk_of_valid {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat} {a : Agreed} {tr : List Event}
    (hv : ValidTrace cfgOf secret net tolPpm a tr) :
    AgreedOk net.version (cfgOf secret).rcvShiftWanted tr a := by
  rcases List.eq_nil_or_concat tr with h | ⟨l, x, h⟩
  · subst h
    simp [AgreedOk, peerSyn, handshakeSeen, rxs]
  · rw [List.concat_eq_append] at h
    subst h
    have := hv.2.2.2.2.2.2.2.2.2.2.2 (l, x) (by rw [withPrefix_append]; simp)
    exact this.1

/-! ## Never stuck -/

/-! ## Sending a reset leaves the closing states as they were -/

section
variable {t : Tx} (hr : t.seg.header.flags.rst = true) (tr : List Event)
include hr

theorem ourFinSeq_rst : ourFinSeq (tr ++ [.sent t]) = ourFinSeq tr := by
  simp [ourFinSeq, txs, List.filterMap_append, Event.tx?, List.find?_append, hr]

theorem sndState_rst (a : Agreed) : sndState a (tr ++ [.sent t]) = sndState a tr := by
  rw [ZeroWindow.sndState_append]
  simp [sndStep, hr]

omit hr in
theorem peerFinSeq_rst (a : Agreed) : peerFinSeq a (tr ++ [.sent t]) = peerFinSeq a tr := by
  simp only [peerFinSeq, receiveState, withPrefix_append, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  generalize List.foldl (receiveStep a) none (withPrefix tr) = o
  cases o <;> rfl

theorem activeClose_rst (a : Agreed) : activeClose a (tr ++ [.sent t]) = activeClose a tr := by
  unfold activeClose
  rw [withPrefix_append, List.find?_append]
  cases (withPrefix tr).find? _ <;> simp [hr]

theorem lastAck_rst (a : Agreed) : lastAck a (tr ++ [.sent t]) = lastAck a tr := by
  simp [lastAck, activeClose_rst hr, ourFinSeq_rst hr, peerFinSeq_rst tr]

theorem timeWait_rst (a : Agreed) : timeWait a (tr ++ [.sent t]) = timeWait a tr := by
  simp [timeWait, ourFinAcked, activeClose_rst hr, ourFinSeq_rst hr, peerFinSeq_rst tr, sndState_rst hr]

end

/-- A reset of this side's own (`pendingAbort`) went out only where §3.10.5
sends one, never in LAST-ACK or TIME-WAIT, and sending it changes neither. -/
theorem pending_not_closing {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat} {a : Agreed} {tr : List Event}
    (hv : ValidTrace cfgOf secret net tolPpm a tr) (hp : pendingAbort a tr = true) :
    lastAck a tr = false ∧ timeWait a tr = false := by
  rcases List.eq_nil_or_concat tr with h | ⟨p, e, h⟩
  · subst h; simp [pendingAbort] at hp
  · rw [List.concat_eq_append] at h
    subst h
    cases e with
    | sent t =>
      have hrst : t.seg.header.flags.rst = true := by
        simp only [pendingAbort, List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Bool.and_eq_true] at hp
        exact hp.1
      have hev := hv.2.2.2.2.2.2.2.2.2.2.2 (p, .sent t) (by rw [withPrefix_append]; simp)
      have hs := hev.2.2.2.2.2.2.2.1
      unfold SendRules at hs
      have hab : abortMayRst a p = true := by
        have h3 := hs.2.2.1
        cases ho : owedReplies a p with
        | nil => rw [ho] at h3; exact (h3 hrst).1
        | cons q rest =>
          rw [ho] at h3
          rcases h3 with hq | ⟨_, hany⟩ | ⟨_, hab, _⟩
          · exfalso
            cases q with
            | ack _ => simp [ReplyOk, hrst] at hq
            | ackData => simp [ReplyOk, hrst] at hq
            | synAck => simp [ReplyOk, hrst] at hq
            | rst o =>
              have hf : RstFormOk o t.seg := hq
              simp [pendingAbort, ho, hf] at hp
          · exfalso
            simp [pendingAbort, ho, hany] at hp
          · exact hab
      simp only [abortMayRst, Bool.and_eq_true, Bool.not_eq_true'] at hab
      rw [lastAck_rst hrst, timeWait_rst hrst]
      exact ⟨hab.1.2, hab.2⟩
    | _ => simp [pendingAbort] at hp

/-- How this side deletes the connection when nothing forces its hand: in
LAST-ACK with its FIN acknowledged, the deletion of §3.10.7.4; in TIME-WAIT,
the time-wait timeout once 2 MSL have run (§3.10.8), else the ABORT that
deletes it there without a reset (§3.10.5); the ABORT that follows its own
reset; otherwise the user timeout. -/
def closeCause (a : Agreed) (tr : List Event) (t : Nat) : CloseCause :=
  if lastAck a tr && ourFinAcked a tr then .finished
  else if timeWait a tr then
    if twAnchor a tr + 2 * mslMs ≤ t then .timeWaitDone else .abort
  else if pendingAbort a tr then .abort
  else .timeout

/-- The time of the last entry, or 0. -/
def lastTime (tr : List Event) : Nat := (tr.getLast?.map Event.time).getD 0

theorem closeOk_cause (a : Agreed) (tr : List Event) (t : Nat) :
    CloseOk a tr t (closeCause a tr t) := by
  unfold closeCause
  by_cases hl : (lastAck a tr && ourFinAcked a tr) = true
  · simp only [hl, ↓reduceIte, CloseOk]
    simpa using hl
  · simp only [hl, Bool.false_eq_true, ↓reduceIte]
    by_cases ht : timeWait a tr = true
    · simp only [ht, ↓reduceIte]
      split
      · exact ⟨ht, by omega⟩
      · simp [CloseOk, abortMayRst, ht]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      by_cases hpa : pendingAbort a tr = true
      · simp [hpa, CloseOk]
      · simp only [Bool.not_eq_true] at ht hpa
        simp [hpa, CloseOk, ht]

/-- **Never stuck.** After every correct log of a connection that has not
ended and owes no closing reset, deleting the connection now is a correct
next entry, and it ends the connection. -/
theorem never_stuck {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat} {a : Agreed} {tr : List Event}
    (hv : ValidTrace cfgOf secret net tolPpm a tr) (hend : ended tr = false)
    (hrst : awaitingRstClose tr = false) :
    ValidTrace cfgOf secret net tolPpm a
        (tr ++ [.closed (lastTime tr) (closeCause a tr (lastTime tr))]) ∧
    ended (tr ++ [.closed (lastTime tr) (closeCause a tr (lastTime tr))]) = true := by
  have hq : Quiet (.closed (lastTime tr) (closeCause a tr (lastTime tr))) := ⟨rfl, rfl⟩
  have hpn := pending_not_closing hv
  refine ⟨validTrace_quiet hq hv ?_ ?_ ?_, ?_⟩
  · intro x hx
    simp [lastTime, hx, Event.time]
  · intro i r hi hn hlate
    have hilen : i < tr.length := (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨l, y, hly⟩ : ∃ l y, tr = l ++ [y] := by
      rcases List.eq_nil_or_concat tr with h | ⟨l, y, h⟩
      · subst h; simp at hilen
      · exact ⟨l, y, by rw [h, List.concat_eq_append]⟩
    have hylast : tr.getLast? = some y := by simp [hly]
    have hyidx : tr[tr.length - 1]? = some y := by
      rw [List.getElem?_eq_getElem (by omega)]
      simp [hly]
    simp only [Event.time, lastTime, hylast, Option.map_some, Option.getD_some] at hlate
    have hlt : i < tr.length - 1 := by
      rcases Nat.lt_or_ge i (tr.length - 1) with h | h
      · exact h
      · have hieq : i = tr.length - 1 := by omega
        subst hieq
        rw [hyidx] at hi
        cases hi
        simp [ackDelayMs] at hlate
    obtain ⟨k, t, hik, hkj, hk, htime, hacks⟩ :=
      hv.2.2.2.2.2.2.2.2.2.1 i (tr.length - 1) r hlt hi hn ⟨y, hyidx, hlate⟩
    exact ⟨k, t, hik, by omega, hk, htime, hacks⟩
  · refine ⟨(agreedOk_quiet hq tr _ _ a).2 (agreedOk_of_valid hv), hend, ?_, ?_, ?_, ?_,
      closeOk_cause a tr _⟩
    · intro h
      rw [hrst] at h
      cases h
    · intro hp
      obtain ⟨hl, ht⟩ := hpn hp
      exact ⟨lastTime tr, by simp [closeCause, hp, hl, ht]⟩
    · intro hl ha
      exact ⟨lastTime tr, by simp [closeCause, hl, ha]⟩
    · intro ht hexp
      have hl : lastAck a tr = false := by
        simp only [timeWait, Bool.and_eq_true] at ht
        simp [lastAck, ht.1.1]
      exact ⟨lastTime tr, by simp only [Event.time] at hexp; simp [closeCause, hl, ht, hexp]⟩
  · unfold ended
    rw [withPrefix_append, List.any_append]
    simp

/-! ## MUST-40 in endless runs -/

/-- **Liveness of MUST-40.** In an endless run whose every prefix is a
correct log and whose clock grows without bound, every arrival that must be
acknowledged (§3.10.7.4 seventh and eighth steps) is acknowledged by a later
send within 500 ms (RFC 9293 §3.8.6.3: "the delay MUST be less than 0.5
seconds"). -/
theorem acked_in_time {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat} {a : Agreed} (r : Nat → Event)
    (hv : ∀ n, ValidTrace cfgOf secret net tolPpm a ((List.range n).map r))
    (htime : ∀ t, ∃ n, t ≤ (r n).time)
    (i : Nat) (x : Rx) (hi : r i = .received x)
    (hn : needsAck a ((List.range i).map r) x = true) :
    ∃ k t, i < k ∧ r k = .sent t ∧ t.t < x.t + ackDelayMs ∧
      acksRx a ((List.range i).map r) x t = true := by
  obtain ⟨j, hj⟩ := htime (x.t + ackDelayMs)
  have hpre : ∀ m n, m ≤ n → ((List.range n).map r).take m = (List.range m).map r := by
    intro m n hmn
    rw [← List.map_take, List.take_range, Nat.min_eq_left hmn]
  have hget : ∀ m n, m < n → ((List.range n).map r)[m]? = some (r m) := by
    intro m n hmn
    simp [hmn]
  have hij : i < j := by
    rcases Nat.lt_or_ge i j with h | h
    · exact h
    · have := timesOk_le _ (hv (i + 1)).2.2.2.2.2.2.1 j i (r j) (r i) h (hget j (i + 1) (by omega))
        (hget i (i + 1) (by omega))
      rw [hi] at this
      simp [Event.time, ackDelayMs] at this hj
      omega
  have hd := (hv (j + 1)).2.2.2.2.2.2.2.2.2.1 i j x hij (by rw [hget i (j + 1) (by omega), hi])
    (by rw [hpre i (j + 1) (by omega)]; exact hn) ⟨r j, hget j (j + 1) (by omega), hj⟩
  obtain ⟨k, t, hik, hkj, hk, htk, hacks⟩ := hd
  rw [hget k (j + 1) (by omega)] at hk
  refine ⟨k, t, hik, Option.some.inj hk, htk, ?_⟩
  rwa [hpre i (j + 1) (by omega)] at hacks

/-! ## A run where the premise holds -/

/-- The connection of `conn` up to FIN-WAIT-2 (this side's FIN sent and
acknowledged, the peer's not yet arrived), then congestion window reductions
every second for ever: an endless run whose clock grows. FIN-WAIT-2 has no
timer that ends it (RFC 9293 §3.10.8 names only the user, retransmission and
time-wait timeouts); TIME-WAIT would not do, since its timeout deletes the
connection (`EventOk`). -/
def idleRun (n : Nat) : Event :=
  if h : n < 8 then conn[n]'(by simp [conn]; omega) else .cwndReduced (1000 * n)

theorem idleRun_pre_le (n : Nat) (h : n ≤ 8) : (List.range n).map idleRun = conn.take n := by
  apply List.ext_getElem
  · simp [conn]; omega
  · intro m h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, idleRun]
    simp only [show m < 8 from by simp at h1; omega, ↓reduceDIte]

theorem idleRun_pre_succ (n : Nat) (h : 8 ≤ n) :
    (List.range (n + 1)).map idleRun = (List.range n).map idleRun ++ [.cwndReduced (1000 * n)] := by
  rw [List.range_succ, List.map_append]
  simp [idleRun, show ¬n < 8 by omega]

theorem conn8_valid :
    ValidTrace exWireCfgOf 0 exNet 0 agreed (conn.take 8) := by
  have hpre : withPrefix (conn.take 8) =
      [([], .sent openSyn), ([.sent openSyn], .received peerSynAck), (conn.take 2, .sent hello),
       (conn.take 3, .received helloAcked), (conn.take 4, .received world), (conn.take 5, .sent worldAck),
       (conn.take 6, .sent ourFin), (conn.take 7, .received finAcked)] := rfl
  unfold ValidTrace
  rw [exWireCfgOf_zero]
  refine ⟨by unfold ConnectionPortsOk; decide +kernel, by decide, by decide, by decide, by decide, by decide,
    by decide +kernel, ?_, fun _ => ⟨isnClockOk_exact _, exWireKeyed⟩, ?_, ?_, ?_⟩
  · intro h
    exact absurd h (by decide +kernel)
  · apply ackDeadlinesOk_of_acked
    decide +kernel
  · apply ackCountOk_of_bounded
    decide +kernel
  · rw [hpre]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7⟩

/-- Every arrival of `conn.take 8` that needs an acknowledgment got one within
500 ms. -/
theorem conn8_acked : ∀ i r, (conn.take 8)[i]? = some (.received r) →
    needsAck agreed ((conn.take 8).take i) r = true →
    ∃ k t, i < k ∧ k < (conn.take 8).length ∧ (conn.take 8)[k]? = some (.sent t) ∧
      t.t < r.t + ackDelayMs ∧ acksRx agreed ((conn.take 8).take i) r t = true := by
  have h := finishedAcks_of_acked agreed (conn.take 8) (by decide +kernel)
  intro i r hi hn
  rcases h i r hi hn with ⟨k, t, hik, hk, ht, hacks⟩ | ⟨k, e, hik, hk, _, hended⟩
  · exact ⟨k, t, hik, (List.getElem?_eq_some_iff.1 hk).1, hk, ht, hacks⟩
  · exfalso
    have hkl : k < 8 := by
      have := (List.getElem?_eq_some_iff.1 hk).1
      simpa [conn] using this
    have : ∀ k < 8, ended ((conn.take 8).take (k + 1)) = false := by decide +kernel
    rw [this k hkl] at hended
    cases hended

theorem withPrefixAux_append_list (acc l m : List Event) :
    withPrefixAux acc (l ++ m) = withPrefixAux acc l ++ withPrefixAux (acc ++ l) m := by
  induction l generalizing acc with
  | nil => simp [withPrefixAux]
  | cons x l ih => simp [withPrefixAux, ih, List.append_assoc]

theorem timesOk_take : ∀ (tr : List Event) (n : Nat), TimesOk tr → TimesOk (tr.take n)
  | [], _, _ => by simp [TimesOk]
  | [_], n, _ => by cases n <;> simp [TimesOk]
  | x :: y :: rest, n, ⟨hxy, hrest⟩ => by
    cases n with
    | zero => simp [TimesOk]
    | succ n =>
      cases n with
      | zero => simp [TimesOk]
      | succ n =>
        have := timesOk_take (y :: rest) (n + 1) hrest
        simp only [List.take_succ_cons] at this ⊢
        exact ⟨hxy, this⟩

/-- Bytes sent by a time, over a log in two parts. -/
theorem bytesSent_append (l m : List Event) (t : Nat) :
    bytesSent (l ++ m) t = bytesSent l t + bytesSent m t := by
  simp [bytesSent, txs, List.filterMap_append, List.filter_append, List.map_append, List.sum_append]

theorem sum_filter_le_mono : ∀ (L : List Tx) {t₁ t₂ : Nat}, t₁ ≤ t₂ →
    ((L.filter (·.t ≤ t₁)).map (·.seg.data.length)).sum ≤ ((L.filter (·.t ≤ t₂)).map (·.seg.data.length)).sum
  | [], _, _, _ => by simp
  | x :: L, t₁, t₂, h => by
    have ih := sum_filter_le_mono L h
    by_cases h1 : x.t ≤ t₁
    · simp [h1, show x.t ≤ t₂ by omega]; omega
    · by_cases h2 : x.t ≤ t₂
      · simp [h1, h2]; omega
      · simp [h1, h2]; omega

/-- Bytes sent by a time never decrease with the time. -/
theorem bytesSent_mono (l : List Event) {t₁ t₂ : Nat} (h : t₁ ≤ t₂) : bytesSent l t₁ ≤ bytesSent l t₂ :=
  sum_filter_le_mono (txs l) h

/-- RFC 7323 §5.4 over a prefix: the clock that meets the rules against all
the bytes a log sends meets them against the bytes its first part sends. -/
theorem tsClockOk_prefix {c : TsClock} {tolPpm : Nat} (l m : List Event)
    (h : TsClockOk c tolPpm (bytesSent (l ++ m)) mslMs) : TsClockOk c tolPpm (bytesSent l) mslMs := by
  obtain ⟨hp, hmono, hrate, h0, hbytes, hmsl⟩ := h
  refine ⟨hp, hmono, hrate, ?_, ?_, hmsl⟩
  · have := bytesSent_append l m 0
    omega
  · intro t₁ t₂ ht
    have e₁ := bytesSent_append l m t₁
    have e₂ := bytesSent_append l m t₂
    have ml := bytesSent_mono l ht
    have mm := bytesSent_mono m ht
    have := hbytes t₁ t₂ ht
    omega

theorem sndStep_maxWnd (a : Agreed) (st : SndState) (pe : List Event × Event) :
    st.maxWnd ≤ (sndStep a st pe).maxWnd := by
  unfold sndStep
  split
  · split
    · exact Nat.le_refl _
    · split
      · split
        · exact Nat.le_max_left _ _
        · exact Nat.le_refl _
      · exact Nat.le_refl _
  · split
    · exact Nat.le_max_left _ _
    · split
      · exact Nat.le_max_left _ _
      · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- MAX.SND.WND, "the largest window that the local sender has ever received
from its peer", never decreases along a log. -/
theorem maxWnd_prefix (a : Agreed) : ∀ (m l : List Event),
    (sndState a l).maxWnd ≤ (sndState a (l ++ m)).maxWnd
  | [], l => by simp
  | e :: m, l => by
    have h1 : (sndState a l).maxWnd ≤ (sndState a (l ++ [e])).maxWnd := by
      rw [ZeroWindow.sndState_append]
      exact sndStep_maxWnd a _ _
    have h2 := maxWnd_prefix a m (l ++ [e])
    rw [List.append_assoc] at h2
    exact Nat.le_trans h1 h2

/-- **A prefix of a correct log is correct.** Every rule of `ValidTrace` is
kept by cutting the log short: the timestamp clock rules of RFC 7323 §5.4
count fewer bytes, and MAX.SND.WND is no larger (`maxWnd_prefix`). -/
theorem validTrace_take {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat} {a : Agreed} {tr : List Event} (n : Nat)
    (hv : ValidTrace cfgOf secret net tolPpm a tr) :
    ValidTrace cfgOf secret net tolPpm a (tr.take n) := by
  obtain ⟨hports, h1, h2, hcap, h3, h4, htimes, hts, hisn, hdead, hcount, hevs⟩ := hv
  have hsub : List.Sublist (tr.take n) tr := List.take_sublist n tr
  have hsplit : tr.take n ++ tr.drop n = tr := List.take_append_drop n tr
  refine ⟨?_, h1, h2, ?_, h3, h4, timesOk_take tr n htimes, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    exact hports x ((hsub.filterMap _).subset hx) y ((hsub.filterMap _).subset hy)
  · intro cap hc
    obtain ⟨hle, hcapb⟩ := hcap cap hc
    have := maxWnd_prefix a (tr.drop n) (tr.take n)
    rw [hsplit] at this
    exact ⟨Nat.le_trans this hle, hcapb⟩
  · intro hag h
    have hs : (txs (tr.take n)).Sublist (txs tr) := hsub.filterMap _
    rw [List.any_eq_true] at h
    obtain ⟨t, ht, hq⟩ := h
    have hfull := hts hag (List.any_eq_true.2 ⟨t, hs.subset ht, hq⟩)
    rw [← hsplit] at hfull
    exact tsClockOk_prefix _ _ hfull
  · intro h
    apply hisn
    have hs : (ourSyns (tr.take n)).Sublist (ourSyns tr) := ((hsub.filterMap _).map _).filter _
    cases hos : ourSyns tr with
    | nil => rw [hos] at hs; simp_all
    | cons _ _ => rfl
  · intro i j r hij hi hn hlate
    have hjn : j < (tr.take n).length := by
      obtain ⟨e, he, _⟩ := hlate
      exact (List.getElem?_eq_some_iff.1 he).1
    simp only [List.length_take] at hjn
    have hget : ∀ m, m < n → (tr.take n)[m]? = tr[m]? := fun m hm => List.getElem?_take_of_lt hm
    have htk : (tr.take n).take i = tr.take i := by rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [hget i (by omega)] at hi
    rw [htk] at hn ⊢
    obtain ⟨e, he, hl⟩ := hlate
    rw [hget j (by omega)] at he
    obtain ⟨k, t, hik, hkj, hk, htime, hacks⟩ := hdead i j r hij hi hn ⟨e, he, hl⟩
    exact ⟨k, t, hik, hkj, by rw [hget k (by omega)]; exact hk, htime, hacks⟩
  · constructor
    · intro m
      rw [List.take_take]
      exact hcount.1 (min m n)
    · intro pe hpe
      apply hcount.2
      have : withPrefix tr = withPrefix (tr.take n) ++ withPrefixAux (tr.take n) (tr.drop n) := by
        have h := withPrefixAux_append_list [] (tr.take n) (tr.drop n)
        rw [List.take_append_drop, List.nil_append] at h
        unfold withPrefix
        exact h
      rw [this]
      exact List.mem_append_left _ hpe
  · intro pe hpe
    apply hevs
    have : withPrefix tr = withPrefix (tr.take n) ++ withPrefixAux (tr.take n) (tr.drop n) := by
      have h := withPrefixAux_append_list [] (tr.take n) (tr.drop n)
      rw [List.take_append_drop, List.nil_append] at h
      unfold withPrefix
      exact h
    rw [this]
    exact List.mem_append_left _ hpe

/-- The cwnd reductions after `conn.take 8`. -/
def tail (d : Nat) : List Event := (List.range d).map (fun j => .cwndReduced (1000 * (8 + j)))

theorem idleRun_pre_ge (d : Nat) : (List.range (8 + d)).map idleRun = conn.take 8 ++ tail d := by
  induction d with
  | zero => exact idleRun_pre_le 8 (Nat.le_refl _)
  | succ d ih =>
    rw [show 8 + (d + 1) = (8 + d) + 1 by omega, idleRun_pre_succ _ (by omega), ih, tail, tail,
      List.range_succ (n := d), List.map_append, List.append_assoc]
    rfl

theorem tail_quiet (d i : Nat) (e : Event) (h : (tail d)[i]? = some e) : Quiet e := by
  have hm : e ∈ tail d := List.mem_of_getElem? h
  simp only [tail, List.mem_map] at hm
  obtain ⟨j, _, rfl⟩ := hm
  exact ⟨rfl, rfl⟩

theorem idle_invariants (d : Nat) :
    ended (conn.take 8 ++ tail d) = false ∧ awaitingRstClose (conn.take 8 ++ tail d) = false ∧
    pendingAbort agreed (conn.take 8 ++ tail d) = false ∧ lastAck agreed (conn.take 8 ++ tail d) = false ∧
    timeWait agreed (conn.take 8 ++ tail d) = false := by
  induction d with
  | zero => simp only [tail, List.range_zero, List.map_nil, List.append_nil]; decide +kernel
  | succ d ih =>
    obtain ⟨he, ha, hp, hl, ht⟩ := ih
    have hsplit : conn.take 8 ++ tail (d + 1) = (conn.take 8 ++ tail d) ++ [.cwndReduced (1000 * (8 + d))] := by
      simp [tail, List.range_succ, List.append_assoc]
    have hq : Quiet (.cwndReduced (1000 * (8 + d))) := ⟨rfl, rfl⟩
    rw [hsplit]
    refine ⟨?_, ?_, ?_, by rw [lastAck_quiet hq]; exact hl, by rw [timeWait_quiet hq]; exact ht⟩
    · unfold ended at he ⊢
      rw [withPrefix_append, List.any_append]
      simp [he]
    · unfold awaitingRstClose lastRxTx at ha ⊢
      rw [List.filter_append]
      simpa using ha
    · simp [pendingAbort]

theorem idleRun_valid (n : Nat) :
    ValidTrace exWireCfgOf 0 exNet 0 agreed
      ((List.range n).map idleRun) := by
  rcases Nat.lt_or_ge n 8 with h | h
  · rw [idleRun_pre_le n (by omega)]
    have := validTrace_take (tr := conn.take 8) n conn8_valid
    rwa [List.take_take, Nat.min_eq_left (by omega)] at this
  · obtain ⟨d, rfl⟩ : ∃ d, n = 8 + d := ⟨n - 8, by omega⟩
    rw [idleRun_pre_ge]
    induction d with
    | zero => simpa [tail] using conn8_valid
    | succ d ih =>
      have hsplit : conn.take 8 ++ tail (d + 1) =
          (conn.take 8 ++ tail d) ++ [.cwndReduced (1000 * (8 + d))] := by
        simp [tail, List.range_succ, List.append_assoc]
      rw [hsplit]
      have hq : Quiet (.cwndReduced (1000 * (8 + d))) := ⟨rfl, rfl⟩
      have hih := ih (by omega)
      obtain ⟨hend, hrst, habort, hlast, htw⟩ := idle_invariants d
      have hlen : (conn.take 8).length = 8 := rfl
      refine validTrace_quiet hq hih ?_ ?_ ?_
      · intro x hx
        have hm := List.mem_of_getLast? hx
        rcases List.mem_append.1 hm with hm | hm
        · have hall : ∀ y ∈ conn.take 8, y.time ≤ 8000 := by decide +kernel
          have := hall x hm
          show x.time ≤ 1000 * (8 + d)
          omega
        · simp only [tail, List.mem_map, List.mem_range] at hm
          obtain ⟨j, hj, rfl⟩ := hm
          simp only [Event.time]
          omega
      · intro i r hi hn _
        rcases Nat.lt_or_ge i 8 with hi10 | hi10
        · rw [List.getElem?_append_left (by omega)] at hi
          rw [List.take_append_of_le_length (by omega)] at hn ⊢
          obtain ⟨k, t, hik, hkl, hk, ht, hacks⟩ := conn8_acked i r hi hn
          exact ⟨k, t, hik, by rw [List.length_append]; omega, by rw [List.getElem?_append_left hkl]; exact hk, ht, hacks⟩
        · rw [List.getElem?_append_right (by omega)] at hi
          exact absurd (tail_quiet d _ _ hi).2 (by simp [Event.rx?])
      · refine ⟨(agreedOk_quiet hq _ _ _ agreed).2 (agreedOk_of_valid hih), hend, ?_, ?_, ?_, ?_, trivial⟩
        · intro h'; rw [hrst] at h'; cases h'
        · intro h'; rw [habort] at h'; cases h'
        · intro h'; rw [hlast] at h'; cases h'
        · intro h'; rw [htw] at h'; cases h'

theorem idleRun_time (t : Nat) : ∃ n, t ≤ (idleRun n).time :=
  ⟨t + 8, by simp [idleRun, Event.time]; omega⟩

/-- The run has an arrival that must be acknowledged: the peer's data
(entry 4). -/
theorem idleRun_needs :
    idleRun 4 = .received world ∧ needsAck agreed ((List.range 4).map idleRun) world = true := by
  rw [idleRun_pre_le 4 (by omega)]
  exact ⟨rfl, by decide +kernel⟩

/-- The liveness theorem applied to `idleRun`: the peer's six octets (entry 4)
are acknowledged by a later send within 500 ms. -/
theorem idleRun_acked :
    ∃ k t, 4 < k ∧ idleRun k = .sent t ∧ t.t < world.t + ackDelayMs ∧
      acksRx agreed ((List.range 4).map idleRun) world t = true :=
  acked_in_time idleRun idleRun_valid idleRun_time 4 world idleRun_needs.1 idleRun_needs.2

end TcpProtoSpec.Progress
