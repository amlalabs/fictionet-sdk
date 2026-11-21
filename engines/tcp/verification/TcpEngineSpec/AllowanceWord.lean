import TcpEngineSpec.Opened

namespace TcpSpec

set_option pp.structureInstances false

/-- RFC 5681 section 3.2 step 1 permits at most two limited transmit segments,
    each at most 65535 octets, only after duplicate ACKs. RFC 9293 section 3.7.1
    gives the sixteen bit MSS option. -/
def Tcb.AllowanceWord (t : Tcb) : Prop :=
  t.congestion.limitedAllowance ≤ 65535 * min 2 t.congestion.duplicateAcks ∧
  t.congestion.mss ≤ 65535 ∧ ∀ m, t.peerMss = some m → m ≤ 65535

theorem newAck_allowanceWord (c : Congestion) (choice : Choice) (counting : Bool)
    (bytes : Nat) (h : c.limitedAllowance ≤ 65535 * min 2 c.duplicateAcks)
    (hm : c.mss ≤ 65535) :
    (newAck c choice counting bytes).limitedAllowance ≤
      65535 * min 2 (newAck c choice counting bytes).duplicateAcks ∧
    (newAck c choice counting bytes).mss ≤ 65535 := by
  unfold newAck
  repeat' (first | exact ⟨h, hm⟩ | exact ⟨by simp, hm⟩ | split)

theorem duplicateAck_allowanceWord (c : Congestion) (choice : Choice) (flight : Nat)
    (allow : Bool) (h : c.limitedAllowance ≤ 65535 * min 2 c.duplicateAcks)
    (hm : c.mss ≤ 65535) :
    (duplicateAck c choice flight allow).limitedAllowance ≤
      65535 * min 2 (duplicateAck c choice flight allow).duplicateAcks ∧
    (duplicateAck c choice flight allow).mss ≤ 65535 := by
  unfold duplicateAck
  dsimp only
  repeat' (first | split | (dsimp only; exact ⟨by
    try simp_all only [Bool.and_eq_true, decide_eq_true_eq]
    omega, hm⟩))

theorem idleRestart_allowanceWord (c : Congestion) (choice : Choice) (idle rto : Tick) :
    (idleRestart c choice idle rto).limitedAllowance = c.limitedAllowance ∧
    (idleRestart c choice idle rto).duplicateAcks = c.duplicateAcks ∧
    (idleRestart c choice idle rto).mss = c.mss := by
  unfold idleRestart
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem congestionTimeout_allowanceWord (c : Congestion) (choice : Choice) (flight : Nat)
    (hm : c.mss ≤ 65535) :
    (congestionTimeout c choice flight).limitedAllowance ≤
      65535 * min 2 (congestionTimeout c choice flight).duplicateAcks ∧
    (congestionTimeout c choice flight).mss ≤ 65535 := ⟨by simp [congestionTimeout], hm⟩

theorem effectiveMss_word (peer : Option Nat) (ipv6 : Bool) (mtu ip tcp : Nat)
    (h : ∀ m, peer = some m → m ≤ 65535) : effectiveMss peer ipv6 mtu ip tcp ≤ 65535 := by
  unfold effectiveMss
  have bound : peer.getD (if ipv6 then 1220 else 536) ≤ 65535 := by
    cases peer with
    | none => cases ipv6 <;> decide
    | some m => exact h m rfl
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.sub_le _ _)
    (Nat.le_trans (Nat.min_le_left _ _) bound))

theorem segment_mss_word (p : Segment) : ∀ m, p.mss = some m → m ≤ 65535 := by
  unfold Segment.mss
  split
  · induction p.options with
    | nil => simp
    | cons option rest ih =>
      cases option <;> simp_all [List.findSome?]
      rename_i n
      have := n.toNat_lt
      omega
  · simp

theorem Tcb.AllowanceWord.congr {t u : Tcb} (h : t.AllowanceWord)
    (allowance : u.congestion.limitedAllowance = t.congestion.limitedAllowance)
    (count : u.congestion.duplicateAcks = t.congestion.duplicateAcks)
    (mss : u.congestion.mss = t.congestion.mss) (peer : u.peerMss = t.peerMss) : u.AllowanceWord := by
  unfold Tcb.AllowanceWord at *
  rw [allowance, count, mss, peer]
  exact h

theorem flush_allowanceWord (t : Tcb) (state : State) (h : t.AllowanceWord) :
    (flush t state).AllowanceWord := by
  exact h

theorem returnToListen_allowanceWord (t : Tcb) (h : t.AllowanceWord) :
    (returnToListen t).AllowanceWord := by
  exact h

theorem enterTimeWait_allowanceWord (t : Tcb) (h : t.AllowanceWord) :
    (enterTimeWait t).AllowanceWord := h

theorem startSyn_allowanceWord (t : Tcb) (iss : Int) (passive : Bool)
    (h : t.AllowanceWord) : (startSyn t iss passive).1.AllowanceWord := by
  cases passive <;> simp_all [Tcb.AllowanceWord, startSyn]

theorem negotiate_allowanceWord (t : Tcb) (c : Choice) (p : Segment)
    (h : t.AllowanceWord) :
    (negotiate t c p).AllowanceWord := by
  exact ⟨h.1, effectiveMss_word p.mss _ _ _ _ (segment_mss_word p), segment_mss_word p⟩

theorem finishHandshake_allowanceWord (t : Tcb) (c : Choice) (h : t.AllowanceWord) :
    (finishHandshake t c).AllowanceWord := by
  unfold finishHandshake
  split <;> exact h

theorem updateRecent_allowanceWord (t : Tcb) (p : Segment) (h : t.AllowanceWord) :
    (updateRecent t p).AllowanceWord := by
  unfold updateRecent
  repeat' (first | exact h | split)

theorem receiveText_allowanceWord (t : Tcb) (p : Segment) (h : t.AllowanceWord) :
    (receiveText t p).1.AllowanceWord := by
  unfold receiveText
  repeat' (first | exact h | split)

theorem settleFin_allowanceWord (t : Tcb) (h : t.AllowanceWord) :
    (settleFin t).AllowanceWord := by
  unfold settleFin
  split <;> exact h

theorem takeFin_allowanceWord (t : Tcb) (h : t.AllowanceWord) :
    (takeFin t).AllowanceWord := settleFin_allowanceWord _ h

theorem receiveFin_allowanceWord (t : Tcb) (p : Segment) (h : t.AllowanceWord) :
    (receiveFin t p).1.AllowanceWord := by
  unfold receiveFin
  dsimp only
  repeat' (first | exact h | exact takeFin_allowanceWord t h | split)

theorem receiveUrgent_allowanceWord (t : Tcb) (p : Segment) (h : t.AllowanceWord) :
    (receiveUrgent t p).1.AllowanceWord := by
  obtain ⟨up, hu⟩ := receiveUrgent_shape t p
  rw [hu]
  exact h

theorem receiveData_allowanceWord (t : Tcb) (p : Segment) (h : t.AllowanceWord) :
    (receiveData t p).1.AllowanceWord := by
  unfold receiveData
  dsimp only
  apply receiveFin_allowanceWord
  apply receiveText_allowanceWord
  repeat' (first | exact receiveUrgent_allowanceWord t p h | split)

theorem acknowledge_allowanceWord (t : Tcb) (c : Choice) (need : AckNeed)
    (h : t.AllowanceWord) : (acknowledge t c need).1.AllowanceWord := by
  unfold acknowledge
  repeat' (first | exact h | split)

theorem challenge_allowanceWord (t : Tcb) (h : t.AllowanceWord) :
    (challenge t).1.AllowanceWord := by
  unfold challenge
  dsimp only
  repeat' (first | exact h | split)

theorem holdAcks_allowanceWord (more : Bool) (r : Tcb × List Effect × Bool)
    (h : r.1.AllowanceWord) : (holdAcks more r).1.AllowanceWord := by
  unfold holdAcks
  split <;> exact h

theorem updatePath_allowanceWord (t : Tcb) (mtu : Nat) (h : t.AllowanceWord) :
    (updatePath t mtu).AllowanceWord :=
  ⟨h.1, effectiveMss_word t.peerMss _ _ _ _ h.2.2, h.2.2⟩

theorem reactEcn_allowanceWord (before after : Tcb) (p : Segment)
    (h : after.AllowanceWord) : (reactEcn before after p).AllowanceWord := by
  unfold reactEcn
  repeat' (first | exact h | split)

theorem ackWindow_allowanceWord (t : Tcb) (p : Segment) (ack : Int) (u : Tcb)
    (h : u.AllowanceWord) : (ackWindow t p ack u).AllowanceWord := by
  unfold ackWindow
  split <;> exact h

theorem ackFin_allowanceWord (t : Tcb) (ack : Int) (u : Tcb) (h : u.AllowanceWord) :
    (ackFin t ack u).AllowanceWord := by
  unfold ackFin
  repeat' (first | exact h | split)

theorem retransmitHead_allowanceWord (t : Tcb) (h : t.AllowanceWord) :
    (retransmitHead t).1.AllowanceWord := by
  rcases retransmitHead_cases t with same | ⟨s, rest, kept, tail, timing, last, _, same, _⟩
  · rw [same]; exact h
  · rw [same]; exact h

theorem takeTimestampSample_allowanceWord (t : Tcb) (p : Segment) (ack : Int)
    (h : t.AllowanceWord) : (takeTimestampSample t p ack).AllowanceWord := by
  rw [(takeTimestampSample_shape t p ack).choose_spec.choose_spec]
  exact h

theorem ackAdvance_allowanceWord (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : t.AllowanceWord) : (ackAdvance t c p ack).AllowanceWord := by
  unfold ackAdvance
  dsimp only
  split
  · exact ⟨(newAck_allowanceWord _ c _ _ h.1 h.2.1).1,
      (newAck_allowanceWord _ c _ _ h.1 h.2.1).2,
      (takeTimestampSample_allowanceWord t p ack h).2.2⟩
  · split
    · exact ⟨(duplicateAck_allowanceWord _ c _ _ h.1 h.2.1).1,
        (duplicateAck_allowanceWord _ c _ _ h.1 h.2.1).2, h.2.2⟩
    · exact h

theorem sendFin_allowanceWord (t : Tcb) (h : t.AllowanceWord) :
    (sendFin t).1.AllowanceWord := by
  unfold sendFin
  split <;> exact h

theorem dispatch_allowanceWord (t : Tcb) (c : Choice) (count : Nat)
    (h : t.AllowanceWord) : (dispatch t c count).1.AllowanceWord := by
  unfold dispatch
  dsimp only
  split
  · apply sendFin_allowanceWord
    rcases idleRestart_allowanceWord t.congestion c (t.now - t.lastSentAt) t.rtt.rto with ⟨ha, hd, hm⟩
    exact ⟨by simpa only [ha, hd] using h.1, by simpa only [hm] using h.2.1, h.2.2⟩
  · exact sendFin_allowanceWord _ h

theorem receiveAck_allowanceWord (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : t.AllowanceWord) : (receiveAck t c p ack).1.AllowanceWord := by
  have hu := ackFin_allowanceWord t ack _
    (ackWindow_allowanceWord t p ack _ (reactEcn_allowanceWord t _ p (ackAdvance_allowanceWord t c p ack h)))
  unfold receiveAck
  dsimp only
  repeat' (first | exact hu | exact retransmitHead_allowanceWord _ hu |
    exact dispatch_allowanceWord _ _ _ hu |
    exact dispatch_allowanceWord _ _ _ (retransmitHead_allowanceWord _ hu) | split)

theorem retainedData_allowanceWord (t : Tcb) (ack : Int) (u : Tcb)
    (h : u.AllowanceWord) : (retainedData t ack u).1.AllowanceWord := by
  unfold retainedData
  repeat' (first | exact h | exact receiveData_allowanceWord _ _ h | split)

theorem ackStart_allowanceWord (t : Tcb) (c : Choice) (ack : Int)
    (h : t.AllowanceWord) : (ackStart t c ack).AllowanceWord := by
  unfold ackStart
  dsimp only
  repeat' (first | exact h | apply finishHandshake_allowanceWord | split)

theorem completeAck_allowanceWord (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : t.AllowanceWord) : (completeAck t c p ack).1.AllowanceWord := by
  unfold completeAck
  dsimp only
  apply acknowledge_allowanceWord
  apply receiveData_allowanceWord
  apply retainedData_allowanceWord
  apply receiveAck_allowanceWord
  split <;> exact ackStart_allowanceWord t c ack h

theorem receiveAccepted_allowanceWord (t : Tcb) (c : Choice) (p : Segment)
    (h : t.AllowanceWord) : (receiveAccepted t c p).1.AllowanceWord := by
  unfold receiveAccepted
  repeat' (first | exact h | exact completeAck_allowanceWord t c p _ h | split)

theorem receiveReset_allowanceWord (t : Tcb) (h : t.AllowanceWord) : (receiveReset t).1.AllowanceWord := by
  unfold receiveReset
  repeat' (first | exact returnToListen_allowanceWord t h | split)

theorem receiveSynchronized_allowanceWord (t : Tcb) (c : Choice) (p : Segment) (ce : Bool)
    (h : t.AllowanceWord) : (receiveSynchronized t c p ce).1.AllowanceWord := by
  unfold receiveSynchronized
  dsimp only [quiet]
  repeat' (first
    | exact h
    | exact receiveReset_allowanceWord t h
    | exact challenge_allowanceWord t h
    | exact enterTimeWait_allowanceWord _ (updateRecent_allowanceWord t p h)
    | exact receiveAccepted_allowanceWord _ c _ (updateRecent_allowanceWord t p h)
    | split)

theorem receiveSegment_allowanceWord (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool)
    (h : t.AllowanceWord) : (receiveSegment t c p iss ce).1.AllowanceWord := by
  unfold receiveSegment
  split
  · split
    · exact startSyn_allowanceWord _ iss true (negotiate_allowanceWord _ c p h)
    · exact h
  split
  · exact h
  · exact h
  · dsimp only
    repeat' (first
      | exact h
      | exact startSyn_allowanceWord _ iss true (negotiate_allowanceWord t c p h)
      | split)
  · dsimp only
    split
    · exact h
    split
    · split
      · exact flush_allowanceWord t .closed h
      · exact h
    split
    · split
      · exact retransmitHead_allowanceWord _ (negotiate_allowanceWord t c p h)
      · split
        · apply receiveData_allowanceWord
          apply finishHandshake_allowanceWord
          exact takeTimestampSample_allowanceWord _ p _ (negotiate_allowanceWord t c p h)
        · exact h
    · exact h
  · exact receiveSynchronized_allowanceWord t c p ce h

theorem reject_allowanceWord (t : Tcb) (h : t.AllowanceWord) : (reject t).1.AllowanceWord :=
  flush_allowanceWord t .closed h

theorem abort_allowanceWord (t : Tcb) (h : t.AllowanceWord) :
    (abort t).1.AllowanceWord := by
  unfold abort
  split <;> exact h

theorem consume_allowanceWord (t : Tcb) (count : Nat) (h : t.AllowanceWord) :
    (consume t count).1.AllowanceWord := by
  unfold consume
  dsimp only
  repeat' (first | exact h | split)

theorem deliver_allowanceWord (t : Tcb) (h : t.AllowanceWord) :
    (deliver t).1.AllowanceWord := by
  unfold deliver
  repeat' (first | exact h | split)

theorem zeroWindowProbe_allowanceWord (t : Tcb) (h : t.AllowanceWord) :
    (zeroWindowProbe t).1.AllowanceWord := by
  unfold zeroWindowProbe
  split <;> exact h

theorem sendKeepAlive_allowanceWord (t : Tcb) (c : Choice) (h : t.AllowanceWord) :
    (sendKeepAlive t c).1.AllowanceWord := by
  unfold sendKeepAlive
  split
  · exact flush_allowanceWord t .closed h
  · exact h

theorem poll_allowanceWord (t : Tcb) (c : Choice) (h : t.AllowanceWord) :
    (poll t c).1.AllowanceWord := by
  unfold poll
  by_cases h0 : t.state = .pending ∧ due t.now t.pendingUntil = true
  · simp only [h0, and_self, ↓reduceIte]
    exact flush_allowanceWord t .closed h
  simp only [h0, ↓reduceIte]
  by_cases h1 : due t.now t.applicationDeadline = true
  · simp only [h1, ↓reduceIte]
    exact flush_allowanceWord t .closed h
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : failureReady t = true ∧ due t.now t.userDeadline = true
  · simp only [h2, and_self, ↓reduceIte]
    exact flush_allowanceWord t .closed h
  simp only [h2, ↓reduceIte]
  by_cases h3 : t.state = .timeWait ∧ due t.now t.timeWaitUntil = true
  · simp only [h3, and_self, ↓reduceIte]
    exact flush_allowanceWord t .closed h
  simp only [h3, ↓reduceIte]
  by_cases h4 : due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext
  · simp only [h4, and_self, ↓reduceIte]
    apply retransmitHead_allowanceWord
    exact ⟨(congestionTimeout_allowanceWord _ c (t.sndNext - t.sndUna).toNat h.2.1).1,
      (congestionTimeout_allowanceWord _ c (t.sndNext - t.sndUna).toNat h.2.1).2, h.2.2⟩
  simp only [h4, ↓reduceIte]
  repeat' (first
    | exact h
    | exact zeroWindowProbe_allowanceWord t h
    | exact sendKeepAlive_allowanceWord t c h
    | apply dispatch_allowanceWord
      rcases idleRestart_allowanceWord t.congestion c (t.now - t.lastSentAt) t.rtt.rto with ⟨ha, hd, hm⟩
      exact ⟨by simpa only [ha, hd] using h.1,
        by simpa only [hm] using h.2.1, h.2.2⟩
    | split)

theorem receiveIcmp_allowanceWord (t : Tcb) (e : IcmpError) (h : t.AllowanceWord) :
    (receiveIcmp t e).1.AllowanceWord := by
  unfold receiveIcmp
  dsimp only
  repeat' (first | exact h | split)

theorem finishEffects_allowanceWord (before t : Tcb) (effects : List Effect)
    (h : t.AllowanceWord) : (finishEffects before t effects).1.AllowanceWord := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => acc.1.AllowanceWord)
  · intro acc effect kept
    cases effect <;> exact kept
  · exact h

theorem finalize_allowanceWord (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) (h : after.AllowanceWord) :
    (finalize before c refresh after effects).1.AllowanceWord := by
  unfold finalize
  dsimp only
  exact finishEffects_allowanceWord before _ _ h

theorem stepCore_allowanceWord (t : Tcb) (c : Choice) (e : Event) (h : t.AllowanceWord) :
    (stepCore t c e).1.AllowanceWord := by
  cases e with
  | segment a iss =>
    dsimp only [stepCore]
    split
    · apply holdAcks_allowanceWord
      apply Tcb.AllowanceWord.congr (t := (receiveSegment _ c a.segment iss a.ce).1) ?_ rfl rfl rfl rfl
      apply receiveSegment_allowanceWord
      apply updatePath_allowanceWord
      split <;> exact h
    · exact holdAcks_allowanceWord _ _ h
  | probePath mtu =>
    dsimp only [stepCore]
    by_cases allowed : (if t.ipv6 then 1280 else 68) ≤ mtu ∧
        mtu ≤ (if t.ipv6 then 65575 else 65535)
    · simp only [allowed, and_self, ↓reduceIte]
      have sent := dispatch_allowanceWord _ c (payloadLimit (updatePath t mtu))
        (updatePath_allowanceWord t mtu h)
      exact ⟨sent.1, h.2.1, sent.2.2⟩
    · simp only [allowed, ↓reduceIte]
      exact h
  | _ =>
    dsimp only [stepCore, quiet]
    repeat' (first
      | exact h
      | with_reducible apply startSyn_allowanceWord
      | with_reducible apply updatePath_allowanceWord
      | with_reducible apply receiveSegment_allowanceWord
      | with_reducible apply sendFin_allowanceWord
      | with_reducible apply abort_allowanceWord
      | with_reducible apply consume_allowanceWord
      | with_reducible apply deliver_allowanceWord
      | with_reducible apply dispatch_allowanceWord
      | with_reducible apply poll_allowanceWord
      | with_reducible apply receiveIcmp_allowanceWord
      | split)

theorem advance_allowanceWord (t : Tcb) (time : Tick) (h : t.AllowanceWord) :
    (advance t time).AllowanceWord := h

theorem step_allowanceWord (t : Tcb) (c : Choice) (time : Tick) (e : Event)
    (h : t.AllowanceWord) : (step t c time e).1.AllowanceWord := by
  unfold step
  dsimp only
  apply finalize_allowanceWord
  split
  · exact advance_allowanceWord t time h
  · exact stepCore_allowanceWord _ c e (advance_allowanceWord t time h)

theorem initial_allowanceWord (config : Tcb) (recovery : Bool) :
    (initial config recovery).AllowanceWord := by
  simp [Tcb.AllowanceWord, initial]

#print axioms stepCore_allowanceWord
#print axioms step_allowanceWord
#print axioms initial_allowanceWord

end TcpSpec
