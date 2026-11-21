import TcpEngineSpec.Window
import TcpEngineSpec.Timers

/-!
One invariant of the connection state, kept by every event and by every
public transition of the engine, so it holds at every point of every run
(`run_wf`):

- the retransmission queue holds at most `sentCapacity` entries, and that
  capacity is positive (RFC 9293 sections 3.8.1 and 3.10.7.4);
- every entry ends at or before SND.NXT, SND.UNA is at most SND.NXT, and a
  nonempty queue means unacknowledged sequence space (section 3.3.1);
- the receive window and the held text fit the buffer (`Tcb.WindowWf`,
  section 3.8.6.2.2, RFC 7323 section 2.4);
- before ESTABLISHED nothing is ready or held, and in SYN-SENT RCV.NXT is
  still zero (sections 3.10.7.2 and 3.10.7.3: no peer text is accepted
  before the handshake completes).
-/

namespace TcpSpec

set_option pp.structureInstances false

/-- RFC 9293 section 3.3.2: the states before ESTABLISHED. -/
def beforeEstablished : State → Bool
  | .closed | .pending | .listen | .synSent | .synReceived => true
  | _ => false

/-- RFC 9293 sections 3.8.1 and 3.10.7.4: the retransmission queue is bounded. -/
def Tcb.SentFits (t : Tcb) : Prop :=
  0 < t.sentCapacity ∧ t.outstanding.length ≤ t.sentCapacity

/-- RFC 9293 section 3.3.1: queue entries lie in sent sequence space. -/
def Tcb.SequenceWf (t : Tcb) : Prop :=
  t.sndUna ≤ t.sndNext ∧ (∀ s ∈ t.outstanding, s.start + s.length ≤ t.sndNext) ∧
    (t.outstanding ≠ [] → t.sndUna < t.sndNext)

/-- RFC 9293 sections 3.10.7.2 to 3.10.7.4: no peer text before the handshake. -/
def Tcb.PhaseWf (t : Tcb) : Prop :=
  (beforeEstablished t.state = true → t.ready = [] ∧ t.held = []) ∧
    (t.state = .synSent → t.rcvNext = 0)

def Tcb.Wf (t : Tcb) : Prop := t.SentFits ∧ t.SequenceWf ∧ t.WindowWf ∧ t.PhaseWf

/-- The invariant reads only these fields. -/
theorem Tcb.Wf.congr {x y : Tcb} (wf : x.Wf)
    (state : y.state = x.state) (outstanding : y.outstanding = x.outstanding)
    (sent : y.sentCapacity = x.sentCapacity) (una : y.sndUna = x.sndUna)
    (nxt : y.sndNext = x.sndNext) (ready : y.ready = x.ready) (held : y.held = x.held)
    (heldFin : y.heldFin = x.heldFin) (rcvNext : y.rcvNext = x.rcvNext)
    (cap : y.receiveCapacity = x.receiveCapacity) (scale : y.receiveScale = x.receiveScale)
    (honored : honoredWindow y = honoredWindow x) : y.Wf := by
  unfold Tcb.Wf Tcb.SentFits Tcb.SequenceWf Tcb.WindowWf Tcb.WindowFits Tcb.HeldWf
    Tcb.PhaseWf at *
  rw [state, outstanding, sent, una, nxt, ready, held, heldFin, rcvNext, cap, scale, honored]
  exact wf

theorem Sent.length_le_of (s s' : Sent) (data : s'.data.length ≤ s.data.length)
    (syn : s'.syn = s.syn) (fin : s'.fin = true → s.fin = true) : s'.length ≤ s.length := by
  unfold Sent.length
  rw [syn]
  cases h : s.fin <;> cases h' : s'.fin <;> simp_all
  all_goals omega

/-- Acknowledging part of an entry keeps where it ends. -/
theorem Sent.after_end (s : Sent) (ack : Int) (inside : ack < s.start + s.length) :
    (s.after ack).start + (s.after ack).length = s.start + s.length := by
  unfold Sent.after Sent.length at *
  dsimp only
  simp only [List.length_drop]
  cases hs : s.syn <;> cases hf : s.fin <;> simp only [hs, hf, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at * <;>
    rcases le_total s.start ack with h | h <;> simp only [max_eq_right, max_eq_left, h] <;>
    (try split) <;> omega

/-! ## Frames and resets -/

theorem flush_wf (t : Tcb) (state : State) (wf : t.Wf) (notSynSent : state ≠ .synSent) :
    (flush t state).Wf := by
  obtain ⟨⟨cap, _⟩, ⟨una, _, _⟩, ⟨_, largest, fits, _⟩, _⟩ := wf
  unfold flush
  refine ⟨⟨cap, by simp⟩, ⟨una, by simp, by simp⟩, ⟨by simp, largest, ?_, ?_⟩, ?_, ?_⟩
  · unfold Tcb.WindowFits at *
    simp only [List.length_nil, Nat.zero_add]
    unfold honoredWindow at *
    dsimp only at *
    omega
  · exact ⟨List.nodup_nil, by simp, by simp⟩
  · intro _
    exact ⟨rfl, rfl⟩
  · intro h
    exact absurd h notSynSent

theorem returnToListen_wf (t : Tcb) (wf : t.Wf) (empty : t.ready = []) :
    (returnToListen t).Wf := by
  obtain ⟨⟨cap, _⟩, ⟨una, _, _⟩, ⟨_, largest, fits, _⟩, _⟩ := wf
  unfold returnToListen
  refine ⟨⟨cap, by simp⟩, ⟨una, by simp, by simp⟩, ⟨by simp, largest, fits, ?_⟩, ?_, ?_⟩
  · exact ⟨List.nodup_nil, by simp, by simp⟩
  · intro _
    exact ⟨empty, rfl⟩
  · intro h
    cases h

theorem enterTimeWait_wf (t : Tcb) (wf : t.Wf) : (enterTimeWait t).Wf :=
  ⟨wf.1, wf.2.1, wf.2.2.1, fun h => absurd h (by simp [enterTimeWait, beforeEstablished]),
    fun h => absurd h (by simp [enterTimeWait])⟩

theorem finishHandshake_wf (t : Tcb) (c : Choice) (wf : t.Wf) : (finishHandshake t c).Wf := by
  unfold finishHandshake
  split
  · exact wf
  · exact wf

theorem takeSample_shape (t : Tcb) (ack : Int) :
    ∃ rtt timing, takeSample t ack = { t with rtt, timing } := by
  unfold takeSample
  dsimp only
  split
  · split
    · exact ⟨_, _, rfl⟩
    · exact ⟨t.rtt, t.timing, rfl⟩
  · exact ⟨t.rtt, t.timing, rfl⟩

theorem takeTimestampSample_shape (t : Tcb) (p : Segment) (ack : Int) :
    ∃ rtt timing, takeTimestampSample t p ack = { t with rtt, timing } := by
  unfold takeTimestampSample
  repeat' (first | exact ⟨t.rtt, t.timing, rfl⟩ | exact takeSample_shape t ack |
    exact ⟨_, _, rfl⟩ | split)

theorem finishHandshake_shape (t : Tcb) (c : Choice) :
    ∃ rtt congestion synRetransmitted,
      finishHandshake t c = { t with rtt, congestion, synRetransmitted } := by
  unfold finishHandshake
  split
  · exact ⟨_, _, _, rfl⟩
  · exact ⟨t.rtt, t.congestion, t.synRetransmitted, rfl⟩

theorem updateRecent_wf (t : Tcb) (p : Segment) (wf : t.Wf) : (updateRecent t p).Wf := by
  unfold updateRecent
  repeat' (first | exact wf | split)

theorem challenge_wf (t : Tcb) (wf : t.Wf) : (challenge t).1.Wf := by
  unfold challenge
  dsimp only
  repeat' (first | exact wf | split)

theorem acknowledge_wf (t : Tcb) (c : Choice) (need : AckNeed) (wf : t.Wf) :
    (acknowledge t c need).1.Wf := by
  unfold acknowledge
  repeat' (first | exact wf | split)

theorem holdAcks_wf (more : Bool) (r : Tcb × List Effect × Bool) (wf : r.1.Wf) :
    (holdAcks more r).1.Wf := by
  unfold holdAcks
  dsimp only
  split
  · exact wf
  · exact wf

theorem updatePath_wf (t : Tcb) (mtu : Nat) (wf : t.Wf) : (updatePath t mtu).Wf := wf

theorem reactEcn_wf (before after : Tcb) (p : Segment) (wf : after.Wf) :
    (reactEcn before after p).Wf := by
  unfold reactEcn
  dsimp only
  repeat' (first | exact wf | split)

theorem ackWindow_wf (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) (wf : u.Wf) :
    (ackWindow t p ack u).Wf := by
  unfold ackWindow
  split
  · exact wf
  · exact wf

theorem ackFin_wf (t : Tcb) (ack : Int) (u : Tcb) (wf : u.Wf) : (ackFin t ack u).Wf := by
  unfold ackFin
  split
  · split
    · exact ⟨wf.1, wf.2.1, wf.2.2.1, fun h => absurd h (by simp [beforeEstablished]),
        fun h => absurd h (by simp)⟩
    · exact enterTimeWait_wf u wf
    · exact flush_wf u .closed wf (by simp)
    · exact wf
  · exact wf


/-! ## The retransmission queue -/

/-- Replacing the queue by one of the same length whose entries each end where
    an old entry ended keeps the invariant. -/
theorem outstanding_wf (x : Tcb) (wf : x.Wf) (o : List Sent)
    (len : o.length = x.outstanding.length)
    (ends : ∀ s ∈ o, ∃ s' ∈ x.outstanding, s.start + s.length = s'.start + s'.length) :
    ({ x with outstanding := o } : Tcb).Wf := by
  obtain ⟨⟨cap, xlen⟩, ⟨una, xends, live⟩, window, phase⟩ := wf
  refine ⟨⟨cap, by dsimp only; omega⟩, ⟨una, fun s mem => ?_, fun ne => live ?_⟩, window, phase⟩
  · obtain ⟨s', mem', same⟩ := ends s mem
    have := xends s' mem'
    dsimp only
    omega
  · intro empty
    apply ne
    dsimp only
    rw [← List.length_eq_zero_iff, len, empty, List.length_nil]

/-- RFC 9293 section 3.8.1 and RFC 6298 section 5: a retransmission resends
    the earliest entry, whole or in part. A part splits the entry only when
    the queue has room for one more (`sentCapacity`). -/
theorem retransmitHead_cases (t : Tcb) :
    (retransmitHead t).1 = t ∨ ∃ (s : Sent) (rest : List Sent) (kept : Sent) (tail : List Sent)
      (timing : Option Timed) (lastSentAt : Tick),
      t.outstanding = s :: rest ∧
      (retransmitHead t).1 = { t with outstanding := kept :: tail ++ rest, timing, lastSentAt } ∧
      kept.start = s.start ∧ kept.length ≤ s.length ∧
      (tail = [] ∨ (tail = [s.after (s.start + kept.length)] ∧ kept.length < s.length ∧
        t.outstanding.length < t.sentCapacity)) := by
  unfold retransmitHead
  split
  · exact Or.inl rfl
  · rename_i s rest heq
    dsimp only
    split_ifs
    all_goals first
      | exact Or.inl rfl
      | refine Or.inr ⟨s, rest, _, _, _, _, heq, rfl, rfl, ?_, ?_⟩
    all_goals first
      | exact le_refl _
      | exact Or.inl rfl
      | (apply Sent.length_le_of
         · simp only [List.length_take]; omega
         · rfl
         · cases s.fin <;> simp)
      | (exfalso
         simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq,
           decide_eq_false_iff_not] at *
         omega)
      | (rename_i hc
         simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
         apply Or.inr
         refine ⟨rfl, hc.1, ?_⟩
         simp only [heq, List.length_cons] at hc ⊢
         exact hc.2)

theorem retransmitHead_wf (t : Tcb) (wf : t.Wf) : (retransmitHead t).1.Wf := by
  rcases retransmitHead_cases t with same | ⟨s, rest, kept, tail, timing, last, heq, hr, start,
    shorter, tailCases⟩
  · rw [same]
    exact wf
  · rw [hr]
    obtain ⟨⟨cap, len⟩, ⟨una, ends, live⟩, window, phase⟩ := wf
    rw [heq] at len ends live
    have headEnd := ends s (List.mem_cons_self ..)
    refine ⟨⟨cap, ?_⟩, ⟨una, ?_, fun _ => live (List.cons_ne_nil _ _)⟩, window, phase⟩
    · rcases tailCases with h | ⟨h, _, room⟩
      · subst h
        simp only [List.length_cons, List.cons_append, List.nil_append] at *
        omega
      · subst h
        rw [heq] at room
        simp only [List.length_cons, List.cons_append, List.nil_append] at *
        omega
    · intro x mem
      simp only [List.cons_append, List.mem_cons, List.mem_append] at mem
      rcases mem with rfl | inTail | inRest
      · dsimp only
        omega
      · rcases tailCases with h | ⟨h, short, _⟩
        · subst h
          exact absurd inTail List.not_mem_nil
        · subst h
          simp only [List.mem_singleton] at inTail
          subst inTail
          rw [Sent.after_end _ _ (by omega)]
          exact headEnd
      · exact ends x (List.mem_cons_of_mem _ inRest)

/-- RFC 9293 section 3.10.7.4, fifth step: SND.UNA moves to the ACK and the
    entries it covers leave the queue; a partly covered one keeps its end. -/
theorem ackAdvance_wf (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (wf : t.Wf) :
    (ackAdvance t c p ack).Wf := by
  unfold ackAdvance
  dsimp only
  by_cases advanced : t.sndUna < ack ∧ ack ≤ t.sndNext
  · simp only [advanced, and_self, ↓reduceIte]
    obtain ⟨rtt, timing, hs⟩ := takeTimestampSample_shape t p ack
    rw [hs]
    obtain ⟨⟨cap, len⟩, ⟨una, ends, live⟩, window, phase⟩ := wf
    refine ⟨⟨cap, ?_⟩, ⟨advanced.2, fun x mem => ?_, fun ne => ?_⟩, window, phase⟩
    · dsimp only
      rw [List.length_map]
      exact le_trans (List.length_filter_le _ _) len
    · dsimp only at mem ⊢
      obtain ⟨s, kept, rfl⟩ := List.mem_map.mp mem
      have inside := (List.mem_filter.mp kept).2
      simp only [decide_eq_true_eq] at inside
      rw [Sent.after_end _ _ inside]
      exact ends s (List.mem_of_mem_filter kept)
    · dsimp only at ne ⊢
      obtain ⟨x, mem⟩ := List.exists_mem_of_ne_nil _ ne
      obtain ⟨s, kept, rfl⟩ := List.mem_map.mp mem
      have inside := (List.mem_filter.mp kept).2
      simp only [decide_eq_true_eq] at inside
      have := ends s (List.mem_of_mem_filter kept)
      omega
  · simp only [advanced, ↓reduceIte]
    exact wf

/-- RFC 9293 sections 3.6 and 3.10.4: the FIN takes a place in the queue only
    when there is one (`finReady`). -/
theorem sendFin_wf (t : Tcb) (wf : t.Wf) : (sendFin t).1.Wf := by
  unfold sendFin
  split
  · rename_i ready
    simp only [finReady, Bool.and_eq_true, decide_eq_true_eq] at ready
    obtain ⟨⟨cap, len⟩, ⟨una, ends, live⟩, window, phase⟩ := wf
    refine ⟨⟨cap, ?_⟩, ⟨?_, fun x mem => ?_, fun _ => ?_⟩, window, ?_, ?_⟩
    · dsimp only
      simp only [List.length_append, List.length_singleton]
      omega
    · dsimp only
      omega
    · dsimp only at mem ⊢
      simp only [List.mem_append, List.mem_singleton] at mem
      rcases mem with old | rfl
      · have := ends x old
        omega
      · simp [Sent.length]
    · dsimp only
      omega
    · intro h
      dsimp only at h
      split at h
      · simp [beforeEstablished] at h
      · split at h <;> simp [beforeEstablished] at h
    · intro h
      dsimp only at h
      split at h
      · simp at h
      · split at h <;> simp at h
  · exact wf

/-- RFC 9293 section 3.9.1.2: a segment of new text takes a place in the
    queue only when there is one (`mayDispatch`). -/
theorem dispatch_wf (t : Tcb) (c : Choice) (count : Nat) (wf : t.Wf) :
    (dispatch t c count).1.Wf := by
  unfold dispatch
  dsimp only
  split
  · rename_i go
    obtain ⟨_, positive, enough, _, _, _, _, _, room⟩ := go.2
    apply sendFin_wf
    obtain ⟨⟨cap, len⟩, ⟨una, ends, live⟩, window, phase⟩ := wf
    refine ⟨⟨cap, ?_⟩, ⟨?_, fun x mem => ?_, fun _ => ?_⟩, window, phase⟩
    · dsimp only at room ⊢
      simp only [List.length_append, List.length_singleton]
      omega
    · dsimp only
      omega
    · dsimp only at mem enough ⊢
      simp only [List.mem_append, List.mem_singleton] at mem
      rcases mem with old | rfl
      · have := ends x old
        omega
      · simp only [Sent.length, List.length_take, Bool.false_eq_true, ↓reduceIte]
        omega
    · dsimp only
      omega
  · exact sendFin_wf t wf

/-- RFC 9293 section 3.8.6.1 (SHLD-29): the persist timer runs only with
    nothing outstanding. -/
theorem persisting_empty (t : Tcb) (wf : t.Wf) (persist : persisting t = true) :
    t.outstanding = [] := by
  simp only [persisting, Bool.and_eq_true, decide_eq_true_eq] at persist
  by_contra ne
  have := wf.2.1.2.2 ne
  omega

theorem zeroWindowProbe_wf (t : Tcb) (wf : t.Wf) (empty : t.outstanding = []) :
    (zeroWindowProbe t).1.Wf := by
  unfold zeroWindowProbe
  split
  · exact wf
  · rename_i some_
    simp only [Bool.or_eq_true, List.isEmpty_iff, decide_eq_true_eq, not_or] at some_
    obtain ⟨⟨cap, len⟩, ⟨una, ends, live⟩, window, phase⟩ := wf
    dsimp only
    refine ⟨⟨cap, ?_⟩, ⟨?_, fun x mem => ?_, fun _ => ?_⟩, window, phase⟩
    all_goals (try dsimp only at mem)
    all_goals (try dsimp only)
    · rw [empty]
      simp only [List.nil_append, List.length_singleton]
      omega
    · omega
    · rw [empty] at mem
      simp only [List.nil_append, List.mem_singleton] at mem
      subst mem
      simp [Sent.length]
    · have : 0 < (t.unsent.take 1).length := by
        cases h : t.unsent with
        | nil => exact absurd h some_.1
        | cons _ _ => simp
      omega

theorem sendKeepAlive_wf (t : Tcb) (c : Choice) (wf : t.Wf) : (sendKeepAlive t c).1.Wf := by
  unfold sendKeepAlive
  split
  · exact flush_wf t .closed wf (by simp)
  · exact wf

/-- RFC 9293 section 3.10.7.4, fifth step, with RFC 5681 section 3.2: the
    acknowledgment, the window, the FIN states, and any fast retransmit or
    send it triggers. -/
theorem receiveAck_wf (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (wf : t.Wf) :
    (receiveAck t c p ack).1.Wf := by
  have hu := ackFin_wf t ack _ (ackWindow_wf t p ack _ (reactEcn_wf t _ p (ackAdvance_wf t c p ack wf)))
  unfold receiveAck
  dsimp only
  repeat' (first | exact hu | exact retransmitHead_wf _ hu | exact dispatch_wf _ _ _ hu |
    exact dispatch_wf _ _ _ (retransmitHead_wf _ hu) | split)

/-- RFC 9293 sections 3.8.3 and 3.10.8 and RFC 6298 section 5: every timer. -/
theorem poll_wf (t : Tcb) (c : Choice) (wf : t.Wf) : (poll t c).1.Wf := by
  have flushed := flush_wf t .closed wf (by simp)
  unfold poll
  by_cases h0 : t.state = .pending ∧ due t.now t.pendingUntil = true
  · simp only [h0, and_self, ↓reduceIte]
    exact flushed
  simp only [h0, ↓reduceIte]
  by_cases h1 : due t.now t.applicationDeadline = true
  · simp only [h1, ↓reduceIte]
    exact flushed
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : failureReady t = true ∧ due t.now t.userDeadline = true
  · simp only [h2, and_self, ↓reduceIte]
    exact flushed
  simp only [h2, ↓reduceIte]
  by_cases h3 : t.state = .timeWait ∧ due t.now t.timeWaitUntil = true
  · simp only [h3, and_self, ↓reduceIte]
    exact flushed
  simp only [h3, ↓reduceIte]
  by_cases h4 : due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext
  · simp only [h4, and_self, ↓reduceIte]
    refine outstanding_wf _ (retransmitHead_wf _ ?_) _ ?_ ?_
    · exact wf
    · split <;> simp_all
    · intro s mem
      split at mem
      · exact absurd mem List.not_mem_nil
      · rename_i head rest heq
        rw [heq]
        simp only [List.mem_cons] at mem ⊢
        rcases mem with rfl | inRest
        · exact ⟨head, Or.inl rfl, rfl⟩
        · exact ⟨s, Or.inr inRest, rfl⟩
  simp only [h4, ↓reduceIte]
  by_cases h5 : due t.now t.ackDue = true
  · simp only [h5, ↓reduceIte]
    exact wf
  simp only [h5, Bool.false_eq_true, ↓reduceIte]
  by_cases h6 : persisting t = true ∧ due t.now t.probeAt = true
  · simp only [h6, and_self, ↓reduceIte]
    exact zeroWindowProbe_wf t wf (persisting_empty t wf h6.1)
  simp only [h6, ↓reduceIte]
  by_cases h7 : due t.now t.overrideAt = true
  · simp only [h7, ↓reduceIte]
    exact dispatch_wf _ c _ wf
  simp only [h7, Bool.false_eq_true, ↓reduceIte]
  by_cases h8 : keepAliveEligible t = true ∧ due t.now t.keepAt = true
  · simp only [h8, and_self, ↓reduceIte]
    exact sendKeepAlive_wf t c wf
  simp only [h8, ↓reduceIte]
  exact wf


/-! ## The receive path -/

theorem readable_finStates (s : State) (rd : readable s = true) :
    ∀ s' ∈ finStates s, beforeEstablished s' = false ∧ s' ≠ .synSent := by
  intro s' mem
  cases s <;> simp [readable] at rd <;> simp [finStates] at mem <;>
    rcases mem with rfl | rfl | rfl | rfl <;> simp [beforeEstablished]

theorem textFin_send (q : Tcb) (p : Segment) :
    (receiveFin (receiveText q p).1 p).1.outstanding = q.outstanding ∧
      (receiveFin (receiveText q p).1 p).1.sentCapacity = q.sentCapacity ∧
      (receiveFin (receiveText q p).1 p).1.sndUna = q.sndUna ∧
      (receiveFin (receiveText q p).1 p).1.sndNext = q.sndNext := by
  have text : (receiveText q p).1.outstanding = q.outstanding ∧
      (receiveText q p).1.sentCapacity = q.sentCapacity ∧
      (receiveText q p).1.sndUna = q.sndUna ∧ (receiveText q p).1.sndNext = q.sndNext := by
    unfold receiveText
    repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | split)
  generalize (receiveText q p).1 = v at text
  rw [← text.1, ← text.2.1, ← text.2.2.1, ← text.2.2.2]
  unfold receiveFin takeFin settleFin enterTimeWait
  dsimp only
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | split)

/-- RFC 9293 section 3.10.7.4, sixth to eighth steps, through the whole
    invariant. -/
theorem receiveData_wf (t : Tcb) (p : Segment) (wf : t.Wf) : (receiveData t p).1.Wf := by
  have window := receiveData_windowWf t p wf.2.2.1
  have send : (receiveData t p).1.outstanding = t.outstanding ∧
      (receiveData t p).1.sentCapacity = t.sentCapacity ∧
      (receiveData t p).1.sndUna = t.sndUna ∧ (receiveData t p).1.sndNext = t.sndNext := by
    obtain ⟨up, hu⟩ := receiveUrgent_shape t p
    unfold receiveData
    dsimp only
    rw [hu, (textFin_send _ p).1, (textFin_send _ p).2.1, (textFin_send _ p).2.2.1,
      (textFin_send _ p).2.2.2]
    repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | split)
  obtain ⟨⟨cap, len⟩, ⟨una, ends, live⟩, _, phase⟩ := wf
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, window.1, ?_⟩
  · rw [send.2.1]; exact cap
  · rw [send.1, send.2.1]; exact len
  · rw [send.2.2.1, send.2.2.2]; exact una
  · rw [send.1, send.2.2.2]; exact ends
  · rw [send.1, send.2.2.1, send.2.2.2]; exact live
  by_cases rd : readable t.state = true
  · have st := readable_finStates t.state rd _ window.2.1
    exact ⟨fun h => absurd h (by simp [st.1]), fun h => absurd h st.2⟩
  · have same := window.2.2 (by simpa using rd)
    unfold Tcb.PhaseWf at *
    rw [same.1, same.2.1, same.2.2.1, same.2.2.2]
    exact phase

theorem retainedData_wf (t : Tcb) (ack : Int) (u : Tcb) (wf : u.Wf) :
    (retainedData t ack u).1.Wf := by
  unfold retainedData
  split
  · split
    · exact wf
    · exact receiveData_wf _ _ wf
  · exact wf

/-- A new state for the connection that is after the handshake, or not
    SYN-SENT, keeps everything else. -/
theorem state_wf (t : Tcb) (s : State) (wf : t.Wf)
    (phase : beforeEstablished s = true → t.ready = [] ∧ t.held = [])
    (notSynSent : s = .synSent → t.rcvNext = 0) : ({ t with state := s } : Tcb).Wf :=
  ⟨wf.1, wf.2.1, wf.2.2.1, phase, notSynSent⟩

theorem ackStart_wf (t : Tcb) (c : Choice) (ack : Int) (wf : t.Wf) : (ackStart t c ack).Wf := by
  have initial : (if t.state = .synReceived then
      ({ t with state := if t.closeQueued then .finWaitOne else .established } : Tcb) else t).Wf := by
    split
    · apply state_wf t _ wf
      · intro h
        split at h <;> simp [beforeEstablished] at h
      · intro h
        split at h <;> simp at h
    · exact wf
  unfold ackStart
  dsimp only
  split
  · exact finishHandshake_wf _ c initial
  · exact initial

/-- RFC 9293 section 3.10.7.4, fifth to eighth steps for an acceptable ACK. -/
theorem completeAck_wf (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (wf : t.Wf) :
    (completeAck t c p ack).1.Wf := by
  unfold completeAck
  dsimp only
  apply acknowledge_wf
  apply receiveData_wf
  apply retainedData_wf
  apply receiveAck_wf
  split
  · exact ackStart_wf t c ack wf
  · exact ackStart_wf t c ack wf

theorem receiveAccepted_wf (t : Tcb) (c : Choice) (p : Segment) (wf : t.Wf) :
    (receiveAccepted t c p).1.Wf := by
  unfold receiveAccepted
  split
  · exact wf
  · split
    · exact wf
    · exact wf
    · exact completeAck_wf t c p _ wf

theorem receiveReset_wf (t : Tcb) (wf : t.Wf) : (receiveReset t).1.Wf := by
  unfold receiveReset
  split
  · rename_i h
    exact returnToListen_wf t wf (wf.2.2.2.1 (by simp [h.1, beforeEstablished])).1
  · split
    · exact flush_wf t .closed wf (by simp)
    · split
      · exact flush_wf t .closed wf (by simp)
      · split
        · exact flush_wf t .closed wf (by simp)
        · exact flush_wf t .closed wf (by simp)

/-- RFC 9293 section 3.10.7.4: every synchronized state's arrival path. -/
theorem receiveSynchronized_wf (t : Tcb) (c : Choice) (p : Segment) (ce : Bool) (wf : t.Wf) :
    (receiveSynchronized t c p ce).1.Wf := by
  unfold receiveSynchronized
  split
  · exact wf
  split
  · exact wf
  split
  · split
    · exact receiveReset_wf t wf
    · split
      · exact challenge_wf t wf
      · exact wf
  split
  · exact challenge_wf t wf
  rename_i notChallenged
  split
  · exact enterTimeWait_wf _ (updateRecent_wf t p wf)
  split
  · exact wf
  split
  · rename_i inWin
    have st : t.state = .synReceived := by
      by_contra other
      exact notChallenged ⟨inWin.1, fun h => other h.1⟩
    exact returnToListen_wf t wf (wf.2.2.2.1 (by simp [st, beforeEstablished])).1
  · dsimp only
    split
    · exact receiveAccepted_wf _ c _ (updateRecent_wf t p wf)
    · exact receiveAccepted_wf _ c _ (updateRecent_wf t p wf)

/-- The receive window from `negotiate` fits the buffer and the shift. -/
theorem negotiate_bounds (t : Tcb) (c : Choice) (p : Segment) :
    (negotiate t c p).receiveScale ≤ 14 ∧ (negotiate t c p).rcvWindow ≤ t.receiveCapacity ∧
      (negotiate t c p).rcvWindow ≤ largestWindow := by
  unfold negotiate
  dsimp only
  have pow : ∀ k, k ≤ 14 → 65535 * 2 ^ k ≤ largestWindow := fun k h =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
  refine ⟨by split <;> omega, by split <;> omega, ?_⟩
  split
  · exact Nat.zero_le _
  · refine le_trans (min_le_right _ _) (pow _ ?_)
    split <;> omega

/-- A connection that starts receiving afresh: nothing ready or held, and
    the window and largest right edge inside the buffer and the shift. -/
theorem freshWindow_wf (y : Tcb) (ready : y.ready = []) (held : y.held = [])
    (scale : y.receiveScale ≤ 14) (wcap : y.rcvWindow ≤ y.receiveCapacity)
    (wlarge : y.rcvWindow ≤ largestWindow)
    (rcap : (y.maxRcvRight - y.rcvNext).toNat ≤ y.receiveCapacity)
    (rlarge : (y.maxRcvRight - y.rcvNext).toNat ≤ largestWindow)
    (syn : y.state = .synSent → y.rcvNext = 0) : y.WindowWf ∧ y.PhaseWf := by
  refine ⟨⟨scale, ?_, ?_, ?_⟩, fun _ => ⟨ready, held⟩, syn⟩
  · unfold honoredWindow
    omega
  · unfold Tcb.WindowFits honoredWindow
    rw [ready, List.length_nil]
    omega
  · unfold Tcb.HeldWf
    rw [held]
    exact ⟨List.nodup_nil, by simp, by simp⟩

/-- RFC 9293 sections 3.10.1 and 3.10.7.2: the SYN or SYN,ACK starts the
    retransmission queue and the receive window afresh. -/
theorem startSyn_wf (t : Tcb) (iss : Int) (passive : Bool) (ready : t.ready = [])
    (held : t.held = []) (scale : t.receiveScale ≤ 14) (wcap : t.rcvWindow ≤ t.receiveCapacity)
    (wlarge : t.rcvWindow ≤ largestWindow) (cap : 0 < t.sentCapacity) :
    (startSyn t iss passive).1.Wf := by
  have pow : ∀ k, k ≤ 14 → 65535 * 2 ^ k ≤ largestWindow := fun k h =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
  unfold startSyn
  dsimp only
  have fresh := freshWindow_wf ({ t with
    state := if passive then .synReceived else .synSent, passive,
    rcvWindow := if t.holdWindow then 0 else if passive then t.rcvWindow
      else min t.receiveCapacity (65535 * 2 ^ (if t.scaleEnabled then min 14 t.offeredScale else 0)),
    receiveScale := if passive then t.receiveScale else 0,
    maxRcvRight := if passive then t.rcvNext else 0,
    rcvNext := if passive then t.rcvNext else 0 } : Tcb) ready held
    (by dsimp only; split <;> omega)
    (by dsimp only; split; · exact Nat.zero_le _
        split; · exact wcap
        exact min_le_left _ _)
    (by dsimp only; split; · exact Nat.zero_le _
        split; · exact wlarge
        exact le_trans (min_le_right _ _) (pow _ (by split <;> omega)))
    (by dsimp only; split <;> simp)
    (by dsimp only; split <;> simp)
    (by dsimp only; split <;> simp)
  refine ⟨⟨cap, by simp; omega⟩, ⟨by dsimp only; omega, fun s mem => ?_, fun _ => by dsimp only; omega⟩,
    fresh.1, fresh.2⟩
  simp only [List.mem_singleton] at mem
  subst mem
  simp [Sent.length]

/-- RFC 9293 section 3.10.7.3: a SYN in SYN-SENT moves RCV.NXT past it. In
    SYN-SENT RCV.NXT is zero, so the largest right edge already announced
    lies no further from the new RCV.NXT than it did from zero. -/
theorem synSentSyn_window (t : Tcb) (c : Choice) (p : Segment) (wf : t.Wf)
    (state : t.state = .synSent) (s : State) (notSynSent : s ≠ .synSent) :
    ({ (negotiate t c p) with
        rcvNext := (p.seq.toNat : Int) + 1, sndWindow := p.window, maxWindow := p.window,
        sndWl1 := p.seq.toNat, retainedSyn := some p, state := s } : Tcb).WindowWf ∧
    ({ (negotiate t c p) with
        rcvNext := (p.seq.toNat : Int) + 1, sndWindow := p.window, maxWindow := p.window,
        sndWl1 := p.seq.toNat, retainedSyn := some p, state := s } : Tcb).PhaseWf := by
  obtain ⟨_, _, ⟨_, largest, fits, _⟩, phase⟩ := wf
  have empty := phase.1 (by simp [state, beforeEstablished])
  have zero := phase.2 state
  have bounds := negotiate_bounds t c p
  unfold Tcb.WindowFits at fits
  unfold honoredWindow at fits largest
  rw [empty.1, zero, List.length_nil] at fits
  rw [zero] at largest
  refine freshWindow_wf _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact empty.1
  · exact empty.2
  · exact bounds.1
  · exact bounds.2.1
  · exact bounds.2.2
  · dsimp only [negotiate]
    omega
  · dsimp only [negotiate]
    omega
  · intro h
    exact absurd h notSynSent

/-- RFC 9293 sections 3.10.7.1 to 3.10.7.4: every arrival path. -/
theorem receiveSegment_wf (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool)
    (wf : t.Wf) : (receiveSegment t c p iss ce).1.Wf := by
  unfold receiveSegment
  split
  · split
    · have flushed := flush_wf t .listen wf (by simp)
      have bounds := negotiate_bounds (flush t .listen) c p
      exact startSyn_wf _ iss true rfl rfl bounds.1 bounds.2.1 bounds.2.2 wf.1.1
    · exact wf
  split
  · exact wf
  · exact wf
  · rename_i state
    dsimp only
    split
    · exact wf
    split
    · exact wf
    split
    · have empty := wf.2.2.2.1 (by simp [state, beforeEstablished])
      have bounds := negotiate_bounds t c p
      exact startSyn_wf _ iss true empty.1 empty.2 bounds.1 bounds.2.1 bounds.2.2 wf.1.1
    · exact wf
  · rename_i state
    dsimp only
    split
    · exact wf
    rename_i notBad
    split
    · split
      · exact flush_wf t .closed wf (by simp)
      · exact wf
    split
    · split
      · apply retransmitHead_wf
        have window := synSentSyn_window t c p wf state .synReceived (by simp)
        exact ⟨wf.1, wf.2.1, window.1, window.2⟩
      · rename_i a ha
        split
        · rename_i advance
          apply receiveData_wf
          apply finishHandshake_wf
          rw [(takeTimestampSample_shape _ p a).choose_spec.choose_spec]
          have below : a ≤ t.sndNext := by
            simp only [ha, Option.any_some, decide_eq_true_eq, not_or] at notBad
            omega
          have window := synSentSyn_window t c p wf state
            (if t.closeQueued then .finWaitOne else .established) (by split <;> simp)
          obtain ⟨⟨cap, len⟩, ⟨una, ends, live⟩, _, _⟩ := wf
          refine ⟨⟨cap, ?_⟩, ⟨?_, fun x mem => ?_, fun ne => ?_⟩, window.1, window.2⟩
          · dsimp only [negotiate]
            exact le_trans (List.length_filter_le _ _) len
          · dsimp only [negotiate]
            omega
          · dsimp only [negotiate] at mem ⊢
            exact ends x (List.mem_of_mem_filter mem)
          · dsimp only [negotiate] at ne ⊢
            obtain ⟨x, mem⟩ := List.exists_mem_of_ne_nil _ ne
            have inside := (List.mem_filter.mp mem).2
            simp only [decide_eq_true_eq] at inside
            have := ends x (List.mem_of_mem_filter mem)
            omega
        · exact wf
    · exact wf
  · exact receiveSynchronized_wf t c p ce wf


/-! ## Resets, refusals and the remaining events -/

theorem abort_wf (t : Tcb) (wf : t.Wf) : (abort t).1.Wf := by
  unfold abort reject
  split <;> first | exact wf | exact flush_wf t .closed wf (by simp)

theorem reject_wf (t : Tcb) (wf : t.Wf) : (reject t).1.Wf :=
  flush_wf t .closed wf (by simp)

theorem receiveIcmp_wf (t : Tcb) (e : IcmpError) (wf : t.Wf) : (receiveIcmp t e).1.Wf := by
  unfold receiveIcmp
  dsimp only
  repeat' (first | exact wf | exact flush_wf t .closed wf (by simp) | split)

theorem consume_wf (t : Tcb) (count : Nat) (wf : t.Wf) : (consume t count).1.Wf := by
  have window := consume_windowWf t count wf.2.2.1
  have send : (consume t count).1.outstanding = t.outstanding ∧
      (consume t count).1.sentCapacity = t.sentCapacity ∧
      (consume t count).1.sndUna = t.sndUna ∧ (consume t count).1.sndNext = t.sndNext := by
    unfold consume
    dsimp only
    repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | split)
  have shorter := window.2.2.2.2.2
  obtain ⟨⟨cap, len⟩, ⟨una, ends, live⟩, _, phase⟩ := wf
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, window.1, ?_, ?_⟩
  · rw [send.2.1]; exact cap
  · rw [send.1, send.2.1]; exact len
  · rw [send.2.2.1, send.2.2.2]; exact una
  · rw [send.1, send.2.2.2]; exact ends
  · rw [send.1, send.2.2.1, send.2.2.2]; exact live
  · intro h
    rw [window.2.2.2.2.1] at h
    have empty := phase.1 h
    refine ⟨?_, by rw [window.2.2.1]; exact empty.2⟩
    rw [empty.1] at shorter
    exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp shorter)
  · intro h
    rw [window.2.2.2.2.1] at h
    rw [window.2.2.2.1]
    exact phase.2 h

/-! ## Output decoration and the timer bookkeeping -/

/-- RFC 9293 section 3.10.7.4 and RFC 7323 section 2.3: an outgoing ACK
    carries the current RCV.NXT and a window no larger than RCV.WND. -/

theorem deliver_wf (t : Tcb) (wf : t.Wf) : (deliver t).1.Wf := by
  have window := deliver_windowWf t wf.2.2.1
  have send : (deliver t).1.outstanding = t.outstanding ∧
      (deliver t).1.sentCapacity = t.sentCapacity ∧
      (deliver t).1.sndUna = t.sndUna ∧ (deliver t).1.sndNext = t.sndNext := by
    unfold deliver
    repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | split)
  have shorter := window.2.2.2.2.2
  obtain ⟨⟨cap, len⟩, ⟨una, ends, live⟩, _, phase⟩ := wf
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, window.1, ?_, ?_⟩
  · rw [send.2.1]; exact cap
  · rw [send.1, send.2.1]; exact len
  · rw [send.2.2.1, send.2.2.2]; exact una
  · rw [send.1, send.2.2.2]; exact ends
  · rw [send.1, send.2.2.1, send.2.2.2]; exact live
  · intro h
    rw [window.2.2.2.2.1] at h
    have empty := phase.1 h
    refine ⟨?_, by rw [window.2.2.1]; exact empty.2⟩
    rw [empty.1] at shorter
    exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp shorter)
  · intro h
    rw [window.2.2.2.2.1] at h
    rw [window.2.2.2.1]
    exact phase.2 h

/-! ## Output decoration and the timer bookkeeping -/

/-- RFC 9293 section 3.10.7.4 and RFC 7323 section 2.3: an outgoing ACK
    carries the current RCV.NXT and a window no larger than RCV.WND. -/

theorem decorate_ack (before w : Tcb) (raw : Segment)
    (live : (decorate before w raw).rst = false) (a : Seq)
    (acked : (decorate before w raw).ack = some a) :
    a = wireSeq w.rcvNext ∧
      (decorate before w raw).window *
        2 ^ (if (decorate before w raw).syn then 0 else w.receiveScale) ≤ w.rcvWindow := by
  unfold decorate at live acked ⊢
  dsimp only at live acked ⊢
  by_cases h : (raw.ack.isSome && !raw.rst) = true
  · simp only [h, ↓reduceIte] at live acked ⊢
    simp only [Segment.ack, Segment.rst, Segment.window, Segment.syn] at live acked h ⊢
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    split at acked
    · simp only [Option.some.injEq] at acked
      refine ⟨acked.symm, ?_⟩
      by_cases sy : raw.header.flags.syn = true
      · simp only [sy, ↓reduceIte]
        rw [UInt16.toNat_ofNat']
        simp only [pow_zero, Nat.mul_one]
        have : min 65535 w.rcvWindow < 65536 := by omega
        rw [Nat.mod_eq_of_lt this]
        exact min_le_right _ _
      · simp only [sy, Bool.false_eq_true, ↓reduceIte]
        unfold advertised
        rw [UInt16.toNat_ofNat']
        have : min 65535 (w.rcvWindow / 2 ^ w.receiveScale) < 65536 := by omega
        rw [Nat.mod_eq_of_lt this]
        exact le_trans (Nat.mul_le_mul_right _ (min_le_right _ _)) (Nat.div_mul_le_self _ _)
    · exact absurd acked (by simp)
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at live acked ⊢
    exfalso
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_and] at h
    simp only [Segment.ack, Segment.rst, Option.isSome] at live acked h
    split at acked
    · rename_i flag
      simp only [flag] at h
      exact absurd (h rfl) (by simp [live])
    · exact absurd acked (by simp)

/-- RFC 7323 section 2.4: recording the right edge an ACK announced never
    moves the honored window, since every ACK announces RCV.NXT and at most
    RCV.WND (`decorate_ack`). -/
theorem finishEffects_wf (before t : Tcb) (effects : List Effect) (wf : t.Wf) :
    (finishEffects before t effects).1.Wf := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => acc.1.Wf)
  · intro acc effect wfa
    cases effect with
    | segment raw =>
      dsimp only
      refine Tcb.Wf.congr wfa rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
      have bound : ∀ w : Tcb, w.rcvNext = acc.1.rcvNext → w.rcvWindow = acc.1.rcvWindow →
          w.receiveScale = acc.1.receiveScale →
          (decorate before w raw).rst = false → ∀ a, (decorate before w raw).ack = some a →
          liftSeq acc.1.rcvNext a + ((decorate before w raw).window *
            2 ^ (if (decorate before w raw).syn then 0 else acc.1.receiveScale) : Nat) ≤
            acc.1.rcvNext + acc.1.rcvWindow := by
        intro w hn hw hs live a acked
        have := decorate_ack before w raw live a acked
        rw [this.1, hn, (liftSeq_exact _ _).mpr rfl, ← hw, ← hs]
        have := this.2
        omega
      have edge : ∀ w : Tcb, w.rcvNext = acc.1.rcvNext → w.rcvWindow = acc.1.rcvWindow →
          w.receiveScale = acc.1.receiveScale →
          honoredWindow { acc.1 with
            maxRcvRight := if (decorate before w raw).rst then acc.1.maxRcvRight else
              max acc.1.maxRcvRight
                (((decorate before w raw).ack.map (liftSeq acc.1.rcvNext)).map (fun a => a +
                  (((decorate before w raw).window * 2 ^
                    (if (decorate before w raw).syn then 0 else acc.1.receiveScale) : Nat) : Int))
                  |>.getD acc.1.maxRcvRight) } = honoredWindow acc.1 := by
        intro w hn hw hs
        unfold honoredWindow
        dsimp only
        split
        · rfl
        · rename_i live
          simp only [Bool.not_eq_true] at live
          cases acked : (decorate before w raw).ack with
          | none => simp
          | some a =>
            have := bound w hn hw hs live a acked
            simp only [Option.map_some, Option.getD_some]
            omega
      split
      · exact edge _ rfl rfl rfl
      · exact edge _ rfl rfl rfl
    | _ => exact wfa
  · exact wf

theorem finalize_wf (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) (wf : after.Wf) : (finalize before c refresh after effects).1.Wf := by
  unfold finalize
  dsimp only
  exact finishEffects_wf before _ _ wf

/-! ## Every event, every step and every run -/

/-- The invariant across a change of state, given the phase facts for the
    new state. -/
theorem Tcb.Wf.restate {x y : Tcb} (wf : x.Wf) (phase : y.PhaseWf)
    (outstanding : y.outstanding = x.outstanding)
    (sent : y.sentCapacity = x.sentCapacity) (una : y.sndUna = x.sndUna)
    (nxt : y.sndNext = x.sndNext) (ready : y.ready = x.ready) (held : y.held = x.held)
    (heldFin : y.heldFin = x.heldFin) (rcvNext : y.rcvNext = x.rcvNext)
    (cap : y.receiveCapacity = x.receiveCapacity) (scale : y.receiveScale = x.receiveScale)
    (honored : honoredWindow y = honoredWindow x) : y.Wf := by
  obtain ⟨sf, sq, ww, _⟩ := wf
  refine ⟨?_, ?_, ?_, phase⟩
  · unfold Tcb.SentFits at *
    rw [outstanding, sent]
    exact sf
  · unfold Tcb.SequenceWf at *
    rw [outstanding, una, nxt]
    exact sq
  · unfold Tcb.WindowWf Tcb.WindowFits Tcb.HeldWf at *
    rw [ready, held, heldFin, rcvNext, cap, scale, honored]
    exact ww

/-- RFC 9293 section 3.3.2: moving between states before ESTABLISHED,
    other than into SYN-SENT, keeps the phase facts. -/
theorem Tcb.Wf.early_phase {x y : Tcb} (wf : x.Wf) (before : beforeEstablished x.state = true)
    (after : y.state ≠ .synSent) (ready : y.ready = x.ready) (held : y.held = x.held) :
    y.PhaseWf := by
  have empty := wf.2.2.2.1 before
  refine ⟨fun _ => ⟨?_, ?_⟩, fun h => absurd h after⟩
  · rw [ready]; exact empty.1
  · rw [held]; exact empty.2

/-- The phase facts of a state after ESTABLISHED. -/
theorem late_phase {y : Tcb} (late : beforeEstablished y.state = false)
    (after : y.state ≠ .synSent) : y.PhaseWf :=
  ⟨fun h => absurd h (by rw [late]; decide), fun h => absurd h after⟩

/-- The receive window is inside the buffer and the largest window. -/
theorem Tcb.Wf.rcvWindow_le {t : Tcb} (wf : t.Wf) :
    t.rcvWindow ≤ t.receiveCapacity ∧ t.rcvWindow ≤ largestWindow := by
  obtain ⟨_, _, ⟨_, largest, fits, _⟩, _⟩ := wf
  unfold Tcb.WindowFits honoredWindow at *
  omega

/-- RFC 8899 and RFC 9293 section 3.7.2: marking queue entries as path
    probes moves no entry and changes no length. -/
theorem Tcb.Wf.mark {x y : Tcb} (wf : x.Wf) (f : Sent → Sent)
    (keeps : ∀ s, (f s).start = s.start ∧ (f s).length = s.length)
    (state : y.state = x.state) (outstanding : y.outstanding = x.outstanding.map f)
    (sent : y.sentCapacity = x.sentCapacity) (una : y.sndUna = x.sndUna)
    (nxt : y.sndNext = x.sndNext) (ready : y.ready = x.ready) (held : y.held = x.held)
    (heldFin : y.heldFin = x.heldFin) (rcvNext : y.rcvNext = x.rcvNext)
    (cap : y.receiveCapacity = x.receiveCapacity) (scale : y.receiveScale = x.receiveScale)
    (honored : honoredWindow y = honoredWindow x) : y.Wf := by
  obtain ⟨⟨positive, len⟩, ⟨le, ends, live⟩, ww, phase⟩ := wf
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [sent]; exact positive
  · rw [outstanding, sent, List.length_map]; exact len
  · rw [una, nxt]; exact le
  · intro s mem
    rw [outstanding] at mem
    obtain ⟨s0, mem0, rfl⟩ := List.mem_map.mp mem
    rw [(keeps s0).1, (keeps s0).2, nxt]
    exact ends s0 mem0
  · intro nonempty
    rw [una, nxt]
    rw [outstanding] at nonempty
    exact live (fun h => nonempty (by rw [h]; rfl))
  · unfold Tcb.WindowWf Tcb.WindowFits Tcb.HeldWf at *
    rw [ready, held, heldFin, rcvNext, cap, scale, honored]
    exact ww
  · unfold Tcb.PhaseWf at *
    rw [state, ready, held, rcvNext]
    exact phase

/-- RFC 9293 sections 3.10.1 to 3.10.8: every event keeps the invariant. -/
theorem stepCore_wf (t : Tcb) (c : Choice) (e : Event) (wf : t.Wf) :
    (stepCore t c e).1.Wf := by
  cases e with
  | activeOpen iss broadcastRemote =>
    dsimp only [stepCore]
    split
    · exact wf
    split
    · rename_i open_
      have before : beforeEstablished t.state = true := by
        rcases open_ with h | h <;> simp [h, beforeEstablished]
      have empty := wf.2.2.2.1 before
      exact startSyn_wf t iss false empty.1 empty.2 wf.2.2.1.1 wf.rcvWindow_le.1
        wf.rcvWindow_le.2 wf.1.1
    · exact wf
  | passiveOpen =>
    dsimp only [stepCore]
    split
    · rename_i closed
      exact wf.restate (wf.early_phase (by simp [closed, beforeEstablished]) (by simp) rfl rfl)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · exact wf
  | request syn wait =>
    dsimp only [stepCore]
    split
    · rename_i go
      exact wf.restate (wf.early_phase (by simp [go.1, beforeEstablished]) (by simp) rfl rfl)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · exact wf
  | accept iss =>
    dsimp only [stepCore]
    split
    · rename_i pending
      split
      · apply receiveSegment_wf
        exact wf.restate (wf.early_phase (by simp [pending, beforeEstablished]) (by simp) rfl rfl)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · exact flush_wf t .closed wf (by simp)
    · exact wf
  | reject =>
    dsimp only [stepCore]
    split
    · exact reject_wf t wf
    · exact wf
  | write span urgent =>
    dsimp only [stepCore]
    repeat' (first
      | exact wf
      | split)
  | consumed count => exact consume_wf t count wf
  | deliver => exact deliver_wf t wf
  | close =>
    dsimp only [stepCore]
    split
    · exact wf
    · exact reject_wf t wf
    · exact flush_wf t .closed wf (by simp)
    · exact flush_wf t .closed wf (by simp)
    · exact sendFin_wf _ (wf.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    · exact sendFin_wf _ (wf.restate (late_phase rfl (by simp))
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    · split
      · exact wf
      · exact sendFin_wf _ (wf.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    · exact wf
    · exact wf
    · exact wf
  | reset => exact abort_wf t wf
  | segment a iss =>
    dsimp only [stepCore]
    split
    · apply holdAcks_wf
      have key : ∀ r : Tcb, r.Wf →
          ({ (receiveSegment (updatePath r r.pathMtu) c a.segment iss a.ce).1 with
            lastReceived := t.now, keepProbes := 0, keepAt := none } : Tcb).Wf :=
        fun r hr => (receiveSegment_wf _ c _ iss _ (updatePath_wf r _ hr)).congr
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      apply key
      split
      · exact wf.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · exact wf
    · exact holdAcks_wf _ _ wf
  | finishBatch => exact holdAcks_wf _ _ wf
  | dispatch count => exact dispatch_wf t c count wf
  | poll => exact poll_wf t c wf
  | holdWindow on =>
    have hw := holdWindow_windowWf t c on wf.2.2.1
    obtain ⟨sf, sq, _, ph⟩ := wf
    exact ⟨sf, sq, hw.1, ph⟩
  | icmp e => exact receiveIcmp_wf t e wf
  | pathMtu mtu =>
    dsimp only [stepCore]
    repeat' (first | exact updatePath_wf t mtu wf | split)
  | probePath mtu =>
    have sent := dispatch_wf _ c (payloadLimit (updatePath t mtu)) (updatePath_wf t mtu wf)
    dsimp only [stepCore]
    repeat' (first
      | exact wf
      | refine sent.mark _ ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      | split)
    all_goals
      intro s
      split <;> exact ⟨rfl, rfl⟩
  | illegalOptions =>
    dsimp only [stepCore]
    split
    · exact abort_wf t wf
    · exact wf
  | recover =>
    exact (flush_wf t .closed wf (by simp)).congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | _ =>
    dsimp only [stepCore]
    repeat' (first
      | exact wf.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      | split)

/-- RFC 9293 sections 3.10.1 to 3.10.8: one public step keeps the invariant. -/
theorem step_wf (t : Tcb) (c : Choice) (time : Tick) (e : Event) (wf : t.Wf) :
    (step t c time e).1.Wf := by
  have w0 : (advance t time).Wf := wf.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  unfold step
  dsimp only
  apply finalize_wf
  split
  · exact w0
  · exact stepCore_wf _ c e w0

/-- A fresh TCB with a valid configuration satisfies the invariant. -/
theorem initial_wf (config : Tcb) (recovery : Bool) (valid : ValidConfig (initial config recovery)) :
    (initial config recovery).Wf := by
  have positive : 0 < (initial config recovery).sentCapacity :=
    valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have honored : honoredWindow (initial config recovery) = (initial config recovery).rcvWindow := by
    simp [honoredWindow, initial]
  have window : (initial config recovery).rcvWindow ≤ 65535 ∧
      (initial config recovery).rcvWindow ≤ (initial config recovery).receiveCapacity := by
    simp only [initial]
    split <;> omega
  have ready : (initial config recovery).ready = [] := rfl
  refine ⟨⟨positive, by simp [initial]⟩, ⟨by simp [initial], by simp [initial], by simp [initial]⟩,
    ⟨by simp [initial], ?_, ?_, ⟨by simp [initial], by simp [initial], by simp [initial]⟩⟩,
    ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by simp [initial])⟩⟩
  · rw [honored, largestWindow_value]
    omega
  · unfold Tcb.WindowFits
    rw [honored, ready, List.length_nil]
    omega

/-- The engine's invariant: its TCB, and any TIME-WAIT incarnation it holds
    for reuse (RFC 9293 section 3.6), satisfy `Tcb.Wf`. -/
def Engine.Wf (s : Engine) : Prop :=
  s.tcb.Wf ∧ ∀ old, s.previousTimeWait = some old → old.Wf

theorem enqueue_wf (before : Engine) (result : Tcb × List Effect) (wfb : before.Wf)
    (wfr : result.1.Wf) : (enqueue before result).Wf := by
  unfold enqueue
  dsimp only
  apply foldl_keeps (fun out : Engine => out.Wf)
  · intro out effect kept
    cases effect <;> exact kept
  · have saved : ∀ old, (if before.tcb.state = .timeWait ∧ result.1.state = .synReceived then
        some before.tcb else before.previousTimeWait) = some old → old.Wf := by
      intro old h
      split at h
      · cases h
        exact wfb.1
      · exact wfb.2 old h
    refine ⟨?_, ?_⟩
    · dsimp only
      split
      · split
        · rename_i old h
          exact enterTimeWait_wf _ ((saved old h).congr
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
        · exact wfr
      · exact wfr
    · intro old h
      have kept : ∀ (p : Prop) [Decidable p] (a : Option Tcb),
          (if p then a else none) = some old → a = some old := by
        intro p _ a h
        split at h
        · exact h
        · cases h
      exact saved old (kept _ _ h)

theorem timerAdvance_wf {s last : Engine} {target : Tick} (wf : s.Wf)
    (timers : TimerAdvance s target last) : last.Wf := by
  cases timers with
  | done _ _ _ => exact ⟨wf.1.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, wf.2⟩
  | service s next _ c _ _ _ result _ =>
    rw [result]
    exact enqueue_wf s _ wf (step_wf _ c _ _ wf.1)
  | blocked _ _ _ _ _ => exact ⟨wf.1.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, wf.2⟩

/-- Every public transition keeps the invariant, whatever the peer sends. -/
theorem engineStep_wf {src : IssSource} {s next : Engine} {input : Input}
    {observation : Observation} (wf : s.Wf) (step : EngineStep src s input observation next) :
    next.Wf := by
  cases step with
  | event e c _ _ _ _ => exact enqueue_wf s _ wf (step_wf _ c _ e wf.1)
  | tick _ _ _ timers => exact timerAdvance_wf wf timers
  | drainIp => exact wf
  | drainUser => exact wf

/-- The invariant holds at every point of every run. -/
theorem run_wf {src : IssSource} (r : Run src) (n : Nat) : (r.state n).Wf := by
  induction n with
  | zero =>
    obtain ⟨⟨config, recovery, fresh⟩, valid, _, _, none⟩ := r.initial
    rw [fresh] at valid
    refine ⟨?_, fun old h => by rw [none] at h; cases h⟩
    rw [fresh]
    exact initial_wf config recovery valid
  | succ n ih => exact engineStep_wf ih (r.follows n)

#print axioms run_wf

end TcpSpec
