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
    ∃ rtt congestion, finishHandshake t c = { t with rtt, congestion } := by
  unfold finishHandshake
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨t.rtt, t.congestion, rfl⟩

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

end TcpSpec
