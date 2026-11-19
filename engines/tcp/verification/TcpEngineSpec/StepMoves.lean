import TcpEngineSpec.Positions

/-!
M1, the spec half (the Fable audit of 2026-11-18, decision D2): every event
moves the positions by `Moves`. By cases on the event, over the spec's own
functions; no translated code.

The events split in two. Most move no position (`Event.Still`): the
settings, the status calls, OPEN in LISTEN, the request, the reject, a
write, a delivery, ICMP and the path MTU, an illegal option, a reset and a
recovery. Their arms keep RCV.NXT, SND.NXT, SND.WND and the send buffer
(`Kept`). The rest move SND.NXT (CLOSE sends a FIN; dispatch, a probe of the
path and a poll send text), start it afresh (OPEN, accept), or take text
from the peer (a segment).
-/

namespace TcpSpec

set_option pp.structureInstances false

/-- The ISS an event carries is the engine's representative: one cycle. -/
def Event.IssInCycle : Event → Prop
  | .activeOpen iss _ | .accept iss | .segment _ iss => 0 ≤ iss ∧ iss < 2 ^ 32
  | _ => True

/-- The events whose core moves no position. -/
def Event.Still : Event → Bool
  | .activeOpen .. | .accept _ | .segment .. | .dispatch _ | .poll | .probePath _ | .close => false
  | _ => true

/-- `u` has the positions of `t`: RCV.NXT, SND.NXT, SND.WND and the send
buffer. -/
def Kept (t u : Tcb) : Prop :=
  u.rcvNext = t.rcvNext ∧ u.sndNext = t.sndNext ∧ u.sndWindow = t.sndWindow ∧
    u.sendCapacity = t.sendCapacity

theorem Kept.refl (t : Tcb) : Kept t t := ⟨rfl, rfl, rfl, rfl⟩

theorem Kept.trans {t u v : Tcb} (a : Kept t u) (b : Kept u v) : Kept t v :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩

theorem Kept.moves {t u : Tcb} (p : Positions t) (k : Kept t u) : Moves t u :=
  Moves.same p k.1 k.2.1 k.2.2.1 k.2.2.2

/-- A move followed by an edit that keeps the positions. -/
theorem Moves.kept {t u v : Tcb} (m : Moves t u) (k : Kept u v) : Moves t v :=
  m.congr k.1 k.2.1 k.2.2.1 k.2.2.2

theorem flush_kept (t : Tcb) (state : State) : Kept t (flush t state) := Kept.refl t

theorem returnToListen_kept (t : Tcb) : Kept t (returnToListen t) := Kept.refl t

theorem enterTimeWait_kept (t : Tcb) : Kept t (enterTimeWait t) := Kept.refl t

theorem updatePath_kept (t : Tcb) (mtu : Nat) : Kept t (updatePath t mtu) := Kept.refl t

theorem reject_kept (t : Tcb) : Kept t (reject t).1 := Kept.refl t

theorem abort_kept (t : Tcb) : Kept t (abort t).1 := by
  unfold abort
  split <;> exact Kept.refl t

theorem deliver_kept (t : Tcb) : Kept t (deliver t).1 := by
  unfold deliver
  dsimp only
  split
  · split <;> exact Kept.refl t
  · exact Kept.refl t

theorem receiveIcmp_kept (t : Tcb) (e : IcmpError) : Kept t (receiveIcmp t e).1 := by
  unfold receiveIcmp
  dsimp only
  repeat' (first | exact Kept.refl t | split)

/-- The arms of the events that move no position keep them. -/
theorem stepCore_kept (t : Tcb) (c : Choice) (ev : Event) (still : ev.Still = true) :
    Kept t (stepCore t c ev).1 := by
  cases ev <;> simp only [Event.Still, Bool.false_eq_true] at still
  all_goals simp only [stepCore, quiet]
  all_goals repeat' (first
    | exact Kept.refl t
    | exact abort_kept t
    | exact deliver_kept t
    | exact receiveIcmp_kept t _
    | split)

/-- From the core to the step: `advance` moves only the clock, and the
finalizer and the quiet time move no position. -/
theorem step_moves_of {t : Tcb} {c : Choice} {time : Tick} {ev : Event} (wf : t.Wf)
    (p : Positions t)
    (core : ∀ t0 : Tcb, t0.Wf → Positions t0 → Moves t0 (stepCore t0 c ev).1) :
    Moves t (step t c time ev).1 := by
  have wf0 : (advance t time).Wf := wf.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have p0 : Positions (advance t time) := p.congr wf0 rfl rfl rfl rfl rfl
  unfold step
  dsimp only
  have fin := fun (r : Tcb × List Effect × Bool) =>
    finalize_positions (advance t time) c r.2.2 r.1 r.2.1
  have mid : Moves (advance t time) (if quietBlocked (advance t time) ev then
      (advance t time, ([] : List Effect), false) else stepCore (advance t time) c ev).1 := by
    split
    · exact (Kept.refl _).moves p0
    · exact core _ wf0 p0
  exact (Moves.kept mid ⟨(fin _).1, (fin _).2.1, (fin _).2.2.2.1, (fin _).2.2.2.2⟩).congr_left
    rfl rfl rfl

/-- M1 for the events that move no position. -/
theorem step_moves_still {t : Tcb} (c : Choice) (time : Tick) {ev : Event} (wf : t.Wf)
    (p : Positions t) (still : ev.Still = true) : Moves t (step t c time ev).1 :=
  step_moves_of wf p fun t0 _ p0 => (stepCore_kept t0 c ev still).moves p0

/-! ## Advances -/

/-- `u` sends from `t`: RCV.NXT, SND.UNA, SND.WND and the send buffer stay,
and SND.NXT moves at most to one past the right edge of the send window or
one past where it was (a window of text, then a FIN or a one-octet probe;
RFC 9293 sections 3.8.6.1 and 3.10.4). -/
def Advances (t u : Tcb) : Prop :=
  u.rcvNext = t.rcvNext ∧ u.sndUna = t.sndUna ∧ u.sndWindow = t.sndWindow ∧
    u.sendCapacity = t.sendCapacity ∧ u.sndNext ≤ max t.sndNext (t.sndUna + t.sndWindow) + 1

theorem Kept.adv {t u : Tcb} (k : Kept t u) (una : u.sndUna = t.sndUna) : Advances t u :=
  ⟨k.1, una, k.2.2.1, k.2.2.2, by rw [k.2.1]; omega⟩

theorem Advances.moves {t u : Tcb} (wf : t.Wf) (p : Positions t) (s : Advances t u) : Moves t u := by
  obtain ⟨rcv, -, wnd, cap, snd⟩ := s
  have una := wf.2.1.1
  have lw : (t.sndWindow : Int) ≤ 65535 * 2 ^ 14 := by
    have := p.peerWindow
    unfold largestWindow at this
    exact_mod_cast this
  refine ⟨by rw [rcv]; omega, by rw [rcv]; exact p.base, ?_, by rw [wnd]; exact p.peerWindow, cap⟩
  have : u.sndNext ≤ t.sndNext + 2 ^ 32 := by omega
  exact this.trans (le_max_left _ _)

theorem sendFin_adv (t : Tcb) : Advances t (sendFin t).1 := by
  unfold sendFin
  split
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    show t.sndNext + 1 ≤ max t.sndNext (t.sndUna + (t.sndWindow : Int)) + 1
    omega
  · exact (Kept.refl t).adv rfl

/-- `Advances` reads only these five fields of the TCB before the event. -/
theorem Advances.from {t t' u : Tcb} (h : Advances t' u) (rcv : t'.rcvNext = t.rcvNext)
    (una : t'.sndUna = t.sndUna) (wnd : t'.sndWindow = t.sndWindow)
    (cap : t'.sendCapacity = t.sendCapacity) (nxt : t'.sndNext = t.sndNext) : Advances t u := by
  obtain ⟨r, a, w, k, s⟩ := h
  rw [rcv] at r; rw [una] at a s; rw [wnd] at w s; rw [cap] at k; rw [nxt] at s
  exact ⟨r, a, w, k, s⟩

/-- `Advances` reads only these five fields of the TCB after the event. -/
theorem Advances.to {t u v : Tcb} (h : Advances t u) (rcv : v.rcvNext = u.rcvNext)
    (una : v.sndUna = u.sndUna) (wnd : v.sndWindow = u.sndWindow)
    (cap : v.sendCapacity = u.sendCapacity) (nxt : v.sndNext = u.sndNext) : Advances t v := by
  obtain ⟨r, a, w, k, s⟩ := h
  exact ⟨rcv.trans r, una.trans a, wnd.trans w, cap.trans k, by rw [nxt]; exact s⟩

/-- A FIN after text sent inside the window. -/
theorem sendFin_after {t u : Tcb} (rcv : u.rcvNext = t.rcvNext) (una : u.sndUna = t.sndUna)
    (wnd : u.sndWindow = t.sndWindow) (cap : u.sendCapacity = t.sendCapacity)
    (snd : u.sndNext ≤ max t.sndNext (t.sndUna + t.sndWindow)) : Advances t (sendFin u).1 := by
  obtain ⟨r, a, w, k, s⟩ := sendFin_adv u
  refine ⟨r.trans rcv, a.trans una, w.trans wnd, k.trans cap, ?_⟩
  rw [una, wnd] at s
  omega

/-- RFC 9293 section 3.8.6.2.1: a dispatch sends inside the send window. -/
theorem mayDispatch_window {t : Tcb} {count : Nat} (h : mayDispatch t count) :
    t.sndNext + count ≤ t.sndUna + t.sndWindow := by
  obtain ⟨-, -, -, -, -, w, -⟩ := h
  have : min t.sndWindow (t.congestion.cwnd + limitedTransmit t.congestion) ≤ t.sndWindow :=
    Nat.min_le_left _ _
  omega

theorem dispatch_adv (t : Tcb) (c : Choice) (count : Nat) : Advances t (dispatch t c count).1 := by
  unfold dispatch
  dsimp only
  split
  · rename_i h
    have w0 := mayDispatch_window h.2
    have w : t.sndNext + (count : Int) ≤ t.sndUna + t.sndWindow := w0
    refine sendFin_after rfl rfl rfl rfl ?_
    show t.sndNext + (count : Int) ≤ max t.sndNext (t.sndUna + (t.sndWindow : Int))
    omega
  · exact sendFin_adv t

theorem retransmitHead_kept (t : Tcb) : Kept t (retransmitHead t).1 ∧
    (retransmitHead t).1.sndUna = t.sndUna := by
  rcases retransmitHead_cases t with same | ⟨s, rest, kept, tail, timing, last, heq, hr, more⟩
  · rw [same]; exact ⟨Kept.refl t, rfl⟩
  · rw [hr]; exact ⟨Kept.refl t, rfl⟩

theorem retransmitHead_rcvNext (t : Tcb) : (retransmitHead t).1.rcvNext = t.rcvNext :=
  (retransmitHead_kept t).1.1
theorem retransmitHead_sndNext (t : Tcb) : (retransmitHead t).1.sndNext = t.sndNext :=
  (retransmitHead_kept t).1.2.1
theorem retransmitHead_sndWindow (t : Tcb) : (retransmitHead t).1.sndWindow = t.sndWindow :=
  (retransmitHead_kept t).1.2.2.1
theorem retransmitHead_sendCapacity (t : Tcb) :
    (retransmitHead t).1.sendCapacity = t.sendCapacity :=
  (retransmitHead_kept t).1.2.2.2

theorem zeroWindowProbe_adv (t : Tcb) : Advances t (zeroWindowProbe t).1 := by
  unfold zeroWindowProbe
  split
  · exact (Kept.refl t).adv rfl
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    show t.sndNext + ((t.unsent.take 1).length : Int) ≤
      max t.sndNext (t.sndUna + (t.sndWindow : Int)) + 1
    have : (t.unsent.take 1).length ≤ 1 := by simp
    omega

theorem sendKeepAlive_kept (t : Tcb) (c : Choice) : Kept t (sendKeepAlive t c).1 := by
  unfold sendKeepAlive
  split <;> exact Kept.refl t

theorem poll_adv (t : Tcb) (c : Choice) : Advances t (poll t c).1 := by
  have flushed : ∀ s, Advances t (flush t s) := fun s => (flush_kept t s).adv rfl
  unfold poll
  by_cases h0 : t.state = .pending ∧ due t.now t.pendingUntil = true
  · simp only [h0, and_self, ↓reduceIte]
    exact flushed _
  simp only [h0, ↓reduceIte]
  by_cases h1 : due t.now t.applicationDeadline = true
  · simp only [h1, ↓reduceIte]
    exact flushed _
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : failureReady t = true ∧ due t.now t.userDeadline = true
  · simp only [h2, and_self, ↓reduceIte]
    exact flushed _
  simp only [h2, ↓reduceIte]
  by_cases h3 : t.state = .timeWait ∧ due t.now t.timeWaitUntil = true
  · simp only [h3, and_self, ↓reduceIte]
    exact flushed _
  simp only [h3, ↓reduceIte]
  by_cases h4 : due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext
  · simp only [h4, and_self, ↓reduceIte]
    refine ⟨by simp only [retransmitHead_rcvNext], by simp only [retransmitHead_sndUna],
      by simp only [retransmitHead_sndWindow], by simp only [retransmitHead_sendCapacity], ?_⟩
    simp only [retransmitHead_sndNext]
    omega
  simp only [h4, ↓reduceIte]
  by_cases h5 : due t.now t.ackDue = true
  · simp only [h5, ↓reduceIte]
    exact (Kept.refl t).adv rfl
  simp only [h5, Bool.false_eq_true, ↓reduceIte]
  by_cases h6 : persisting t = true ∧ due t.now t.probeAt = true
  · simp only [h6, and_self, ↓reduceIte]
    exact zeroWindowProbe_adv t
  simp only [h6, ↓reduceIte]
  by_cases h7 : due t.now t.overrideAt = true
  · simp only [h7, ↓reduceIte]
    exact ((dispatch_adv (restarted t c) c (ownCount t c)).from rfl rfl rfl rfl rfl).to
      rfl rfl rfl rfl rfl
  simp only [h7, Bool.false_eq_true, ↓reduceIte]
  by_cases h8 : keepAliveEligible t = true ∧ due t.now t.keepAt = true
  · simp only [h8, and_self, ↓reduceIte]
    exact (sendKeepAlive_kept t c).adv (by unfold sendKeepAlive; split <;> rfl)
  simp only [h8, ↓reduceIte]
  exact (Kept.refl t).adv rfl

/-! ## The arms that move a position, other than a segment -/

theorem activeOpen_moves (t : Tcb) (c : Choice) (iss : Int) (broadcast : Bool)
    (p : Positions t) (cycle : 0 ≤ iss ∧ iss < 2 ^ 32) :
    Moves t (stepCore t c (.activeOpen iss broadcast)).1 := by
  simp only [stepCore, quiet]
  split
  · exact (Kept.refl t).moves p
  split
  · refine ⟨?_, ?_, ?_, ?_, rfl⟩
    · show (0 : Int) ≤ max (t.rcvNext + 2 ^ 32) (2 ^ 32 + (largestWindow : Int) + 1)
      have : (0 : Int) ≤ 2 ^ 32 + (largestWindow : Int) + 1 := by positivity
      exact this.trans (le_max_right _ _)
    · show (0 : Int) ≤ 0
      exact le_refl 0
    · show iss + 1 ≤ max (t.sndNext + 2 ^ 32) (2 ^ 32)
      have : iss + 1 ≤ 2 ^ 32 := by omega
      exact this.trans (le_max_right _ _)
    · show (0 : Nat) ≤ largestWindow
      exact Nat.zero_le _
  · exact (Kept.refl t).moves p

theorem close_moves (t : Tcb) (c : Choice) (wf : t.Wf) (p : Positions t) :
    Moves t (stepCore t c .close).1 := by
  simp only [stepCore, quiet]
  split
  · exact (Kept.refl t).moves p
  · exact (Kept.refl t).moves p
  · exact (Kept.refl t).moves p
  · exact (Kept.refl t).moves p
  · exact ((sendFin_adv { t with closeQueued := true }).from rfl rfl rfl rfl rfl).moves wf p
  · exact ((sendFin_adv { t with closeQueued := true, state := .finWaitOne }).from
      rfl rfl rfl rfl rfl).moves wf p
  · split
    · exact (Kept.refl t).moves p
    · exact ((sendFin_adv { t with closeQueued := true }).from rfl rfl rfl rfl rfl).moves wf p
  · exact (Kept.refl t).moves p
  · exact (Kept.refl t).moves p
  · exact (Kept.refl t).moves p

theorem dispatch_moves (t : Tcb) (c : Choice) (count : Nat) (wf : t.Wf) (p : Positions t) :
    Moves t (stepCore t c (.dispatch count)).1 :=
  (dispatch_adv t c count).moves wf p

theorem poll_moves (t : Tcb) (c : Choice) (wf : t.Wf) (p : Positions t) :
    Moves t (stepCore t c .poll).1 :=
  (poll_adv t c).moves wf p

theorem probePath_moves (t : Tcb) (c : Choice) (mtu : Nat) (wf : t.Wf) (p : Positions t) :
    Moves t (stepCore t c (.probePath mtu)).1 := by
  have sent : Moves t { (dispatch (updatePath t mtu) c (payloadLimit (updatePath t mtu))).1 with
      pathMtu := t.pathMtu } :=
    Advances.moves wf p (((dispatch_adv (updatePath t mtu) c (payloadLimit (updatePath t mtu))).from
        rfl rfl rfl rfl rfl).to rfl rfl rfl rfl rfl)
  simp only [stepCore]
  split
  all_goals split
  · exact sent.congr rfl rfl rfl rfl
  · exact (Kept.refl t).moves p
  · exact sent.congr rfl rfl rfl rfl
  · exact (Kept.refl t).moves p

#print axioms stepCore_kept
#print axioms step_moves_still
#print axioms activeOpen_moves
#print axioms close_moves
#print axioms dispatch_moves
#print axioms poll_moves
#print axioms probePath_moves

end TcpSpec
