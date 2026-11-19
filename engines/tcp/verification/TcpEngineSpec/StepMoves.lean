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

/-- The ISS an event carries is the engine's representative, in the cycle
`[2^32, 2^33)` (`draw_iss` is `CYCLE` plus the world's 32-bit ISS).
`Event.freshIss` fixes only the ISS's wire value (RFC 9293 section 3.4.1),
so the representative is the refinement's choice. This one keeps the ISS,
and so SND.UNA and SND.NXT, at least `2^32` while the connection holds
sequence space (`Tcb.IssBelow`, IssRange.lean), as the engine's sending
positions are. -/
def Event.IssInCycle : Event → Prop
  | .activeOpen iss _ | .accept iss | .segment _ iss => 2 ^ 32 ≤ iss ∧ iss < 2 ^ 33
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
    (p : Positions t) (cycle : 2 ^ 32 ≤ iss ∧ iss < 2 ^ 33) :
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
    · show iss + 1 ≤ max (t.sndNext + 2 ^ 32) (2 ^ 33)
      have : iss + 1 ≤ 2 ^ 33 := by omega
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

/-- Text and FIN only advance the receive position; the send positions stay. -/
structure Receives (t u : Tcb) : Prop where
  low : t.rcvNext ≤ u.rcvNext
  high : u.rcvNext ≤ t.rcvNext + honoredWindow t + 1
  snd : u.sndNext = t.sndNext
  una : u.sndUna = t.sndUna
  wnd : u.sndWindow = t.sndWindow
  cap : u.sendCapacity = t.sendCapacity

theorem receiveText_positions (t : Tcb) (p : Segment)
    (held : ∀ e ∈ t.held, e.1 < t.rcvNext + honoredWindow t) :
    t.rcvNext ≤ (receiveText t p).1.rcvNext ∧
      (receiveText t p).1.rcvNext ≤ t.rcvNext + honoredWindow t ∧
      (receiveText t p).1.sndNext = t.sndNext ∧
      (receiveText t p).1.sndUna = t.sndUna ∧
      (receiveText t p).1.sndWindow = t.sndWindow ∧
      (receiveText t p).1.sendCapacity = t.sendCapacity := by
  unfold receiveText
  split
  · exact ⟨le_refl _, by dsimp only; omega, rfl, rfl, rfl, rfl⟩
  split
  · exact ⟨le_refl _, by dsimp only; omega, rfl, rfl, rfl, rfl⟩
  dsimp only
  generalize hh : retainText t p = text
  generalize min text.length ((t.heldFin.getD (t.rcvNext + text.length) -
    t.rcvNext).toNat) = fuel
  have inside : ∀ e ∈ text, e.1 < t.rcvNext + honoredWindow t := by
    intro e he
    rw [← hh] at he
    rcases retainText_mem he with old | new
    · exact held e old
    · exact new.2.1
  have after := drain_after fuel t.rcvNext text
  have present := drain_present fuel t.rcvNext text
  generalize drain fuel t.rcvNext text = r at *
  rcases r with ⟨bytes, next, rest⟩
  dsimp only at *
  refine ⟨by omega, ?_, rfl, rfl, rfl, rfl⟩
  cases hn : bytes.length with
  | zero => omega
  | succ n =>
    obtain ⟨e, he, at_⟩ := present n (by omega)
    have := inside e he
    omega

theorem receiveFin_positions (t : Tcb) (p : Segment) :
    t.rcvNext ≤ (receiveFin t p).1.rcvNext ∧
      (receiveFin t p).1.rcvNext ≤ t.rcvNext + 1 ∧
      (receiveFin t p).1.sndNext = t.sndNext ∧
      (receiveFin t p).1.sndUna = t.sndUna ∧
      (receiveFin t p).1.sndWindow = t.sndWindow ∧
      (receiveFin t p).1.sendCapacity = t.sendCapacity := by
  unfold receiveFin takeFin settleFin enterTimeWait
  dsimp only
  repeat' (first | exact ⟨by dsimp only; omega, by dsimp only; omega, rfl, rfl, rfl, rfl⟩ | split)

theorem receiveData_positions (t : Tcb) (p : Segment)
    (held : ∀ e ∈ t.held, e.1 < t.rcvNext + honoredWindow t) :
    Receives t (receiveData t p).1 := by
  obtain ⟨up, hu⟩ := receiveUrgent_shape t p
  unfold receiveData
  dsimp only
  rw [hu]
  generalize liftSeq t.rcvNext p.seq + (if p.syn then 1 else 0) + (p.data.length : Int) = finAt
  generalize hq : (if p.fin && readable t.state &&
    decide (inWindow t.rcvNext (honoredWindow t) finAt) then
      { { t with rcvUp := up } with
        heldFin := some (min finAt (t.heldFin.getD finAt)),
        held := t.held.filter (fun e => decide (e.1 < finAt)) }
      else { t with rcvUp := up }) = q
  have frame : q.rcvNext = t.rcvNext ∧ honoredWindow q = honoredWindow t ∧
      q.sndNext = t.sndNext ∧ q.sndUna = t.sndUna ∧ q.sndWindow = t.sndWindow ∧
      q.sendCapacity = t.sendCapacity ∧
      (∀ e ∈ q.held, e.1 < q.rcvNext + honoredWindow q) := by
    rw [← hq]
    repeat' (first
      | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
          fun e he => held e (List.mem_of_mem_filter he)⟩
      | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, held⟩
      | split)
  obtain ⟨lo, hi, snd, una, wnd, cap⟩ := receiveText_positions q p frame.2.2.2.2.2.2
  obtain ⟨flo, fhi, fsnd, funa, fwnd, fcap⟩ := receiveFin_positions (receiveText q p).1 p
  rw [frame.1] at lo
  rw [frame.1, frame.2.1] at hi
  exact ⟨by omega, by omega,
    fsnd.trans (snd.trans frame.2.2.1), funa.trans (una.trans frame.2.2.2.1),
    fwnd.trans (wnd.trans frame.2.2.2.2.1), fcap.trans (cap.trans frame.2.2.2.2.2.1)⟩

theorem retainedData_positions (t : Tcb) (ack : Int) (u : Tcb) (wf : u.Wf) :
    Receives u (retainedData t ack u).1 := by
  unfold retainedData
  split
  · split
    · exact ⟨le_refl _, by dsimp only; omega, rfl, rfl, rfl, rfl⟩
    · rename_i syn _
      have h := receiveData_positions { u with retainedSyn := none } syn
        (fun e he => (wf.2.2.1.2.2.2.2.1 e he).2)
      exact ⟨h.low, h.high, h.snd, h.una, h.wnd, h.cap⟩
  · exact ⟨le_refl _, by dsimp only; omega, rfl, rfl, rfl, rfl⟩

theorem offeredWindow_le (t : Tcb) (p : Segment) : offeredWindow t p ≤ largestWindow := by
  have w : p.window < 65536 := p.header.window.toNat_lt
  exact Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_right (by decide) (by split <;> omega))

theorem acknowledge_kept (t : Tcb) (c : Choice) (need : AckNeed) :
    Kept t (acknowledge t c need).1 := by
  unfold acknowledge
  repeat' (first | exact Kept.refl t | split)

theorem ackStart_positions (t : Tcb) (c : Choice) (ack : Int) :
    Kept t (ackStart t c ack) ∧ (ackStart t c ack).sndUna = t.sndUna := by
  unfold ackStart finishHandshake
  dsimp only
  repeat' (first | exact ⟨Kept.refl t, rfl⟩ | split)

theorem ackAdvance_positions (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (una : t.sndUna ≤ t.sndNext) :
    Kept t (ackAdvance t c p ack) ∧ (ackAdvance t c p ack).sndUna ≤ t.sndNext := by
  obtain ⟨rtt, timing, hs⟩ := takeTimestampSample_shape t p ack
  unfold ackAdvance
  dsimp only
  split
  · rename_i advanced
    rw [hs]
    exact ⟨Kept.refl t, advanced.2⟩
  · exact ⟨Kept.refl t, una⟩

theorem reactEcn_positions (t u : Tcb) (p : Segment) :
    Kept u (reactEcn t u p) ∧ (reactEcn t u p).sndUna = u.sndUna := by
  unfold reactEcn
  dsimp only
  repeat' (first | exact ⟨Kept.refl u, rfl⟩ | split)

theorem ackFin_positions (t u : Tcb) (ack : Int) :
    Kept u (ackFin t ack u) ∧ (ackFin t ack u).sndUna = u.sndUna := by
  unfold ackFin
  repeat' (first | exact ⟨Kept.refl u, rfl⟩ | split)

theorem receiveAck_positions (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (una : t.sndUna ≤ t.sndNext) (wnd : t.sndWindow ≤ largestWindow) :
    (receiveAck t c p ack).1.rcvNext = t.rcvNext ∧
      (receiveAck t c p ack).1.sndNext ≤ t.sndNext + largestWindow + 1 ∧
      (receiveAck t c p ack).1.sndWindow ≤ largestWindow ∧
      (receiveAck t c p ack).1.sendCapacity = t.sendCapacity := by
  obtain ⟨adv, auna⟩ := ackAdvance_positions t c p ack una
  obtain ⟨ecn, euna⟩ := reactEcn_positions t (ackAdvance t c p ack) p
  have window : ∀ u : Tcb, Kept t u → u.sndUna ≤ t.sndNext →
      (ackWindow t p ack u).rcvNext = t.rcvNext ∧
      (ackWindow t p ack u).sndNext = t.sndNext ∧
      (ackWindow t p ack u).sndUna ≤ t.sndNext ∧
      (ackWindow t p ack u).sndWindow ≤ largestWindow ∧
      (ackWindow t p ack u).sendCapacity = t.sendCapacity := by
    intro u k a
    unfold ackWindow
    split
    · exact ⟨k.1, k.2.1, a, offeredWindow_le t p, k.2.2.2⟩
    · exact ⟨k.1, k.2.1, a, k.2.2.1 ▸ wnd, k.2.2.2⟩
  have w := window _ (adv.trans ecn) (by rw [euna]; exact auna)
  obtain ⟨fin, fina⟩ := ackFin_positions t
    (ackWindow t p ack (reactEcn t (ackAdvance t c p ack) p)) ack
  unfold receiveAck
  dsimp only
  generalize ackFin t ack (ackWindow t p ack (reactEcn t (ackAdvance t c p ack) p)) = u at *
  have f : u.rcvNext = t.rcvNext ∧ u.sndNext = t.sndNext ∧ u.sndUna ≤ t.sndNext ∧
      u.sndWindow ≤ largestWindow ∧ u.sendCapacity = t.sendCapacity :=
    ⟨fin.1.trans w.1, fin.2.1.trans w.2.1, fina ▸ w.2.2.1,
      fin.2.2.1 ▸ w.2.2.2.1, fin.2.2.2.trans w.2.2.2.2⟩
  generalize hr : (if isDuplicateAck t p ack ∧
      (reactEcn t (ackAdvance t c p ack) p).congestion.duplicateAcks = 3 ∧
      ¬t.congestion.fastRecovery then
      ((retransmitHead u).1, ([Effect.pathAck (wireSeq ack)] ++
        if u.state = .closed then [Effect.closed] else []) ++ (retransmitHead u).2)
      else (u, [Effect.pathAck (wireSeq ack)] ++
        if u.state = .closed then [Effect.closed] else [])) = r
  have rframe : r.1.rcvNext = t.rcvNext ∧ r.1.sndNext = t.sndNext ∧
      r.1.sndUna ≤ t.sndNext ∧ r.1.sndWindow ≤ largestWindow ∧
      r.1.sendCapacity = t.sendCapacity := by
    rw [← hr]
    split
    · obtain ⟨k, a⟩ := retransmitHead_kept u
      exact ⟨k.1.trans f.1, k.2.1.trans f.2.1, a ▸ f.2.2.1,
        k.2.2.1 ▸ f.2.2.2.1, k.2.2.2.trans f.2.2.2.2⟩
    · exact f
  split
  · obtain ⟨dr, -, dw, dc, ds⟩ := dispatch_adv r.1 c
      (min ((r.1.sndUna + (min r.1.sndWindow
        (r.1.congestion.cwnd + limitedTransmit r.1.congestion) : Nat) - r.1.sndNext).toNat)
        (min r.1.unsent.length (payloadLimit r.1)))
    refine ⟨dr.trans rframe.1, ?_, dw.le.trans rframe.2.2.2.1, dc.trans rframe.2.2.2.2⟩
    have bound : (r.1.sndWindow : Int) ≤ (largestWindow : Int) := by exact_mod_cast rframe.2.2.2.1
    exact ds.trans (by have := rframe.2.1; have := rframe.2.2.1; omega)
  · exact ⟨rframe.1, by have := rframe.2.1; omega, rframe.2.2.2.1, rframe.2.2.2.2⟩

theorem completeAck_moves (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (wf : t.Wf) (pos : Positions t) : Moves t (completeAck t c p ack).1 := by
  obtain ⟨start, suna⟩ := ackStart_positions t c ack
  have swf := ackStart_wf t c ack wf
  unfold completeAck
  dsimp only
  generalize hs : (if t.state = .synReceived then
    { (ackStart t c ack) with
      sndWindow := offeredWindow t p,
      maxWindow := max t.maxWindow (offeredWindow t p),
      sndWl1 := liftSeq t.rcvNext p.seq, sndWl2 := ack }
    else ackStart t c ack) = s
  have sf : s.rcvNext = t.rcvNext ∧ s.sndNext = t.sndNext ∧
      s.sendCapacity = t.sendCapacity ∧ s.sndWindow ≤ largestWindow ∧ s.Wf := by
    rw [← hs]
    split
    · exact ⟨start.1, start.2.1, start.2.2.2, offeredWindow_le t p, swf⟩
    · exact ⟨start.1, start.2.1, start.2.2.2, start.2.2.1 ▸ pos.peerWindow, swf⟩
  have af := receiveAck_positions s c p ack sf.2.2.2.2.2.1.1 sf.2.2.2.1
  have awf := receiveAck_wf s c p ack sf.2.2.2.2
  generalize receiveAck s c p ack = a at *
  have rf := retainedData_positions t ack a.1 awf
  have rwf := retainedData_wf t ack a.1 awf
  generalize retainedData t ack a.1 = r at *
  have df := receiveData_positions r.1 p (fun e he => (rwf.2.2.1.2.2.2.2.1 e he).2)
  have alarge := awf.2.2.1.2.1
  have rlarge := rwf.2.2.1.2.1
  have alo := rf.low
  have ahi := rf.high
  have dlo := df.low
  have dhi := df.high
  have result : Moves t (receiveData r.1 p).1 := by
    refine ⟨?_, ?_, ?_, df.wnd.le.trans (rf.wnd.le.trans af.2.2.1),
      df.cap.trans (rf.cap.trans (af.2.2.2.trans sf.2.2.1))⟩
    · have lw : (largestWindow : Int) = 1073725440 := by norm_num [largestWindow]
      have al : (honoredWindow a.1 : Int) ≤ (largestWindow : Int) := by exact_mod_cast alarge
      have rl : (honoredWindow r.1 : Int) ≤ (largestWindow : Int) := by exact_mod_cast rlarge
      have := pos.base
      rw [sf.1] at af
      omega
    · have := pos.base
      rw [sf.1] at af
      omega
    · rw [df.snd, rf.snd]
      have lw : (largestWindow : Int) = 1073725440 := by norm_num [largestWindow]
      rw [sf.2.1] at af
      omega
  exact result.kept (acknowledge_kept _ c _)

theorem receiveAccepted_moves (t : Tcb) (c : Choice) (p : Segment)
    (wf : t.Wf) (pos : Positions t) : Moves t (receiveAccepted t c p).1 := by
  unfold receiveAccepted
  split
  · exact (Kept.refl t).moves pos
  · split
    · exact (Kept.refl t).moves pos
    · exact (Kept.refl t).moves pos
    · exact completeAck_moves t c p _ wf pos

theorem receiveReset_kept (t : Tcb) : Kept t (receiveReset t).1 := by
  unfold receiveReset
  repeat' (first | exact Kept.refl t | split)

theorem challenge_kept (t : Tcb) : Kept t (challenge t).1 := by
  unfold challenge
  dsimp only
  repeat' (first | exact Kept.refl t | split)

theorem updateRecent_kept (t : Tcb) (p : Segment) : Kept t (updateRecent t p) := by
  unfold updateRecent
  repeat' (first | exact Kept.refl t | split)

theorem receiveSynchronized_moves (t : Tcb) (c : Choice) (p : Segment) (ce : Bool)
    (wf : t.Wf) (pos : Positions t) : Moves t (receiveSynchronized t c p ce).1 := by
  have recent := updateRecent_kept t p
  have rwf := updateRecent_wf t p wf
  have runa : (updateRecent t p).sndUna = t.sndUna := by
    unfold updateRecent
    repeat' (first | rfl | split)
  have rpos := pos.congr rwf recent.1 recent.2.1 runa recent.2.2.1 recent.2.2.2
  have echo : ∀ flag : Bool,
      Moves t (receiveAccepted { (updateRecent t p) with echoCe := flag } c (trimSyn t p)).1 := by
    intro flag
    have ewf : ({ (updateRecent t p) with echoCe := flag } : Tcb).Wf :=
      rwf.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have ep := rpos.congr ewf rfl rfl rfl rfl rfl
    exact (receiveAccepted_moves _ c _ ewf ep).congr_left recent.1.symm
      recent.2.1.symm recent.2.2.2.symm
  unfold receiveSynchronized
  dsimp only
  repeat' (first
    | exact (Kept.refl t).moves pos
    | exact (receiveReset_kept t).moves pos
    | exact (challenge_kept t).moves pos
    | exact ((enterTimeWait_kept _).moves rpos).congr_left recent.1.symm
        recent.2.1.symm recent.2.2.2.symm
    | exact (receiveAccepted_moves _ c _ rwf rpos).congr_left recent.1.symm
        recent.2.1.symm recent.2.2.2.symm
    | exact echo _
    | split)

theorem startSyn_passive_moves (t u : Tcb) (iss : Int)
    (cycle : 2 ^ 32 ≤ iss ∧ iss < 2 ^ 33) (low : 0 ≤ u.rcvNext) (high : u.rcvNext ≤ 2 ^ 32)
    (wnd : u.sndWindow ≤ largestWindow) (cap : u.sendCapacity = t.sendCapacity) :
    Moves t (startSyn u iss true).1 := by
  refine ⟨?_, low, ?_, wnd, cap⟩
  · change u.rcvNext ≤ max (t.rcvNext + 2 ^ 32) (2 ^ 32 + (largestWindow : Int) + 1)
    have : (0 : Int) ≤ largestWindow := by positivity
    omega
  · change iss + 1 ≤ max (t.sndNext + 2 ^ 32) (2 ^ 33)
    omega

theorem Receives.fresh_moves {t u v : Tcb} (h : Receives u v)
    (low : 0 ≤ u.rcvNext) (high : u.rcvNext ≤ 2 ^ 32)
    (window : honoredWindow u ≤ largestWindow) (snd : u.sndNext = t.sndNext)
    (wnd : u.sndWindow ≤ largestWindow) (cap : u.sendCapacity = t.sendCapacity) :
    Moves t v := by
  have wh : (honoredWindow u : Int) ≤ (largestWindow : Int) := by exact_mod_cast window
  refine ⟨?_, low.trans h.low, ?_, h.wnd.le.trans wnd, h.cap.trans cap⟩
  · exact h.high.trans (by omega)
  · rw [h.snd, snd]
    omega

theorem receiveSegment_moves (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool)
    (wf : t.Wf) (pos : Positions t) (cycle : 2 ^ 32 ≤ iss ∧ iss < 2 ^ 33) :
    Moves t (receiveSegment t c p iss ce).1 := by
  have seqBound : p.seq.toNat < 2 ^ 32 := p.header.seq.toNat_lt
  have wndBound : p.window ≤ largestWindow := by
    have : p.window < 65536 := p.header.window.toNat_lt
    norm_num [largestWindow]
    omega
  have fresh : ∀ u : Tcb, u.rcvNext = (p.seq.toNat : Int) + 1 →
      u.sndNext = t.sndNext → u.sndWindow = p.window → u.sendCapacity = t.sendCapacity →
      Moves t u := by
    intro u r s w k
    refine ⟨?_, ?_, ?_, w ▸ wndBound, k⟩
    · rw [r]
      have : (0 : Int) ≤ largestWindow := by positivity
      omega
    · rw [r]; omega
    · rw [s]; omega
  unfold receiveSegment
  split
  · split
    · exact startSyn_passive_moves t _ iss cycle (by dsimp only; omega)
        (by dsimp only; omega) wndBound rfl
    · exact (Kept.refl t).moves pos
  split
  · exact (Kept.refl t).moves pos
  · exact (Kept.refl t).moves pos
  · dsimp only
    split
    · exact (Kept.refl t).moves pos
    split
    · exact (Kept.refl t).moves pos
    split
    · exact startSyn_passive_moves t _ iss cycle (by dsimp only; omega)
        (by dsimp only; omega) wndBound rfl
    · exact (Kept.refl t).moves pos
  · rename_i state
    dsimp only
    split
    · exact (Kept.refl t).moves pos
    split
    · split <;> exact (Kept.refl t).moves pos
    split
    · split
      · simp only [quiet]
        apply fresh
        · rw [retransmitHead_rcvNext]
        · rw [retransmitHead_sndNext]; rfl
        · rw [retransmitHead_sndWindow]
        · rw [retransmitHead_sendCapacity]; rfl
      · rename_i a _
        split
        · obtain ⟨rtt, timing, hs⟩ := takeTimestampSample_shape _ p a
          rw [hs]
          obtain ⟨rtt', cong, _, hf⟩ := finishHandshake_shape _ c
          rw [hf]
          apply Receives.fresh_moves
          · apply receiveData_positions
            have empty := (wf.2.2.2.1 (by simp [state, beforeEstablished])).2
            dsimp only [negotiate]
            rw [empty]
            simp
          · dsimp only; omega
          · dsimp only; omega
          · have window := synSentSyn_window t c p wf state
              (if t.closeQueued then .finWaitOne else .established) (by split <;> simp)
            exact window.1.2.1
          · rfl
          · exact wndBound
          · rfl
        · exact (Kept.refl t).moves pos
    · exact (Kept.refl t).moves pos
  · exact receiveSynchronized_moves t c p ce wf pos

theorem segment_moves (t : Tcb) (c : Choice) (a : Arrival) (iss : Int) (wf : t.Wf)
    (pos : Positions t) (cycle : 2 ^ 32 ≤ iss ∧ iss < 2 ^ 33) :
    Moves t (stepCore t c (.segment a iss)).1 := by
  simp only [stepCore]
  split
  · generalize hr : (if !t.routeFromUser && (a.returnRoute.isSome || t.state == .listen) then
      { t with sourceRoute := a.returnRoute } else t) = routed
    have rf : routed.rcvNext = t.rcvNext ∧ routed.sndNext = t.sndNext ∧
        routed.sndUna = t.sndUna ∧ routed.sndWindow = t.sndWindow ∧
        routed.sendCapacity = t.sendCapacity ∧ routed.Wf := by
      rw [← hr]
      split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, wf⟩
    have uwf := updatePath_wf routed routed.pathMtu rf.2.2.2.2.2
    have upos := pos.congr uwf rf.1 rf.2.1 rf.2.2.1 rf.2.2.2.1 rf.2.2.2.2.1
    have m := receiveSegment_moves (updatePath routed routed.pathMtu) c a.segment iss a.ce
      uwf upos cycle
    have held := holdAcks_positions a.more
      ({ (receiveSegment (updatePath routed routed.pathMtu) c a.segment iss a.ce).1 with
          lastReceived := t.now, keepProbes := 0, keepAt := none },
        (if a.segment.windowScale.any (fun n => 14 < n) then
          [Effect.scaleClamped (a.segment.windowScale.getD 0)] else []) ++
          (receiveSegment (updatePath routed routed.pathMtu) c a.segment iss a.ce).2.1,
        (receiveSegment (updatePath routed routed.pathMtu) c a.segment iss a.ce).2.2)
    exact (m.congr held.1 held.2.1 held.2.2.2.1 held.2.2.2.2).congr_left
      rf.1.symm rf.2.1.symm rf.2.2.2.2.1.symm
  · have h := holdAcks_positions a.more (t, [], false)
    exact Moves.same pos h.1 h.2.1 h.2.2.2.1 h.2.2.2.2

theorem accept_moves (t : Tcb) (c : Choice) (iss : Int) (wf : t.Wf) (pos : Positions t)
    (cycle : 2 ^ 32 ≤ iss ∧ iss < 2 ^ 33) :
    Moves t (stepCore t c (.accept iss)).1 := by
  simp only [stepCore]
  split
  · rename_i pending
    split
    · have uwf : ({ t with state := .listen, passive := true, pendingUntil := none } : Tcb).Wf := by
        apply state_wf t .listen wf
        · intro _
          apply wf.2.2.2.1
          simp [pending, beforeEstablished]
        · intro h; cases h
      have upos := pos.congr uwf rfl rfl rfl rfl rfl
      exact (receiveSegment_moves _ c _ iss false uwf upos cycle).congr_left rfl rfl rfl
    · exact (Kept.refl t).moves pos
  · exact (Kept.refl t).moves pos

/-- Every event moves the positions by `Moves`. -/
theorem stepCore_moves (t : Tcb) (c : Choice) (ev : Event) (wf : t.Wf) (p : Positions t)
    (iss : ev.IssInCycle) : Moves t (stepCore t c ev).1 := by
  cases ev
  all_goals first
    | exact activeOpen_moves t c _ _ p iss
    | exact accept_moves t c _ wf p iss
    | exact segment_moves t c _ _ wf p iss
    | exact close_moves t c wf p
    | exact dispatch_moves t c _ wf p
    | exact poll_moves t c wf p
    | exact probePath_moves t c _ wf p
    | exact (stepCore_kept t c _ rfl).moves p

theorem step_moves {t : Tcb} (c : Choice) (time : Tick) {ev : Event}
    (wf : t.Wf) (p : Positions t) (iss : ev.IssInCycle) :
    Moves t (step t c time ev).1 :=
  step_moves_of wf p (fun t0 wf0 p0 => stepCore_moves t0 c ev wf0 p0 iss)

#print axioms receiveText_positions
#print axioms receiveFin_positions
#print axioms receiveData_positions
#print axioms retainedData_positions
#print axioms offeredWindow_le
#print axioms acknowledge_kept
#print axioms ackStart_positions
#print axioms ackAdvance_positions
#print axioms reactEcn_positions
#print axioms ackFin_positions
#print axioms receiveAck_positions
#print axioms completeAck_moves
#print axioms receiveAccepted_moves
#print axioms receiveReset_kept
#print axioms challenge_kept
#print axioms updateRecent_kept
#print axioms receiveSynchronized_moves
#print axioms startSyn_passive_moves
#print axioms Receives.fresh_moves
#print axioms receiveSegment_moves
#print axioms segment_moves
#print axioms accept_moves
#print axioms stepCore_moves
#print axioms step_moves
#print axioms stepCore_kept
#print axioms step_moves_still
#print axioms activeOpen_moves
#print axioms close_moves
#print axioms dispatch_moves
#print axioms poll_moves
#print axioms probePath_moves

end TcpSpec
