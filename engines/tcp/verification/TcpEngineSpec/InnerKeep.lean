import TcpEngineSpec.InnerFrame
import TcpEngineSpec.InnerSide
import TcpEngineSpec.CarriedFold

/-!
`Inner` contracts for calls made during an event.
Every `room` premise is exactly the slack premise required by `Inner.move`.

Two unrestricted leaf calls do not preserve `Inner`. For `negotiate`, take
an established TCB with ISS, SND.UNA and SND.NXT equal to `2^32`, RCV.NXT
zero, receive capacity one, ready text `[0]`, no held text, receive window
zero and maximum receive right zero. Set `scaleEnabled` and `holdWindow`
to false. Use a default segment. Negotiation advertises one byte while the ready
byte already fills the buffer, violating `WindowFits`.

For `receiveFin`, take an established TCB with the same sending positions,
RCV.NXT zero, capacity and receive window ten, maximum receive right zero,
no ready text and held text `[(2, 0)]`. A segment with sequence one, FIN
true and all other fields at their defaults
sets the held FIN to one while retaining position two, violating `HeldWf`.
The whole `receiveData` call first trims this text and does preserve `Inner`.

An arbitrary state argument to `flush` also need not preserve `Inner`:
take an established TCB with ISS, SND.UNA and SND.NXT equal to `2^32`,
RCV.NXT one, empty ready and held text, receive capacity and window ten,
and maximum receive right one. Flushing it to SYN-SENT keeps RCV.NXT one
and violates `PhaseWf`. The contract below covers the default CLOSED destination.

In these three witnesses, every unmentioned TCB field has its default
value, the choice is the default `Choice`, and the initial slack is zero.
Each starting TCB satisfies `Inner`; the stated output field violates it.
-/

namespace TcpSpec

set_option autoImplicit false
set_option pp.structureInstances false

open InnerFrame

theorem Receives.moves {t u : Tcb} (r : Receives t u) (wf : t.Wf)
    (p : Positions t) : Moves t u := by
  have window : (honoredWindow t : Int) ≤ largestWindow := by
    exact_mod_cast wf.2.2.1.2.1
  have large : (largestWindow : Int) < 2 ^ 32 := by norm_num [largestWindow]
  refine ⟨?_, p.base.trans r.low, ?_, r.wnd.le.trans p.peerWindow, r.cap⟩
  · exact r.high.trans (by omega)
  · rw [r.snd]
    omega

theorem receiveText_moves (t : Tcb) (p : Segment) (wf : t.Wf) (pos : Positions t) :
    Moves t (receiveText t p).1 := by
  obtain ⟨lo, hi, snd, una, wnd, cap⟩ := receiveText_positions t p
    (fun e he => (wf.2.2.1.2.2.2.2.1 e he).2)
  exact (Receives.mk lo (by omega) snd una wnd cap).moves wf pos

theorem takeFin_moves (t : Tcb) (pos : Positions t) : Moves t (takeFin t) := by
  unfold takeFin settleFin enterTimeWait
  dsimp only
  repeat' (first
    | exact ⟨by dsimp only; omega, by dsimp only; have := pos.base; omega,
        by dsimp only; omega, pos.peerWindow, rfl⟩
    | split)

theorem startSyn_moves (t : Tcb) (iss : Int) (passive : Bool) (pos : Positions t)
    (cycle : 2 ^ 32 ≤ iss ∧ iss < 2 ^ 33) : Moves t (startSyn t iss passive).1 := by
  cases passive with
  | true =>
    refine ⟨?_, pos.base, ?_, pos.peerWindow, rfl⟩
    · change t.rcvNext ≤ max (t.rcvNext + 2 ^ 32) (2 ^ 32 + (largestWindow : Int) + 1)
      omega
    · change iss + 1 ≤ max (t.sndNext + 2 ^ 32) (2 ^ 33)
      omega
  | false =>
    refine ⟨?_, by change (0 : Int) ≤ 0; omega, ?_, by change 0 ≤ largestWindow; omega, rfl⟩
    · change (0 : Int) ≤ max (t.rcvNext + 2 ^ 32) (2 ^ 32 + (largestWindow : Int) + 1)
      have := pos.base
      omega
    · change iss + 1 ≤ max (t.sndNext + 2 ^ 32) (2 ^ 33)
      omega

theorem receiveAck_moves (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (wf : t.Wf) (pos : Positions t) : Moves t (receiveAck t c p ack).1 := by
  obtain ⟨rcv, snd, wnd, cap⟩ := receiveAck_positions t c p ack wf.2.1.1 pos.peerWindow
  have large : (largestWindow : Int) + 1 ≤ 2 ^ 32 := by norm_num [largestWindow]
  exact ⟨by rw [rcv]; omega, by rw [rcv]; exact pos.base, by omega, wnd, cap⟩

theorem retainedData_moves (t : Tcb) (ack : Int) (u : Tcb) (wf : u.Wf)
    (pos : Positions u) : Moves u (retainedData t ack u).1 :=
  (retainedData_positions t ack u wf).moves wf pos

theorem ackWindow_moves (t : Tcb) (p : Segment) (ack : Int) (u : Tcb)
    (pos : Positions u) : Moves u (ackWindow t p ack u) := by
  unfold ackWindow
  split
  · exact ⟨by dsimp only; omega, pos.base, by dsimp only; omega, offeredWindow_le t p, rfl⟩
  · exact (Kept.refl u).moves pos

theorem receiveText_wf (t : Tcb) (p : Segment) (wf : t.Wf) :
    (receiveText t p).1.Wf := by
  have w := receiveText_window t p wf.2.2.1.2.2.1 wf.2.2.1.2.2.2
  have f := TcpSpec.receiveText_frame t p
  have send : (receiveText t p).1.SentFits ∧ (receiveText t p).1.SequenceWf := by
    unfold receiveText
    repeat' (first | exact ⟨wf.1, wf.2.1⟩ | split)
  refine ⟨send.1, send.2, ?_, ?_⟩
  · refine ⟨?_, ?_, w.1, w.2.1⟩
    · rw [f.2.2.2.2.1]; exact wf.2.2.1.1
    · have shrink := w.2.2.2.2.2
      have next := w.2.2.2.1
      have bound := wf.2.2.1.2.1
      unfold honoredWindow at bound ⊢
      rw [f.2.2.2.1]
      omega
  · by_cases rd : readable t.state = true
    · have noBefore : beforeEstablished t.state = false := by
        generalize t.state = s at rd ⊢
        cases s <;> simp_all [readable, beforeEstablished]
      have noSyn : t.state ≠ .synSent := by
        intro h
        simp [h, readable] at rd
      exact ⟨by rw [f.2.1, noBefore]; simp, by rw [f.2.1]; exact fun h => (noSyn h).elim⟩
    · have same : (receiveText t p).1 = t := by
        have rdFalse : readable t.state = false := by simpa using rd
        simp [receiveText, rdFalse]
      rw [same]
      exact wf.2.2.2

/-- `empty` and `open_` are the held text and positive window premises of
`takeFin_windowWf`; `reads` is the readability premise of `takeFin_opened`. -/
theorem takeFin_wf (t : Tcb) (wf : t.Wf) (empty : t.held = [])
    (open_ : 0 < honoredWindow t) (reads : readable t.state = true) : (takeFin t).Wf := by
  have window := takeFin_windowWf t wf.2.2.1 empty open_
  have send : (takeFin t).SentFits ∧ (takeFin t).SequenceWf := by
    unfold takeFin settleFin enterTimeWait
    dsimp only
    repeat' (first | exact ⟨wf.1, wf.2.1⟩ | split)
  refine ⟨send.1, send.2, window, ?_⟩
  have st := takeFin_state t
  have after := readable_finStates t.state reads (takeFin t).state st
  exact ⟨fun h => absurd h (by simp [after.1]), fun h => absurd h after.2⟩

theorem updateRecent_inner {c : Choice} {n : Nat} {t : Tcb} (p : Segment)
    (i : Inner c n t) : Inner c n (updateRecent t p) := by
  exact i.keep (updateRecent_wf t p i.wf) (updateRecent_kept t p) (updateRecent_frame t p)
    ⟨updateRecent_opened t p i.carried.1, updateRecent_unacked t p i.carried.2.1,
      by rw [updateRecent_localMss]; exact i.carried.2.2.1,
      updateRecent_segments t p i.segments, (updateRecent_stable t p).below i.iss,
      updateRecent_sackSafe t p i.sack, updateRecent_deferredMore t p i.deferredMore,
      updateRecent_scaleWord t p i.scaleWord,
      updateRecent_synText t p i.synText,
      updateRecent_pendingSyn t p i.pendingSyn,
      CarriedFold.updateRecent_pathMtu t p i.more,
      CarriedFold.updateRecent_probeMtu t p i.more,
      SendFacts.updateRecent t p i.sendFacts⟩

theorem flush_inner {c : Choice} {n : Nat} {t : Tcb} (i : Inner c n t) :
    Inner c n (flush t) := by
  exact i.keep (flush_wf t .closed i.wf (by simp)) (flush_kept t .closed) (flush_frame t .closed)
    ⟨flush_opened t .closed, flush_unacked t .closed i.carried.2.1,
      by rw [flush_localMss]; exact i.carried.2.2.1,
      flush_segments t .closed, (flush_stable t).below i.iss,
      flush_sackSafe t .closed, flush_deferredMore t .closed,
      flush_scaleWord t .closed,
      flush_synText t .closed,
      flush_pendingSyn t .closed,
      CarriedFold.flush_pathMtu t .closed i.more.2.1,
      CarriedFold.flush_probeMtu t .closed i.more.2.1,
      SendFacts.flush t i.sendFacts⟩

/-- `empty` is required by `returnToListen_wf`; `fin` is required by
`returnToListen_opened`; `five` by `SendFacts.returnToListen`. -/
theorem returnToListen_inner {c : Choice} {n : Nat} {t : Tcb} (i : Inner c n t)
    (empty : t.ready = []) (fin : t.peerFin = false) (five : beforeEstablished t.state = true) :
    Inner c n (returnToListen t) := by
  exact i.keep (returnToListen_wf t i.wf empty) (returnToListen_kept t) (returnToListen_frame t)
    ⟨returnToListen_opened t fin, returnToListen_unacked t i.carried.2.1,
      by rw [returnToListen_localMss]; exact i.carried.2.2.1,
      returnToListen_segments t, (returnToListen_stable t).below i.iss,
      returnToListen_sackSafe t, returnToListen_deferredMore t,
      returnToListen_scaleWord t,
      returnToListen_synText t,
      returnToListen_pendingSyn t,
      CarriedFold.returnToListen_pathMtu t i.more.2.1,
      CarriedFold.returnToListen_probeMtu t i.more.2.1,
      SendFacts.returnToListen t five i.sendFacts⟩

/-- `holds` is the sequence space premise of `enterTimeWait_stable`. -/
theorem enterTimeWait_inner {c : Choice} {n : Nat} {t : Tcb} (i : Inner c n t)
    (holds : holdsSequence t.state = true) : Inner c n (enterTimeWait t) := by
  exact i.keep (enterTimeWait_wf t i.wf) (enterTimeWait_kept t) (enterTimeWait_frame t)
    ⟨enterTimeWait_opened t, enterTimeWait_unacked t i.carried.2.1,
      by rw [enterTimeWait_localMss]; exact i.carried.2.2.1,
      enterTimeWait_segments t i.segments, (enterTimeWait_stable t holds).below i.iss,
      enterTimeWait_sackSafe t i.sack, enterTimeWait_deferredMore t i.deferredMore,
      enterTimeWait_scaleWord t i.scaleWord,
      enterTimeWait_synText t,
      enterTimeWait_pendingSyn t,
      CarriedFold.enterTimeWait_pathMtu t i.more,
      CarriedFold.enterTimeWait_probeMtu t i.more,
      SendFacts.enterTimeWait t holds i.sendFacts⟩

/-- `ready` and `held` are required by `startSyn_wf`. `fin` and `zero` are
required by `startSyn_opened` and `startSyn_unacked`. The lower bound of
`cycle` is required by `startSyn_issBelow`; its upper bound keeps the new
send position within one sequence cycle, as in `startSyn_passive_moves`.
`five` is required by `SendFacts.startSyn`. -/
theorem startSyn_inner {c : Choice} {n : Nat} {t : Tcb} (iss : Int) (passive : Bool)
    (i : Inner c n t) (room : n < innerSlack) (ready : t.ready = []) (held : t.held = [])
    (fin : t.peerFin = false) (zero : t.unackedBytes = 0)
    (cycle : 2 ^ 32 ≤ iss ∧ iss < 2 ^ 33) (five : beforeEstablished t.state = true) :
    Inner c (n + 1) (startSyn t iss passive).1 := by
  have cap : t.rcvWindow ≤ t.receiveCapacity := by
    have fits := i.wf.2.2.1.2.2.1
    unfold Tcb.WindowFits honoredWindow at fits
    omega
  have large : t.rcvWindow ≤ largestWindow := by
    have h := i.wf.2.2.1.2.1
    unfold honoredWindow at h
    omega
  exact i.move room
    (startSyn_wf t iss passive ready held i.wf.2.2.1.1 cap large i.wf.1.1)
    (startSyn_moves t iss passive i.positions cycle) (startSyn_frame t iss passive)
    ⟨startSyn_opened t iss passive fin, startSyn_unacked t iss passive i.carried.2.1 zero,
      by rw [startSyn_localMss]; exact i.carried.2.2.1,
      startSyn_segments t iss passive i.segments, startSyn_issBelow t iss passive cycle.1,
      startSyn_sackSafe t iss passive i.sack,
      startSyn_deferredMore t iss passive i.deferredMore,
      startSyn_scaleWord t iss passive i.scaleWord,
      startSyn_synText t iss passive,
      startSyn_pendingSyn t iss passive,
      CarriedFold.startSyn_pathMtu t iss passive i.more,
      CarriedFold.startSyn_probeMtu t iss passive i.more,
      SendFacts.startSyn t iss passive cycle.1 five i.sendFacts⟩

theorem receiveText_inner {c : Choice} {n : Nat} {t : Tcb} (p : Segment)
    (i : Inner c n t) (room : n < innerSlack) : Inner c (n + 1) (receiveText t p).1 := by
  exact i.move room (receiveText_wf t p i.wf) (receiveText_moves t p i.wf i.positions)
    (InnerFrame.receiveText_frame t p)
    ⟨receiveText_opened t p i.carried.1, receiveText_unacked t p i.carried.2.1,
      by rw [receiveText_localMss]; exact i.carried.2.2.1,
      receiveText_segments t p i.segments, (receiveText_stable (IssStable.refl t) p).below i.iss,
      receiveText_sackSafe t p i.sack, receiveText_deferredMore t p i.deferredMore,
      receiveText_scaleWord t p i.scaleWord,
      receiveText_synText t p i.synText,
      receiveText_pendingSyn t p i.pendingSyn,
      CarriedFold.receiveText_pathMtu t p i.more,
      CarriedFold.receiveText_probeMtu t p i.more,
      SendFacts.receiveText t p i.sendFacts⟩

/-- `empty` and `open_` are required by `takeFin_windowWf`; `reads` is
required by `takeFin_opened`. -/
theorem takeFin_inner {c : Choice} {n : Nat} {t : Tcb} (i : Inner c n t)
    (room : n < innerSlack) (empty : t.held = []) (open_ : 0 < honoredWindow t)
    (reads : readable t.state = true) : Inner c (n + 1) (takeFin t) := by
  exact i.move room (takeFin_wf t i.wf empty open_ reads) (takeFin_moves t i.positions)
    (takeFin_frame t)
    ⟨takeFin_opened t reads, takeFin_unacked t i.carried.2.1,
      by rw [takeFin_localMss]; exact i.carried.2.2.1,
      takeFin_segments t i.segments, (takeFin_stable (IssStable.refl t)).below i.iss,
      takeFin_sackSafe t i.sack, takeFin_deferredMore t i.deferredMore,
      takeFin_scaleWord t i.scaleWord,
      takeFin_synText t i.synText,
      takeFin_pendingSyn t i.pendingSyn,
      CarriedFold.takeFin_pathMtu t i.more,
      CarriedFold.takeFin_probeMtu t i.more,
      SendFacts.takeFin t i.sendFacts⟩

theorem settleFin_inner {c : Choice} {n : Nat} {t : Tcb} (i : Inner c n t) :
    Inner c n (settleFin t) := by
  have kept : Kept t (settleFin t) := by
    unfold settleFin
    split <;> exact Kept.refl t
  have wf : (settleFin t).Wf := by
    unfold settleFin
    split
    · exact enterTimeWait_wf t i.wf
    · exact i.wf
  exact i.keep wf kept (settleFin_frame t)
    ⟨settleFin_opened t i.carried.1, settleFin_unacked t i.carried.2.1,
      by rw [settleFin_localMss]; exact i.carried.2.2.1,
      settleFin_segments t i.segments, (settleFin_stable (IssStable.refl t)).below i.iss,
      settleFin_sackSafe t i.sack, settleFin_deferredMore t i.deferredMore,
      settleFin_scaleWord t i.scaleWord,
      settleFin_synText t i.synText,
      settleFin_pendingSyn t i.pendingSyn,
      CarriedFold.settleFin_pathMtu t i.more,
      CarriedFold.settleFin_probeMtu t i.more,
      SendFacts.settleFin t i.sendFacts⟩

theorem receiveUrgent_inner {c : Choice} {n : Nat} {t : Tcb} (p : Segment)
    (i : Inner c n t) : Inner c n (receiveUrgent t p).1 := by
  obtain ⟨up, shape⟩ := receiveUrgent_shape t p
  have wf : (receiveUrgent t p).1.Wf := by rw [shape]; exact i.wf
  have kept : Kept t (receiveUrgent t p).1 := by rw [shape]; exact Kept.refl t
  have carried : (receiveUrgent t p).1.Carried := by rw [shape]; exact i.carried
  exact i.keep wf kept (receiveUrgent_frame t p) carried

theorem receiveData_inner {c : Choice} {n : Nat} {t : Tcb} (p : Segment)
    (i : Inner c n t) (room : n < innerSlack) : Inner c (n + 1) (receiveData t p).1 := by
  exact i.move room (receiveData_wf t p i.wf)
    ((receiveData_positions t p (fun e he => (i.wf.2.2.1.2.2.2.2.1 e he).2)).moves
      i.wf i.positions) (receiveData_frame t p)
    ⟨receiveData_opened t p i.carried.1, receiveData_unacked t p i.carried.2.1,
      by rw [receiveData_localMss]; exact i.carried.2.2.1,
      receiveData_segments t p i.segments, (receiveData_stable (IssStable.refl t) p).below i.iss,
      receiveData_sackSafe t p i.sack, receiveData_deferredMore t p i.deferredMore,
      receiveData_scaleWord t p i.scaleWord,
      receiveData_synText t p i.synText,
      receiveData_pendingSyn t p i.pendingSyn,
      CarriedFold.receiveData_pathMtu t p i.more,
      CarriedFold.receiveData_probeMtu t p i.more,
      SendFacts.receiveData t p i.sendFacts⟩

theorem acknowledge_inner {c : Choice} {n : Nat} {t : Tcb} (need : AckNeed)
    (i : Inner c n t) : Inner c n (acknowledge t c need).1 := by
  exact i.keep (acknowledge_wf t c need i.wf) (acknowledge_kept t c need)
    (acknowledge_frame t c need)
    ⟨acknowledge_opened t c need i.carried.1, acknowledge_unacked t c need i.carried.2.1,
      by rw [acknowledge_localMss]; exact i.carried.2.2.1,
      acknowledge_segments t c need i.segments,
      (acknowledge_stable (IssStable.refl t) c need).below i.iss,
      acknowledge_sackSafe t c need i.sack, acknowledge_deferredMore t c need i.deferredMore,
      acknowledge_scaleWord t c need i.scaleWord,
      acknowledge_synText t c need i.synText,
      acknowledge_pendingSyn t c need i.pendingSyn,
      CarriedFold.acknowledge_pathMtu t c need i.more,
      CarriedFold.acknowledge_probeMtu t c need i.more,
      SendFacts.acknowledge t c need i.sendFacts⟩

theorem challenge_inner {c : Choice} {n : Nat} {t : Tcb} (i : Inner c n t) :
    Inner c n (challenge t).1 := by
  exact i.keep (challenge_wf t i.wf) (challenge_kept t) (challenge_frame t)
    ⟨challenge_opened t i.carried.1, challenge_unacked t i.carried.2.1,
      by rw [challenge_localMss]; exact i.carried.2.2.1,
      challenge_segments t i.segments, (challenge_stable t).below i.iss,
      challenge_sackSafe t i.sack, challenge_deferredMore t i.deferredMore,
      challenge_scaleWord t i.scaleWord,
      challenge_synText t i.synText,
      challenge_pendingSyn t i.pendingSyn,
      CarriedFold.challenge_pathMtu t i.more,
      CarriedFold.challenge_probeMtu t i.more,
      SendFacts.challenge t i.sendFacts⟩

theorem takeTimestampSample_inner {c : Choice} {n : Nat} {t : Tcb} (p : Segment) (ack : Int)
    (i : Inner c n t) : Inner c n (takeTimestampSample t p ack) := by
  obtain ⟨rtt, timing, shape⟩ := takeTimestampSample_shape t p ack
  have wf : (takeTimestampSample t p ack).Wf := by rw [shape]; exact i.wf
  have kept : Kept t (takeTimestampSample t p ack) := by rw [shape]; exact Kept.refl t
  have carried : (takeTimestampSample t p ack).Carried := by rw [shape]; exact i.carried
  exact i.keep wf kept (takeTimestampSample_frame t p ack) carried

theorem retransmitHead_inner {c : Choice} {n : Nat} {t : Tcb} (i : Inner c n t) :
    Inner c n (retransmitHead t).1 := by
  exact i.keep (retransmitHead_wf t i.wf) (retransmitHead_kept t).1 (retransmitHead_frame t)
    ⟨retransmitHead_opened t i.carried.1, retransmitHead_unacked t i.carried.2.1,
      by rw [retransmitHead_localMss]; exact i.carried.2.2.1,
      retransmitHead_segments t i.segments, (retransmitHead_stable (IssStable.refl t)).below i.iss,
      retransmitHead_sackSafe t i.sack, retransmitHead_deferredMore t i.deferredMore,
      retransmitHead_scaleWord t i.scaleWord,
      retransmitHead_synText t i.synText,
      retransmitHead_pendingSyn t i.pendingSyn,
      CarriedFold.retransmitHead_pathMtu t i.more,
      CarriedFold.retransmitHead_probeMtu t i.more,
      SendFacts.retransmitHead t i.sendFacts⟩

theorem ackAdvance_inner {c : Choice} {n : Nat} {t : Tcb} (p : Segment) (ack : Int)
    (i : Inner c n t) : Inner c n (ackAdvance t c p ack) := by
  exact i.keep (ackAdvance_wf t c p ack i.wf)
    (ackAdvance_positions t c p ack i.wf.2.1.1).1
    (ackAdvance_frame t c p ack)
    ⟨ackAdvance_opened t c p ack i.carried.1, ackAdvance_unacked t c p ack i.carried.2.1,
      by rw [ackAdvance_localMss]; exact i.carried.2.2.1,
      ackAdvance_segments t c p ack i.segments, (ackAdvance_stable t c p ack).below i.iss,
      ackAdvance_sackSafe t c p ack i.sack, ackAdvance_deferredMore t c p ack i.deferredMore,
      ackAdvance_scaleWord t c p ack i.scaleWord,
      ackAdvance_synText t c p ack i.synText,
      ackAdvance_pendingSyn t c p ack i.pendingSyn,
      CarriedFold.ackAdvance_pathMtu t c p ack i.more,
      CarriedFold.ackAdvance_probeMtu t c p ack i.more,
      SendFacts.ackAdvance t c p ack i.sendFacts⟩

theorem ackWindow_inner {c : Choice} {n : Nat} (t : Tcb) (p : Segment) (ack : Int)
    {u : Tcb} (i : Inner c n u) (room : n < innerSlack) :
    Inner c (n + 1) (ackWindow t p ack u) := by
  exact i.move room (ackWindow_wf t p ack u i.wf) (ackWindow_moves t p ack u i.positions)
    (ackWindow_frame t p ack u)
    ⟨ackWindow_opened t p ack u i.carried.1, ackWindow_unacked t p ack u i.carried.2.1,
      by rw [ackWindow_localMss]; exact i.carried.2.2.1,
      ackWindow_segments t p ack u i.segments,
      (ackWindow_stable (IssStable.refl u) t p ack).below i.iss,
      ackWindow_sackSafe t p ack u i.sack, ackWindow_deferredMore t p ack u i.deferredMore,
      ackWindow_scaleWord t p ack u i.scaleWord,
      ackWindow_synText t p ack u i.synText,
      ackWindow_pendingSyn t p ack u i.pendingSyn,
      CarriedFold.ackWindow_pathMtu t p ack u i.more,
      CarriedFold.ackWindow_probeMtu t p ack u i.more,
      SendFacts.ackWindow t p ack u i.sendFacts⟩

/-- `state` is the matching state premise of `ackFin_opened` and `ackFin_stable`. -/
theorem ackFin_inner {c : Choice} {n : Nat} (t : Tcb) (ack : Int) {u : Tcb}
    (i : Inner c n u) (state : u.state = t.state) : Inner c n (ackFin t ack u) := by
  exact i.keep (ackFin_wf t ack u i.wf) (ackFin_positions t u ack).1 (ackFin_frame t ack u)
    ⟨ackFin_opened t ack u i.carried.1 state, ackFin_unacked t ack u i.carried.2.1,
      by rw [ackFin_localMss]; exact i.carried.2.2.1,
      ackFin_segments t ack u i.segments,
      (ackFin_stable (IssStable.refl u) t ack state).below i.iss, ackFin_sackSafe t ack u i.sack,
      ackFin_deferredMore t ack u i.deferredMore,
      ackFin_scaleWord t ack u i.scaleWord,
      ackFin_synText t ack u i.synText,
      ackFin_pendingSyn t ack u i.pendingSyn,
      CarriedFold.ackFin_pathMtu t ack u i.more,
      CarriedFold.ackFin_probeMtu t ack u i.more,
      SendFacts.ackFin t ack u state i.sendFacts⟩

theorem reactEcn_inner {c : Choice} {n : Nat} (before : Tcb) {after : Tcb} (p : Segment)
    (i : Inner c n after) : Inner c n (reactEcn before after p) := by
  exact i.keep (reactEcn_wf before after p i.wf) (reactEcn_positions before after p).1
    (reactEcn_frame before after p)
    ⟨reactEcn_opened before after p i.carried.1, reactEcn_unacked before after p i.carried.2.1,
      by rw [reactEcn_localMss]; exact i.carried.2.2.1,
      reactEcn_segments before after p i.segments,
      (reactEcn_stable (IssStable.refl after) before p).below i.iss,
      reactEcn_sackSafe before after p i.sack, reactEcn_deferredMore before after p i.deferredMore,
      reactEcn_scaleWord before after p i.scaleWord,
      reactEcn_synText before after p i.synText,
      reactEcn_pendingSyn before after p i.pendingSyn,
      CarriedFold.reactEcn_pathMtu before after p i.more,
      CarriedFold.reactEcn_probeMtu before after p i.more,
      SendFacts.reactEcn before after p i.sendFacts⟩

theorem sendFin_inner {c : Choice} {n : Nat} {t : Tcb} (i : Inner c n t)
    (room : n < innerSlack) : Inner c (n + 1) (sendFin t).1 := by
  exact i.move room (sendFin_wf t i.wf) ((sendFin_adv t).moves i.wf i.positions)
    (sendFin_frame t)
    ⟨sendFin_opened t i.carried.1, sendFin_unacked t i.carried.2.1,
      by rw [sendFin_localMss]; exact i.carried.2.2.1,
      sendFin_segments t i.segments, (sendFin_stable (IssStable.refl t)).below i.iss,
      sendFin_sackSafe t i.sack, sendFin_deferredMore t i.deferredMore,
      sendFin_scaleWord t i.scaleWord,
      sendFin_synText t i.synText,
      sendFin_pendingSyn t i.pendingSyn,
      CarriedFold.sendFin_pathMtu t i.more,
      CarriedFold.sendFin_probeMtu t i.more,
      SendFacts.sendFin t i.sendFacts⟩

theorem dispatch_inner {c : Choice} {n : Nat} {t : Tcb} (count : Nat) (i : Inner c n t)
    (room : n < innerSlack) : Inner c (n + 1) (dispatch t c count).1 := by
  exact i.move room (dispatch_wf t c count i.wf) (dispatch_moves t c count i.wf i.positions)
    (dispatch_frame t c count)
    ⟨dispatch_opened t c count i.carried.1, dispatch_unacked t c count i.carried.2.1,
      by rw [dispatch_localMss]; exact i.carried.2.2.1,
      dispatch_segments t c count i.segments,
      (dispatch_stable (IssStable.refl t) c count).below i.iss, dispatch_sackSafe t c count i.sack,
      dispatch_deferredMore t c count i.deferredMore,
      dispatch_scaleWord t c count i.scaleWord,
      dispatch_synText t c count i.synText,
      dispatch_pendingSyn t c count i.pendingSyn,
      CarriedFold.dispatch_pathMtu t c count i.more,
      CarriedFold.dispatch_probeMtu t c count i.more,
      SendFacts.dispatch t c count i.sendFacts⟩

theorem receiveAck_inner {c : Choice} {n : Nat} {t : Tcb} (p : Segment) (ack : Int)
    (i : Inner c n t) (room : n < innerSlack) : Inner c (n + 1) (receiveAck t c p ack).1 := by
  exact i.move room (receiveAck_wf t c p ack i.wf) (receiveAck_moves t c p ack i.wf i.positions)
    (receiveAck_frame t c p ack)
    ⟨receiveAck_opened t c p ack i.carried.1, receiveAck_unacked t c p ack i.carried.2.1,
      by rw [receiveAck_localMss]; exact i.carried.2.2.1,
      receiveAck_segments t c p ack i.segments,
      (receiveAck_stable (IssStable.refl t) c p ack).below i.iss,
      receiveAck_sackSafe t c p ack i.sack, receiveAck_deferredMore t c p ack i.deferredMore,
      receiveAck_scaleWord t c p ack i.scaleWord,
      receiveAck_synText t c p ack i.synText,
      receiveAck_pendingSyn t c p ack i.pendingSyn,
      CarriedFold.receiveAck_pathMtu t c p ack i.more,
      CarriedFold.receiveAck_probeMtu t c p ack i.more,
      SendFacts.receiveAck t c p ack i.sendFacts⟩

theorem finishHandshake_inner {c : Choice} {n : Nat} {t : Tcb} (i : Inner c n t) :
    Inner c n (finishHandshake t c) := by
  have kept : Kept t (finishHandshake t c) := by
    unfold finishHandshake
    split <;> exact Kept.refl t
  exact i.keep (finishHandshake_wf t c i.wf) kept (finishHandshake_frame t c)
    ⟨finishHandshake_opened t c i.carried.1, finishHandshake_unacked t c i.carried.2.1,
      by rw [finishHandshake_localMss]; exact i.carried.2.2.1,
      finishHandshake_segments t c i.segments,
      (finishHandshake_stable (IssStable.refl t) c).below i.iss,
      finishHandshake_sackSafe t c i.sack, finishHandshake_deferredMore t c i.deferredMore,
      finishHandshake_scaleWord t c i.scaleWord,
      finishHandshake_synText t c i.synText,
      finishHandshake_pendingSyn t c i.pendingSyn,
      CarriedFold.finishHandshake_pathMtu t c i.more,
      CarriedFold.finishHandshake_probeMtu t c i.more,
      SendFacts.finishHandshake t c i.sendFacts⟩

theorem receiveReset_inner {c : Choice} {n : Nat} {t : Tcb} (i : Inner c n t) :
    Inner c n (receiveReset t).1 := by
  exact i.keep (receiveReset_wf t i.wf) (receiveReset_kept t) (receiveReset_frame t)
    ⟨receiveReset_opened t i.carried.1, receiveReset_unacked t i.carried.2.1,
      by rw [receiveReset_localMss]; exact i.carried.2.2.1,
      receiveReset_segments t, (receiveReset_stable t).below i.iss,
      receiveReset_sackSafe t, receiveReset_deferredMore t,
      receiveReset_scaleWord t,
      receiveReset_synText t,
      receiveReset_pendingSyn t,
      CarriedFold.receiveReset_pathMtu t i.more.2.1,
      CarriedFold.receiveReset_probeMtu t i.more.2.1,
      SendFacts.receiveReset t i.sendFacts⟩

theorem ackStart_inner {c : Choice} {n : Nat} {t : Tcb} (ack : Int) (i : Inner c n t) :
    Inner c n (ackStart t c ack) := by
  exact i.keep (ackStart_wf t c ack i.wf) (ackStart_positions t c ack).1
    (ackStart_frame t c ack)
    ⟨ackStart_opened t c ack i.carried.1, ackStart_unacked t c ack i.carried.2.1,
      by rw [ackStart_localMss]; exact i.carried.2.2.1,
      ackStart_segments t c ack i.segments, (ackStart_stable t c ack).below i.iss,
      ackStart_sackSafe t c ack i.sack, ackStart_deferredMore t c ack i.deferredMore,
      ackStart_scaleWord t c ack i.scaleWord,
      ackStart_synText t c ack i.synText,
      ackStart_pendingSyn t c ack i.pendingSyn,
      CarriedFold.ackStart_pathMtu t c ack i.more,
      CarriedFold.ackStart_probeMtu t c ack i.more,
      SendFacts.ackStart t c ack i.sendFacts⟩

theorem retainedData_inner {c : Choice} {n : Nat} (t : Tcb) (ack : Int) {u : Tcb}
    (i : Inner c n u) (room : n < innerSlack) : Inner c (n + 1) (retainedData t ack u).1 := by
  exact i.move room (retainedData_wf t ack u i.wf) (retainedData_moves t ack u i.wf i.positions)
    (retainedData_frame t ack u)
    ⟨retainedData_opened t ack u i.carried.1, retainedData_unacked t ack u i.carried.2.1,
      by rw [retainedData_localMss]; exact i.carried.2.2.1,
      retainedData_segments t ack u i.segments,
      (retainedData_stable (IssStable.refl u) t ack).below i.iss,
      retainedData_sackSafe t ack u i.sack, retainedData_deferredMore t ack u i.deferredMore,
      retainedData_scaleWord t ack u i.scaleWord,
      retainedData_synText t ack u i.synText,
      retainedData_pendingSyn t ack u i.pendingSyn,
      CarriedFold.retainedData_pathMtu t ack u i.more,
      CarriedFold.retainedData_probeMtu t ack u i.more,
      SendFacts.retainedData t ack u i.sendFacts⟩

theorem completeAck_inner {c : Choice} {n : Nat} {t : Tcb} (p : Segment) (ack : Int)
    (i : Inner c n t) (room : n < innerSlack) : Inner c (n + 1) (completeAck t c p ack).1 := by
  exact i.move room (completeAck_wf t c p ack i.wf) (completeAck_moves t c p ack i.wf i.positions)
    (completeAck_frame t c p ack)
    ⟨completeAck_opened t c p ack i.carried.1, completeAck_unacked t c p ack i.carried.2.1,
      by rw [completeAck_localMss]; exact i.carried.2.2.1,
      completeAck_segments t c p ack i.segments, (completeAck_stable t c p ack).below i.iss,
      completeAck_sackSafe t c p ack i.sack, completeAck_deferredMore t c p ack i.deferredMore,
      completeAck_scaleWord t c p ack i.scaleWord,
      completeAck_synText t c p ack i.synText,
      completeAck_pendingSyn t c p ack i.pendingSyn,
      CarriedFold.completeAck_pathMtu t c p ack i.more,
      CarriedFold.completeAck_probeMtu t c p ack i.more,
      SendFacts.completeAck t c p ack i.sendFacts⟩

theorem receiveAccepted_inner {c : Choice} {n : Nat} {t : Tcb} (p : Segment)
    (i : Inner c n t) (room : n < innerSlack) : Inner c (n + 1) (receiveAccepted t c p).1 := by
  exact i.move room (receiveAccepted_wf t c p i.wf) (receiveAccepted_moves t c p i.wf i.positions)
    (receiveAccepted_frame t c p)
    ⟨receiveAccepted_opened t c p i.carried.1, receiveAccepted_unacked t c p i.carried.2.1,
      by rw [receiveAccepted_localMss]; exact i.carried.2.2.1,
      receiveAccepted_segments t c p i.segments,
      (receiveAccepted_stable (IssStable.refl t) c p).below i.iss,
      receiveAccepted_sackSafe t c p i.sack, receiveAccepted_deferredMore t c p i.deferredMore,
      receiveAccepted_scaleWord t c p i.scaleWord,
      receiveAccepted_synText t c p i.synText,
      receiveAccepted_pendingSyn t c p i.pendingSyn,
      CarriedFold.receiveAccepted_pathMtu t c p i.more,
      CarriedFold.receiveAccepted_probeMtu t c p i.more,
      SendFacts.receiveAccepted t c p i.sendFacts⟩

/-- `holds` is the sequence space premise of `receiveSynchronized_stable`. -/
theorem receiveSynchronized_inner {c : Choice} {n : Nat} {t : Tcb} (p : Segment) (ce : Bool)
    (i : Inner c n t) (room : n < innerSlack) (holds : holdsSequence t.state = true) :
    Inner c (n + 1) (receiveSynchronized t c p ce).1 := by
  exact i.move room (receiveSynchronized_wf t c p ce i.wf)
    (receiveSynchronized_moves t c p ce i.wf i.positions) (receiveSynchronized_frame t c p ce)
    ⟨receiveSynchronized_opened t c p ce i.carried.1,
      receiveSynchronized_unacked t c p ce i.carried.2.1,
      by rw [receiveSynchronized_localMss]; exact i.carried.2.2.1,
      receiveSynchronized_segments t c p ce i.segments,
      (receiveSynchronized_stable t c p ce holds).below i.iss,
      receiveSynchronized_sackSafe t c p ce i.sack,
      receiveSynchronized_deferredMore t c p ce i.deferredMore,
      receiveSynchronized_scaleWord t c p ce i.scaleWord,
      receiveSynchronized_synText t c p ce i.synText,
      receiveSynchronized_pendingSyn t c p ce i.pendingSyn,
      CarriedFold.receiveSynchronized_pathMtu t c p ce i.more,
      CarriedFold.receiveSynchronized_probeMtu t c p ce i.more,
      SendFacts.receiveSynchronized t c p ce i.sendFacts⟩

theorem reject_inner {c : Choice} {n : Nat} {t : Tcb} (i : Inner c n t) :
    Inner c n (reject t).1 := by
  exact i.keep (reject_wf t i.wf) (reject_kept t) (reject_frame t)
    ⟨reject_opened t, reject_unacked t i.carried.2.1,
      by rw [reject_localMss]; exact i.carried.2.2.1,
      reject_segments t, (reject_stable t).below i.iss,
      reject_sackSafe t, reject_deferredMore t,
      reject_scaleWord t,
      reject_synText t,
      reject_pendingSyn t,
      CarriedFold.reject_pathMtu t i.more.2.1,
      CarriedFold.reject_probeMtu t i.more.2.1,
      SendFacts.reject t i.sendFacts⟩

theorem abort_inner {c : Choice} {n : Nat} {t : Tcb} (i : Inner c n t) :
    Inner c n (abort t).1 := by
  exact i.keep (abort_wf t i.wf) (abort_kept t) (abort_frame t)
    ⟨abort_opened t i.carried.1, abort_unacked t i.carried.2.1,
      by rw [abort_localMss]; exact i.carried.2.2.1,
      abort_segments t i.segments, (abort_stable t).below i.iss,
      abort_sackSafe t i.sack, abort_deferredMore t i.deferredMore,
      abort_scaleWord t i.scaleWord,
      abort_synText t i.synText,
      abort_pendingSyn t i.pendingSyn,
      CarriedFold.abort_pathMtu t i.more,
      CarriedFold.abort_probeMtu t i.more,
      SendFacts.abort t i.sendFacts⟩

/-- `cycle` is required by `receiveSegment_moves`; its lower bound is
also required by `receiveSegment_issBelow`. -/
theorem receiveSegment_inner {c : Choice} {n : Nat} {t : Tcb} (p : Segment) (iss : Int)
    (ce : Bool) (i : Inner c n t) (room : n < innerSlack)
    (cycle : 2 ^ 32 ≤ iss ∧ iss < 2 ^ 33) : Inner c (n + 1) (receiveSegment t c p iss ce).1 := by
  exact i.move room (receiveSegment_wf t c p iss ce i.wf)
    (receiveSegment_moves t c p iss ce i.wf i.positions cycle) (receiveSegment_frame t c p iss ce)
    ⟨receiveSegment_opened t c p iss ce i.carried.1,
      receiveSegment_unacked t c p iss ce i.wf.2.2.2.2 i.carried.2.1,
      by rw [receiveSegment_localMss]; exact i.carried.2.2.1,
      receiveSegment_segments t c p iss ce i.segments,
      receiveSegment_issBelow t c p iss ce i.iss cycle.1,
      receiveSegment_sackSafe t c p iss ce i.sack,
      receiveSegment_deferredMore t c p iss ce i.deferredMore,
      receiveSegment_scaleWord t c p iss ce i.scaleWord,
      receiveSegment_synText t c p iss ce i.synText,
      receiveSegment_pendingSyn t c p iss ce i.pendingSyn,
      CarriedFold.receiveSegment_pathMtu t c p iss ce i.more,
      CarriedFold.receiveSegment_probeMtu t c p iss ce i.more,
      SendFacts.receiveSegment t c p iss ce cycle.1 i.sendFacts⟩

theorem deliver_inner {c : Choice} {n : Nat} {t : Tcb} (i : Inner c n t) :
    Inner c n (deliver t).1 := by
  exact i.keep (deliver_wf t i.wf) (deliver_kept t) (deliver_frame t)
    ⟨deliver_opened t i.carried.1, deliver_unacked t i.carried.2.1,
      by rw [deliver_localMss]; exact i.carried.2.2.1,
      deliver_segments t i.segments, (deliver_stable t).below i.iss,
      deliver_sackSafe t i.sack, deliver_deferredMore t i.deferredMore,
      deliver_scaleWord t i.scaleWord,
      deliver_synText t i.synText,
      deliver_pendingSyn t i.pendingSyn,
      CarriedFold.deliver_pathMtu t i.more,
      CarriedFold.deliver_probeMtu t i.more,
      SendFacts.deliver t i.sendFacts⟩

/-- `empty` is the empty retransmission queue premise of `zeroWindowProbe_wf`.
`active` prevents the standalone probe from queuing text during a handshake;
CarriedFold checks the SYN-SENT counterexample. -/
theorem zeroWindowProbe_inner {c : Choice} {n : Nat} {t : Tcb} (i : Inner c n t)
    (room : n < innerSlack) (empty : t.outstanding = []) (active : sending t = true) :
    Inner c (n + 1) (zeroWindowProbe t).1 := by
  exact i.move room (zeroWindowProbe_wf t i.wf empty)
    ((zeroWindowProbe_adv t).moves i.wf i.positions) (zeroWindowProbe_frame t)
    ⟨zeroWindowProbe_opened t i.carried.1, zeroWindowProbe_unacked t i.carried.2.1,
      by rw [zeroWindowProbe_localMss]; exact i.carried.2.2.1,
      zeroWindowProbe_segments t i.segments, (zeroWindowProbe_stable t).below i.iss,
      zeroWindowProbe_sackSafe t i.sack, zeroWindowProbe_deferredMore t i.deferredMore,
      zeroWindowProbe_scaleWord t i.scaleWord,
      zeroWindowProbe_synText t i.synText active,
      zeroWindowProbe_pendingSyn t i.pendingSyn,
      CarriedFold.zeroWindowProbe_pathMtu t i.more,
      CarriedFold.zeroWindowProbe_probeMtu t i.more,
      SendFacts.zeroWindowProbe t (i.sndPositions (SendShort.sending_holds t active)).2 active
        i.sendFacts⟩

theorem sendKeepAlive_inner {c : Choice} {n : Nat} {t : Tcb} (i : Inner c n t) :
    Inner c n (sendKeepAlive t c).1 := by
  exact i.keep (sendKeepAlive_wf t c i.wf) (sendKeepAlive_kept t c) (sendKeepAlive_frame t c)
    ⟨sendKeepAlive_opened t c i.carried.1, sendKeepAlive_unacked t c i.carried.2.1,
      by rw [sendKeepAlive_localMss]; exact i.carried.2.2.1,
      sendKeepAlive_segments t c i.segments, (sendKeepAlive_stable t c).below i.iss,
      sendKeepAlive_sackSafe t c i.sack, sendKeepAlive_deferredMore t c i.deferredMore,
      sendKeepAlive_scaleWord t c i.scaleWord,
      sendKeepAlive_synText t c i.synText,
      sendKeepAlive_pendingSyn t c i.pendingSyn,
      CarriedFold.sendKeepAlive_pathMtu t c i.more,
      CarriedFold.sendKeepAlive_probeMtu t c i.more,
      SendFacts.sendKeepAlive t c i.sendFacts⟩

theorem poll_inner {c : Choice} {n : Nat} {t : Tcb} (i : Inner c n t)
    (room : n < innerSlack) : Inner c (n + 1) (poll t c).1 := by
  exact i.move room (poll_wf t c i.wf) (poll_moves t c i.wf i.positions) (poll_frame t c)
    ⟨poll_opened t c i.carried.1, poll_unacked t c i.carried.2.1,
      by rw [poll_localMss]; exact i.carried.2.2.1,
      poll_segments t c i.segments, (poll_stable t c).below i.iss,
      poll_sackSafe t c i.sack, poll_deferredMore t c i.deferredMore,
      poll_scaleWord t c i.scaleWord,
      poll_synText t c i.synText,
      poll_pendingSyn t c i.pendingSyn,
      CarriedFold.poll_pathMtu t c i.more,
      CarriedFold.poll_probeMtu t c i.more,
      SendFacts.poll t c i.sendFacts⟩

theorem receiveIcmp_inner {c : Choice} {n : Nat} {t : Tcb} (e : IcmpError)
    (i : Inner c n t) : Inner c n (receiveIcmp t e).1 := by
  exact i.keep (receiveIcmp_wf t e i.wf) (receiveIcmp_kept t e) (receiveIcmp_frame t e)
    ⟨receiveIcmp_opened t e i.carried.1, receiveIcmp_unacked t e i.carried.2.1,
      by rw [receiveIcmp_localMss]; exact i.carried.2.2.1,
      receiveIcmp_segments t e i.segments, (receiveIcmp_stable t e).below i.iss,
      receiveIcmp_sackSafe t e i.sack, receiveIcmp_deferredMore t e i.deferredMore,
      receiveIcmp_scaleWord t e i.scaleWord,
      receiveIcmp_synText t e i.synText,
      receiveIcmp_pendingSyn t e i.pendingSyn,
      CarriedFold.receiveIcmp_pathMtu t e i.more,
      CarriedFold.receiveIcmp_probeMtu t e i.more,
      SendFacts.receiveIcmp t e i.sendFacts⟩

/-- `bound` keeps the arbitrary path MTU within its word; CarriedFold checks
the counterexample at one sequence cycle. -/
theorem updatePath_inner {c : Choice} {n : Nat} {t : Tcb} (mtu : Nat) (i : Inner c n t) (bound : mtu < 2 ^ 32) :
    Inner c n (updatePath t mtu) := by
  exact i.keep (updatePath_wf t mtu i.wf) (updatePath_kept t mtu) (updatePath_frame t mtu)
    ⟨updatePath_opened t mtu i.carried.1, updatePath_unacked t mtu i.carried.2.1,
      by rw [updatePath_localMss]; exact i.carried.2.2.1,
      updatePath_segments t mtu i.segments,
      by exact i.iss,
      updatePath_sackSafe t mtu i.sack, updatePath_deferredMore t mtu i.deferredMore,
      updatePath_scaleWord t mtu i.scaleWord,
      updatePath_synText t mtu i.synText,
      updatePath_pendingSyn t mtu i.pendingSyn,
      CarriedFold.updatePath_pathMtu t mtu i.more bound,
      CarriedFold.updatePath_probeMtu t mtu i.more bound,
      SendFacts.updatePath t mtu i.sendFacts⟩

/-- `plain` excludes incoming SACK options, as required by `holdAcks_sack`. -/
theorem holdAcks_inner {c : Choice} {n : Nat} (more : Bool) (r : Tcb × List Effect × Bool)
    (i : Inner c n r.1) (plain : SackPlain r.2.1)
    (sends : SendShort.Sends (SendShort.High r.1) r.2.1) : Inner c n (holdAcks more r).1 := by
  obtain ⟨rcv, snd, _, wnd, cap⟩ := holdAcks_positions more r
  exact i.keep (holdAcks_wf more r i.wf) ⟨rcv, snd, wnd, cap⟩ (holdAcks_frame more r)
    ⟨holdAcks_opened more r i.carried.1, holdAcks_unacked more r i.carried.2.1,
      by rw [holdAcks_localMss]; exact i.carried.2.2.1,
      holdAcks_segments more r i.segments, (holdAcks_stable more r).below i.iss,
      (holdAcks_sack more r i.sack plain).1, holdAcks_deferredMore more r i.deferredMore,
      holdAcks_scaleWord more r i.scaleWord,
      holdAcks_synText more r i.synText,
      holdAcks_pendingSyn more r i.pendingSyn,
      CarriedFold.holdAcks_pathMtu more r i.more,
      CarriedFold.holdAcks_probeMtu more r i.more,
      SendFacts.holdAcks more r sends i.sendFacts⟩

/-- `plain` excludes incoming SACK options, as required by `finishEffects_hist`. -/
theorem finishEffects_inner {c : Choice} {n : Nat} (before : Tcb) {t : Tcb}
    (effects : List Effect) (i : Inner c n t) (plain : SackPlain effects) :
    Inner c n (finishEffects before t effects).1 := by
  obtain ⟨rcv, snd, _, wnd, cap⟩ := finishEffects_positions before t effects
  obtain ⟨iss, una, state⟩ := finishEffects_fields before t effects
  exact i.keep (finishEffects_wf before t effects i.wf) ⟨rcv, snd, wnd, cap⟩
    (finishEffects_frame before t effects)
    ⟨finishEffects_opened before t effects i.carried.1,
      finishEffects_unacked before t effects i.carried.2.1,
      by rw [finishEffects_localMss]; exact i.carried.2.2.1,
      finishEffects_segments before t effects i.segments, i.iss.congr iss una state,
      ⟨finishEffects_hist before t effects plain i.wf.2.2.1.heldNear i.hist,
        by unfold Tcb.DeferredNoSack; rw [(finishEffects_deferred before t effects).1];
           exact i.sack.2⟩,
      finishEffects_deferredMore before t effects i.deferredMore,
      finishEffects_scaleWord before t effects i.scaleWord,
      finishEffects_synText before t effects i.synText,
      finishEffects_pendingSyn before t effects i.pendingSyn,
      CarriedFold.finishEffects_pathMtu before t effects i.more,
      CarriedFold.finishEffects_probeMtu before t effects i.more,
      SendFacts.finishEffects before t effects i.sendFacts⟩

/-- `plain` excludes incoming SACK options, as required by `finalize_hist`. -/
theorem finalize_inner {c : Choice} {n : Nat} (before : Tcb) (refresh : Bool) {after : Tcb}
    (effects : List Effect) (i : Inner c n after) (plain : SackPlain effects) :
    Inner c n (finalize before c refresh after effects).1 := by
  obtain ⟨rcv, snd, _, wnd, cap⟩ := finalize_positions before c refresh after effects
  have sack := finalize_hist before c refresh after effects plain i.wf.2.2.1.heldNear i.hist
  exact i.keep (finalize_wf before c refresh after effects i.wf) ⟨rcv, snd, wnd, cap⟩
    (finalize_frame before c refresh after effects)
    ⟨finalize_opened before c refresh after effects i.carried.1,
      finalize_unacked before c refresh after effects i.carried.2.1,
      by rw [finalize_localMss]; exact i.carried.2.2.1,
      finalize_segments before c refresh after effects i.segments,
      (finalize_stable before c refresh after effects).below i.iss,
      ⟨sack.1, by unfold Tcb.DeferredNoSack; rw [sack.2]; exact i.sack.2⟩,
      finalize_deferredMore before c refresh after effects i.deferredMore,
      finalize_scaleWord before c refresh after effects i.scaleWord,
      finalize_synText before c refresh after effects i.synText,
      finalize_pendingSyn before c refresh after effects i.pendingSyn,
      CarriedFold.finalize_pathMtu before c refresh after effects i.more,
      CarriedFold.finalize_probeMtu before c refresh after effects i.more,
      SendFacts.finalize before c refresh after effects i.sendFacts⟩

/-- Every core event uses at most one additional sequence cycle. -/
theorem stepCore_inner {c : Choice} {n : Nat} {t : Tcb} (ev : Event)
    (i : Inner c n t) (room : n + 1 ≤ innerSlack) (cycle : ev.IssInCycle) :
    Inner c (n + 1) (stepCore t c ev).1 := by
  have frame := stepCore_framed t c ev
  exact i.move (by omega) (stepCore_wf t c ev i.wf)
    (stepCore_moves t c ev i.wf i.positions cycle) ⟨frame.1, frame.2.1⟩
    ⟨stepCore_opened t c ev i.carried.1, stepCore_unacked t c ev i.wf i.carried.2.1,
      by rw [stepCore_localMss]; exact i.carried.2.2.1,
      stepCore_segments t c ev i.segments, stepCore_issBelow t c ev i.iss cycle,
      stepCore_sackSafe t c ev i.sack, stepCore_deferredMore t c ev i.deferredMore,
      stepCore_scaleWord t c ev i.scaleWord,
      stepCore_synText t c ev i.synText,
      stepCore_pendingSyn t c ev i.pendingSyn,
      CarriedFold.stepCore_pathMtu t c ev i.more,
      CarriedFold.stepCore_probeMtu t c ev i.more,
      SendFacts.stepCore t c ev cycle.floor i.sendFacts⟩

#print axioms Receives.moves
#print axioms receiveText_moves
#print axioms takeFin_moves
#print axioms startSyn_moves
#print axioms receiveAck_moves
#print axioms retainedData_moves
#print axioms ackWindow_moves
#print axioms receiveText_wf
#print axioms takeFin_wf
#print axioms updateRecent_inner
#print axioms flush_inner
#print axioms returnToListen_inner
#print axioms enterTimeWait_inner
#print axioms startSyn_inner
#print axioms receiveText_inner
#print axioms takeFin_inner
#print axioms settleFin_inner
#print axioms receiveUrgent_inner
#print axioms receiveData_inner
#print axioms acknowledge_inner
#print axioms challenge_inner
#print axioms takeTimestampSample_inner
#print axioms retransmitHead_inner
#print axioms ackAdvance_inner
#print axioms ackWindow_inner
#print axioms ackFin_inner
#print axioms reactEcn_inner
#print axioms sendFin_inner
#print axioms dispatch_inner
#print axioms receiveAck_inner
#print axioms finishHandshake_inner
#print axioms receiveReset_inner
#print axioms ackStart_inner
#print axioms retainedData_inner
#print axioms completeAck_inner
#print axioms receiveAccepted_inner
#print axioms receiveSynchronized_inner
#print axioms reject_inner
#print axioms abort_inner
#print axioms receiveSegment_inner
#print axioms deliver_inner
#print axioms zeroWindowProbe_inner
#print axioms sendKeepAlive_inner
#print axioms poll_inner
#print axioms receiveIcmp_inner
#print axioms updatePath_inner
#print axioms holdAcks_inner
#print axioms finishEffects_inner
#print axioms finalize_inner
#print axioms stepCore_inner

end TcpSpec
