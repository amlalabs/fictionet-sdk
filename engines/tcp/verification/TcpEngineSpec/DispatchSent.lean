import TcpEngineSpec.InnerFrame
import TcpEngineSpec.SendSide

namespace TcpSpec

set_option autoImplicit false
set_option pp.structureInstances false

def dispatchEntry (t : Tcb) (c : Choice) (count : Nat) : Sent :=
  let u := restarted t c
  { start := u.sndNext, data := u.unsent.take count,
    psh := decide (count = u.unsent.length), firstSentAt := u.now, sentAt := u.now }

def dispatchSent (t : Tcb) (c : Choice) (count : Nat) : Tcb :=
  let u := restarted t c
  { u with
    sndNext := u.sndNext + count, unsent := u.unsent.drop count, lastSentAt := u.now,
    outstanding := u.outstanding ++ [dispatchEntry t c count],
    congestion := { u.congestion with
      limitedSent := u.congestion.limitedSent + beyondCwnd u count },
    timing := u.timing.or (some ⟨u.sndNext, u.sndNext + count, u.now⟩) }

theorem dispatch_eq_sent (t : Tcb) (c : Choice) (count : Nat)
    (send : sending (restarted t c) = true) (may : mayDispatch (restarted t c) count) :
    dispatch t c count =
      ((sendFin (dispatchSent t c count)).1,
        .segment (render (dispatchSent t c count) (dispatchEntry t c count)) ::
          (sendFin (dispatchSent t c count)).2) := by
  change (if sending (restarted t c) = true ∧ mayDispatch (restarted t c) count then _
    else _) = _
  rw [ite_eq_left ⟨send, may⟩]
  rfl

theorem dispatchSent_wf (t : Tcb) (c : Choice) (count : Nat) (wf : t.Wf)
    (may : mayDispatch (restarted t c) count) : (dispatchSent t c count).Wf := by
  obtain ⟨positive, enough, _, _, _, _, _, _, room⟩ := may
  obtain ⟨⟨cap, _⟩, ⟨una, ends, _⟩, window, phase⟩ := wf
  refine ⟨⟨cap, ?_⟩, ⟨?_, fun x mem => ?_, fun _ => ?_⟩, window, phase⟩
  · change (t.outstanding ++ [dispatchEntry t c count]).length ≤ t.sentCapacity
    simp only [List.length_append, List.length_singleton]
    change t.outstanding.length < t.sentCapacity at room
    omega
  · change t.sndUna ≤ t.sndNext + count
    omega
  · change x ∈ t.outstanding ++ [dispatchEntry t c count] at mem
    simp only [List.mem_append, List.mem_singleton] at mem
    change x.start + x.length ≤ t.sndNext + count
    rcases mem with old | rfl
    · have := ends x old
      omega
    · simp only [dispatchEntry, restarted, Sent.length, List.length_take,
        Bool.false_eq_true, ↓reduceIte]
      change count ≤ t.unsent.length at enough
      omega
  · change t.sndUna < t.sndNext + count
    omega

theorem dispatchSent_side {S Y D : Nat} (t : Tcb) (c : Choice) (count : Nat)
    (side : SendReach.Side S Y D t) (send : sending (restarted t c) = true)
    (may : mayDispatch (restarted t c) count) :
    SendReach.Side S Y D (dispatchSent t c count) := by
  have holds : holdsSequence t.state = true := SendReach.holds_of_sending send
  have notSent : t.state ≠ .synSent := by
    intro state
    unfold sending restarted at send
    simp [state] at send
  have take : (t.unsent.take count).length = count := by
    rw [List.length_take]
    exact Nat.min_eq_left may.2.1
  exact SendReach.append_side t _ _ count side holds notSent rfl take rfl rfl
    may.1 may.2.1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem dispatchSent_deferredMore (t : Tcb) (c : Choice) (count : Nat)
    (h : t.DeferredMore) : (dispatchSent t c count).DeferredMore := h

theorem dispatchSent_inner {c : Choice} {n : Nat} {t : Tcb} (count : Nat)
    (i : Inner c n t) (room : n < innerSlack)
    (send : sending (restarted t c) = true) (may : mayDispatch (restarted t c) count) :
    Inner c (n + 1) (dispatchSent t c count) := by
  have iss := i.iss (SendReach.holds_of_sending send)
  have bound : (dispatchSent t c count).sndNext ≤
      max t.sndNext (t.sndUna + t.sndWindow) := by
    have window := mayDispatch_window may
    change t.sndNext + (count : Int) ≤ t.sndUna + t.sndWindow at window
    exact window.trans (le_max_right _ _)
  have adv : Advances t (dispatchSent t c count) := ⟨rfl, rfl, rfl, rfl, by omega⟩
  exact i.move room (dispatchSent_wf t c count i.wf may) (adv.moves i.wf i.positions)
    ⟨rfl, rfl⟩
    ⟨i.carried.1, i.carried.2.1, i.carried.2.2.1, i.segments,
      fun _ => iss, i.sack, dispatchSent_deferredMore t c count i.deferredMore⟩
    (by
      change (idleRestart t.congestion c (t.now - t.lastSentAt) t.rtt.rto).duplicateAcks ≤
        t.congestion.duplicateAcks + 1
      rw [idleRestart_duplicateAcks]
      exact Nat.le_succ _)

#print axioms dispatch_eq_sent
#print axioms dispatchSent_wf
#print axioms dispatchSent_side
#print axioms dispatchSent_deferredMore
#print axioms dispatchSent_inner

end TcpSpec
