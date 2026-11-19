import TcpEngineSpec.Effects

/-!
# The core's own effects, apart from the released ones

The engine stages an event's own effects in a fixed array of 24 places
(`rules::FX`, "besides released deferred segments"), and keeps the
deferred segments of a reception batch in their own array. When a batch
ends (`holdAcks false`: `finishBatch`, or an arrival with `more` clear),
the spec puts the deferred segments, with the current ACK and window, in
front of the event's own effects. The engine queues them from their own
array instead (`finish_effects` takes the first `releasing` deferred slots
first).

`core_room` splits every event's effects that way: the released segments
(`releasedBy`, a function of the TCB, the choices and the event), then at
most 14 effects of the event's own. So two more (`finalize`'s R1 advice,
`adviceFx`) always fit in the 24 places. `effects_bound` does not give
this: it counts the deferred segments in with the requests for IP.

Counted from `stepCore_other` (seven requests and seven results for every
event but an arrival and `finishBatch`) and `receiveSegment_fx` (five and
six for an arrival, plus one window-scale log).
-/

namespace TcpSpec

/-- RFC 9293 section 3.7.4 and RFC 1122 section 4.2.3.2: the deferred
segments `holdAcks false` releases from `t`, carrying the current ACK and
window (`holdAcks`'s `pending`). -/
def released (t : Tcb) : List Effect :=
  t.deferredSegments.map (fun s => Effect.segment
    { s with header := { s.header with
      ack := wireSeq t.rcvNext,
      window := UInt16.ofNat (if s.syn then min 65535 t.rcvWindow else advertised t) } })

theorem holdAcks_false (r : Tcb × List Effect × Bool) :
    holdAcks false r =
      ({ r.1 with batchPending := false, deferredSegments := [] }, released r.1 ++ r.2.1, r.2.2) :=
  rfl

theorem holdAcks_true_length (r : Tcb × List Effect × Bool) :
    (holdAcks true r).2.1.length ≤ r.2.1.length := by
  simp only [holdAcks, ↓reduceIte]
  exact List.length_filter_le _ _

/-- What `stepCore` hands `holdAcks` for an arrival: the TCB after the
segment and the arrival's own effects. -/
def arrivalHold (t : Tcb) (c : Choice) (a : Arrival) (iss : Int) : Tcb × List Effect × Bool :=
  if validEnvelope a then
    let routed := if !t.routeFromUser && (a.returnRoute.isSome || t.state == .listen) then
      { t with sourceRoute := a.returnRoute } else t
    let routed := updatePath routed routed.pathMtu
    let received := receiveSegment routed c a.segment iss a.ce
    let log := if a.segment.windowScale.any (fun n => 14 < n) then
      [Effect.scaleClamped (a.segment.windowScale.getD 0)] else []
    ({ received.1 with lastReceived := t.now, keepProbes := 0, keepAt := none },
      log ++ received.2.1, received.2.2)
  else (t, [], false)

theorem stepCore_segment (t : Tcb) (c : Choice) (a : Arrival) (iss : Int) :
    stepCore t c (.segment a iss) = holdAcks a.more (arrivalHold t c a iss) := by
  unfold arrivalHold
  cases h : validEnvelope a <;> simp only [stepCore, h, Bool.false_eq_true, ↓reduceIte]

/-- Every effect goes to IP or to the application. -/
theorem length_counts (es : List Effect) : es.length = ipCount es + userCount es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp only [ipCount, userCount, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    cases e.toIp <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem Fx.length {a b : Nat} {es : List Effect} (h : Fx a b es) : es.length ≤ a + b := by
  rw [length_counts]
  unfold Fx at h
  omega

/-- An arrival's own effects: at most one window-scale log and the
segment's eleven. -/
theorem arrivalHold_length (t : Tcb) (c : Choice) (a : Arrival) (iss : Int) :
    (arrivalHold t c a iss).2.1.length ≤ 12 := by
  unfold arrivalHold
  split
  · dsimp only
    rw [List.length_append]
    have own : ∀ r, (receiveSegment r c a.segment iss a.ce).2.1.length ≤ 5 + 6 :=
      fun r => (receiveSegment_fx r c a.segment iss a.ce).length
    have log : (if Option.any (fun n => decide (14 < n)) a.segment.windowScale = true then
        [Effect.scaleClamped (a.segment.windowScale.getD 0)] else []).length ≤ 1 := by
      split <;> simp
    exact Nat.le_trans (Nat.add_le_add log (own _)) (Nat.le_refl 12)
  · simp

/-- The segments an event releases from the deferred list, ahead of its
own effects: all of them when it ends a batch, none otherwise. -/
def releasedBy (t : Tcb) (c : Choice) : Event → List Effect
  | .finishBatch => released t
  | .segment a iss => if a.more then [] else released (arrivalHold t c a iss).1
  | _ => []

/-- Every event's effects are the segments it releases (`releasedBy`), then
at most 14 of its own. -/
theorem core_room (t : Tcb) (c : Choice) (e : Event) :
    ∃ fx, fx.length ≤ 14 ∧ (stepCore t c e).2.1 = releasedBy t c e ++ fx := by
  by_cases hb : e = .finishBatch
  · subst hb
    exact ⟨[], by simp, by simp [stepCore, releasedBy, holdAcks_false]⟩
  by_cases hs : ∃ a iss, e = .segment a iss
  · obtain ⟨a, iss, rfl⟩ := hs
    rw [stepCore_segment]
    cases hm : a.more
    · refine ⟨(arrivalHold t c a iss).2.1, (arrivalHold_length t c a iss).trans (by decide), ?_⟩
      simp only [releasedBy, hm, holdAcks_false, Bool.false_eq_true, ↓reduceIte]
    · refine ⟨_, ((holdAcks_true_length _).trans (arrivalHold_length t c a iss)).trans (by decide), ?_⟩
      simp only [releasedBy, hm, ↓reduceIte, List.nil_append]
  · obtain ⟨fx, -⟩ := stepCore_other t c e hb (fun a iss h => hs ⟨a, iss, h⟩)
    have hr : releasedBy t c e = [] := by
      cases e <;> first | rfl | exact absurd rfl hb | exact absurd ⟨_, _, rfl⟩ hs
    exact ⟨_, fx.length, by rw [hr, List.nil_append]⟩

/-- The form the trunk's wrappers use: when the engine has related an
event's released segments to `releasedBy`, the effects it staged number
at most 14, so `finalize`'s two (`advise_spec`'s room) fit in 24. -/
theorem core_room_of {t : Tcb} {c : Choice} {e : Event} {fx : List Effect}
    (h : (stepCore t c e).2.1 = releasedBy t c e ++ fx) : fx.length + 2 ≤ 24 := by
  obtain ⟨fx', le, h'⟩ := core_room t c e
  rw [h', List.append_cancel_left_eq] at h
  subst h
  omega

#print axioms core_room
#print axioms core_room_of

end TcpSpec
