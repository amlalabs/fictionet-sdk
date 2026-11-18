import SshSatisfiable.RequestCapacity

/-! # A full request queue is released by the application's answer

RFC 4254 sections 4 and 5.4. `EngineStep.process` waits while the oldest
packet is a request the application would decide and its queue is full
(`requestFull`). `request_full_releases` shows the wait always ends: in any
reachable state where `process` waits on a full queue, the matching answer
(`answerGlobal` or `answerRequest`, accepted or not) is enabled whenever the
answer has room to queue its reply, and after it `requestFull` is false, the
inbox is unchanged, and `process` is enabled under its ordinary room guards.

Every drain (`drainNotice`, `flushService`, `transmitted`) leaves `inbox`,
`globalIn`, `requestsIn` and the channels as they are, and the theorem is
stated for every reachable state, so it applies after any drains that make
the reply room. -/

namespace SshSpec.Capacity.Requests

open Ssh SshSpec

/-- After the answer: the queue no longer blocks `process`, the inbox and
liveness are unchanged, and `process` is enabled whenever its room guards
hold. -/
def Released (c : Config) (s t : State) : Prop :=
  requestFull c t = false ∧ bufferFull c t = false ∧ t.inbox = s.inbox ∧ t.closed = s.closed ∧
    processEnabled t = processEnabled s ∧
    (t.closed = false → processEnabled t = true → transportRoom c t → readyBatchRoom c t →
      noticeRoom c t → EngineStep c t .process (process c t))

theorem forwardResult_fields (c : Config) (s : State) (q : PendingGlobal) (accepted : Bool)
    (allocated : UInt32) :
    (forwardResult c s q accepted allocated).1.globalIn = s.globalIn ∧
    (forwardResult c s q accepted allocated).1.inbox = s.inbox ∧
    (forwardResult c s q accepted allocated).1.closed = s.closed ∧
    (forwardResult c s q accepted allocated).1.auth = s.auth ∧
    (forwardResult c s q accepted allocated).1.service = s.service ∧
    (forwardResult c s q accepted allocated).1.channels = s.channels := by
  unfold forwardResult
  repeat' (split <;> try dsimp only)
  all_goals simp

theorem answerGlobal_fields (c : Config) (s : State) (accepted : Bool) (allocated : UInt32)
    (q : PendingGlobal) (rest : List PendingGlobal) (head : s.globalIn = q :: rest) :
    (answerGlobal c s accepted allocated).globalIn = rest ∧
    (answerGlobal c s accepted allocated).inbox = s.inbox ∧
    (answerGlobal c s accepted allocated).closed = s.closed ∧
    (answerGlobal c s accepted allocated).auth = s.auth ∧
    (answerGlobal c s accepted allocated).service = s.service ∧
    (answerGlobal c s accepted allocated).channels = s.channels := by
  have f := forwardResult_fields c { s with globalIn := rest } q accepted allocated
  unfold answerGlobal
  rw [head]
  dsimp only
  exact f

@[simp] private theorem applyRequest_requestsIn (c : Config) (s : State) (ch : Channel)
    (r : ChanReq) : (applyRequest c s ch r).requestsIn = s.requestsIn := by
  cases r <;> rfl

theorem applyRequest_fields (c : Config) (s : State) (ch : Channel) (r : ChanReq) :
    (applyRequest c s ch r).inbox = s.inbox ∧ (applyRequest c s ch r).closed = s.closed ∧
    (applyRequest c s ch r).auth = s.auth ∧ (applyRequest c s ch r).service = s.service ∧
    (applyRequest c s ch r).requestsIn = s.requestsIn := by
  cases r <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem answerRequest_fields (c : Config) (s : State) (ch : Channel) (accepted : Bool)
    (q : PendingRequest) (rest : List PendingRequest) (head : s.requestsIn ch.localId = q :: rest) :
    (answerRequest c s ch accepted).requestsIn ch.localId = rest ∧
    (answerRequest c s ch accepted).inbox = s.inbox ∧
    (answerRequest c s ch accepted).closed = s.closed ∧
    (answerRequest c s ch accepted).auth = s.auth ∧
    (answerRequest c s ch accepted).service = s.service := by
  unfold answerRequest
  rw [head]
  dsimp only
  split
  · obtain ⟨i, cl, a, sv, rq⟩ := applyRequest_fields c
      { s with requestsIn := fun id => if id = ch.localId then rest else s.requestsIn id } ch q.request
    exact ⟨by simp, i, cl, a, sv⟩
  · simp

/-- The head of the inbox decides `requestFull` and `bufferFull` through the
fields an answer keeps. -/
theorem process_of_guards {c : Config} {t : State} (rf : requestFull c t = false)
    (bf : bufferFull c t = false) :
    t.closed = false → processEnabled t = true → transportRoom c t → readyBatchRoom c t →
      noticeRoom c t → EngineStep c t .process (process c t) :=
  fun live enabled room batch notices => .process _ live enabled room batch notices bf rf

/-- RFC 4254 sections 4, 5.4: a wait on a full request queue is released by
the application's answer to the oldest request it was shown. -/
theorem request_full_releases {c : Config} {s : State}
    (reachable : Capacity.Steps c (initial c) s) (live : s.closed = false)
    (full : requestFull c s = true) :
    (s.globalIn ≠ [] ∧ ∀ accepted allocated, readyRoom c s →
      EngineStep c s (.answerGlobal accepted allocated) (answerGlobal c s accepted allocated) ∧
      Released c s (answerGlobal c s accepted allocated)) ∨
    (∃ ch, channel s ch.localId = some ch ∧ ch.closing = false ∧ s.requestsIn ch.localId ≠ [] ∧
      ∀ accepted, readyRoom c s → noticeRoom c s →
      EngineStep c s (.answerRequest ch.localId accepted) (answerRequest c s ch accepted) ∧
      Released c s (answerRequest c s ch accepted)) := by
  obtain ⟨p, tail, head⟩ : ∃ p tail, s.inbox = p :: tail := by
    cases h : s.inbox with
    | nil => simp [requestFull, h] at full
    | cons p tail => exact ⟨p, tail, rfl⟩
  have fullHead := full
  simp only [requestFull, head, Bool.and_eq_true] at fullHead
  obtain ⟨⟨admitted, active⟩, kind⟩ := fullHead
  cases message : p.packet.message with
  | globalRequest reply r =>
    rw [message] at kind
    simp only [decide_eq_true_eq] at kind
    obtain ⟨positive, atLimit⟩ := kind
    have bound := Capacity.reachable_global_bound c s reachable
    obtain ⟨q, rest, split⟩ : ∃ q rest, s.globalIn = q :: rest := by
      cases h : s.globalIn with
      | nil => rw [h] at atLimit; simp at atLimit; omega
      | cons q rest => exact ⟨q, rest, rfl⟩
    have len : rest.length + 1 = c.globalLimit := by
      rw [split] at atLimit bound; simp only [List.length_cons] at atLimit bound; omega
    refine Or.inl ⟨by rw [split]; simp, fun accepted allocated ready => ?_⟩
    obtain ⟨gi, ib, cl, au, sv, chs⟩ := answerGlobal_fields c s accepted allocated q rest split
    have rf : requestFull c (answerGlobal c s accepted allocated) = false := by
      simp only [requestFull, ib, head, message]
      simp only [gi]
      have nl : ¬ c.globalLimit ≤ rest.length := by omega
      simp [nl]
    have bf : bufferFull c (answerGlobal c s accepted allocated) = false := by
      simp [bufferFull, ib, head, message]
    have pe : processEnabled (answerGlobal c s accepted allocated) = processEnabled s := by
      simp only [processEnabled, ib, au]
    refine ⟨.answerGlobal _ _ _ live ready (by rw [split]; simp), rf, bf, ib, cl, pe,
      process_of_guards rf bf⟩
  | channelRequest id reply r =>
    cases known : channel s id with
    | none => simp [message, known] at kind
    | some ch =>
      simp only [message, known, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at kind
      obtain ⟨⟨⟨⟨notClosed, confirmed⟩, notClosing⟩, decided⟩, positive, atLimit⟩ := kind
      have hid : ch.localId = id := by simpa using List.find?_some known
      have bound := reachable_bound c s reachable id
      obtain ⟨q, rest, split⟩ : ∃ q rest, s.requestsIn ch.localId = q :: rest := by
        cases h : s.requestsIn ch.localId with
        | nil => rw [hid] at h; rw [h] at atLimit; simp at atLimit; omega
        | cons q rest => exact ⟨q, rest, rfl⟩
      have len : rest.length + 1 = c.requestLimit := by
        rw [← hid, split] at atLimit bound
        simp only [List.length_cons] at atLimit bound; omega
      have known' : channel s ch.localId = some ch := by rw [hid]; exact known
      refine Or.inr ⟨ch, known', notClosing, by rw [split]; simp, fun accepted ready notices => ?_⟩
      obtain ⟨rq, ib, cl, au, sv⟩ := answerRequest_fields c s ch accepted q rest split
      have rf : requestFull c (answerRequest c s ch accepted) = false := by
        simp only [requestFull, ib, head, message]
        cases channel (answerRequest c s ch accepted) id with
        | none => simp
        | some ch' =>
          rw [← hid, rq]
          have nl : ¬ c.requestLimit ≤ rest.length := by omega
          simp [nl]
      have bf : bufferFull c (answerRequest c s ch accepted) = false := by
        simp [bufferFull, ib, head, message]
      have pe : processEnabled (answerRequest c s ch accepted) = processEnabled s := by
        simp only [processEnabled, ib, au]
      refine ⟨.answerRequest _ _ _ live ready notices known' notClosing (by rw [split]; simp),
        rf, bf, ib, cl, pe, process_of_guards rf bf⟩
  | _ =>
    rw [message] at kind
    cases kind

#print axioms process_of_guards
#print axioms request_full_releases

end SshSpec.Capacity.Requests
