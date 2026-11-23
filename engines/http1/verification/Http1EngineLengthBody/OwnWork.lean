module
public import Http1EngineLengthBody.Basics
public import Http1EngineLengthBody.Commands
@[expose] public section

/-! # The engine's own work

`own_work_room`: the engine's own work runs only with room for the three
events a rule queues at most. `drive_spec`: `drive` does nothing, or a
piece of work that is quiet, or the idle timeout, which reports the message
being read `Incomplete` and then stops reading, queueing only benign events.
`transport_failed_spec`: a lost transport reports the message being read
`Incomplete` when the queue has room, marks the end acted on, stops reading
and closes. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineLengthBody

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-! ## Room -/

/-- `room` says yes only when the application queue has `user` free places. -/
theorem room_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (user wire : Usize) :
    Ok (rules.Http1.room aR aM cB hH kK cC s user wire) fun b =>
      b = true → s.user.len.val + user.val ≤ USER.val := by
  unfold rules.Http1.room fictionet_core.queue.Queue.impl.len
  intro b h
  ok_simp h
  obtain ⟨held, rfl, queued, rfl, h⟩ := h
  split at h
  · ok_simp h; subst h; simp
  · rename_i hheld
    have hheld' := (UScalar.lt_equiv _ _).not.mp hheld
    split at h
    · ok_simp h; subst h; simp
    · ok_simp h
      obtain ⟨i, hi, h⟩ := h
      obtain ⟨-, hiv⟩ := usub_ok hi
      split at h
      · rename_i hge
        have := (UScalar.le_equiv _ _).mp hge
        intro _; omega
      · ok_simp h; subst h; simp

/-- The engine's own work queues three events at most, and runs only with room for them. -/
theorem own_work_room (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (w : rules.Own)
    (h : rules.Http1.own_work aR aM cB hH kK cC s = ok (some w)) :
    s.user.len.val + 3 ≤ USER.val := by
  unfold rules.Http1.own_work at h
  ok_simp h
  obtain ⟨b, hb, h⟩ := h
  have hr := room_spec aR aM cB hH kK cC s _ _ b hb
  split at h
  · have := hr ‹_›
    simpa [rules.RULE_EVENTS] using this
  · simp at h

/-! ## The pieces of own work -/

theorem tick_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.tick aR aM cB hH kK cC s) (Quiet s) := by
  unfold rules.Http1.tick
  intro s' h
  split at h
  · ok_simp h; subst h; exact Quiet.refl _
  · refine Quiet.trans ?_ (emit_quiet aR aM cB hH kK cC _ _ (by simp [Benign]) s' h).1
    quiet_rfl
  · ok_simp h; subst h; exact Quiet.refl _

theorem finish_server_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.finish_server aR aM cB hH kK cC s) (Quiet s) := by
  unfold rules.Http1.finish_server
  intro s' h
  ok_simp h
  obtain ⟨s1, h1, h⟩ := h
  exact (half_close_quiet aR aM cB hH kK cC s s1 h1).1.trans
    (finish_closure_quiet aR aM cB hH kK cC s1 s' h).1

theorem continue_now_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (x : Info) :
    Ok (rules.Http1.continue_now aR aM cB hH kK cC s x) (Quiet s) := by
  unfold rules.Http1.continue_now
  intro s' h
  ok_simp h
  obtain ⟨o, back, -, t, -, o1, -, h⟩ := h
  split at h
  · ok_simp h; subst h; quiet_rfl
  · ok_simp h
    obtain ⟨date, -, sl, -, rc, -, ctx, -, head, -, out, rb, -, sl1, -, r, e, out1, -, h⟩ := h
    split at h
    · ok_simp h
      obtain ⟨r1, e1, out2, -, h⟩ := h
      split at h
      · split at h
        · ok_simp h; subst h; quiet_rfl
        · ok_simp h
          obtain ⟨head2, -, s1, h1, h⟩ := h
          refine Quiet.trans ?_ ((active_quiet aR aM cB hH kK cC _ s1 h1).1.trans
            (send_quiet aR aM cB hH kK cC _ _ s' h).1)
          quiet_rfl
      · ok_simp h; subst h; quiet_rfl
    · ok_simp h; subst h; quiet_rfl

theorem send_error_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (x : Info) :
    Ok (rules.Http1.send_error aR aM cB hH kK cC s x) (Quiet s) := by
  unfold rules.Http1.send_error
  intro s' h
  split at h
  · ok_simp h; subst h; exact Quiet.refl _
  · rename_i p _
    obtain ⟨_, status⟩ := p
    ok_simp h
    obtain ⟨a, b, -, kind, -, o, -, h⟩ := h
    split at h
    · ok_simp h; subst h; exact Quiet.refl _
    · ok_simp h
      obtain ⟨date, -, o1, e, -, h⟩ := h
      split at h
      · ok_simp h; subst h; quiet_rfl
      · rename_i p1
        obtain ⟨pre, head⟩ := p1
        ok_simp h
        obtain ⟨b1, -, s1, h1, h⟩ := h
        have q1 : Quiet s s1 := by
          split at h1
          · ok_simp h1; subst h1; quiet_rfl
          · exact Quiet.trans (by quiet_rfl) (send_quiet aR aM cB hH kK cC _ _ s1 h1).1
        split at h <;>
        · ok_simp h
          obtain ⟨s2, h2, s3, h3, h⟩ := h
          exact q1.trans ((resume_after_connect_quiet aR aM cB hH kK cC s1 _ s2 h2).1.trans
            ((remove_oldest_quiet aR aM cB hH kK cC s2 s3 h3).1.trans
              (start_response_quiet aR aM cB hH kK cC s3 _ _ _ _ _ s' h)))

/-- `timeout`: the message being read is reported `Incomplete` (when the
queue has room), then reading stops and only benign events follow. -/
theorem timeout_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.timeout aR aM cB hH kK cC s) fun s' =>
      (s'.read = Read.Discard ∨ s'.read = Read.Ended) ∧
      ∃ es0 es1, Calm s s' (es0 ++ es1) ∧ (∀ e ∈ es1, Benign e) ∧
        (es0 = [] ∨ ∃ rd, s.read = Read.Body rd ∧ es0 = [Event.Error rd.number Error.Incomplete]) ∧
        (∀ rd, s.read = Read.Body rd → ¬ (s.server = true ∧ rd.discard = true) →
          s.user.len.val < USER.val → es0 = [Event.Error rd.number Error.Incomplete]) := by
  unfold rules.Http1.timeout
  intro s' h
  ok_simp h
  obtain ⟨s1, h1, s2, h2, h⟩ := h
  obtain ⟨-, -, es0, c1, d1, d2⟩ := abandon_response_spec aR aM cB hH kK cC s s1 h1
  obtain ⟨q2, hr2, -⟩ := half_close_quiet aR aM cB hH kK cC s1 s2 h2
  obtain ⟨q3, hr3⟩ := finish_closure_quiet aR aM cB hH kK cC s2 s' h
  obtain ⟨es1, c, b⟩ := q2.trans q3
  refine ⟨?_, es0, es1, c1.trans c, b, d1, d2⟩
  rcases hr3 with ⟨e, -⟩ | ⟨e, -⟩
  · rw [e]; exact hr2
  · exact Or.inr e

theorem drive_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.drive aR aM cB hH kK cC s) fun r =>
      (r.1 = false ∧ r.2 = s ∧ rules.Http1.own_work aR aM cB hH kK cC s = ok none) ∨
      (r.1 = true ∧ ∃ w, rules.Http1.own_work aR aM cB hH kK cC s = ok (some w) ∧
        ((w ≠ rules.Own.Timeout ∧ Quiet s r.2) ∨
         (w = rules.Own.Timeout ∧ (r.2.read = Read.Discard ∨ r.2.read = Read.Ended) ∧
          ∃ es0 es1, Calm s r.2 (es0 ++ es1) ∧ (∀ e ∈ es1, Benign e) ∧
            (∀ rd, s.read = Read.Body rd → ¬ (s.server = true ∧ rd.discard = true) →
              es0 = [Event.Error rd.number Error.Incomplete]) ∧
            ((∀ rd, s.read ≠ Read.Body rd) → es0 = [])))) := by
  unfold rules.Http1.drive
  intro r h
  ok_simp h
  obtain ⟨o, ho, h⟩ := h
  rcases o with _ | w
  · ok_simp h; subst h; exact Or.inl ⟨rfl, rfl, ho⟩
  · refine Or.inr ?_
    have hroom := own_work_room aR aM cB hH kK cC s w ho
    cases w with
    | Tick =>
      ok_simp h
      obtain ⟨s1, h1, rfl⟩ := h
      exact ⟨rfl, _, ho, Or.inl ⟨by simp, tick_quiet aR aM cB hH kK cC s s1 h1⟩⟩
    | SendError =>
      ok_simp h
      obtain ⟨o1, -, h⟩ := h
      rcases o1 with _ | x
      · ok_simp h; subst h; exact ⟨rfl, _, ho, Or.inl ⟨by simp, Quiet.refl _⟩⟩
      · ok_simp h
        obtain ⟨s1, h1, rfl⟩ := h
        exact ⟨rfl, _, ho, Or.inl ⟨by simp, send_error_quiet aR aM cB hH kK cC s x s1 h1⟩⟩
    | ContinueNow =>
      ok_simp h
      obtain ⟨o1, -, h⟩ := h
      rcases o1 with _ | x
      · ok_simp h; subst h; exact ⟨rfl, _, ho, Or.inl ⟨by simp, Quiet.refl _⟩⟩
      · ok_simp h
        obtain ⟨s1, h1, rfl⟩ := h
        exact ⟨rfl, _, ho, Or.inl ⟨by simp, continue_now_quiet aR aM cB hH kK cC s x s1 h1⟩⟩
    | FinishServer =>
      ok_simp h
      obtain ⟨s1, h1, rfl⟩ := h
      exact ⟨rfl, _, ho, Or.inl ⟨by simp, finish_server_quiet aR aM cB hH kK cC s s1 h1⟩⟩
    | Timeout =>
      ok_simp h
      obtain ⟨s1, h1, rfl⟩ := h
      obtain ⟨hr, es0, es1, c, b, d1, d2⟩ := timeout_spec aR aM cB hH kK cC s s1 h1
      refine ⟨rfl, _, ho, Or.inr ⟨rfl, hr, es0, es1, c, b,
        fun rd hrd hn => d2 rd hrd hn (by omega), fun hn => ?_⟩⟩
      rcases d1 with e | ⟨rd, hrd, -⟩
      · exact e
      · exact absurd hrd (hn rd)

theorem transport_failed_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.transport_failed aR aM cB hH kK cC s) fun s' =>
      s'.config = s.config ∧ s'.server = s.server ∧ s'.carry = s.carry ∧
      s'.segment = s.segment ∧ s'.decoder = s.decoder ∧ s'.below = s.below ∧
      s'.reading = { s.reading with settled := true } ∧ s'.read = Read.Ended ∧
      s'.connection.live = false ∧
      ∃ es0 es1, Pushed s.user s'.user (es0 ++ es1) ∧ (∀ e ∈ es1, Benign e) ∧
        (es0 = [] ∨ ∃ rd, s.read = Read.Body rd ∧ es0 = [Event.Error rd.number Error.Incomplete]) ∧
        (∀ rd, s.read = Read.Body rd → ¬ (s.server = true ∧ rd.discard = true) →
          s.user.len.val < USER.val → es0 = [Event.Error rd.number Error.Incomplete]) := by
  unfold rules.Http1.transport_failed
  intro s' h
  ok_simp h
  obtain ⟨s1, h1, left, -, q, -, h⟩ := h
  obtain ⟨-, -, es0, c1, d1, d2⟩ := abandon_response_spec aR aM cB hH kK cC s s1 h1
  obtain ⟨⟨es1, c, b⟩, hr, hl⟩ := close_quiet aR aM cB hH kK cC _ s' h
  refine ⟨c.config.trans c1.config, c.server.trans c1.server, c.carry.trans c1.carry,
    c.segment.trans c1.segment, c.decoder.trans c1.decoder, c.below.trans c1.below, ?_, hr, hl,
    es0, es1, c1.user.trans c.user, b, d1, d2⟩
  rw [c.reading]
  simp only [c1.reading]

end Http1EngineLengthBody

#print axioms Http1EngineLengthBody.own_work_room
#print axioms Http1EngineLengthBody.drive_spec
#print axioms Http1EngineLengthBody.transport_failed_spec
