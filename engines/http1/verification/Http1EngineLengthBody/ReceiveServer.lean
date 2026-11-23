module
public import Http1EngineLengthBody.Reading
@[expose] public section

/-! # The rules that read (server side and shared): what each keeps, moves and queues

One theorem per function on the reading path (the rule for a decoder
event, the ends of a message, the end of the stream). Each says, for every
`ok` result: which fields of the reading state it kept (`Fr`), where `read`
went, and the events it queued, up to the room the application queue had
(a push onto a full queue queues nothing, and nothing after it). -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineLengthBody

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- The fields of the reading state a call kept: all but `read`, the
connection's status and the application queue. -/
def Fr (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop :=
  s'.config = s.config ∧ s'.server = s.server ∧ s'.carry = s.carry ∧ s'.segment = s.segment ∧
    s'.decoder = s.decoder ∧ s'.reading = s.reading ∧ s'.below = s.below

/-- No head of any message. -/
def NoHead (es : List (Event B)) : Prop := ∀ e ∈ es, ∀ m, ¬ HeadOf m e

theorem Fr.refl (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Fr s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Fr.trans {s s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE} (h1 : Fr s s1)
    (h2 : Fr s1 s2) : Fr s s2 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2⟩

theorem Calm.fr {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {es : List (Event B)}
    (h : Calm s s' es) : Fr s s' :=
  ⟨h.config, h.server, h.carry, h.segment, h.decoder, h.reading, h.below⟩

/-- `Fr` across a step that starts from a record built from `s`. -/
theorem Fr.pre {s x y : Http1 B H K C HEAD LINES PENDING USER WIRE} (h2 : Fr x y) (h1 : Fr s x) :
    Fr s y := h1.trans h2

theorem Pushed.of_eq {T : Type _} {N : Usize} {q q' : fictionet_core.queue.Queue T N}
    (h : q' = q) : Pushed q q' [] := h ▸ Pushed.refl q

theorem benign_nohead {e : Event B} (h : Benign e) (m : U64) : ¬ HeadOf m e := by
  cases e <;> simp_all [Benign, HeadOf]

theorem incomplete_nohead (k m : U64) : ¬ HeadOf m (Event.Error k Error.Incomplete : Event B) := by
  simp [HeadOf]

theorem benign_error {k : U64} {e : fictionet_engine_http1.Error} (h : e ≠ Error.Incomplete) :
    Benign (Event.Error k e : Event B) := by
  cases e <;> simp_all [Benign]

theorem after_request_cases {c k : Bool} {r : Read} (h : rules.after_request c k = ok r) :
    r = Read.Head ∨ r = Read.Paused ∨ r = Read.Discard := by
  unfold rules.after_request at h
  split at h
  · ok_simp h; subst h; simp
  · split at h <;> (ok_simp h; subst h; simp)

/-- The fields `insert` keeps. -/
theorem insert_keeps (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (number : U64)
    (head : Option H) :
    Ok (rules.Http1.insert aR aM cB hH kK cC s number head) fun p =>
      Fr s p.2 ∧ p.2.read = s.read ∧ p.2.user = s.user ∧ p.2.connection = s.connection := by
  unfold rules.Http1.insert
  intro p h
  ok_simp h
  obtain ⟨rr, t, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨i, -, h⟩ := h
    split at h
    · ok_simp h; subst h
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    · ok_simp h; subst h
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  · ok_simp h; subst h
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem empty_body_iff {k : fictionet_proto_http1.http1.head.BodyKind} {e : Bool}
    (h : rules.empty_body k = ok e) : e = true ↔ (k = .None ∨ k = .Length 0#u64) := by
  unfold rules.empty_body at h
  split at h <;> (ok_simp h; subst h; simp)

/-- The octets a carried span holds. -/
def spanLen : Option fictionet_codec.parse.Span → Nat
  | none => 0
  | some sp => sp.«end».val - sp.start.val

theorem carryLen_eq (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    carryLen s = spanLen s.carry := by
  unfold carryLen spanLen; cases s.carry <;> rfl

theorem after_request_not_body {c k : Bool} {r : Read} (h : rules.after_request c k = ok r) :
    ∀ x, r ≠ Read.Body x := by
  unfold rules.after_request at h
  split at h
  · ok_simp h; subst h; simp
  · split at h <;> (ok_simp h; subst h; simp)

/-- What `finish_receive` does up to its last step: the new `read` and
the end it queued. -/
theorem finish_receive_mid (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving)
    (trailers : Usize) (r : Read) (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (r1 : _) (rh : _)
    (h1 : (if rd.discard = true then
        ok { s with read := r, rules := r1, history := rh }
      else rules.Http1.emit aR aM cB hH kK cC
        { s with read := r, rules := r1, history := rh }
        (Event.EndMessage rd.number trailers)) = ok s1) :
    Fr s s1 ∧ s1.read = r ∧ ∃ es0, Pushed s.user s1.user es0 ∧
      (es0 = [] ∨ (rd.discard = false ∧ es0 = [Event.EndMessage rd.number trailers])) ∧
      (rd.discard = false → s.user.len.val < USER.val →
        es0 = [Event.EndMessage rd.number trailers]) := by
  split at h1
  · ok_simp h1; subst h1
    rename_i hd
    exact ⟨Fr.refl s, rfl, [], Pushed.refl _, Or.inl rfl, fun h => by simp_all⟩
  · rename_i hd
    have hd' : rd.discard = false := by simpa using hd
    obtain ⟨hc, hrd, -⟩ := emit_spec aR aM cB hH kK cC _ _ s1 h1
    rcases hc with ⟨c, -⟩ | ⟨c, hl⟩
    · have f := Calm.fr c
      exact ⟨f, hrd, _, c.user, Or.inr ⟨hd', rfl⟩, fun _ _ => rfl⟩
    · have f := Calm.fr c
      exact ⟨f, hrd, [], c.user, Or.inl rfl, fun _ hlt => by simp at hl; omega⟩

/-- `finishReceive`: the message is complete, its end queued (unless it is
a discarded one), and `read` moves off the body. -/
theorem finish_receive_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving)
    (trailers : Usize) :
    Ok (rules.Http1.finish_receive aR aM cB hH kK cC s rd trailers) fun s' =>
      Fr s s' ∧ (∀ r, s'.read ≠ Read.Body r) ∧
      ∃ es0 es1, Pushed s.user s'.user (es0 ++ es1) ∧ (∀ e ∈ es1, Benign e) ∧
        (es0 = [] ∨ (rd.discard = false ∧ es0 = [Event.EndMessage rd.number trailers])) ∧
        (rd.discard = false → s.user.len.val < USER.val →
          es0 = [Event.EndMessage rd.number trailers]) := by
  unfold rules.Http1.finish_receive
  intro s' h
  ok_simp h
  obtain ⟨pending, -, r, r1, rh, rb, hif, s1, h1, h⟩ := h
  have hr : ∀ x, r ≠ Read.Body x := by
    split at hif
    · ok_simp hif
      obtain ⟨r2, -, b, -, r3, rb1, h2, hif⟩ := hif
      simp only [Prod.mk.injEq] at hif
      obtain ⟨rfl, -⟩ := hif
      split at h2
      · ok_simp h2; simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, -⟩ := h2; simp
      · ok_simp h2
        obtain ⟨r2, h3, h2⟩ := h2
        simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, -⟩ := h2
        split at h3
        · split at h3
          · exact after_request_not_body h3
          · ok_simp h3; subst h3; simp
        · exact after_request_not_body h3
    · ok_simp hif
      obtain ⟨r1, h2, hif⟩ := hif
      simp only [Prod.mk.injEq] at hif; obtain ⟨rfl, -⟩ := hif
      split at h2 <;> (ok_simp h2; subst h2; simp)
  obtain ⟨fr1, hr1, es0, p0, he0, hl0⟩ :=
    finish_receive_mid aR aM cB hH kK cC s rd trailers r s1 r1 rh h1
  split at h
  · obtain ⟨⟨es1, c, hb⟩, hre, -⟩ := close_quiet aR aM cB hH kK cC s1 s' h
    exact ⟨fr1.trans (Calm.fr c), by rw [hre]; simp, es0, es1, p0.trans c.user, hb, he0, hl0⟩
  · ok_simp h; subst h
    exact ⟨fr1, by rw [hr1]; exact hr, es0, [], by simpa using p0, by simp, he0, hl0⟩

theorem receive_end_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving) :
    Ok (rules.Http1.receive_end aR aM cB hH kK cC s rd) fun s' =>
      Fr s s' ∧ (∀ r, s'.read ≠ Read.Body r) ∧
      ∃ t es0 es1, Pushed s.user s'.user (es0 ++ es1) ∧ (∀ e ∈ es1, Benign e) ∧
        (es0 = [] ∨ (rd.discard = false ∧ es0 = [Event.EndMessage rd.number t])) ∧
        (rd.discard = false → s.user.len.val < USER.val →
          es0 = [Event.EndMessage rd.number t]) := by
  unfold rules.Http1.receive_end
  intro s' h
  ok_simp h
  obtain ⟨s1, h1, tr, -, h⟩ := h
  unfold rules.Http1.active at h1
  ok_simp h1
  subst h1
  obtain ⟨fr, hr, es0, es1, p, hb, h0, hl⟩ := finish_receive_spec aR aM cB hH kK cC _ rd tr s' h
  exact ⟨fr, hr, tr, es0, es1, p, hb, h0, hl⟩

/-- `failBody`, with what `fail_body_spec` leaves out: on `Incomplete` no
benign event comes before the report. -/
theorem fail_body_full (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving)
    (reason : fictionet_engine_http1.Error) (status : U16) :
    Ok (rules.Http1.fail_body aR aM cB hH kK cC s rd reason status) fun s' =>
      Fr s s' ∧ (s'.read = Read.Discard ∨ s'.read = Read.Ended) ∧
      ∃ a b c, Pushed s.user s'.user (a ++ b ++ c) ∧ (∀ e ∈ a ++ c, Benign e) ∧
        (b = [] ∨ b = [Event.Error rd.number Error.Incomplete]) ∧
        (reason = fictionet_engine_http1.Error.Incomplete → a = [] ∧
          (s.user.len.val < USER.val → b = [Event.Error rd.number Error.Incomplete])) := by
  unfold rules.Http1.fail_body
  intro s' h
  split at h
  · ok_simp h
    obtain ⟨r, -, h⟩ := h
    obtain ⟨hc, hrd, -⟩ := emit_spec aR aM cB hH kK cC _ _ s' h
    rcases hc with ⟨c, hl⟩ | ⟨c, hl⟩
    · have f := Calm.fr c
      by_cases hre : reason = Error.Incomplete
      · subst hre
        exact ⟨f, Or.inl hrd, [], _, [], by simpa using c.user, by simp, Or.inr rfl,
          fun _ => ⟨rfl, fun _ => rfl⟩⟩
      · exact ⟨f, Or.inl hrd, _, [], [], by simpa using c.user,
          by simpa using benign_error hre, Or.inl rfl, fun h => absurd h hre⟩
    · have f := Calm.fr c
      exact ⟨f, Or.inl hrd, [], [], [], by simpa using c.user, by simp, Or.inl rfl,
        fun _ => ⟨rfl, fun hlt => by simp at hl; omega⟩⟩
  · ok_simp h
    obtain ⟨bb, hbb, s1, rd1, hs1, s2, h2, h⟩ := h
    have key : (bb = true ∧ reason = Error.Incomplete) ∨ (bb = false ∧ reason ≠ Error.Incomplete) := by
      cases reason <;> (ok_simp hbb; subst hbb; simp)
    have hs : rd1 = rd ∧ ∃ a, Calm s s1 a ∧ (∀ e ∈ a, Benign e) ∧
        (reason = Error.Incomplete → a = [] ∧ s1 = s) := by
      split at hs1
      · ok_simp hs1; obtain ⟨rfl, rfl⟩ := hs1
        exact ⟨rfl, [], Calm.refl _, by simp, fun _ => ⟨rfl, rfl⟩⟩
      · rename_i hb
        ok_simp hs1
        obtain ⟨s3, h3, hs1⟩ := hs1
        simp only [Prod.mk.injEq] at hs1
        obtain ⟨rfl, rfl⟩ := hs1
        have hre : reason ≠ Error.Incomplete := by
          rcases key with ⟨h, -⟩ | ⟨-, h⟩
          · exact absurd h hb
          · exact h
        obtain ⟨hc, -, -⟩ := emit_spec aR aM cB hH kK cC _ _ _ h3
        rcases hc with ⟨c, -⟩ | ⟨c, -⟩
        · exact ⟨rfl, _, c, by simpa using benign_error hre, fun h => absurd h hre⟩
        · exact ⟨rfl, [], c, by simp, fun h => absurd h hre⟩
    obtain ⟨rfl, a, ca, ba, ia⟩ := hs
    obtain ⟨⟨cs, cc, cb⟩, hre, -⟩ := close_quiet aR aM cB hH kK cC s2 s' h
    obtain ⟨hc, -, -⟩ := emit_spec aR aM cB hH kK cC _ _ s2 h2
    rcases hc with ⟨c, -⟩ | ⟨c, hl⟩
    · refine ⟨(Calm.fr ca).trans ((Calm.fr c).trans (Calm.fr cc)), Or.inr hre, a, _, cs,
        (ca.user.trans c.user).trans cc.user, ?_, Or.inr rfl, fun h => ⟨(ia h).1, fun _ => rfl⟩⟩
      intro e he
      rcases List.mem_append.mp he with h | h
      · exact ba e h
      · exact cb e h
    · refine ⟨(Calm.fr ca).trans ((Calm.fr c).trans (Calm.fr cc)), Or.inr hre, a, [], cs,
        by simpa using ca.user.trans (c.user.trans cc.user), ?_, Or.inl rfl,
        fun h => ⟨(ia h).1, fun hlt => ?_⟩⟩
      · intro e he
        rcases List.mem_append.mp he with h | h
        · exact ba e h
        · exact cb e h
      · obtain ⟨-, rfl⟩ := ia h
        omega

/-- `failBody`: the body cannot be read on; `read` stops, and the message is
reported `Incomplete` (when the reason is that, or on a client), after
benign events at most. -/
theorem fail_body_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving)
    (reason : fictionet_engine_http1.Error) (status : U16) :
    Ok (rules.Http1.fail_body aR aM cB hH kK cC s rd reason status) fun s' =>
      Fr s s' ∧ (s'.read = Read.Discard ∨ s'.read = Read.Ended) ∧
      ∃ a b c, Pushed s.user s'.user (a ++ b ++ c) ∧ (∀ e ∈ a ++ c, Benign e) ∧
        (b = [] ∨ b = [Event.Error rd.number Error.Incomplete]) ∧
        (reason = fictionet_engine_http1.Error.Incomplete → s.user.len.val < USER.val →
          b = [Event.Error rd.number Error.Incomplete]) := by
  intro s' h
  obtain ⟨fr, hr, a, b, c, p, hb, h0, hl⟩ := fail_body_full aR aM cB hH kK cC s rd reason status s' h
  exact ⟨fr, hr, a, b, c, p, hb, h0, fun h => (hl h).2⟩

theorem body_failure_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving)
    (error : fictionet_proto_http1.http1.head.RequestError) :
    Ok (rules.Http1.body_failure aR aM cB hH kK cC s rd error) fun s' =>
      Fr s s' ∧ (s'.read = Read.Discard ∨ s'.read = Read.Ended) ∧
      ∃ es, Pushed s.user s'.user es ∧ NoHead es := by
  unfold rules.Http1.body_failure
  intro s' h
  ok_simp h
  obtain ⟨reason, -, st, -, h⟩ := h
  obtain ⟨fr, hr, a, b, c, p, hb, h0, -⟩ := fail_body_full aR aM cB hH kK cC s rd reason st s' h
  refine ⟨fr, hr, _, p, ?_⟩
  intro e he m
  simp only [List.mem_append] at he
  rcases he with (he | he) | he
  · exact benign_nohead (hb e (List.mem_append_left _ he)) m
  · rcases h0 with rfl | rfl
    · simp at he
    · simp only [List.mem_singleton] at he; subst he; exact incomplete_nohead _ _
  · exact benign_nohead (hb e (List.mem_append_right _ he)) m

/-- `bodyEof`: the stream ended inside a body of a known end. -/
theorem body_eof_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving) :
    Ok (rules.Http1.body_eof aR aM cB hH kK cC s rd) fun s' =>
      Fr s s' ∧ s'.read = Read.Ended ∧
      ∃ b c, Pushed s.user s'.user (b ++ c) ∧ (∀ e ∈ c, Benign e) ∧
        (b = [] ∨ b = [Event.Error rd.number Error.Incomplete]) ∧
        (s.user.len.val < USER.val → b = [Event.Error rd.number Error.Incomplete]) := by
  unfold rules.Http1.body_eof
  intro s' h
  ok_simp h
  obtain ⟨s1, h1, h⟩ := h
  subst h
  obtain ⟨fr, -, a, b, c, p, hb, h0, hl⟩ :=
    fail_body_full aR aM cB hH kK cC s rd Error.Incomplete 400#u16 s1 h1
  obtain ⟨ha, hroom⟩ := hl rfl
  subst ha
  exact ⟨fr, rfl, b, c, by simpa using p, fun e he => hb e (by simpa using he), h0, hroom⟩

theorem close_body_eof_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving) :
    Ok (rules.Http1.close_body_eof aR aM cB hH kK cC s rd) fun s' =>
      Fr s s' ∧ (s'.read = Read.Discard ∨ s'.read = Read.Ended) ∧
      ∃ es, Pushed s.user s'.user es ∧ NoHead es := by
  unfold rules.Http1.close_body_eof
  intro s' h
  ok_simp h
  obtain ⟨s1, h1, h⟩ := h
  obtain ⟨⟨cs, cc, cb⟩, hre, -⟩ := close_quiet aR aM cB hH kK cC s1 s' h
  obtain ⟨hc, -, -⟩ := emit_spec aR aM cB hH kK cC _ _ s1 h1
  have hn : ∀ e ∈ cs, ∀ m, ¬ HeadOf m e := fun e he m => benign_nohead (cb e he) m
  rcases hc with ⟨c, -⟩ | ⟨c, -⟩
  · refine ⟨(Calm.fr cc).pre ((Calm.fr c).pre ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩), Or.inr hre, _,
      c.user.trans cc.user, ?_⟩
    intro e he m
    rcases List.mem_append.mp he with he | he
    · simp only [List.mem_singleton] at he; subst he; simp [HeadOf]
    · exact hn e he m
  · refine ⟨(Calm.fr cc).pre ((Calm.fr c).pre ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩), Or.inr hre, _,
      c.user.trans cc.user, ?_⟩
    intro e he m
    exact hn e (by simpa using he) m

theorem close_body_broken_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving) :
    Ok (rules.Http1.close_body_broken aR aM cB hH kK cC s rd) fun s' =>
      Fr s s' ∧ (s'.read = Read.Discard ∨ s'.read = Read.Ended) ∧
      ∃ es, Pushed s.user s'.user es ∧ NoHead es := by
  unfold rules.Http1.close_body_broken
  intro s' h
  obtain ⟨fr, hr, a, b, c, p, hb, h0, -⟩ := fail_body_full aR aM cB hH kK cC _ rd _ _ s' h
  refine ⟨fr.pre ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hr, _, p, ?_⟩
  intro e he m
  simp only [List.mem_append] at he
  rcases he with (he | he) | he
  · exact benign_nohead (hb e (List.mem_append_left _ he)) m
  · rcases h0 with rfl | rfl
    · simp at he
    · simp only [List.mem_singleton] at he; subst he; exact incomplete_nohead _ _
  · exact benign_nohead (hb e (List.mem_append_right _ he)) m

theorem server_eof_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.server_eof aR aM cB hH kK cC s) fun s' =>
      Fr s s' ∧ s'.read = Read.Ended ∧ Pushed s.user s'.user [] := by
  unfold rules.Http1.server_eof
  intro s' h
  ok_simp h; obtain ⟨r1, -, h⟩ := h; subst h
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, Pushed.refl _⟩

theorem paused_eof_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.paused_eof aR aM cB hH kK cC s) fun s' =>
      Fr s s' ∧ s'.read = Read.Ended ∧ Pushed s.user s'.user [] := by
  unfold rules.Http1.paused_eof
  intro s' h
  ok_simp h; obtain ⟨r1, -, h⟩ := h; subst h
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, Pushed.refl _⟩

theorem discard_eof_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.discard_eof aR aM cB hH kK cC s) fun s' =>
      Fr s s' ∧ s'.read = Read.Ended ∧
      ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, Benign e := by
  unfold rules.Http1.discard_eof
  intro s' h
  obtain ⟨⟨es, c, hb⟩, hr⟩ := finish_closure_quiet aR aM cB hH kK cC _ s' h
  refine ⟨(Calm.fr c).pre ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, es, c.user, hb⟩
  rcases hr with ⟨hr, -⟩ | ⟨hr, -⟩ <;> exact hr

theorem server_rejected_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (error : fictionet_proto_http1.http1.head.RequestError) :
    Ok (rules.Http1.server_rejected aR aM cB hH kK cC s error) fun s' =>
      Fr s s' ∧ s'.read = Read.Discard ∧ Pushed s.user s'.user [] := by
  unfold rules.Http1.server_rejected
  intro s' h
  ok_simp h
  obtain ⟨reason, -, st, -, rh, -, oc, -, s1, -, asked, x, y, -, request, -, o, rr, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨r1, -, h⟩ := h
    subst h
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, Pushed.refl _⟩
  ok_simp h
  obtain ⟨o1, self1, hins, h⟩ := h
  obtain ⟨fr, -, hu, -⟩ := insert_keeps aR aM cB hH kK cC _ _ _ _ hins
  simp only at fr hu
  split at h
  · ok_simp h; subst h
    exact ⟨fr.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, Pushed.of_eq hu⟩
  · ok_simp h
    obtain ⟨o2, back, -, h⟩ := h
    split at h <;>
    · ok_simp h; subst h
      exact ⟨fr.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, Pushed.of_eq hu⟩

/-- `serverHead`: a request head. Unless the exchange table had no room
(then nothing changes but the table's bookkeeping), the head of request
`next_number` is queued, and its end too when it has no body; `read` opens
the body, or moves to what follows the request. -/
theorem server_head_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.server_head aR aM cB hH kK cC s) fun s' =>
      Fr s s' ∧ s'.connection.live = s.connection.live ∧
      ((s'.read = s.read ∧ Pushed s.user s'.user []) ∨
       (let k := s.decoder.request.kind
        let empty := k = .None ∨ k = .Length 0#u64
        ∃ es, Pushed s.user s'.user es ∧
          (es <+: [Event.RequestHead s.rules.next_number] ∨
            (empty ∧ es <+: [Event.RequestHead s.rules.next_number,
              Event.EndMessage s.rules.next_number 0#usize])) ∧
          (empty → s'.read = Read.Head ∨ s'.read = Read.Paused ∨ s'.read = Read.Discard) ∧
          (¬ empty → ∃ rd, s'.read = Read.Body rd ∧ rd.number = s.rules.next_number ∧
            rd.to_close = false ∧ rd.discard = false))) := by
  unfold rules.Http1.server_head
  intro s' h
  ok_simp h
  obtain ⟨head, hhead, facts, -, oc, -, s1, -, asked, safe, idem, -, modern, -, empty, hempty,
    connect, -, b, -, o, rr, hrr, h⟩ := h
  have hk : head = s.decoder.request := by
    unfold fictionet_proto_http1.http1.decoder.Decoder.request_head at hhead
    ok_simp hhead; exact hhead.symm
  subst hk
  have hnum := receive_request_number _ _ _ hrr
  simp only at hnum
  split at h
  · ok_simp h; subst h
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, Or.inl ⟨rfl, Pushed.refl _⟩⟩
  rename_i number
  have hn : number = s.rules.next_number := hnum number rfl
  subst hn
  ok_simp h
  obtain ⟨o1, self1, hins, h⟩ := h
  obtain ⟨fr1, -, hu1, hc1⟩ := insert_keeps aR aM cB hH kK cC _ _ _ _ hins
  simp only at fr1 hu1 hc1
  have he := empty_body_iff hempty
  split at h
  · ok_simp h; subst h
    obtain ⟨-, hrd1, -, -⟩ := insert_keeps aR aM cB hH kK cC _ _ _ _ hins
    simp only at hrd1
    exact ⟨fr1, by rw [hc1], Or.inl ⟨hrd1, Pushed.of_eq hu1⟩⟩
  · ok_simp h
    obtain ⟨request, -, o2, gmb, -, t, -, h⟩ := h
    split at h
    all_goals
      ok_simp h
      obtain ⟨self2, hexp, r, hr, self3, hact, self4, he1, h⟩ := h
      have k2 : Fr s self2 ∧ self2.user = s.user ∧ self2.connection = s.connection := by
        unfold rules.Http1.expose_request_fields at hexp
        split at hexp
        · ok_simp hexp
          obtain ⟨cnt, -, a, bb, vis, -, hexp⟩ := hexp
          subst hexp
          exact ⟨fr1.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hu1, hc1⟩
        · ok_simp hexp; subst hexp
          exact ⟨fr1.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hu1, hc1⟩
      unfold rules.Http1.active at hact
      ok_simp hact
      subst hact
      obtain ⟨hc, hrd4, hcn4⟩ := emit_spec aR aM cB hH kK cC _ _ self4 he1
      have fr4 : Fr s self4 := by
        rcases hc with ⟨c, -⟩ | ⟨c, -⟩ <;>
          exact (Calm.fr c).pre (k2.1.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      have live4 : self4.connection.live = s.connection.live := by
        rw [hcn4]; simp [k2.2.2]
      have p4 : ∃ e1, Pushed s.user self4.user e1 ∧
          ((e1 = [Event.RequestHead s.rules.next_number]) ∨
            (e1 = [] ∧ USER.val ≤ self4.user.len.val)) := by
        rcases hc with ⟨c, -⟩ | ⟨c, hl⟩
        · exact ⟨_, by simpa using (Pushed.of_eq k2.2.1).trans c.user, Or.inl rfl⟩
        · refine ⟨[], by simpa using (Pushed.of_eq k2.2.1).trans c.user, Or.inr ⟨rfl, ?_⟩⟩
          rw [c.user.nil]; simpa using hl
      obtain ⟨e1, p1, he1'⟩ := p4
      cases hemp : empty
      · rw [hemp] at hr h
        simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at hr h
        subst h
        refine ⟨fr4, live4, Or.inr ?_⟩
        intro k emp
        have ne : ¬ emp := fun hh => by have := he.mpr hh; simp_all
        refine ⟨e1, p1, Or.inl ?_, fun hh => absurd hh ne, fun _ => ?_⟩
        · rcases he1' with rfl | ⟨rfl, -⟩ <;> simp
        · rw [hrd4, ← hr]; exact ⟨_, rfl, rfl, rfl, rfl⟩
      · rw [hemp] at hr h
        simp only [↓reduceIte] at hr h
        obtain ⟨hc5, hrd5, hcn5⟩ := emit_spec aR aM cB hH kK cC _ _ s' h
        have hr' := after_request_cases hr
        refine ⟨?_, ?_, Or.inr ?_⟩
        · rcases hc5 with ⟨c, -⟩ | ⟨c, -⟩ <;> exact fr4.trans (Calm.fr c)
        · rw [hcn5, live4]
        intro k emp
        have ye : emp := he.mp hemp
        have hread : s'.read = Read.Head ∨ s'.read = Read.Paused ∨ s'.read = Read.Discard := by
          rw [hrd5, hrd4]; exact hr'
        rcases hc5 with ⟨c, hl5⟩ | ⟨c, -⟩
        · refine ⟨_, p1.trans c.user, ?_, fun _ => hread, fun hh => absurd ye hh⟩
          rcases he1' with rfl | ⟨rfl, hfull⟩
          · exact Or.inr ⟨ye, by simp⟩
          · exfalso; omega
        · refine ⟨_, p1.trans c.user, ?_, fun _ => hread, fun hh => absurd ye hh⟩
          rcases he1' with rfl | ⟨rfl, -⟩ <;> simp

/-- `receiveData`: the carried content, in the cut that fits the application
queue. -/
theorem receive_data_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving)
    (hc : ∀ sp, s.carry = some sp → ∃ held, s.segment = some held ∧
      sp.start.val ≤ sp.«end».val ∧ sp.«end».val ≤ olen held.bytes) :
    Ok (rules.Http1.receive_data aR aM cB hH kK cC s rd) fun r =>
      r.2.config = s.config ∧ r.2.server = s.server ∧ r.2.segment = s.segment ∧
      r.2.decoder = s.decoder ∧ r.2.reading = s.reading ∧ r.2.below = s.below ∧
      r.2.read = s.read ∧ r.2.connection = s.connection ∧
      ((r.2.carry = s.carry ∧ Pushed s.user r.2.user []) ∨
       (rd.discard = true ∧ r.2.carry = none ∧ Pushed s.user r.2.user []) ∨
       (rd.discard = false ∧ ∃ sp, s.carry = some sp ∧
          (∀ sp', r.2.carry = some sp' → sp'.start.val ≤ sp'.«end».val ∧
            sp'.«end».val = sp.«end».val ∧ sp.start.val ≤ sp'.start.val) ∧
          ((s.user.len.val < USER.val ∧ ∃ o, Pushed s.user r.2.user [Event.Content rd.number o] ∧
              olen o + carryLen r.2 = carryLen s) ∨
           (USER.val ≤ s.user.len.val ∧ Pushed s.user r.2.user [])))) := by
  unfold rules.Http1.receive_data
  intro r h
  split at h
  · ok_simp h; subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, Pushed.refl _⟩⟩
  rename_i span hsp
  ok_simp h
  obtain ⟨rr, rd1, hif, h⟩ := h
  have hrd1 : rd = rd1 := by
    split at hif
    · ok_simp hif; obtain ⟨r1, -, hif⟩ := hif; simp only [Prod.mk.injEq] at hif; exact hif.2
    · ok_simp hif; simp only [Prod.mk.injEq] at hif; exact hif.2
  subst hrd1
  split at h
  · rename_i hd
    ok_simp h
    obtain ⟨s1, h1, h⟩ := h
    subst h
    unfold rules.Http1.active at h1
    ok_simp h1; subst h1
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inl ⟨hd, rfl, Pushed.refl _⟩)⟩
  rename_i hd
  have hd' : rd.discard = false := by simpa using hd
  split at h
  · ok_simp h; subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, Pushed.refl _⟩⟩
  ok_simp h
  obtain ⟨space, -, len, hlen, count, hcount, cut, hcut, h⟩ := h
  obtain ⟨held0, hheld0, hse, hel⟩ := hc span hsp
  split at h
  · rename_i hn; rw [hn] at hheld0; cases hheld0
  rename_i held hheld
  rw [hheld] at hheld0
  cases hheld0
  ok_simp h
  obtain ⟨bytes, hbytes, o, ho, s1, h1, s2, h2, h⟩ := h
  subst h
  simp only [lift, ok_eq_ok] at hlen
  have hlenv : len.val = span.«end».val - span.start.val := by
    rw [← hlen]; exact usize_saturating_sub_val _ _
  have hcv : count.val ≤ len.val := by
    split at hcount
    · ok_simp hcount; subst hcount; omega
    · rename_i hnl
      ok_simp hcount; subst hcount
      have := (UScalar.lt_equiv len space).not.mp hnl
      omega
  have hcutv := uadd_ok hcut
  have hbl : olen bytes = cut.val - span.start.val :=
    octets_part aR cB _ span.start cut (by omega) (by omega) bytes hbytes
  unfold rules.Http1.active at h1
  ok_simp h1; subst h1
  have hocar : (∀ sp', o = some sp' → sp'.start.val ≤ sp'.«end».val ∧
      sp'.«end».val = span.«end».val ∧ span.start.val ≤ sp'.start.val) ∧
      cut.val - span.start.val + spanLen o = span.«end».val - span.start.val := by
    by_cases hlt : cut < span.«end»
    · have := (UScalar.lt_equiv _ _).mp hlt
      simp only [hlt, ↓reduceIte, ok_eq_ok] at ho
      subst ho
      refine ⟨fun sp' e => ?_, ?_⟩
      · cases e; refine ⟨?_, rfl, ?_⟩ <;> simp only <;> omega
      · simp only [spanLen]; omega
    · have := (UScalar.lt_equiv _ _).not.mp hlt
      simp only [hlt, ↓reduceIte, ok_eq_ok] at ho
      subst ho
      exact ⟨fun sp' e => (by cases e), (by simp only [spanLen]; omega)⟩
  obtain ⟨hc2, hrd2, hcn2⟩ := emit_spec aR aM cB hH kK cC _ _ s2 h2
  have hlen_s : carryLen s = span.«end».val - span.start.val := by
    rw [carryLen_eq, hsp]; rfl
  rcases hc2 with ⟨c, hlt⟩ | ⟨c, hge⟩
  · have hcar : s2.carry = o := c.carry
    refine ⟨c.config, c.server, c.segment, c.decoder, c.reading, c.below, hrd2, hcn2,
      Or.inr (Or.inr ⟨hd', span, hsp, fun sp' e => hocar.1 sp' (hcar ▸ e), Or.inl ⟨hlt, bytes,
        c.user, ?_⟩⟩)⟩
    rw [hlen_s, hbl, ← hocar.2, carryLen_eq, hcar]
  · have hcar : s2.carry = o := c.carry
    exact ⟨c.config, c.server, c.segment, c.decoder, c.reading, c.below, hrd2, hcn2,
      Or.inr (Or.inr ⟨hd', span, hsp, fun sp' e => hocar.1 sp' (hcar ▸ e), Or.inr ⟨hge, c.user⟩⟩)⟩

#print axioms finish_receive_spec
#print axioms receive_end_spec
#print axioms fail_body_spec
#print axioms body_failure_spec
#print axioms body_eof_spec
#print axioms close_body_eof_spec
#print axioms close_body_broken_spec
#print axioms server_eof_spec
#print axioms paused_eof_spec
#print axioms discard_eof_spec
#print axioms server_rejected_spec
#print axioms server_head_spec
#print axioms receive_data_spec

end Http1EngineLengthBody
