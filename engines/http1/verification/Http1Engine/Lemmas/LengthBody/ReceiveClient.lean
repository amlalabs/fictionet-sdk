module
public import Http1Engine.Lemmas.LengthBody.ReceiveServer
public import Http1Engine.Lemmas.LengthBody.Commands
@[expose] public section

/-! # The rules that read (client side): what each keeps, moves and queues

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



/-! ## Kept fields and queued events -/

theorem cl_fr_refl (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Fr s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cl_fr_trans {s s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h1 : Fr s s1) (h2 : Fr s1 s2) : Fr s s2 := by
  obtain ⟨a1, b1, c1, d1, e1, f1, g1⟩ := h1
  obtain ⟨a2, b2, c2, d2, e2, f2, g2⟩ := h2
  exact ⟨a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1, e2.trans e1, f2.trans f1,
    g2.trans g1⟩

theorem cl_calm_fr {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {es : List (Event B)}
    (h : Calm s s' es) : Fr s s' :=
  ⟨h.config, h.server, h.carry, h.segment, h.decoder, h.reading, h.below⟩

/-- A call kept the fields `Fr` names and queued only events meeting `P`. -/
def ClQs (P : Event B → Prop) (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop :=
  Fr s s' ∧ ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, P e

theorem ClQs.refl (P : Event B → Prop) (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    ClQs P s s :=
  ⟨cl_fr_refl s, [], Pushed.refl _, by simp⟩

theorem ClQs.trans {P : Event B → Prop} {s s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h1 : ClQs P s s1) (h2 : ClQs P s1 s2) : ClQs P s s2 := by
  obtain ⟨f1, e1, p1, b1⟩ := h1
  obtain ⟨f2, e2, p2, b2⟩ := h2
  refine ⟨cl_fr_trans f1 f2, e1 ++ e2, p1.trans p2, ?_⟩
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact b1 e h
  · exact b2 e h

theorem ClQs.mono {P P' : Event B → Prop} {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h : ClQs P s s') (w : ∀ e, P e → P' e) : ClQs P' s s' :=
  ⟨h.1, h.2.choose, h.2.choose_spec.1, fun e he => w e (h.2.choose_spec.2 e he)⟩

theorem Quiet.clqs {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} (h : Quiet s s') :
    ClQs Benign s s' := by
  obtain ⟨es, c, b⟩ := h
  exact ⟨cl_calm_fr c, es, c.user, b⟩

/-- A record update that keeps the fields `Fr` names and the application queue. -/
theorem ClQs.same {P : Event B → Prop} {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (hf : Fr s s') (hu : s'.user = s.user) : ClQs P s s' :=
  ⟨hf, [], hu ▸ Pushed.refl _, by simp⟩

theorem cl_benign_nohead {e : Event B} (hb : Benign e) : ∀ m, ¬ HeadOf m e := by
  intro m hh
  cases e <;> simp_all [HeadOf, Benign]

/-- A push onto a full queue queues nothing. -/
theorem Pushed.cl_full {T : Type _} {N : Usize} {q q' : fictionet_core.queue.Queue T N}
    {es : List T} (h : Pushed q q' es) (hf : N.val ≤ q.len.val) : es = [] := by
  rcases h.fits with h | ⟨-, h⟩
  · exact h
  · cases es with
    | nil => rfl
    | cons e es => simp at h; omega

/-! ## The end of the stream and the calls that close -/

theorem cl_client_eof_loop_spec :
    ∀ (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (number : U64) (left : Usize),
      Ok (rules.Http1.client_eof_loop aR aM cB hH kK cC s number left) fun s' =>
        s'.read = s.read ∧
        ClQs (fun e => Benign e ∨ ∃ k, e = Event.Error k Error.Incomplete) s s' := by
  apply rules.Http1.client_eof_loop.fixpoint_induct aR aM cB hH kK cC
    (motive := fun f => ∀ s number left, Ok (f s number left) fun s' =>
        s'.read = s.read ∧
        ClQs (fun e => Benign e ∨ ∃ k, e = Event.Error k Error.Incomplete) s s')
  · exact Ok.admissible3 (fun s _ _ s' => s'.read = s.read ∧
        ClQs (fun e => Benign e ∨ ∃ k, e = Event.Error k Error.Incomplete) s s')
  · intro f ih s number left s' h
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨s1, h1, n1, -, l1, -, h⟩ := h
      obtain ⟨hc, hr, -⟩ := emit_spec aR aM cB hH kK cC s _ s1 h1
      have q1 : ClQs (fun e => Benign e ∨ ∃ k, e = Event.Error k Error.Incomplete) s s1 := by
        rcases hc with ⟨c, -⟩ | ⟨c, -⟩
        · exact ⟨cl_calm_fr c, _, c.user, by simp⟩
        · exact ⟨cl_calm_fr c, _, c.user, by simp⟩
      obtain ⟨hr2, q2⟩ := ih _ _ _ s' h
      exact ⟨hr2.trans hr, q1.trans q2⟩
    · ok_simp h; subst h; exact ⟨rfl, ClQs.refl _ _⟩

/-- `clientEof`: the requests still waiting are reported incomplete, then
the client closes. -/
theorem client_eof_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.client_eof aR aM cB hH kK cC s) fun s' =>
      Fr s s' ∧ s'.read = Read.Ended ∧
      ∃ es, Pushed s.user s'.user es ∧
        ∀ e ∈ es, Benign e ∨ ∃ k, e = Event.Error k Error.Incomplete := by
  unfold rules.Http1.client_eof
  intro s' h
  ok_simp h
  obtain ⟨number, -, left, -, s1, h1, h⟩ := h
  obtain ⟨-, q1⟩ := cl_client_eof_loop_spec aR aM cB hH kK cC _ _ _ s1 h1
  obtain ⟨q2, hr, -⟩ := close_quiet aR aM cB hH kK cC s1 s' h
  have q0 : ClQs (fun e => Benign e ∨ ∃ k, e = Event.Error k Error.Incomplete) s
      { s with connection := { s.connection with peer_ended := true } } :=
    ClQs.same (cl_fr_refl s) rfl
  obtain ⟨f, es, p, b⟩ := q0.trans (q1.trans (q2.clqs.mono fun e he => Or.inl he))
  exact ⟨f, hr, es, p, b⟩

theorem client_rejected_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (framing : Option fictionet_proto_http1.http1.head.FramingError) :
    Ok (rules.Http1.client_rejected aR aM cB hH kK cC s framing) fun s' =>
      Fr s s' ∧ s'.read = Read.Ended ∧ ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, Benign e := by
  unfold rules.Http1.client_rejected
  intro s' h
  ok_simp h
  obtain ⟨i, -, s1, h1, h⟩ := h
  have q1 : Quiet s s1 := by
    split at h1
    · ok_simp h1
      obtain ⟨i1, -, e, he, h1⟩ := h1
      have hb : Benign (Event.Error i1 e : Event B) := by
        unfold rules.response_error at he
        split at he
        · ok_simp he; subst he; simp [Benign]
        · split at he <;> (ok_simp he; subst he; simp [Benign])
      exact (emit_quiet aR aM cB hH kK cC s _ hb s1 h1).1
    · ok_simp h1; subst h1; exact Quiet.refl _
  obtain ⟨q2, hr, -⟩ := close_quiet aR aM cB hH kK cC s1 s' h
  obtain ⟨f, es, p, b⟩ := (q1.trans q2).clqs
  exact ⟨f, hr, es, p, b⟩

theorem extra_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.extra aR aM cB hH kK cC s) fun s' =>
      Fr s s' ∧ s'.read = Read.Ended ∧ ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, Benign e := by
  unfold rules.Http1.extra
  intro s' h
  obtain ⟨q, hr, -⟩ := close_quiet aR aM cB hH kK cC s s' h
  obtain ⟨f, es, p, b⟩ := q.clqs
  exact ⟨f, hr, es, p, b⟩

theorem gave_up_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.gave_up aR aM cB hH kK cC s) fun s' =>
      Fr s s' ∧ (s'.read = s.read ∧ Pushed s.user s'.user [] ∨
        (s'.read = Read.Discard ∨ s'.read = Read.Ended) ∧
        ∃ es, Pushed s.user s'.user es ∧ NoHead es) := by
  unfold rules.Http1.gave_up
  intro s' h
  split at h
  · ok_simp h; subst h
    exact ⟨cl_fr_refl s, Or.inl ⟨rfl, Pushed.refl _⟩⟩
  · split at h
    · obtain ⟨f, hr, es, p, b⟩ := client_rejected_spec aR aM cB hH kK cC s none s' h
      exact ⟨f, Or.inr ⟨Or.inr hr, es, p, fun e he => cl_benign_nohead (b e he)⟩⟩
    · rename_i rd _
      obtain ⟨f, hr, a, b, c, p, hac, hb, -⟩ :=
        fail_body_spec aR aM cB hH kK cC s rd _ _ s' h
      refine ⟨f, Or.inr ⟨hr, _, p, ?_⟩⟩
      intro e he m hh
      simp only [List.mem_append] at he
      rcases he with (he | he) | he
      · exact cl_benign_nohead (hac e (List.mem_append_left _ he)) m hh
      · rcases hb with rfl | rfl
        · simp at he
        · simp at he; subst he; simp [HeadOf] at hh
      · exact cl_benign_nohead (hac e (List.mem_append_right _ he)) m hh
    all_goals (ok_simp h; subst h; exact ⟨cl_fr_refl s, Or.inl ⟨rfl, Pushed.refl _⟩⟩)


/-! ## The calls a response head makes -/

theorem cl_stop_body_still (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.stop_body aR aM cB hH kK cC s) (Still s) := by
  unfold rules.Http1.stop_body
  intro s' h
  ok_simp h
  obtain ⟨s1, h1, h⟩ := h
  have q1 := cancel_requests_quiet aR aM cB hH kK cC s s1 h1
  split at h
  · ok_simp h; subst h; exact q1
  · ok_simp h
    obtain ⟨s2, h2, h⟩ := h
    have q2 := send_quiet aR aM cB hH kK cC _ _ s2 h2
    have q3 := emit_quiet aR aM cB hH kK cC _ _ (by simp [Benign]) s' h
    exact q1.trans ((Still.trans (by still_rfl) q2).trans q3)
  · ok_simp h; subst h; exact q1

/-- `clientInterim`: an interim response; no head is queued, and `read`
stays unless the connection closes. -/
theorem cl_client_interim_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (status : U16)
    (modern close faulty : Bool) (after : fictionet_proto_http1.http1.head.After) :
    Ok (rules.Http1.client_interim aR aM cB hH kK cC s status modern close faulty after) fun s' =>
      (s'.read = s.read ∨ s'.read = Read.Ended) ∧ ClQs (fun e => ∀ m, ¬ HeadOf m e) s s' := by
  unfold rules.Http1.client_interim
  intro s' h
  ok_simp h
  obtain ⟨ends, -, number, -, s1, h1, s2, h2, r, -, i, -, s3, h3, h⟩ := h
  have q1 : Still s s1 := by
    split at h1
    · split at h1
      · ok_simp h1; subst h1; exact Still.refl _
      · split at h1
        · exact Still.trans (by still_rfl)
            (emit_quiet aR aM cB hH kK cC _ _ (by simp [Benign]) s1 h1)
        · ok_simp h1; subst h1; exact Still.refl _
      · ok_simp h1; subst h1; exact Still.refl _
    · ok_simp h1; subst h1; exact Still.refl _
  have q2 := active_quiet aR aM cB hH kK cC s1 s2 h2
  have q3 := emit_quiet aR aM cB hH kK cC _ _ (by simp [Benign]) s3 h3
  have q13 : Quiet s s3 :=
    q1.1.trans (q2.1.trans (Quiet.trans (by quiet_rfl) q3.1))
  have r13 : s3.read = s.read := q3.2.1.trans (q2.2.1.trans q1.2.1)
  have n13 : ClQs (fun e => ∀ m, ¬ HeadOf m e) s s3 :=
    q13.clqs.mono fun e he => cl_benign_nohead he
  split at h
  · ok_simp h
    obtain ⟨s4, h4, h⟩ := h
    obtain ⟨hc, -, -⟩ := emit_spec aR aM cB hH kK cC _ _ s4 h4
    have n4 : ClQs (fun e => ∀ m, ¬ HeadOf m e)
        { s3 with history := { s3.history with last_complete_closed := close } } s4 := by
      rcases hc with ⟨c, -⟩ | ⟨c, -⟩
      · refine ⟨cl_calm_fr c, _, c.user, ?_⟩
        simp [HeadOf]
      · exact ⟨cl_calm_fr c, _, c.user, by simp⟩
    replace n4 := ClQs.trans (ClQs.same (cl_fr_refl _) rfl) n4
    obtain ⟨q5, hr, -⟩ := close_quiet aR aM cB hH kK cC s4 s' h
    exact ⟨Or.inr hr, n13.trans (n4.trans (q5.clqs.mono fun e he => cl_benign_nohead he))⟩
  · ok_simp h; subst h
    exact ⟨Or.inl r13, n13⟩

theorem cl_client_upgrade_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.client_upgrade aR aM cB hH kK cC s) fun s' =>
      s'.read = Read.Paused ∧ ClQs Benign s s' := by
  unfold rules.Http1.client_upgrade
  intro s' h
  ok_simp h
  obtain ⟨number, -, r, -, s1, h1, s2, h2, w, b, hw, h⟩ := h
  have q0 : Still s { s with rules := r } := by still_rfl
  have q1 := q0.trans (drop_oldest_quiet aR aM cB hH kK cC _ s1 h1)
  have q2 := emit_quiet aR aM cB hH kK cC _ _ (by simp [Benign]) s2 h2
  have q12 : ClQs Benign s s2 := (q1.trans q2).1.clqs
  split at h
  · obtain ⟨q3, hr, -⟩ := hand_over_quiet aR aM cB hH kK cC _ _ s' h
    exact ⟨hr, q12.trans (ClQs.trans (ClQs.same (cl_fr_refl _) rfl) q3.clqs)⟩
  · ok_simp h; subst h
    exact ⟨rfl, q12.trans (ClQs.same (cl_fr_refl _) rfl)⟩

theorem cl_client_invalid_upgrade_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.client_invalid_upgrade aR aM cB hH kK cC s) fun s' =>
      s'.read = Read.Ended ∧ ClQs Benign s s' := by
  unfold rules.Http1.client_invalid_upgrade
  intro s' h
  ok_simp h
  obtain ⟨i, -, s1, h1, h⟩ := h
  have q1 := emit_quiet aR aM cB hH kK cC _ _ (by simp [Benign]) s1 h1
  obtain ⟨q2, hr, -⟩ := close_quiet aR aM cB hH kK cC s1 s' h
  exact ⟨hr, (q1.1.trans q2).clqs⟩

theorem cl_client_tunnel_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (status : U16) :
    Ok (rules.Http1.client_tunnel aR aM cB hH kK cC s status) fun s' =>
      s'.read = Read.Paused ∧ ClQs (fun e => ∀ m, HeadOf m e → m = s.rules.first) s s' := by
  unfold rules.Http1.client_tunnel
  intro s' h
  ok_simp h
  obtain ⟨number, hnum, r, -, s1, h1, s2, h2, h⟩ := h
  simp only [connection.Rules.impl.first, ok_eq_ok] at hnum
  subst hnum
  have q0 : Still s { s with rules := r } := by still_rfl
  have q1 := q0.trans (drop_oldest_quiet aR aM cB hH kK cC _ s1 h1)
  obtain ⟨hc, hr2, -⟩ := emit_spec aR aM cB hH kK cC _ _ s2 h2
  have n2 : ClQs (fun e => ∀ m, HeadOf m e → m = s.rules.first) { s1 with read := Read.Paused } s2 := by
    rcases hc with ⟨c, -⟩ | ⟨c, -⟩
    · refine ⟨cl_calm_fr c, _, c.user, ?_⟩
      simp only [List.mem_singleton]
      rintro e rfl m hm
      simp only [HeadOf] at hm
      exact hm.symm
    · exact ⟨cl_calm_fr c, _, c.user, by simp⟩
  obtain ⟨q3, hr, -⟩ := hand_over_quiet aR aM cB hH kK cC _ _ s' h
  refine ⟨hr.trans hr2, ?_⟩
  have m1 : ClQs (fun e => ∀ m, HeadOf m e → m = s.rules.first) s s1 :=
    q1.1.clqs.mono fun e he m hm => absurd hm (cl_benign_nohead he m)
  exact m1.trans ((ClQs.same (cl_fr_refl _) rfl).trans (n2.trans
    (q3.clqs.mono fun e he m hm => absurd hm (cl_benign_nohead he m))))



theorem cl_empty_body {kind : fictionet_proto_http1.http1.head.BodyKind} {b : Bool}
    (h : rules.empty_body kind = ok b) :
    (b = true ↔ (kind = .None ∨ kind = .Length 0#u64)) := by
  cases kind <;> (simp only [rules.empty_body, ok_eq_ok] at h; subst h; simp)

theorem cl_client_final_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (exchange : connection.Info)
    (status : U16) (kind : fictionet_proto_http1.http1.head.BodyKind)
    (modern closes explicit : Bool) :
    Ok (rules.Http1.client_final aR aM cB hH kK cC s exchange status kind modern closes explicit)
      fun s' =>
        Fr s s' ∧ ∃ a eff b, Pushed s.user s'.user (a ++ b) ∧ (∀ e ∈ a, Benign e) ∧
          (b = [] ∨ ∃ b', b = Event.ResponseHead s.rules.first status eff :: b' ∧
            ∀ e ∈ b', Benign e ∨ e = Event.EndMessage s.rules.first 0#usize) ∧
          ((kind = .None ∨ kind = .Length 0#u64) → ∀ r, s'.read ≠ Read.Body r) ∧
          (¬ (kind = .None ∨ kind = .Length 0#u64) →
            (∀ e ∈ b, ∀ t, e ≠ Event.EndMessage s.rules.first t) ∧
            ∃ rd, s'.read = Read.Body rd ∧ rd.number = s.rules.first ∧
              (rd.to_close = true ↔ kind = .UntilClose) ∧ rd.discard = false) := by
  unfold rules.Http1.client_final
  intro s' h
  ok_simp h
  obtain ⟨number, hnum, to_close, hto, r, -, s1, h1, s2, h2, s3, h3, i, -, s4, h4, s5, h5, b, hb, h⟩ :=
    h
  simp only [connection.Rules.impl.first, ok_eq_ok] at hnum
  subst hnum
  have hto' : to_close = true ↔ kind = .UntilClose := by
    cases kind <;> (simp only [ok_eq_ok] at hto; subst hto; simp)
  have hbk := cl_empty_body hb
  -- before the head: benign events only
  have q0 : Still s { s with rules := r } := by still_rfl
  have q1 := q0.trans (drop_oldest_quiet aR aM cB hH kK cC _ s1 h1)
  have q2 := active_quiet aR aM cB hH kK cC _ s2 h2
  have q3 : Still s2 s3 := by
    split at h3
    · exact cl_stop_body_still aR aM cB hH kK cC s2 s3 h3
    · ok_simp h3; subst h3; exact Still.refl _
  obtain ⟨f3, a, pa, ba⟩ := (q1.1.trans (Quiet.trans (by quiet_rfl) (q2.1.trans q3.1))).clqs
  -- the head
  obtain ⟨hc4, -, -⟩ := emit_spec aR aM cB hH kK cC s3 _ s4 h4
  obtain ⟨c4, k4, hc4⟩ : ∃ c4, Calm s3 s4 c4 ∧
      (c4 = [Event.ResponseHead s.rules.first status i] ∨ (c4 = [] ∧ USER.val ≤ s3.user.len.val)) := by
    rcases hc4 with ⟨c, -⟩ | ⟨c, hl⟩
    · exact ⟨_, c, Or.inl rfl⟩
    · exact ⟨_, c, Or.inr ⟨rfl, hl⟩⟩
  -- `RepeatWithoutExpect`
  obtain ⟨c5, k5, b5, n5⟩ : ∃ c5, Calm s4 s5 c5 ∧ (∀ e ∈ c5, Benign e) ∧
      (USER.val ≤ s4.user.len.val → c5 = []) := by
    split at h5
    · obtain ⟨hc, -, -⟩ := emit_spec aR aM cB hH kK cC s4 _ s5 h5
      rcases hc with ⟨c, hl⟩ | ⟨c, -⟩
      · exact ⟨_, c, by simp [Benign], fun h => by omega⟩
      · exact ⟨_, c, by simp, fun _ => rfl⟩
    · ok_simp h5; subst h5; exact ⟨[], Calm.refl _, by simp, fun _ => rfl⟩
  -- the end of the message, or the body opened
  obtain ⟨c6, f6, p6, b6, e6, n6⟩ : ∃ c6, Fr s5 s' ∧ Pushed s5.user s'.user c6 ∧
      (∀ e ∈ c6, Benign e ∨ e = Event.EndMessage s.rules.first 0#usize) ∧
      (b = true → ∀ r, s'.read ≠ Read.Body r) ∧
      (b = false → c6 = [] ∧ ∃ rd, s'.read = Read.Body rd ∧ rd.number = s.rules.first ∧
        (rd.to_close = true ↔ kind = .UntilClose) ∧ rd.discard = false) := by
    split at h
    · rename_i hbt
      obtain ⟨f, hr, es0, es1, p, b1, h0, -⟩ :=
        finish_receive_spec aR aM cB hH kK cC s5 _ _ s' h
      refine ⟨es0 ++ es1, f, p, ?_, fun _ => hr, fun hf => by simp_all⟩
      intro e he
      rcases List.mem_append.mp he with he | he
      · rcases h0 with rfl | ⟨-, rfl⟩
        · simp at he
        · simp at he; exact Or.inr he
      · exact Or.inl (b1 e he)
    · ok_simp h; subst h
      refine ⟨[], cl_fr_refl _, Pushed.refl _, by simp, fun hbt => by simp_all, fun _ =>
        ⟨rfl, _, rfl, rfl, hto', rfl⟩⟩
  refine ⟨cl_fr_trans f3 (cl_fr_trans (cl_calm_fr k4) (cl_fr_trans (cl_calm_fr k5) f6)),
    a, i, c4 ++ c5 ++ c6, ?_, ba, ?_, ?_, ?_⟩
  · have := pa.trans (k4.user.trans (k5.user.trans p6))
    simpa [List.append_assoc] using this
  · rcases hc4 with rfl | ⟨rfl, hl⟩
    · exact Or.inr ⟨c5 ++ c6, rfl, fun e he => by
        rcases List.mem_append.mp he with he | he
        · exact Or.inl (b5 e he)
        · exact b6 e he⟩
    · left
      have e4 := k4.user.nil
      have hc5 := n5 (by rw [e4]; exact hl)
      subst hc5
      have e5 := k5.user.nil
      have hc6 := p6.cl_full (by rw [e5, e4]; exact hl)
      subst hc6
      rfl
  · intro hk; exact e6 (hbk.mpr hk)
  · intro hk
    have hbf : b = false := by
      cases b
      · rfl
      · exact absurd (hbk.mp rfl) hk
    obtain ⟨hc6, hrd⟩ := n6 hbf
    subst hc6
    refine ⟨?_, hrd⟩
    intro e he t het
    subst het
    simp only [List.append_nil, List.mem_append] at he
    rcases he with he | he
    · rcases hc4 with rfl | ⟨rfl, -⟩
      · simp at he
      · simp at he
    · exact b5 _ he

theorem cl_interim_test {st : U16} {b : Bool}
    (h : (if 100#u16 ≤ st then (if st ≤ 199#u16 then ok true else ok false) else ok false) = ok b) :
    (b = true ↔ (100 ≤ st.val ∧ st.val ≤ 199)) := by
  have e1 : (100#u16 ≤ st) ↔ 100 ≤ st.val := by simp [UScalar.le_equiv]
  have e2 : (st ≤ 199#u16) ↔ st.val ≤ 199 := by simp [UScalar.le_equiv]
  split at h
  · rename_i h1
    split at h
    · rename_i h2; ok_simp h; subst h; simp only [true_iff]; exact ⟨e1.mp h1, e2.mp h2⟩
    · rename_i h2; ok_simp h; subst h; simp only [Bool.false_eq_true, false_iff, not_and]
      intro _ h3; exact h2 (e2.mpr h3)
  · rename_i h1; ok_simp h; subst h; simp only [Bool.false_eq_true, false_iff, not_and]
    intro h3; exact absurd (e1.mpr h3) h1

/-- The rule for a response head (`response_head`): the branches the reading
cares about. `st` and `k` are the status and the body kind the decoder read. -/
theorem response_head_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.response_head aR aM cB hH kK cC s) fun s' =>
      Fr s s' ∧
      (let st := s.decoder.response.status
       let k := s.decoder.response.kind
       -- no exchange waits for a response: nothing happens
       (s'.read = s.read ∧ Pushed s.user s'.user []) ∨
       -- 1xx (101 included): no head, `read` stays or the connection closes
       (100 ≤ st.val ∧ st.val ≤ 199 ∧ (s'.read = s.read ∨ s'.read = Read.Paused ∨
          s'.read = Read.Ended) ∧ ∃ es, Pushed s.user s'.user es ∧ NoHead es) ∨
       -- a tunnel
       (k = .Tunnel ∧ s'.read = Read.Paused ∧ ∃ es, Pushed s.user s'.user es ∧
          ∀ e ∈ es, ∀ m, HeadOf m e → m = s.rules.first) ∨
       -- the final response to the oldest request
       (k ≠ .Tunnel ∧ ¬ (100 ≤ st.val ∧ st.val ≤ 199) ∧
        ∃ a eff b, Pushed s.user s'.user (a ++ b) ∧ (∀ e ∈ a, Benign e) ∧
          (b = [] ∨ ∃ b', b = Event.ResponseHead s.rules.first st eff :: b' ∧
            ∀ e ∈ b', Benign e ∨ e = Event.EndMessage s.rules.first 0#usize) ∧
          ((k = .None ∨ k = .Length 0#u64) → ∀ r, s'.read ≠ Read.Body r) ∧
          (¬ (k = .None ∨ k = .Length 0#u64) →
            (∀ e ∈ b, ∀ t, e ≠ Event.EndMessage s.rules.first t) ∧
            ∃ rd, s'.read = Read.Body rd ∧ rd.number = s.rules.first ∧
              (rd.to_close = true ↔ k = .UntilClose) ∧ rd.discard = false))) := by
  unfold rules.Http1.response_head
  intro s' h
  ok_simp h
  obtain ⟨head, hhead, o, -, h⟩ := h
  simp only [fictionet_proto_http1.http1.decoder.Decoder.response_head, ok_eq_ok] at hhead
  subst hhead
  dsimp only
  split at h
  · ok_simp h; subst h; exact ⟨cl_fr_refl s, Or.inl ⟨rfl, Pushed.refl _⟩⟩
  · rename_i exchange
    ok_simp h
    obtain ⟨modern, -, faulty, -, h⟩ := h
    split at h
    · rename_i h101
      have hst : s.decoder.response.status.val = 101 := by rw [h101]; rfl
      ok_simp h
      obtain ⟨b, -, h⟩ := h
      split at h
      · obtain ⟨hr, f, es, p, be⟩ := cl_client_upgrade_spec aR aM cB hH kK cC s s' h
        exact ⟨f, Or.inr (Or.inl ⟨by omega, by omega, Or.inr (Or.inl hr), es, p,
          fun e he => cl_benign_nohead (be e he)⟩)⟩
      · obtain ⟨hr, f, es, p, be⟩ := cl_client_invalid_upgrade_spec aR aM cB hH kK cC s s' h
        exact ⟨f, Or.inr (Or.inl ⟨by omega, by omega, Or.inr (Or.inr hr), es, p,
          fun e he => cl_benign_nohead (be e he)⟩)⟩
    · ok_simp h
      obtain ⟨b, hb, h⟩ := h
      have hbi := cl_interim_test hb
      split at h
      · rename_i hbt
        obtain ⟨h1, h2⟩ := hbi.mp hbt
        obtain ⟨hr, f, es, p, be⟩ := cl_client_interim_spec aR aM cB hH kK cC s _ _ _ _ _ s' h
        refine ⟨f, Or.inr (Or.inl ⟨h1, h2, ?_, es, p, be⟩)⟩
        rcases hr with hr | hr
        · exact Or.inl hr
        · exact Or.inr (Or.inr hr)
      · rename_i hbf
        have hni : ¬ (100 ≤ s.decoder.response.status.val ∧ s.decoder.response.status.val ≤ 199) :=
          fun hh => hbf (hbi.mpr hh)
        ok_simp h
        obtain ⟨bk, b1, hbk, h⟩ := h
        have hk : bk = s.decoder.response.kind ∧
            (b1 = true ↔ s.decoder.response.kind = .Tunnel) := by
          split at hbk <;>
            (rename_i hkd; ok_simp hbk; simp only [Prod.mk.injEq] at hbk
             obtain ⟨rfl, rfl⟩ := hbk; simp [hkd])
        obtain ⟨rfl, hkt⟩ := hk
        split at h
        · rename_i hb1
          obtain ⟨hr, f, es, p, be⟩ := cl_client_tunnel_spec aR aM cB hH kK cC s _ s' h
          exact ⟨f, Or.inr (Or.inr (Or.inl ⟨hkt.mp hb1, hr, es, p, be⟩))⟩
        · rename_i hb1
          ok_simp h
          obtain ⟨b2, -, h⟩ := h
          obtain ⟨f, rest⟩ := cl_client_final_spec aR aM cB hH kK cC s _ _ _ _ _ _ s' h
          exact ⟨f, Or.inr (Or.inr (Or.inr ⟨fun ht => hb1 (hkt.mpr ht), hni, rest⟩))⟩

/-- `response_head` on a client: the statement of `response_head_spec` for
a state with `server = false`; `response_head_spec` holds on every state. -/
theorem cl_response_head_client_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (_hs : s.server = false) :
    Ok (rules.Http1.response_head aR aM cB hH kK cC s) fun s' =>
      Fr s s' ∧
      (let st := s.decoder.response.status
       let k := s.decoder.response.kind
       (s'.read = s.read ∧ Pushed s.user s'.user []) ∨
       (100 ≤ st.val ∧ st.val ≤ 199 ∧ (s'.read = s.read ∨ s'.read = Read.Paused ∨
          s'.read = Read.Ended) ∧ ∃ es, Pushed s.user s'.user es ∧ NoHead es) ∨
       (k = .Tunnel ∧ s'.read = Read.Paused ∧ ∃ es, Pushed s.user s'.user es ∧
          ∀ e ∈ es, ∀ m, HeadOf m e → m = s.rules.first) ∨
       (k ≠ .Tunnel ∧ ¬ (100 ≤ st.val ∧ st.val ≤ 199) ∧
        ∃ a eff b, Pushed s.user s'.user (a ++ b) ∧ (∀ e ∈ a, Benign e) ∧
          (b = [] ∨ ∃ b', b = Event.ResponseHead s.rules.first st eff :: b' ∧
            ∀ e ∈ b', Benign e ∨ e = Event.EndMessage s.rules.first 0#usize) ∧
          ((k = .None ∨ k = .Length 0#u64) → ∀ r, s'.read ≠ Read.Body r) ∧
          (¬ (k = .None ∨ k = .Length 0#u64) →
            (∀ e ∈ b, ∀ t, e ≠ Event.EndMessage s.rules.first t) ∧
            ∃ rd, s'.read = Read.Body rd ∧ rd.number = s.rules.first ∧
              (rd.to_close = true ↔ k = .UntilClose) ∧ rd.discard = false))) :=
  fun s' h => response_head_spec aR aM cB hH kK cC s s' h

end Http1EngineLengthBody

#print axioms Http1EngineLengthBody.client_eof_spec
#print axioms Http1EngineLengthBody.client_rejected_spec
#print axioms Http1EngineLengthBody.extra_spec
#print axioms Http1EngineLengthBody.gave_up_spec
#print axioms Http1EngineLengthBody.response_head_spec
#print axioms Http1EngineLengthBody.cl_response_head_client_spec
