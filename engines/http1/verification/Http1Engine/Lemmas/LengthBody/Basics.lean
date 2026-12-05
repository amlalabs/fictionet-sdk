module
public import Http1Engine.Lemmas.LengthBody.Frame
@[expose] public section

/-! # The queues, and the calls that only queue

`push_ok`: what `Queue.push` did when it returned. `emit_calm`: `emit`
queues its event, or nothing when the application queue is full. `send`,
`active`, `unpark`, `time`: quiet. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineLengthBody

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

theorem usub_ok {ty : UScalarTy} {x y z : UScalar ty} (h : x - y = ok z) :
    y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have e := UScalar.sub_equiv x y
  rw [h, Result.match.ok] at e
  exact ⟨e.1, by omega⟩

theorem uadd_ok {ty : UScalarTy} {x y z : UScalar ty} (h : x + y = ok z) :
    z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  rw [h, Result.match.ok] at e
  exact e.2.1

/-- `push` on a full queue hands the item back; otherwise it puts the item
in the slot after the newest. -/
theorem push_ok {T : Type _} {N : Usize} (q : fictionet_core.queue.Queue T N) (item : T) :
    Ok (fictionet_core.queue.Queue.push q item) fun r =>
      (N.val ≤ q.len.val ∧ r.1 = .Err item ∧ r.2 = q) ∨
      (q.len.val < N.val ∧ r.1 = .Ok () ∧ Pushed q r.2 [item]) := by
  unfold fictionet_core.queue.Queue.push
  by_cases hfull : q.len ≥ N
  · simp only [hfull, ↓reduceIte, Ok.ret]
    exact Or.inl ⟨(UScalar.le_equiv _ _).mp hfull, trivial, trivial⟩
  · have hlt : q.len.val < N.val := by
      have := (UScalar.le_equiv N q.len).not.mp hfull; omega
    simp only [hfull, ↓reduceIte]
    intro r hr
    simp only [bind_eq_ok, Prod.exists, uncurry_apply_pair] at hr
    obtain ⟨room, hroom, at_, hat, u, hu, o, back, hidx, a1, hupd, i, hi, hr⟩ := hr
    obtain ⟨hhead, hroomv⟩ := usub_ok hroom
    have hatv : at_.val = qpos N.val q.head.val q.len.val := by
      unfold qpos
      split at hat
      · rename_i hlr
        have := (UScalar.lt_equiv _ _).mp hlr
        have := uadd_ok hat; split <;> omega
      · rename_i hlr
        have := (UScalar.lt_equiv _ _).not.mp hlr
        have := usub_ok hat; split <;> omega
    have hil := uadd_ok hi
    unfold Array.index_mut_usize Array.index_usize at hidx
    simp only [bind_tc_eq_ok] at hidx
    obtain ⟨x, hx, hidx⟩ := hidx
    have hxl : at_.val < q.slots.val.length := by
      split at hx
      · simp at hx
      · rename_i y hy
        simp [getElem?_def] at hy
        have := q.slots.property
        obtain ⟨h1, _⟩ := hy
        omega
    simp only [ok_eq_ok, Prod.mk.injEq] at hidx
    obtain ⟨rfl, rfl⟩ := hidx
    unfold Array.update at hupd
    split at hupd
    · simp at hupd
    · simp only [ok_eq_ok] at hupd
      simp only [ok_eq_ok] at hr
      subst hr
      subst hupd
      refine Or.inr ⟨hlt, rfl, ?_⟩
      refine ⟨rfl, by simp [hil], Or.inr ⟨hhead, by simp; omega⟩, ?_, ?_⟩
      · intro j hj
        simp only [List.length_singleton, Nat.lt_one_iff] at hj
        subst hj
        simp only [Nat.add_zero, ← hatv, List.getElem_singleton]
        simp only [Array.from_val, Array.set_val_eq, List.set_set]
        rw [List.getElem?_set_self (by simpa using hxl)]
      · intro i' hi'
        have hne : at_.val ≠ i' := by
          intro e; exact hi' 0 (by simp) (by rw [← e, hatv]; simp)
        simp only [Array.from_val, Array.set_val_eq, List.set_set]
        rw [List.getElem?_set_ne hne]

/-- The simp set that turns `call = ok r` into the calls it made. -/
macro "ok_simp" h:ident : tactic =>
  `(tactic| simp only [bind_tc_eq_ok, bind_eq_ok, itree_bind_eq_ok, Prod.exists, uncurry_apply_pair,
    ok_eq_ok] at $h:ident)

/-- A record update outside the reading state is quiet. -/
macro "quiet_rfl" : tactic =>
  `(tactic| exact Quiet.of_calm (Calm.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl))

/-- `emit` queues its event, or, on a full application queue, nothing. -/
theorem emit_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (ev : Event B) :
    Ok (rules.Http1.emit aR aM cB hH kK cC s ev) fun s' =>
      ((Calm s s' [ev] ∧ s.user.len.val < USER.val) ∨ (Calm s s' [] ∧ USER.val ≤ s.user.len.val)) ∧
      s'.read = s.read ∧ s'.connection = s.connection := by
  unfold rules.Http1.emit
  intro s' h
  ok_simp h
  obtain ⟨octets, -, parks, -, r, q, hpush, h⟩ := h
  have hp := push_ok s.user ev _ hpush
  split at h
  · rcases hp with ⟨-, hr, -⟩ | ⟨hlt, -, hq⟩
    · simp_all
    · ok_simp h
      obtain ⟨i, -, h⟩ := h
      split at h
      · ok_simp h
        obtain ⟨i1, -, h⟩ := h
        subst h
        exact ⟨Or.inl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ReadStep.refl _, id, hq⟩, hlt⟩, rfl, rfl⟩
      · ok_simp h
        subst h
        exact ⟨Or.inl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ReadStep.refl _, id, hq⟩, hlt⟩, rfl, rfl⟩
  · rcases hp with ⟨hge, -, hq⟩ | ⟨-, hr, -⟩
    · ok_simp h
      subst h
      simp only at hq
      subst hq
      exact ⟨Or.inr ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ReadStep.refl _, id, Pushed.refl _⟩, hge⟩,
        rfl, rfl⟩
    · simp_all

/-- The calls that change neither `read` nor the connection's status. -/
def Still (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop :=
  Quiet s s' ∧ s'.read = s.read ∧ s'.connection = s.connection

theorem Still.refl (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Still s s :=
  ⟨Quiet.refl s, rfl, rfl⟩

theorem Still.trans {s s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h1 : Still s s1) (h2 : Still s1 s2) : Still s s2 :=
  ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- A record update outside the reading state, `read` and the connection. -/
macro "still_rfl" : tactic =>
  `(tactic| exact ⟨Quiet.of_calm (Calm.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl), rfl, rfl⟩)

/-- `emit` of an event the reading does not read is quiet. -/
theorem emit_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (ev : Event B) (hb : Benign ev) :
    Ok (rules.Http1.emit aR aM cB hH kK cC s ev) (Still s) := by
  intro s' h
  obtain ⟨hc, hr, hcn⟩ := emit_spec aR aM cB hH kK cC s ev s' h
  rcases hc with ⟨c, -⟩ | ⟨c, -⟩
  · exact ⟨⟨[ev], c, by simpa using hb⟩, hr, hcn⟩
  · exact ⟨⟨[], c, by simp⟩, hr, hcn⟩

theorem send_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (w : Wire B) :
    Ok (rules.Http1.send aR aM cB hH kK cC s w) (Still s) := by
  unfold rules.Http1.send
  intro s' h
  ok_simp h
  obtain ⟨b1, -, h⟩ := h
  split at h
  · ok_simp h; subst h; still_rfl
  · ok_simp h
    obtain ⟨r, q, -, h⟩ := h
    split at h <;> (ok_simp h; subst h; still_rfl)

theorem active_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.active aR aM cB hH kK cC s) (Still s) := by
  unfold rules.Http1.active
  intro s' h; ok_simp h; subst h; still_rfl

theorem unpark_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.unpark aR aM cB hH kK cC s) (Still s) := by
  unfold rules.Http1.unpark
  intro s' h
  split at h
  · ok_simp h; obtain ⟨i, -, h⟩ := h; subst h; still_rfl
  · ok_simp h; subst h; exact Still.refl _

theorem clear_pending_loop_quiet :
    ∀ (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (row : Usize),
      Ok (rules.Http1.clear_pending_loop s row) (Still s) := by
  apply rules.Http1.clear_pending_loop.fixpoint_induct
    (motive := fun f => ∀ s row, Ok (f s row) (Still s))
  · exact Ok.admissible2 (fun s _ => Still s)
  · intro f ih s row s' h
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨r, t, -, row1, -, h⟩ := h
      refine Still.trans ?_ (ih _ _ s' h)
      still_rfl
    · ok_simp h; subst h; exact Still.refl _

theorem clear_pending_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.clear_pending aR aM cB hH kK cC s) (Still s) := by
  unfold rules.Http1.clear_pending
  exact clear_pending_loop_quiet s _

theorem cancel_requests_loop_quiet :
    ∀ (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (left : Usize),
      Ok (rules.Http1.cancel_requests_loop aR aM cB hH kK cC s left) (Still s) := by
  apply rules.Http1.cancel_requests_loop.fixpoint_induct aR aM cB hH kK cC
    (motive := fun f => ∀ s left, Ok (f s left) (Still s))
  · exact Ok.admissible2 (fun s _ => Still s)
  · intro f ih s left s' h
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨o, q, -, s1, h1, left1, -, h⟩ := h
      have q1 : Still s s1 := by
        split at h1
        · ok_simp h1; subst h1; still_rfl
        · split at h1
          · ok_simp h1; subst h1; still_rfl
          · refine Still.trans ?_ (send_quiet aR aM cB hH kK cC _ _ s1 h1)
            still_rfl
          · refine Still.trans ?_ (send_quiet aR aM cB hH kK cC _ _ s1 h1)
            still_rfl
      exact q1.trans (ih _ _ s' h)
    · ok_simp h; subst h; exact Still.refl _

theorem cancel_requests_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.cancel_requests aR aM cB hH kK cC s) (Still s) := by
  unfold rules.Http1.cancel_requests
  intro s' h
  generalize core.option.Option.take s.front = p at h
  obtain ⟨o, o1⟩ := p
  ok_simp h
  obtain ⟨o2, -, left, -, s1, h1, h⟩ := h
  have q0 : Still s { s with front := o2 } := by still_rfl
  have q1 := q0.trans (cancel_requests_loop_quiet aR aM cB hH kK cC _ _ s1 h1)
  split at h
  · ok_simp h
    obtain ⟨o3, q, -, h⟩ := h
    subst h
    exact q1.trans (by still_rfl)
  · ok_simp h; subst h
    exact q1.trans (by still_rfl)

/-- A state whose `read` and liveness a call moved the way `Calm` allows. -/
theorem quiet_read_live {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (hc : s'.config = s.config) (hs : s'.server = s.server) (hca : s'.carry = s.carry)
    (hse : s'.segment = s.segment) (hd : s'.decoder = s.decoder) (hr : s'.reading = s.reading)
    (hb : s'.below = s.below) (hrd : ReadStep s.read s'.read)
    (hl : s'.connection.live = true → s.connection.live = true) (hu : s'.user = s.user) :
    Quiet s s' :=
  ⟨[], ⟨hc, hs, hca, hse, hd, hr, hb, hrd, hl, hu ▸ Pushed.refl _⟩, by simp⟩

theorem close_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.close aR aM cB hH kK cC s) fun s' =>
      Quiet s s' ∧ s'.read = Read.Ended ∧ s'.connection.live = false := by
  unfold rules.Http1.close
  intro s' h
  ok_simp h
  obtain ⟨s1, h1, s2, h2, rl, -, s3, h3, h⟩ := h
  have q1 : Still s s1 := by
    split at h1
    · ok_simp h1; subst h1; exact Still.refl _
    · ok_simp h1
      obtain ⟨s4, h4, r, b, hm, fst, -, frm, -, i, -, i1, -, i2, -, b2, -, h1⟩ := h1
      have q4 := cancel_requests_quiet aR aM cB hH kK cC s s4 h4
      have hr : r = s4.read := by
        split at hm <;> (ok_simp hm; obtain ⟨rfl, -⟩ := hm; first | rfl | (symm; assumption))
      subst hr
      refine q4.trans (Still.trans ?_ (emit_quiet aR aM cB hH kK cC _ _ (by simp [Benign]) s1 h1))
      still_rfl
  have q2 := clear_pending_quiet aR aM cB hH kK cC _ s2 h2
  have q3 := send_quiet aR aM cB hH kK cC _ _ s3 h3
  have qf := emit_quiet aR aM cB hH kK cC s3 _ (by simp [Benign]) s' h
  refine ⟨q1.1.trans (Quiet.trans ?_ (q2.1.trans (Quiet.trans ?_ (q3.1.trans qf.1)))), ?_, ?_⟩
  · exact quiet_read_live rfl rfl rfl rfl rfl rfl rfl (Or.inr (Or.inr (Or.inl rfl))) (by simp) rfl
  · quiet_rfl
  · rw [qf.2.1, q3.2.1]; simp [q2.2.1]
  · rw [qf.2.2, q3.2.2]; simp [q2.2.2]

theorem half_close_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.half_close aR aM cB hH kK cC s) fun s' =>
      Quiet s s' ∧ (s'.read = Read.Discard ∨ s'.read = Read.Ended) ∧ s'.connection = s.connection := by
  unfold rules.Http1.half_close
  intro s' h
  ok_simp h
  obtain ⟨ended, -, r, hr, r1, -, h⟩ := h
  have hr' : r = Read.Discard ∨ r = Read.Ended := by
    split at hr <;> (ok_simp hr; subst hr; simp)
  have hstep : ReadStep s.read r := by
    rcases hr' with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  split at h
  · ok_simp h; subst h
    exact ⟨quiet_read_live rfl rfl rfl rfl rfl rfl rfl hstep id rfl, hr', rfl⟩
  · have q := send_quiet aR aM cB hH kK cC _ _ s' h
    refine ⟨Quiet.trans ?_ q.1, ?_, ?_⟩
    · exact quiet_read_live rfl rfl rfl rfl rfl rfl rfl hstep id rfl
    · rw [q.2.1]; exact hr'
    · rw [q.2.2]

theorem finish_closure_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.finish_closure aR aM cB hH kK cC s) fun s' =>
      Quiet s s' ∧ (s'.read = s.read ∧ s'.connection = s.connection ∨
        s'.read = Read.Ended ∧ s'.connection.live = false) := by
  unfold rules.Http1.finish_closure
  intro s' h
  ok_simp h
  obtain ⟨w, b, -, h⟩ := h
  split at h
  · obtain ⟨q, hr, hl⟩ := close_quiet aR aM cB hH kK cC _ s' h
    exact ⟨Quiet.trans (by quiet_rfl) q, Or.inr ⟨hr, hl⟩⟩
  · ok_simp h; subst h
    exact ⟨by quiet_rfl, Or.inl ⟨rfl, rfl⟩⟩

theorem hand_over_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (hand : Handoff) :
    Ok (rules.Http1.hand_over aR aM cB hH kK cC s hand) fun s' =>
      Quiet s s' ∧ s'.read = s.read ∧ s'.connection.live = false := by
  unfold rules.Http1.hand_over
  intro s' h
  ok_simp h
  obtain ⟨s1, h1, rl, -, h⟩ := h
  have q1 : Still s s1 := by
    split at h1
    · ok_simp h1; subst h1; exact Still.refl _
    · ok_simp h1
      obtain ⟨i, -, h1⟩ := h1
      split at h1
      · ok_simp h1
        obtain ⟨fst, -, i1, -, i2, -, h1⟩ := h1
        exact emit_quiet aR aM cB hH kK cC _ _ (by simp [Benign]) s1 h1
      · ok_simp h1; subst h1; exact Still.refl _
  have qf := emit_quiet aR aM cB hH kK cC _ _ (by simp [Benign]) s' h
  refine ⟨q1.1.trans (Quiet.trans ?_ qf.1), ?_, ?_⟩
  · exact quiet_read_live rfl rfl rfl rfl rfl rfl rfl (Or.inl rfl) (by simp) rfl
  · rw [qf.2.1, q1.2.1]
  · rw [qf.2.2]

/-- `abandon_response`: a message being read is reported `Incomplete`
(when it was delivered and the queue had room). -/
theorem abandon_response_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.abandon_response aR aM cB hH kK cC s) fun s' =>
      s'.read = s.read ∧ s'.connection = s.connection ∧
      ∃ es, Calm s s' es ∧
        (es = [] ∨ ∃ rd, s.read = Read.Body rd ∧ es = [Event.Error rd.number Error.Incomplete]) ∧
        (∀ rd, s.read = Read.Body rd → ¬ (s.server = true ∧ rd.discard = true) →
          s.user.len.val < USER.val → es = [Event.Error rd.number Error.Incomplete]) := by
  unfold rules.Http1.abandon_response
  intro s' h
  split at h
  · ok_simp h; subst h
    refine ⟨rfl, rfl, [], Calm.refl _, Or.inl rfl, ?_⟩
    intro rd hrd; simp_all
  · rename_i rd hrd
    split at h
    · split at h
      · ok_simp h; subst h
        refine ⟨rfl, rfl, [], Calm.refl _, Or.inl rfl, ?_⟩
        intro rd' hrd' hn; rw [hrd] at hrd'; cases hrd'; simp_all
      · obtain ⟨hc, hr, hcn⟩ := emit_spec aR aM cB hH kK cC _ _ s' h
        refine ⟨hr, hcn, ?_⟩
        rcases hc with ⟨c, hl⟩ | ⟨c, hl⟩
        · exact ⟨_, c, Or.inr ⟨rd, hrd, rfl⟩, fun rd' hrd' _ _ => by rw [hrd] at hrd'; cases hrd'; rfl⟩
        · refine ⟨_, c, Or.inl rfl, fun rd' _ _ hlt => ?_⟩
          omega
    · obtain ⟨hc, hr, hcn⟩ := emit_spec aR aM cB hH kK cC _ _ s' h
      refine ⟨hr, hcn, ?_⟩
      have c0 : Calm s { s with abandoned := some rd.number } [] :=
        Calm.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rcases hc with ⟨c, hl⟩ | ⟨c, hl⟩
      · exact ⟨_, c0.trans c, Or.inr ⟨rd, hrd, rfl⟩,
          fun rd' hrd' _ _ => by rw [hrd] at hrd'; cases hrd'; rfl⟩
      · refine ⟨_, c0.trans c, Or.inl rfl, fun rd' _ _ hlt => ?_⟩
        simp at hl; omega
  · ok_simp h; subst h
    refine ⟨rfl, rfl, [], Calm.refl _, Or.inl rfl, ?_⟩
    intro rd hrd; simp_all
  · ok_simp h; subst h
    refine ⟨rfl, rfl, [], Calm.refl _, Or.inl rfl, ?_⟩
    intro rd hrd; simp_all
  · ok_simp h; subst h
    refine ⟨rfl, rfl, [], Calm.refl _, Or.inl rfl, ?_⟩
    intro rd hrd; simp_all

/-! ## The rule state: numbers given to requests -/

/-- `Rules.insert` gives the new request the next number. -/
theorem rules_insert_number {P : Usize} (rs : connection.Rules P) (info : connection.Info) :
    Ok (connection.Rules.insert rs info) fun p => ∀ n, p.1 = some n → n = rs.next_number := by
  unfold connection.Rules.insert
  intro p h n hn
  split at h
  · ok_simp h; subst h; simp at hn
  · ok_simp h
    obtain ⟨at_, -, h⟩ := h
    split at h
    · ok_simp h; subst h; simp at hn
    · ok_simp h
      obtain ⟨x, back, -, i, -, i1, -, i2, -, h⟩ := h
      split at h
      · ok_simp h; obtain ⟨i3, -, h⟩ := h; subst h; simp at hn; exact hn.symm
      · ok_simp h; subst h; simp at hn; exact hn.symm

/-- `Rules.receive_request` gives the request the next number. -/
theorem receive_request_number {P : Usize} (rs : connection.Rules P) (info : connection.Info) :
    Ok (connection.Rules.receive_request rs info) fun p =>
      ∀ n, p.1 = some n → n = rs.next_number := by
  unfold connection.Rules.receive_request
  intro p h n hn
  split at h
  · ok_simp h; subst h; simp at hn
  ok_simp h
  obtain ⟨o, r1, hi, h⟩ := h
  have k := rules_insert_number rs info _ hi
  simp only at k
  split at h
  · ok_simp h; subst h; simp at hn
  · rename_i m
    split at h
    · split at h <;> (ok_simp h; subst h; exact k n hn)
    · ok_simp h; subst h; exact k n hn

end Http1EngineLengthBody
