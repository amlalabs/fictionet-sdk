module
public import Http1Engine.Lemmas.LengthBody.Reading
public import Http1Engine.Lemmas.LengthBody.Commands
public import Http1Engine.Lemmas.LengthBody.OwnWork
public import Http1Engine.Lemmas.LengthBody.Assembly
@[expose] public section

/-! # Every step of the engine, as the length-body reading sees it

One theorem per kind of step a run is made of (the clock, an event from
below under `room_below`, one of the engine's own rules (`advance`), an
application command under `takes_command`, a pull up, a pull down): each
keeps `Good`, says what the step queued for the application, how a message
being read goes on (`ReadStepOut`), and where a head of a message declaring
a length came from (`Opens`). -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineLengthBody

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

theorem good_new (config : Config) (server : Bool) (knowledge : K) (clock : C)
    (s0 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (h : Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC config server knowledge clock
      = ok (some s0)) : Good s0 := by
  unfold Http1.new at h
  ok_simp h
  obtain ⟨b, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨d, -, h⟩ := h
    split at h
    · ok_simp h; cases h
    · ok_simp h
      obtain ⟨e, -, rl, -, t, -, q, -, q1, -, h⟩ := h
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨fun h => absurd rfl h, fun _ => rfl⟩
  · ok_simp h; cases h

/-- A step that queues nothing and leaves the reading state alone. -/
def Keeps (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop :=
  Good s' ∧ Pushed s.user s'.user [] ∧ ∀ m n e, Reads m n e s → Reads m n e s'

/-- A step that changed none of the fields the reading looks at keeps it. -/
theorem Keeps.of_same {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} (g : Good s)
    (hca : s'.carry = s.carry) (hse : s'.segment = s.segment) (hd : s'.decoder = s.decoder)
    (hr : s'.reading = s.reading) (hrd : s'.read = s.read)
    (hl : s'.connection.live = s.connection.live) (hu : s'.user = s.user) : Keeps s s' := by
  refine ⟨⟨fun h => by rw [hse]; exact g.carry_held (by rwa [← hca]),
    fun h => by rw [hca]; exact g.carry_body (by rwa [← hrd])⟩, hu ▸ Pushed.refl _, ?_⟩
  intro m n e hr'
  obtain ⟨hb, hst, hac⟩ := hr'
  refine ⟨by rw [hrd]; exact hb, by rw [hr]; exact hst, fun hlv => ?_⟩
  obtain ⟨left, hstate, hsum, hin⟩ := hac (by rwa [← hl])
  refine ⟨left, by rw [hd]; exact hstate, by unfold carryLen at *; rw [hca]; exact hsum, ?_⟩
  intro sp hsp
  rw [hca] at hsp
  obtain ⟨held, hh, h1, h2⟩ := hin sp hsp
  exact ⟨held, by rw [hse]; exact hh, h1, h2⟩

theorem time_step (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (now : fictionet_core.Time)
    (g : Good s) : Ok (rules.Http1.time aR aM cB hH kK cC s now) (Keeps s) := by
  unfold rules.Http1.time
  intro s' h
  split at h <;> (ok_simp h; subst h; exact Keeps.of_same g rfl rfl rfl rfl rfl rfl rfl)

theorem take_below_step (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (ev : fictionet_interface_byte_stream.Event B) (g : Good s)
    (room : rules.Http1.room_below aR aM cB hH kK cC s = ok true) :
    Ok (rules.Http1.take_below aR aM cB hH kK cC s ev) (Keeps s) := by
  have hseg : s.segment = none := by
    unfold rules.Http1.room_below at room
    ok_simp room
    cases hs : s.segment <;> simp_all
  have hca : s.carry = none := by
    cases hc : s.carry with
    | none => rfl
    | some sp => exact absurd hseg (g.carry_held (by simp [hc]))
  unfold rules.Http1.take_below
  intro s' h
  split at h
  · ok_simp h
    obtain ⟨i, -, i1, -, h⟩ := h
    split at h
    · ok_simp h; subst h; exact Keeps.of_same g rfl rfl rfl rfl rfl rfl rfl
    · ok_simp h; subst h
      refine ⟨⟨fun _ => by simp, fun _ => hca⟩, Pushed.refl _, ?_⟩
      intro m n e hr'
      obtain ⟨hb, hst, hac⟩ := hr'
      refine ⟨hb, hst, fun hlv => ?_⟩
      obtain ⟨left, hstate, hsum, hin⟩ := hac hlv
      refine ⟨left, hstate, hsum, fun sp hsp => ?_⟩
      simp [hca] at hsp
  · ok_simp h
    obtain ⟨b, b1, -, h⟩ := h
    split at h <;> (ok_simp h; subst h; exact Keeps.of_same g rfl rfl rfl rfl rfl rfl rfl)
  all_goals (ok_simp h; subst h; exact Keeps.of_same g rfl rfl rfl rfl rfl rfl rfl)

theorem give_down_step (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (g : Good s) :
    Ok (Http1.Insts.Fictionet_codecMachineSourceDownCommand.next aR aM cB hH kK cC s)
      fun r => Keeps s r.2 := by
  unfold Http1.Insts.Fictionet_codecMachineSourceDownCommand.next rules.Http1.give_down
  intro r h
  generalize core.option.Option.take s.front = p at h
  obtain ⟨o, o1⟩ := p
  ok_simp h
  split at h
  · ok_simp h; subst h; exact Keeps.of_same g rfl rfl rfl rfl rfl rfl rfl
  · split at h
    · ok_simp h
      obtain ⟨len, -, count, -, i, -, h⟩ := h
      split at h
      · ok_simp h
        obtain ⟨f, -, o2, -, h⟩ := h
        subst h; exact Keeps.of_same g rfl rfl rfl rfl rfl rfl rfl
      · ok_simp h
        obtain ⟨o2, q, -, h⟩ := h
        subst h; exact Keeps.of_same g rfl rfl rfl rfl rfl rfl rfl
    all_goals
      ok_simp h
      obtain ⟨o2, q, -, h⟩ := h
      subst h
      exact Keeps.of_same g rfl rfl rfl rfl rfl rfl rfl

theorem pull_step (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (g : Good s) :
    Ok (Http1.Insts.Fictionet_codecMachineSourceUpEvent.next aR aM cB hH kK cC s)
      fun r => Good r.2 ∧ ∀ m n e, Reads m n e s → Reads m n e r.2 := by
  have keep : ∀ s' : Http1 B H K C HEAD LINES PENDING USER WIRE, s'.carry = s.carry →
      s'.segment = s.segment → s'.decoder = s.decoder → s'.reading = s.reading →
      s'.read = s.read → s'.connection = s.connection →
      Good s' ∧ ∀ m n e, Reads m n e s → Reads m n e s' := by
    intro s' hca hse hd hr hrd hc
    obtain ⟨g', -, hk⟩ := Keeps.of_same (s' := { s' with user := s.user, config := s.config }) g
      hca hse hd hr hrd (by rw [hc]) rfl
    refine ⟨⟨g'.carry_held, g'.carry_body⟩, fun m n e hr' => ?_⟩
    have := hk m n e hr'
    obtain ⟨hb, hst, hac⟩ := this
    refine ⟨hb, hst, fun hlv => ?_⟩
    obtain ⟨left, hstate, hsum, hin⟩ := hac hlv
    exact ⟨left, hstate, hsum, hin⟩
  unfold Http1.Insts.Fictionet_codecMachineSourceUpEvent.next
  intro r h
  ok_simp h
  obtain ⟨o, q, -, h⟩ := h
  split at h
  · ok_simp h; subst h; exact keep _ rfl rfl rfl rfl rfl rfl
  · rename_i ev
    split at h
    all_goals first
      | (ok_simp h; subst h; exact keep _ rfl rfl rfl rfl rfl rfl)
      | (ok_simp h; obtain ⟨s1, h1, h⟩ := h; subst h
         obtain ⟨-, hr, hc⟩ := unpark_quiet aR aM cB hH kK cC _ s1 h1
         obtain ⟨es, c, -⟩ := (unpark_quiet aR aM cB hH kK cC _ s1 h1).1
         exact keep _ c.carry c.segment c.decoder c.reading hr hc)
      | (ok_simp h; obtain ⟨l, -, i, -, h⟩ := h; subst h; exact keep _ rfl rfl rfl rfl rfl rfl)
      | (split at h
         · ok_simp h; obtain ⟨s1, h1, h⟩ := h; subst h
           obtain ⟨-, hr, hc⟩ := unpark_quiet aR aM cB hH kK cC _ s1 h1
           obtain ⟨es, c, -⟩ := (unpark_quiet aR aM cB hH kK cC _ s1 h1).1
           exact keep _ c.carry c.segment c.decoder c.reading hr hc
         · ok_simp h; subst h; exact keep _ rfl rfl rfl rfl rfl rfl)

theorem command_step (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (c : Command B H)
    (g : Good s) (_room : rules.Http1.takes_command aR aM cB hH kK cC s = ok true) :
    Ok (rules.Http1.command aR aM cB hH kK cC s c) fun s' =>
      Good s' ∧ ∃ es, Pushed s.user s'.user es ∧ (∀ ev ∈ es, ∀ m, ¬ HeadOf m ev) ∧
        ∀ m n e, Reads m n e s → ReadStepOut m n e False False s' es := by
  intro s' h
  have hgood : ∀ {es}, Calm s s' es → Good s' := by
    intro es c
    refine ⟨fun hc => by rw [c.segment]; exact g.carry_held (by rwa [← c.carry]), fun hr => ?_⟩
    rw [c.carry]
    rcases c.read with h1 | h1 | h1 | ⟨h1, h2⟩
    · exact g.carry_body (by rwa [← h1])
    · rcases hr with h | h <;> rw [h1] at h <;> cases h
    · rcases hr with h | h <;> rw [h1] at h <;> cases h
    · exact g.carry_body (Or.inr h1)
  have hreads : ∀ {es}, Calm s s' es → ∀ m n e, Reads m n e s → s'.read = s.read → Reads m n e s' := by
    intro es c m n e hr hrd
    obtain ⟨hb, hst, hac⟩ := hr
    refine ⟨by rw [hrd]; exact hb, by rw [c.reading]; exact hst, fun hlv => ?_⟩
    obtain ⟨left, hstate, hsum, hin⟩ := hac (c.live hlv)
    refine ⟨left, by rw [c.decoder]; exact hstate, by unfold carryLen at *; rw [c.carry]; exact hsum, ?_⟩
    intro sp hsp
    rw [c.carry] at hsp
    obtain ⟨held, hh, h1, h2⟩ := hin sp hsp
    exact ⟨held, by rw [c.segment]; exact hh, h1, h2⟩
  have hother : ∀ {es : List (Event B)}, (∀ e ∈ es, Benign e) → ∀ m, ∀ e ∈ es, Other m e := by
    intro es hb m e he
    have := hb e he
    refine ⟨fun h => ?_, fun ⟨o, ho⟩ => ?_, fun ⟨t, ht⟩ => ?_, fun hi => ?_⟩
    · cases e <;> simp_all [Benign, HeadOf]
    · subst ho; simp [Benign] at this
    · subst ht; simp [Benign] at this
    · rw [IncompleteOf] at hi; subst hi; simp [Benign] at this
  rcases command_spec aR aM cB hH kK cC s c s' h with ⟨es, c, hb⟩ | ⟨rd, es, hrd, c, hb, hrd'⟩
  · refine ⟨hgood c, es, c.user, fun ev hev m hm => (hother hb m ev hev).1 hm, ?_⟩
    intro m n e hr
    by_cases hsame : s'.read = s.read
    · refine Or.inl ⟨?_, fun ev hev => ?_, id, id⟩
      · have hcl : contentLen m es = 0 := by
          unfold contentLen
          rw [List.sum_eq_zero]
          intro x hx
          obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp hx
          cases ev with
          | Content k o =>
            by_cases hk : k = m
            · subst hk; exact absurd ⟨o, rfl⟩ (hother hb k _ hev).2.1
            · simp [hk]
          | _ => rfl
        rw [hcl, Nat.add_zero]
        exact hreads c m n e hr hsame
      · obtain ⟨h1, -, h3, h4⟩ := hother hb m ev hev
        exact ⟨h1, h3, h4⟩
    · refine Or.inr ⟨?_, Or.inl ⟨id, id, hother hb m⟩⟩
      rintro ⟨rd', hrd', -⟩
      obtain ⟨rd0, h0, -⟩ := hr.body
      rcases c.read with h1 | h1 | h1 | ⟨h1, -⟩
      · exact hsame h1
      · rw [h1] at hrd'; cases hrd'
      · rw [h1] at hrd'; cases hrd'
      · rw [h0] at h1; cases h1
  · refine ⟨hgood c, _, c.user, ?_, ?_⟩
    · intro ev hev m hm
      rcases List.mem_cons.mp hev with rfl | hev
      · simp [HeadOf] at hm
      · exact (hother hb m ev hev).1 hm
    · intro m n e hr
      obtain ⟨rd0, h0, hm, -⟩ := hr.body
      rw [hrd] at h0; cases h0
      refine Or.inr ⟨?_, Or.inr (Or.inl ⟨[], es, by simp [hm], ?_⟩)⟩
      · rintro ⟨rd', hrd'', -⟩
        rcases hrd' with h1 | h1 <;> rw [h1] at hrd'' <;> cases hrd''
      · intro ev hev
        exact hother hb m ev (by simpa using hev)

/-- A quiet step: what the reading sees of it. -/
theorem quiet_out {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {es : List (Event B)}
    (g : Good s) (c : Calm s s' es) (hb : ∀ e ∈ es, Benign e) {flip tmo : Prop}
    (nf : ¬ flip) (nt : ¬ tmo) :
    Good s' ∧ (∀ ev ∈ es, ∀ m, ¬ HeadOf m ev) ∧
      ∀ m n e, Reads m n e s → ReadStepOut m n e flip tmo s' es := by
  have hother : ∀ m, ∀ e ∈ es, Other m e := by
    intro m e he
    have := hb e he
    refine ⟨fun h => ?_, fun ⟨o, ho⟩ => ?_, fun ⟨t, ht⟩ => ?_, fun hi => ?_⟩
    · cases e <;> simp_all [Benign, HeadOf]
    · subst ho; simp [Benign] at this
    · subst ht; simp [Benign] at this
    · rw [IncompleteOf] at hi; subst hi; simp [Benign] at this
  refine ⟨⟨fun hc => by rw [c.segment]; exact g.carry_held (by rwa [← c.carry]), fun hr => ?_⟩,
    fun ev hev m => (hother m ev hev).1, fun m n e hr => ?_⟩
  · rw [c.carry]
    rcases c.read with h1 | h1 | h1 | ⟨h1, h2⟩
    · exact g.carry_body (by rwa [← h1])
    · rcases hr with h | h <;> rw [h1] at h <;> cases h
    · rcases hr with h | h <;> rw [h1] at h <;> cases h
    · exact g.carry_body (Or.inr h1)
  by_cases hsame : s'.read = s.read
  · refine Or.inl ⟨?_, fun ev hev => ?_, nf, nt⟩
    · have hcl : contentLen m es = 0 := by
        unfold contentLen
        rw [List.sum_eq_zero]
        intro x hx
        obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp hx
        cases ev with
        | Content k o =>
          by_cases hk : k = m
          · subst hk; exact absurd ⟨o, rfl⟩ (hother k _ hev).2.1
          · simp [hk]
        | _ => rfl
      rw [hcl, Nat.add_zero]
      obtain ⟨hbd, hst, hac⟩ := hr
      refine ⟨by rw [hsame]; exact hbd, by rw [c.reading]; exact hst, fun hlv => ?_⟩
      obtain ⟨left, hstate, hsum, hin⟩ := hac (c.live hlv)
      refine ⟨left, by rw [c.decoder]; exact hstate, by unfold carryLen at *; rw [c.carry]; exact hsum,
        fun sp hsp => ?_⟩
      rw [c.carry] at hsp
      obtain ⟨held, hh, h1, h2⟩ := hin sp hsp
      exact ⟨held, by rw [c.segment]; exact hh, h1, h2⟩
    · obtain ⟨h1, -, h3, h4⟩ := hother m ev hev
      exact ⟨h1, h3, h4⟩
  · refine Or.inr ⟨?_, Or.inl ⟨nf, nt, hother m⟩⟩
    rintro ⟨rd', hrd', -⟩
    obtain ⟨rd0, h0, -⟩ := hr.body
    rcases c.read with h1 | h1 | h1 | ⟨h1, -⟩
    · exact hsame h1
    · rw [h1] at hrd'; cases hrd'
    · rw [h1] at hrd'; cases hrd'
    · rw [h0] at h1; cases h1

theorem other_of_benign {e : Event B} (h : Benign e) (m : U64) : Other m e := by
  refine ⟨fun h' => ?_, fun ⟨o, ho⟩ => ?_, fun ⟨t, ht⟩ => ?_, fun hi => ?_⟩
  · cases e <;> simp_all [Benign, HeadOf]
  · subst ho; simp [Benign] at h
  · subst ht; simp [Benign] at h
  · rw [IncompleteOf] at hi; subst hi; simp [Benign] at h

theorem with_below_self (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    { s with below := s.below } = s := rfl

/-- The events a step queued are determined by the two queues. -/
theorem Pushed.unique {T : Type _} {N : Usize} {q q' : fictionet_core.queue.Queue T N}
    {es1 es2 : List T} (h1 : Pushed q q' es1) (h2 : Pushed q q' es2) : es1 = es2 := by
  have hl : es1.length = es2.length := by have := h1.len; have := h2.len; omega
  apply List.ext_getElem hl
  intro j hj1 hj2
  have a1 := h1.slots j hj1
  have a2 := h2.slots j hj2
  rw [a1] at a2
  simpa using a2

theorem good_of_calm {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {es : List (Event B)}
    (g : Good s) (c : Calm s s' es) : Good s' := by
  refine ⟨fun hc => by rw [c.segment]; exact g.carry_held (by rwa [← c.carry]), fun hr => ?_⟩
  rw [c.carry]
  rcases c.read with h1 | h1 | h1 | ⟨h1, -⟩
  · exact g.carry_body (by rwa [← h1])
  · rcases hr with h | h <;> rw [h1] at h <;> cases h
  · rcases hr with h | h <;> rw [h1] at h <;> cases h
  · exact g.carry_body (Or.inr h1)

theorem not_body_of {r : Read} (h : r = Read.Discard ∨ r = Read.Ended) : ∀ rd, r ≠ Read.Body rd := by
  intro rd e; rcases h with h | h <;> rw [h] at e <;> cases e

/-- `drive` under a timeout is `timeout`. -/
theorem drive_timeout (s s1 : Http1 B H K C HEAD LINES PENDING USER WIRE) (b : Bool)
    (hw : rules.Http1.own_work aR aM cB hH kK cC s = ok (some rules.Own.Timeout))
    (h : rules.Http1.drive aR aM cB hH kK cC s = ok (b, s1)) :
    rules.Http1.timeout aR aM cB hH kK cC s = ok s1 := by
  unfold rules.Http1.drive at h
  rw [hw] at h
  simp only [bind_ok] at h
  ok_simp h
  obtain ⟨s2, h2, h⟩ := h
  obtain ⟨-, rfl⟩ := h
  exact h2

/-- `release_segment`: the held segment goes, and the carry with it, or nothing changes. -/
theorem release_segment_spec' (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (whole : Bool) :
    Ok (rules.Http1.release_segment aR aM cB hH kK cC s whole) fun r =>
      r.2 = s ∨
        r.2 = { s with segment := none, carry := none, reading := { s.reading with again := false } } := by
  unfold rules.Http1.release_segment
  intro r h
  ok_simp h
  obtain ⟨b, -, h⟩ := h
  split at h <;> (ok_simp h; subst h; simp)

theorem advance_step (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (g : Good s) :
    Ok (rules.Http1.advance aR aM cB hH kK cC s) fun r =>
      Good r.2 ∧ ∃ es, Pushed s.user r.2.user es ∧
        (∀ m (len : U64),
          ((Event.RequestHead m ∈ es ∧ ∃ h, Http1.request aR aM cB hH kK cC r.2 = ok h ∧
              h.kind = .Length len) ∨
           (∃ st ef, Event.ResponseHead m st ef ∈ es ∧ ∃ h, Http1.response aR aM cB hH kK cC r.2 = ok h ∧
              h.kind = .Length len)) →
          Opens m len.val r.2 es) ∧
        ∀ m n e, Reads m n e s →
          ReadStepOut m n e (Flip s r.2) (Tmo aR aM cB hH kK cC s) r.2 es := by
  intro r h
  have nohead_opens : ∀ {s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {es : List (Event B)},
      (∀ ev ∈ es, ∀ m, ¬ HeadOf m ev) → ∀ m (len : U64),
      ((Event.RequestHead m ∈ es ∧ ∃ h, Http1.request aR aM cB hH kK cC s' = ok h ∧
          h.kind = .Length len) ∨
       (∃ st ef, Event.ResponseHead m st ef ∈ es ∧ ∃ h, Http1.response aR aM cB hH kK cC s' = ok h ∧
          h.kind = .Length len)) → Opens m len.val s' es := by
    intro s' es hn m len hocc
    rcases hocc with ⟨hm, -⟩ | ⟨st, ef, hm, -⟩
    · exact absurd (by simp [HeadOf]) (hn _ hm m)
    · exact absurd (by simp [HeadOf]) (hn _ hm m)
  -- the state is the same
  have same : Good s ∧ ∃ es, Pushed s.user s.user es ∧
      (∀ m (len : U64),
        ((Event.RequestHead m ∈ es ∧ ∃ h, Http1.request aR aM cB hH kK cC s = ok h ∧
            h.kind = .Length len) ∨
         (∃ st ef, Event.ResponseHead m st ef ∈ es ∧ ∃ h, Http1.response aR aM cB hH kK cC s = ok h ∧
            h.kind = .Length len)) →
        Opens m len.val s es) ∧
      ∀ m n e, Reads m n e s → ¬ Tmo aR aM cB hH kK cC s →
        ReadStepOut m n e (Flip s s) (Tmo aR aM cB hH kK cC s) s es := by
    refine ⟨g, [], Pushed.refl _, nohead_opens (by simp), fun m n e hr nt => ?_⟩
    refine Or.inl ⟨by simpa [contentLen] using hr, by simp, by rintro ⟨h1, h2⟩; simp_all, nt⟩
  unfold rules.Http1.advance at h
  split at h
  · rename_i hlive
    ok_simp h
    obtain ⟨b, b1, hb, h⟩ := h
    rcases hbel : s.below with _ | ending | _ <;> rw [hbel] at hb <;> ok_simp hb <;>
      obtain ⟨rfl, rfl⟩ := hb
    · -- open
      have hnf : s.below ≠ Below.Failed := by rw [hbel]; simp
      have e0 : { s with below := Below.Open } = s := by rw [← hbel]
      simp only [Bool.false_eq_true, ↓reduceIte, e0] at h
      ok_simp h
      obtain ⟨b2, s1, hd, h⟩ := h
      rcases drive_spec aR aM cB hH kK cC _ _ hd with ⟨hf, hs1, hnone⟩ | ⟨ht, w, hw, hcase⟩
      · simp only at hf hs1
        subst hf; subst s1
        have nt : ¬ Tmo aR aM cB hH kK cC s := by
          rintro ⟨-, -, hw'⟩; rw [hnone] at hw'; cases Result.ok_injective hw'
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨g', es, hp, ho, hr⟩ := receive_step aR aM cB hH kK cC s g hlive r h
        refine ⟨g', es, hp, ho, fun m n e hrd => ?_⟩
        have := hr m n e hrd
        have heq : Tmo aR aM cB hH kK cC s = False := propext ⟨fun h => nt h, False.elim⟩
        rw [heq]; exact this
      · simp only at ht
        subst ht
        simp only [↓reduceIte] at h
        ok_simp h
        subst h
        rcases hcase with ⟨hne, es, c, hbn⟩ | ⟨rfl, hrd', es0, es1, c, hb1', hes0, -⟩
        · have nt : ¬ Tmo aR aM cB hH kK cC s := by
            rintro ⟨-, -, hw'⟩; rw [hw] at hw'
            exact hne (Option.some.inj (Result.ok_injective hw'))
          have nf : ¬ Flip s s1 := by
            rintro ⟨h1, h2⟩; rw [c.reading] at h2; rw [h1] at h2; cases h2
          obtain ⟨g', hn, hr⟩ := quiet_out g c hbn nf nt
          exact ⟨g', es, c.user, nohead_opens hn, hr⟩
        · refine ⟨good_of_calm g c, es0 ++ es1, c.user, ?_, ?_⟩
          · apply nohead_opens
            intro ev hev m hm
            rcases List.mem_append.mp hev with h0 | h0
            · obtain ⟨-, fs0, fs1, fc, fb1, fes0, -⟩ :=
                timeout_spec aR aM cB hH kK cC s s1 (drive_timeout aR aM cB hH kK cC s s1 _ hw hd)
              have hu : es0 ++ es1 = fs0 ++ fs1 := Pushed.unique c.user fc.user
              have hev' : ev ∈ fs0 ++ fs1 := by rw [← hu]; exact List.mem_append_left _ h0
              rcases List.mem_append.mp hev' with h2 | h2
              · rcases fes0 with rfl | ⟨rd, -, rfl⟩
                · simp at h2
                · simp at h2; subst h2; simp [HeadOf] at hm
              · exact (other_of_benign (fb1 ev h2) m).1 hm
            · exact (other_of_benign (hb1' ev h0) m).1 hm
          · intro m n e hr
            obtain ⟨rd, hrdb, hm, -, hdis⟩ := hr.body
            refine Or.inr ⟨by rintro ⟨rd', h', -⟩; exact not_body_of hrd' rd' h',
              Or.inr (Or.inl ?_)⟩
            have h0 := hes0 rd hrdb (by simp [hdis])
            subst h0
            exact ⟨[], es1, by simp [hm], fun ev hev => other_of_benign (hb1' ev (by simpa using hev)) m⟩
    · -- ended
      have hnf : s.below ≠ Below.Failed := by rw [hbel]; simp
      have e0 : { s with below := Below.Ended ending } = s := by rw [← hbel]
      simp only [Bool.false_eq_true, ↓reduceIte, e0] at h
      ok_simp h
      obtain ⟨b2, s1, hd, h⟩ := h
      rcases drive_spec aR aM cB hH kK cC _ _ hd with ⟨hf, hs1, hnone⟩ | ⟨ht, w, hw, hcase⟩
      · simp only at hf hs1
        subst hf; subst s1
        have nt : ¬ Tmo aR aM cB hH kK cC s := by
          rintro ⟨-, -, hw'⟩; rw [hnone] at hw'; cases Result.ok_injective hw'
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨g', es, hp, ho, hr⟩ := receive_step aR aM cB hH kK cC s g hlive r h
        refine ⟨g', es, hp, ho, fun m n e hrd => ?_⟩
        have := hr m n e hrd
        have heq : Tmo aR aM cB hH kK cC s = False := propext ⟨fun h => nt h, False.elim⟩
        rw [heq]; exact this
      · simp only at ht
        subst ht
        simp only [↓reduceIte] at h
        ok_simp h
        subst h
        rcases hcase with ⟨hne, es, c, hbn⟩ | ⟨rfl, hrd', es0, es1, c, hb1', hes0, -⟩
        · have nt : ¬ Tmo aR aM cB hH kK cC s := by
            rintro ⟨-, -, hw'⟩; rw [hw] at hw'
            exact hne (Option.some.inj (Result.ok_injective hw'))
          have nf : ¬ Flip s s1 := by
            rintro ⟨h1, h2⟩; rw [c.reading] at h2; rw [h1] at h2; cases h2
          obtain ⟨g', hn, hr⟩ := quiet_out g c hbn nf nt
          exact ⟨g', es, c.user, nohead_opens hn, hr⟩
        · refine ⟨good_of_calm g c, es0 ++ es1, c.user, ?_, ?_⟩
          · apply nohead_opens
            intro ev hev m hm
            rcases List.mem_append.mp hev with h0 | h0
            · obtain ⟨-, fs0, fs1, fc, fb1, fes0, -⟩ :=
                timeout_spec aR aM cB hH kK cC s s1 (drive_timeout aR aM cB hH kK cC s s1 _ hw hd)
              have hu : es0 ++ es1 = fs0 ++ fs1 := Pushed.unique c.user fc.user
              have hev' : ev ∈ fs0 ++ fs1 := by rw [← hu]; exact List.mem_append_left _ h0
              rcases List.mem_append.mp hev' with h2 | h2
              · rcases fes0 with rfl | ⟨rd, -, rfl⟩
                · simp at h2
                · simp at h2; subst h2; simp [HeadOf] at hm
              · exact (other_of_benign (fb1 ev h2) m).1 hm
            · exact (other_of_benign (hb1' ev h0) m).1 hm
          · intro m n e hr
            obtain ⟨rd, hrdb, hm, -, hdis⟩ := hr.body
            refine Or.inr ⟨by rintro ⟨rd', h', -⟩; exact not_body_of hrd' rd' h',
              Or.inr (Or.inl ?_)⟩
            have h0 := hes0 rd hrdb (by simp [hdis])
            subst h0
            exact ⟨[], es1, by simp [hm], fun ev hev => other_of_benign (hb1' ev (by simpa using hev)) m⟩
    · -- the stream failed
      have hfail := hbel
      have e0 : { s with below := Below.Failed } = s := by rw [← hbel]
      simp only [↓reduceIte, e0] at h
      ok_simp h
      obtain ⟨b2, hroom, h⟩ := h
      split at h
      · rename_i hb2
        ok_simp h
        obtain ⟨s1, h1, h⟩ := h
        subst h
        have hl := room_spec aR aM cB hH kK cC _ _ _ b2 hroom hb2
        obtain ⟨hc, hs, hca, hse, hd, hbl, hrd, hrr, hlv, es0, es1, hp, hb1', hes0, hroom0⟩ :=
          transport_failed_spec aR aM cB hH kK cC _ s1 h1
        refine ⟨⟨fun h => by rw [hse]; exact g.carry_held (by rwa [← hca]), fun hr => ?_⟩,
          es0 ++ es1, hp, ?_, ?_⟩
        · rcases hr with h | h <;> rw [hrr] at h <;> cases h
        · apply nohead_opens
          intro ev hev m hm
          rcases List.mem_append.mp hev with h0 | h0
          · rcases hes0 with rfl | ⟨rd, -, rfl⟩
            · simp at h0
            · simp at h0; subst h0; simp [HeadOf] at hm
          · exact (other_of_benign (hb1' ev h0) m).1 hm
        · intro m n e hr
          obtain ⟨rd, hrdb, hm, -, hdis⟩ := hr.body
          refine Or.inr ⟨fun hrm => ?_, Or.inr (Or.inl ?_)⟩
          · obtain ⟨rd', h', -⟩ := hrm
            exact not_body_of (Or.inr hrr) rd' h'
          have h0 := hroom0 rd hrdb (by simp [hdis]) (by simp [rules.RULE_EVENTS] at hl; omega)
          subst h0
          exact ⟨[], es1, by simp [hm], fun ev hev => other_of_benign (hb1' ev (by simpa using hev)) m⟩
      · ok_simp h; subst h
        obtain ⟨g', es, hp, ho, hr⟩ := same
        refine ⟨g', es, hp, ho, fun m n e hrd => hr m n e hrd ?_⟩
        rintro ⟨-, hbf, -⟩; exact hbf hfail
  · -- not live
    rename_i hlive
    have nt : ¬ Tmo aR aM cB hH kK cC s := by rintro ⟨hl, -, -⟩; simp_all
    split at h
    · ok_simp h; subst h
      obtain ⟨g', es, hp, ho, hr⟩ := same
      exact ⟨g', es, hp, ho, fun m n e hrd => hr m n e hrd nt⟩
    · rcases release_segment_spec' aR aM cB hH kK cC s true r h with hr | hr
      · rw [hr]
        obtain ⟨g', es, hp, ho, hr'⟩ := same
        exact ⟨g', es, hp, ho, fun m n e hrd => hr' m n e hrd nt⟩
      · rw [hr]
        refine ⟨⟨fun hc => by simp at hc, fun _ => rfl⟩, [], Pushed.refl _,
          nohead_opens (by simp), fun m n e hrd => Or.inl ⟨?_, by simp, ?_, nt⟩⟩
        · obtain ⟨hb, hst, -⟩ := hrd
          exact ⟨hb, hst, fun hl => absurd hl (by simp_all)⟩
        · rintro ⟨h1, h2⟩; simp_all

end Http1EngineLengthBody
