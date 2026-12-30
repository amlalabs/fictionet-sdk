module
public import Http1Engine.Inv.Http1.Frame
public import Http1Engine.Effect.Http1.Pull
public import Http1Engine.Effect.Http1.SourceDown
public import Http1Engine.Lemmas.LengthBody.Reading
public import Http1Engine.Lemmas.LengthBody.Commands
public import Http1Engine.Lemmas.LengthBody.OwnWork
public import Http1Engine.Lemmas.LengthBody.Assembly
@[expose] public section

/-! # Every step of the engine, as the length-body reading sees it

Proves `good_new`, `time_step`, `take_below_step`, `give_down_step`,
`pull_step`, `advance_step`, and `command_step` from
`Effect/Http1/ServerLifecycle` and `Lemmas/LengthBody/Commands` with zero unfolds. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns

namespace Http1EngineLengthBody

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

theorem good_new {opened : fictionet_core.Time} (config : Config) (server : Bool) (knowledge : K) (clock : C)
    (s0 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (h : Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC opened config server knowledge clock
      = ok (some s0)) : Good s0 := by
  obtain ⟨_, _, _, hn⟩ := http1_new_effect aR aM cB hH kK cC config server knowledge clock s0 h
  exact ⟨fun hc => absurd hn.carry_eq hc, fun _ => hn.carry_eq⟩

theorem time_step (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (now : fictionet_core.Time)
    (g : Good s) : Ok (rules.Http1.time aR aM cB hH kK cC s now) (Keeps s) := fun s' h => by
  obtain ⟨sc, hu⟩ := http1_time_core aR aM cB hH kK cC s s' now h
  exact Keeps.of_same g sc.carry sc.segment sc.decoder sc.reading sc.read
    (by rw [sc.connection]) hu

theorem take_below_step (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (ev : fictionet_interface_byte_stream.Event B) (g : Good s)
    (room : rules.Http1.room_below aR aM cB hH kK cC s = ok true) :
    Ok (rules.Http1.receive_stream aR aM cB hH kK cC s ev) (Keeps s) := fun s' h => by
  have hseg : s.segment = none := by
    rw [room_below_eq, ok_eq_ok] at room
    cases hh : s.handed <;> cases hs : s.segment <;> simp_all
  have hca : s.carry = none := by
    cases hc : s.carry with
    | none => rfl
    | some sp => exact absurd hseg (g.carry_held (by simp [hc]))
  cases http1_take_below_effect aR aM cB hH kK cC s s' ev h with
  | sameCore sc hu =>
    exact Keeps.of_same g sc.carry sc.segment sc.decoder sc.reading sc.read
      (by rw [sc.connection]) hu
  | loaded held _ _ eq =>
    subst eq
    refine ⟨⟨fun _ => by simp, fun _ => hca⟩, Pushed.refl _, ?_⟩
    intro m n e hr'
    refine {
      body := by
        obtain ⟨rd, hrb⟩ := hr'.body
        exact ⟨rd, { read := hrb.read, number := hrb.number,
                     to_close := hrb.to_close, discard := hrb.discard }⟩
      started := hr'.started, acct := fun hlv => ?_
    }
    obtain ⟨left, hstate, hsum, hin⟩ := hr'.acct hlv
    exact ⟨left, hstate, hsum, fun sp hsp => by simp [hca] at hsp⟩

theorem give_down_step (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (g : Good s) :
    Ok (Http1.give_below aR aM cB hH kK cC s)
      fun r => Keeps s r.2 := fun r h => by
  obtain ⟨sc, hu⟩ := http1_give_down_core aR aM cB hH kK cC s h
  exact Keeps.of_same g sc.carry sc.segment sc.decoder sc.reading sc.read
    (by rw [sc.connection]) hu

theorem pull_step (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (g : Good s) :
    Ok (Http1.give_above aR aM cB hH kK cC s)
      fun r => Good r.2 ∧ ∀ m n e, Reads m n e s → Reads m n e r.2 := fun r h => by
  have sc := http1_pull_core aR aM cB hH kK cC s h
  exact ⟨g.frame sc.carry sc.segment sc.read,
         fun _ _ _ hr' => hr'.frame sc.carry sc.segment sc.decoder sc.reading sc.read
           (fun hlv => sc.connection ▸ hlv)⟩

/-- Postcondition of `advance_step`. -/
structure AdvanceStepPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (es : List (Event B)) : Prop where
  good : Good s'
  user : Pushed s.user s'.user es
  opens : ∀ m (len : U64),
    ((Event.RequestHead m ∈ es ∧ ∃ h, Http1.request aR aM cB hH kK cC s' = ok h ∧
        h.kind = .Length len) ∨
     (∃ st ef, Event.ResponseHead m st ef ∈ es ∧ ∃ h, Http1.response aR aM cB hH kK cC s' = ok h ∧
        h.kind = .Length len)) →
    Opens m len.val s' es
  reads : ∀ m n e, Reads m n e s →
    ReadStepOut m n e (Flip s s') (Tmo aR aM cB hH kK cC s) s' es

theorem advance_step (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (g : Good s) :
    Ok (rules.Http1.advance aR aM cB hH kK cC s) fun r =>
      ∃ es, AdvanceStepPost aR aM cB hH kK cC s r.2 es := fun r h => by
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
  have mk_same : ¬ Tmo aR aM cB hH kK cC s →
      ∃ es, AdvanceStepPost aR aM cB hH kK cC s s es := fun nt =>
    ⟨[], {
      good := g
      user := Pushed.refl _
      opens := nohead_opens (by simp)
      reads := fun m n e hr =>
        Or.inl ⟨by simpa [contentLen] using hr, by simp, by rintro ⟨h1, h2⟩; simp_all, nt⟩
    }⟩
  dsimp only
  cases http1_advance_effect aR aM cB hH kK cC s r.2 r.1 h with
  | noop eq hreason =>
    rw [eq]
    exact mk_same (fun ⟨hl, hbf, _⟩ => by rcases hreason with h1 | h1 <;> simp_all)
  | transportFailed hlive hfail hl htf_call =>
    obtain ⟨es0, es1, htf⟩ := transport_failed_spec aR aM cB hH kK cC _ r.2 htf_call
    refine ⟨es0 ++ es1, {
      good := ⟨fun h => by rw [htf.segment]; exact g.carry_held (by rwa [← htf.carry]),
        fun hr => by rcases hr with h | h <;> rw [htf.read] at h <;> cases h⟩
      user := htf.user
      opens := ?_
      reads := ?_
    }⟩
    · apply nohead_opens
      intro ev hev m hm
      rcases List.mem_append.mp hev with h0 | h0
      · rcases htf.events with rfl | ⟨rd, -, rfl⟩
        · simp at h0
        · simp at h0; subst h0; simp [HeadOf] at hm
      · exact (other_of_benign (htf.benign ev h0) m).1 hm
    · intro m n e hr
      obtain ⟨rd, hrb⟩ := hr.body
      have h0 := htf.when_body rd hrb.read (by simp [hrb.discard]) (by omega)
      subst h0
      exact Or.inr ⟨fun ⟨rd', h', _⟩ => not_body_of (Or.inr htf.read) rd' h',
        .incomplete [] es1 (by simp [hrb.number])
          (fun ev hev => other_of_benign (htf.benign ev (by simpa using hev)) m)⟩
  | drove hlive _ hdr =>
    rcases drive_spec aR aM cB hH kK cC s (true, r.2) hdr with ⟨hf, -, -⟩ | ⟨-, w, hw, hcase⟩
    · cases hf
    · rcases hcase with ⟨hne, es, c, hbn⟩ | ⟨rfl, es0, es1, hdt⟩
      · have nt : ¬ Tmo aR aM cB hH kK cC s := by
          rintro ⟨-, -, hw'⟩; rw [hw] at hw'
          exact hne (Option.some.inj (Result.ok_injective hw'))
        have nf : ¬ Flip s r.2 := by
          rintro ⟨h1, h2⟩; rw [c.reading] at h2; rw [h1] at h2; cases h2
        obtain ⟨g', hn, hr⟩ := quiet_out g c hbn nf nt
        exact ⟨es, { good := g', user := c.user, opens := nohead_opens hn, reads := hr }⟩
      · refine ⟨es0 ++ es1, {
          good := good_of_calm g hdt.calm, user := hdt.calm.user,
          opens := ?_, reads := ?_
        }⟩
        · apply nohead_opens
          intro ev hev m hm
          rcases List.mem_append.mp hev with h0 | h0
          · obtain ⟨fs0, fs1, ht⟩ :=
              stop_spec aR aM cB hH kK cC s r.2 (drive_timeout aR aM cB hH kK cC s r.2 true hw hdr)
            have hu : es0 ++ es1 = fs0 ++ fs1 := Pushed.unique hdt.calm.user ht.calm.user
            have hev' : ev ∈ fs0 ++ fs1 := by rw [← hu]; exact List.mem_append_left _ h0
            rcases List.mem_append.mp hev' with h2 | h2
            · rcases ht.events with rfl | ⟨rd, -, rfl⟩
              · simp at h2
              · simp at h2; subst h2; simp [HeadOf] at hm
            · exact (other_of_benign (ht.benign ev h2) m).1 hm
          · exact (other_of_benign (hdt.benign ev h0) m).1 hm
        · intro m n e hr
          obtain ⟨rd, hrb⟩ := hr.body
          have h0 := hdt.when_body rd hrb.read (by simp [hrb.discard])
          subst h0
          exact Or.inr ⟨fun ⟨rd', h', _⟩ => not_body_of hdt.stopped rd' h',
            .incomplete [] es1 (by simp [hrb.number])
              (fun ev hev => other_of_benign (hdt.benign ev (by simpa using hev)) m)⟩
  | received hlive _ hdr hrec =>
    have hnone : rules.Http1.own_work aR aM cB hH kK cC s = ok none := by
      rcases drive_spec aR aM cB hH kK cC s (false, s) hdr with ⟨-, -, hnone⟩ | ⟨ht, -⟩
      · exact hnone
      · cases ht
    have nt : ¬ Tmo aR aM cB hH kK cC s := by
      rintro ⟨-, -, hw'⟩; rw [hnone] at hw'; cases Result.ok_injective hw'
    obtain ⟨es, hrp⟩ := receive_step aR aM cB hH kK cC s g hlive r hrec
    refine ⟨es, { good := hrp.good, user := hrp.user, opens := hrp.opens, reads := ?_ }⟩
    intro m n e hrd
    have := hrp.reads m n e hrd
    have heq : Tmo aR aM cB hH kK cC s = False := propext ⟨fun h => nt h, False.elim⟩
    rw [heq]; exact this
  | deadReleased hdead hrel =>
    have nt : ¬ Tmo aR aM cB hH kK cC s := by rintro ⟨hl, -, -⟩; simp_all
    cases hrel with
    | kept eq => rw [eq]; exact mk_same nt
    | cleared eq =>
      rw [eq]
      refine ⟨[], {
        good := ⟨fun hc => (by simp at hc), fun _ => rfl⟩
        user := Pushed.refl _
        opens := nohead_opens (by simp)
        reads := fun m n e hrd => Or.inl ⟨?_, by simp, ?_, nt⟩
      }⟩
      · exact {
          body := by
            obtain ⟨rd, hrb⟩ := hrd.body
            exact ⟨rd, { read := hrb.read, number := hrb.number,
                         to_close := hrb.to_close, discard := hrb.discard }⟩
          started := hrd.started,
          acct := fun hl => absurd hl (by simp_all)
        }
      · rintro ⟨h1, h2⟩; simp_all

/-- Postcondition of `command_step`. -/
structure CommandStepPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (es : List (Event B)) : Prop where
  good : Good s'
  user : Pushed s.user s'.user es
  no_head : ∀ ev ∈ es, ∀ m, ¬ HeadOf m ev
  reads : ∀ m n e, Reads m n e s → ReadStepOut m n e False False s' es

theorem command_step (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (c : Command B H)
    (g : Good s) (_room : rules.Http1.takes_command aR aM cB hH kK cC s = ok true) :
    Ok (rules.Http1.command aR aM cB hH kK cC s c) fun s' =>
      ∃ es, CommandStepPost s s' es := by
  intro s' h
  have hother : ∀ {es : List (Event B)}, (∀ e ∈ es, Benign e) → ∀ m, ∀ e ∈ es, Other m e :=
    fun hb m e he => other_of_benign (hb e he) m
  rcases command_spec aR aM cB hH kK cC s c s' h with ⟨es, c, hb⟩ | ⟨rd, es, hab⟩
  · refine ⟨es, {
      good := good_of_calm g c
      user := c.user
      no_head := fun ev hev m hm => (hother hb m ev hev).1 hm
      reads := ?_
    }⟩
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
        exact hr.frame c.carry c.segment c.decoder c.reading hsame c.live
      · obtain ⟨h1, -, h34⟩ := hother hb m ev hev
        exact ⟨h1, h34.1, h34.2⟩
    · refine Or.inr ⟨?_, .other id id (hother hb m)⟩
      rintro ⟨rd', hrd', -⟩
      obtain ⟨rd0, hrb⟩ := hr.body
      cases c.read with
      | same h1 => exact hsame h1
      | discard h1 | ended h1 => rw [h1] at hrd'; cases hrd'
      | resume h1 _ => rw [hrb.read] at h1; cases h1
  · refine ⟨_, {
      good := good_of_calm g hab.calm
      user := hab.calm.user
      no_head := ?_
      reads := ?_
    }⟩
    · intro ev hev m hm
      rcases List.mem_cons.mp hev with rfl | hev
      · simp [HeadOf] at hm
      · exact (hother hab.benign m ev hev).1 hm
    · intro m n e hr
      obtain ⟨rd0, hrb⟩ := hr.body
      have h0 := hrb.read
      rw [hab.body] at h0; cases h0
      refine Or.inr ⟨?_, .incomplete [] es (by simp [hrb.number]) ?_⟩
      · rintro ⟨rd', hrd'', -⟩
        rcases hab.stopped with h1 | h1 <;> rw [h1] at hrd'' <;> cases hrd''
      · intro ev hev
        exact hother hab.benign m ev (by simpa using hev)

end Http1EngineLengthBody
