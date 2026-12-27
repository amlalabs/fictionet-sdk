module
public import Http1Engine.Lemmas.LengthBody.Basics
public import Http1Engine.Lemmas.LengthBody.Commands
@[expose] public section

/-! # Length-body quietness lemmas for the engine's own work

Proves `tick_quiet`, `finish_server_quiet`, `send_error_quiet`, `timeout_spec`,
`drive_spec`, and `transport_failed_spec` from `Effect/Http1/{Respond,OwnWork,ServerLifecycle}`
with zero unfolds. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns

namespace Http1EngineLengthBody

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

theorem own_work_room (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (w : rules.Own)
    (h : rules.Http1.own_work aR aM cB hH kK cC s = ok (some w)) :
    s.user.len.val + 3 ≤ USER.val :=
  Http1EngineRuns.own_work_room aR aM cB hH kK cC s w h

theorem tick_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.tick aR aM cB hH kK cC s) (Quiet s) := fun s' h => by
  rcases tick_effect aR aM cB hH kK cC s s' h with rfl | ⟨w, -, hem⟩
  · exact Quiet.refl _
  · exact Quiet.trans (by quiet_rfl) (emit_quiet aR aM cB hH kK cC _ _ (by simp [Benign]) s' hem).1

theorem finish_server_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.finish_server aR aM cB hH kK cC s) (Quiet s) := fun s' h => by
  obtain ⟨s2, h1, h2⟩ := finish_server_effect aR aM cB hH kK cC s s' h
  exact (half_close_quiet aR aM cB hH kK cC s s2 h1).1.trans
    (finish_closure_quiet aR aM cB hH kK cC s2 s' h2).1

theorem send_error_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (x : connection.Info) :
    Ok (rules.Http1.send_error aR aM cB hH kK cC s x) (Quiet s) := fun s' h => by
  cases send_error_effect aR aM cB hH kK cC s s' x h with
  | sameCore sc hu => exact (Still.of_sameCore sc hu).1
  | commit _ _ s1 s2 s3 _ hc =>
    have q1 := (Still.of_sameCore hc.core1 hc.user1).1
    obtain ⟨_, hres⟩ := hc.resume
    have q2 := (resume_after_connect_quiet aR aM cB hH kK cC _ _ s2 hres).1
    have q3 := (drop_oldest_quiet aR aM cB hH kK cC s2 s3 hc.drop).1
    have q4 := start_response_quiet aR aM cB hH kK cC s3 _ _ _ _ _ s' hc.start.call
    exact q1.trans (Quiet.trans (by quiet_rfl) (q2.trans (q3.trans q4)))

/-- Postcondition of `rules.Http1.timeout`. -/
structure TimeoutPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (es0 es1 : List (Event B)) : Prop where
  stopped : s'.read = Read.Discard ∨ s'.read = Read.Ended
  calm : Calm s s' (es0 ++ es1)
  benign : ∀ e ∈ es1, Benign e
  events : es0 = [] ∨ ∃ rd, s.read = Read.Body rd ∧ es0 = [Event.Error rd.number Error.Incomplete]
  when_body : ∀ rd, s.read = Read.Body rd → ¬ (s.server = true ∧ rd.discard = true) →
    s.user.len.val < USER.val → es0 = [Event.Error rd.number Error.Incomplete]

/-- `timeout`: the message being read is reported `Incomplete` (when the
queue has room), then reading stops and only benign events follow. -/
theorem timeout_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.timeout aR aM cB hH kK cC s) fun s' =>
      ∃ es0 es1, TimeoutPost s s' es0 es1 := fun s' h => by
  obtain ⟨ht⟩ := timeout_effect aR aM cB hH kK cC s s' h
  obtain ⟨es0, hab⟩ := abandon_response_spec aR aM cB hH kK cC s ht.s_ab ht.abandon
  obtain ⟨q2, hr2, -⟩ := half_close_quiet aR aM cB hH kK cC ht.s_ab ht.s_hc ht.half_close
  obtain ⟨q3, hr3⟩ := finish_closure_quiet aR aM cB hH kK cC ht.s_hc s' ht.finish_closure
  obtain ⟨es1, c, b⟩ := q2.trans q3
  refine ⟨es0, es1, {
    stopped := ?_
    calm := hab.calm.trans c
    benign := b
    events := hab.events
    when_body := hab.when_body
  }⟩
  rcases hr3 with ⟨e, -⟩ | ⟨e, -⟩
  · rw [e]; exact hr2
  · exact Or.inr e

/-- Postcondition of `rules.Http1.drive` when it runs the idle timeout. -/
structure DriveTimeoutPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (es0 es1 : List (Event B)) : Prop where
  stopped : s'.read = Read.Discard ∨ s'.read = Read.Ended
  calm : Calm s s' (es0 ++ es1)
  benign : ∀ e ∈ es1, Benign e
  when_body : ∀ rd, s.read = Read.Body rd → ¬ (s.server = true ∧ rd.discard = true) →
    es0 = [Event.Error rd.number Error.Incomplete]
  not_body : (∀ rd, s.read ≠ Read.Body rd) → es0 = []

theorem drive_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.drive aR aM cB hH kK cC s) fun r =>
      (r.1 = false ∧ r.2 = s ∧ rules.Http1.own_work aR aM cB hH kK cC s = ok none) ∨
      (r.1 = true ∧ ∃ w, rules.Http1.own_work aR aM cB hH kK cC s = ok (some w) ∧
        ((w ≠ rules.Own.Timeout ∧ Quiet s r.2) ∨
         (w = rules.Own.Timeout ∧ ∃ es0 es1, DriveTimeoutPost s r.2 es0 es1))) := fun r h => by
  cases drive_effect aR aM cB hH kK cC s r.2 r.1 h with
  | none hb eq how => exact Or.inl ⟨hb, eq, how⟩
  | tick hb how htick =>
    exact Or.inr ⟨hb, _, how, Or.inl ⟨by simp, tick_quiet aR aM cB hH kK cC s r.2 htick⟩⟩
  | sendErrorNone hb eq how _ =>
    subst eq; exact Or.inr ⟨hb, _, how, Or.inl ⟨by simp, Quiet.refl _⟩⟩
  | sendError hb exchange how _ hse =>
    exact Or.inr ⟨hb, _, how, Or.inl ⟨by simp, send_error_quiet aR aM cB hH kK cC s exchange r.2 hse⟩⟩
  | continueNowNone hb eq how _ =>
    subst eq; exact Or.inr ⟨hb, _, how, Or.inl ⟨by simp, Quiet.refl _⟩⟩
  | continueNow hb exchange how _ hcn =>
    exact Or.inr ⟨hb, _, how, Or.inl ⟨by simp, continue_now_quiet aR aM cB hH kK cC s exchange r.2 hcn⟩⟩
  | finishServer hb how hfs =>
    exact Or.inr ⟨hb, _, how, Or.inl ⟨by simp, finish_server_quiet aR aM cB hH kK cC s r.2 hfs⟩⟩
  | timeout hb how hto =>
    have hroom := own_work_room aR aM cB hH kK cC s .Timeout how
    obtain ⟨es0, es1, ht⟩ := timeout_spec aR aM cB hH kK cC s r.2 hto
    refine Or.inr ⟨hb, _, how, Or.inr ⟨rfl, es0, es1, {
      stopped := ht.stopped, calm := ht.calm, benign := ht.benign
      when_body := fun rd hrd hn => ht.when_body rd hrd hn (by omega)
      not_body := fun hn => ?_
    }⟩⟩
    rcases ht.events with e | ⟨rd, hrd, -⟩
    · exact e
    · exact absurd hrd (hn rd)

/-- `drive` under a timeout is `timeout`. -/
theorem drive_timeout (s s1 : Http1 B H K C HEAD LINES PENDING USER WIRE) (b : Bool)
    (hw : rules.Http1.own_work aR aM cB hH kK cC s = ok (some rules.Own.Timeout))
    (h : rules.Http1.drive aR aM cB hH kK cC s = ok (b, s1)) :
    rules.Http1.timeout aR aM cB hH kK cC s = ok s1 := by
  cases drive_effect aR aM cB hH kK cC s s1 b h with
  | timeout _ _ hto => exact hto
  | none _ _ h0 | tick _ h0 _ | sendErrorNone _ _ h0 _ | sendError _ _ h0 _ _
  | continueNowNone _ _ h0 _ | continueNow _ _ h0 _ _ | finishServer _ h0 _ =>
    rw [hw] at h0; cases Result.ok_injective h0

/-- Postcondition of `rules.Http1.transport_failed`. -/
structure TransportFailedPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (es0 es1 : List (Event B)) : Prop where
  config : s'.config = s.config
  server : s'.server = s.server
  carry : s'.carry = s.carry
  segment : s'.segment = s.segment
  decoder : s'.decoder = s.decoder
  below : s'.below = s.below
  reading : s'.reading = { s.reading with settled := true }
  read : s'.read = Read.Ended
  live : s'.connection.live = false
  user : Pushed s.user s'.user (es0 ++ es1)
  benign : ∀ e ∈ es1, Benign e
  events : es0 = [] ∨ ∃ rd, s.read = Read.Body rd ∧ es0 = [Event.Error rd.number Error.Incomplete]
  when_body : ∀ rd, s.read = Read.Body rd → ¬ (s.server = true ∧ rd.discard = true) →
    s.user.len.val < USER.val → es0 = [Event.Error rd.number Error.Incomplete]

theorem transport_failed_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.transport_failed aR aM cB hH kK cC s) fun s' =>
      ∃ es0 es1, TransportFailedPost s s' es0 es1 := fun s' h => by
  obtain ⟨s2, q, hab_call, hcl_call⟩ := http1_transport_failed_effect aR aM cB hH kK cC s s' h
  obtain ⟨es0, hab⟩ := abandon_response_spec aR aM cB hH kK cC s s2 hab_call
  obtain ⟨⟨es1, c2, hb1⟩, hr2, hl2⟩ := close_quiet aR aM cB hH kK cC _ s' hcl_call
  exact ⟨es0, es1, {
    config := c2.config.trans hab.calm.config
    server := c2.server.trans hab.calm.server
    carry := c2.carry.trans hab.calm.carry
    segment := c2.segment.trans hab.calm.segment
    decoder := c2.decoder.trans hab.calm.decoder
    below := c2.below.trans hab.calm.below
    reading := by rw [c2.reading, hab.calm.reading]
    read := hr2
    live := hl2
    user := hab.calm.user.trans c2.user
    benign := hb1
    events := hab.events
    when_body := hab.when_body
  }⟩

end Http1EngineLengthBody
