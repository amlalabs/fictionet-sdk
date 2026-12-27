module
public import Http1Engine.Lemmas.LengthBody.Frame
public import Http1Engine.Effect.Http1.Active
public import Http1Engine.Effect.Http1.Unpark
public import Http1Engine.Effect.Http1.RoomBelow
public import Http1Engine.Effect.Http1.TakesCommand
public import Http1Engine.Effect.Http1.AbandonResponse
public import Http1Engine.Effect.Http1.StopBody
public import Http1Engine.Effect.Http1.HalfClose
public import Http1Engine.Effect.Http1.FinishClosure
public import Http1Engine.Effect.Http1.HandOver
@[expose] public section

/-! # Length-body quietness lemmas for core `Http1` queue and closure helpers

Proved directly from `Effect/Http1/RunsCore` with zero unfolds. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns (SameCore active_core unpark_core send_core emit_core
  cancel_requests_core clear_pending_core abandon_response_effect stop_body_core
  half_close_core close_core finish_closure_core hand_over_core)

namespace Http1EngineLengthBody

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- `room` says yes only when the application queue has `user` free places. -/
theorem room_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (user wire : Usize) :
    Ok (rules.Http1.room aR aM cB hH kK cC s user wire) fun b =>
      b = true → s.user.len.val + user.val ≤ USER.val :=
  Http1EngineRuns.room_spec aR aM cB hH kK cC s user wire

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

/-- A state whose `read` and liveness a call moved the way `Calm` allows. -/
theorem quiet_read_live {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (hc : s'.config = s.config) (hs : s'.server = s.server) (hca : s'.carry = s.carry)
    (hse : s'.segment = s.segment) (hd : s'.decoder = s.decoder) (hr : s'.reading = s.reading)
    (hb : s'.below = s.below) (hrd : ReadStep s.read s'.read)
    (hl : s'.connection.live = true → s.connection.live = true) (hu : s'.user = s.user) :
    Quiet s s' :=
  ⟨[], {
    config := hc, server := hs, carry := hca, segment := hse, decoder := hd
    reading := hr, below := hb, read := hrd, live := hl, user := hu ▸ Pushed.refl _
  }, by simp⟩

theorem Still.of_sameCore {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (sc : SameCore s s') (hu : s'.user = s.user) : Still s s' :=
  ⟨Quiet.of_calm (Calm.same sc.config sc.server sc.carry sc.segment sc.decoder sc.reading
    sc.below sc.read (by rw [sc.connection]) hu), sc.read, sc.connection⟩

/-- `emit` queues its event, or, on a full application queue, nothing. -/
theorem emit_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (ev : Event B) :
    Ok (rules.Http1.emit aR aM cB hH kK cC s ev) fun s' =>
      ((Calm s s' [ev] ∧ s.user.len.val < USER.val) ∨ (Calm s s' [] ∧ USER.val ≤ s.user.len.val)) ∧
      s'.read = s.read ∧ s'.connection = s.connection := by
  intro s' h
  obtain ⟨sc, hp⟩ := emit_core aR aM cB hH kK cC s ev s' h
  refine ⟨?_, sc.read, sc.connection⟩
  rcases hp with ⟨hlt, hq⟩ | ⟨hge, hq⟩
  · exact Or.inl ⟨Calm.of_user sc.config sc.server sc.carry sc.segment sc.decoder sc.reading
      sc.below sc.read (by rw [sc.connection]) hq, hlt⟩
  · exact Or.inr ⟨Calm.of_user sc.config sc.server sc.carry sc.segment sc.decoder sc.reading
      sc.below sc.read (by rw [sc.connection]) hq, hge⟩

/-- `emit` of an event the reading does not read is quiet. -/
theorem emit_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (ev : Event B) (hb : Benign ev) :
    Ok (rules.Http1.emit aR aM cB hH kK cC s ev) (Still s) := by
  intro s' h
  obtain ⟨hc, hr, hcn⟩ := emit_spec aR aM cB hH kK cC s ev s' h
  rcases hc with ⟨c, -⟩ | ⟨c, -⟩
  · exact ⟨⟨[ev], c, by simpa using hb⟩, hr, hcn⟩
  · exact ⟨⟨[], c, by simp⟩, hr, hcn⟩

theorem send_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (w : Wire B) :
    Ok (rules.Http1.send aR aM cB hH kK cC s w) (Still s) := fun s' h => by
  obtain ⟨sc, hu⟩ := send_core aR aM cB hH kK cC s w s' h
  exact Still.of_sameCore sc hu

theorem active_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.active aR aM cB hH kK cC s) (Still s) := fun s' h => by
  obtain ⟨sc, hu⟩ := active_core aR aM cB hH kK cC s s' h
  exact Still.of_sameCore sc hu

theorem unpark_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.unpark aR aM cB hH kK cC s) (Still s) := fun s' h => by
  obtain ⟨sc, hu⟩ := unpark_core aR aM cB hH kK cC s s' h
  exact Still.of_sameCore sc hu

theorem clear_pending_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.clear_pending aR aM cB hH kK cC s) (Still s) := fun s' h => by
  have cp := clear_pending_core aR aM cB hH kK cC s s' h
  exact ⟨Quiet.of_calm (Calm.same cp.config cp.server cp.carry cp.segment cp.decoder cp.reading
    cp.below cp.read (by rw [cp.connection]) cp.user), cp.read, cp.connection⟩

theorem cancel_requests_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.cancel_requests aR aM cB hH kK cC s) (Still s) := fun s' h => by
  obtain ⟨sc, hu⟩ := cancel_requests_core aR aM cB hH kK cC s s' h
  exact Still.of_sameCore sc hu

theorem stop_body_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.stop_body aR aM cB hH kK cC s) (Still s) := fun s' h => by
  have sb := stop_body_core aR aM cB hH kK cC s s' h
  obtain ⟨es, hp, hb⟩ := sb.user_quiet
  exact ⟨⟨es, Calm.of_user sb.config sb.server sb.carry sb.segment sb.decoder sb.reading
    sb.below sb.read (by rw [sb.connection]) hp, fun e he => (hb e he).1⟩, sb.read, sb.connection⟩

theorem close_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.close aR aM cB hH kK cC s) fun s' =>
      Quiet s s' ∧ s'.read = Read.Ended ∧ s'.connection.live = false := fun s' h => by
  have cl := close_core aR aM cB hH kK cC s s' h
  obtain ⟨es, hp, hb⟩ := cl.user_quiet
  exact ⟨⟨es, {
    config := cl.config, server := cl.server, carry := cl.carry, segment := cl.segment
    decoder := cl.decoder, reading := cl.reading, below := cl.below
    read := .ended cl.read
    live := fun hl => by rw [cl.not_live] at hl; cases hl
    user := hp
  }, fun e he => (hb e he).1⟩, cl.read, cl.not_live⟩

theorem half_close_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.half_close aR aM cB hH kK cC s) fun s' =>
      Quiet s s' ∧ (s'.read = Read.Discard ∨ s'.read = Read.Ended) ∧ s'.connection = s.connection :=
  fun s' h => by
  have hc := half_close_core aR aM cB hH kK cC s s' h
  have hstep : ReadStep s.read s'.read := by
    rcases hc.read with h1 | h1
    · exact .discard h1
    · exact .ended h1
  exact ⟨quiet_read_live hc.config hc.server hc.carry hc.segment hc.decoder hc.reading
    hc.below hstep (fun hl => hc.connection ▸ hl) hc.user, hc.read, hc.connection⟩

theorem finish_closure_quiet {waited : Bool} (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.finish_closure aR aM cB hH kK cC s waited) fun s' =>
      Quiet s s' ∧ (s'.read = s.read ∧ s'.connection = s.connection ∨
        s'.read = Read.Ended ∧ s'.connection.live = false) := fun s' h => by
  rcases finish_closure_core aR aM cB hH kK cC s s' h with rfl | cl
  · exact ⟨Quiet.refl _, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨es, hp, hb⟩ := cl.user_quiet
    exact ⟨⟨es, {
      config := cl.config, server := cl.server, carry := cl.carry, segment := cl.segment
      decoder := cl.decoder, reading := cl.reading, below := cl.below
      read := .ended cl.read
      live := fun hl => by rw [cl.not_live] at hl; cases hl
      user := hp
    }, fun e he => (hb e he).1⟩, Or.inr ⟨cl.read, cl.not_live⟩⟩

theorem hand_over_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (hand : Handoff) :
    Ok (rules.Http1.hand_over aR aM cB hH kK cC s hand) fun s' =>
      Quiet s s' ∧ s'.read = s.read ∧ s'.connection.live = false := fun s' h => by
  have ho := hand_over_core aR aM cB hH kK cC s hand s' h
  obtain ⟨es, hp, hb⟩ := ho.user_quiet
  exact ⟨⟨es, {
    config := ho.config, server := ho.server, carry := ho.carry, segment := ho.segment
    decoder := ho.decoder, reading := ho.reading, below := ho.below
    read := .same ho.read
    live := fun hl => by rw [ho.not_live] at hl; cases hl
    user := hp
  }, fun e he => (hb e he).1⟩, ho.read, ho.not_live⟩

/-- Postcondition of `rules.Http1.abandon_response`. -/
structure AbandonResult (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (es : List (Event B)) : Prop where
  read : s'.read = s.read
  connection : s'.connection = s.connection
  calm : Calm s s' es
  events : es = [] ∨ ∃ rd, s.read = Read.Body rd ∧ es = [Event.Error rd.number Error.Incomplete]
  when_body : ∀ rd, s.read = Read.Body rd → ¬ (s.server = true ∧ rd.discard = true) →
    s.user.len.val < USER.val → es = [Event.Error rd.number Error.Incomplete]

/-- `abandon_response`: a message being read is reported `Incomplete`
(when it was delivered and the queue had room). -/
theorem abandon_response_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.abandon_response aR aM cB hH kK cC s) fun s' =>
      ∃ es, AbandonResult s s' es := fun s' h => by
  obtain ⟨es, ha⟩ := abandon_response_effect aR aM cB hH kK cC s s' h
  exact ⟨es, {
    read := ha.core.read
    connection := ha.core.connection
    calm := Calm.of_user ha.core.config ha.core.server ha.core.carry ha.core.segment
      ha.core.decoder ha.core.reading ha.core.below ha.core.read
      (by rw [ha.core.connection]) ha.pushed
    events := ha.events
    when_body := ha.when_body
  }⟩

end Http1EngineLengthBody
