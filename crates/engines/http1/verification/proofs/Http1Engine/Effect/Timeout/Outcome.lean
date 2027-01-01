import Http1Engine.Effect.Timeout.Barrier

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineLengthBody (Pushed bind_eq_ok)
open fictionet_core (Time)
open Http1Timeout
open Http1EnginePorts

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE
local notation "driver" => native (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

variable {mid : Http1 B H K C HEAD LINES PENDING USER WIRE}
  {calls : Calls (Http1 B H K C HEAD LINES PENDING USER WIRE) B H K C} {did : Bool}

theorem Turn.tail_of_move (turn : Turn calls Checked s did next)
    (move : calls.advance s = ok (true,mid)) :
    did = true ∧ ∃ b, Turn calls Checked mid b next := by
  cases turn with
  | done stop _ => cases Result.ok_injective (move.symm.trans stop)
  | more first _ tail =>
    cases Result.ok_injective (move.symm.trans first)
    exact ⟨rfl, _, tail⟩

theorem Turn.stays_live (turn : Turn calls Checked s did next)
    (live : next.connection.live = true) : s.connection.live = true := by
  induction turn with
  | done _ check => exact (check.clock.2 live).1
  | more _ check _ ih => exact (check.clock.2 (ih live)).1

theorem Turn.barrier (turn : Turn driver Checked s did next)
    (write : s.write = .Ended) (read : s.read = .Discard)
    (live : next.connection.live = true) : Barrier s next := by
  induction turn with
  | done step _ => exact barrier_step aR aM cB hH kK cC write read live step
  | more move check rest ih =>
    obtain ⟨still, fr, wr⟩ := barrier_step aR aM cB hH kK cC write read (rest.stays_live live) move
    obtain ⟨r, f, w⟩ := ih (check.write.ended write) still live
    exact ⟨r, f.trans fr, w.trans wr⟩

private theorem stopped_after {b} (rest : Turn driver Checked mid b next)
    (enabled : CanStop s) (post : Stopped s mid)
    (halted : rules.Http1.stop aR aM cB hH kK cC s = ok mid) : FinalStop s next := by
  have closed := (turn_writer rest).1.ended post.1
  have forced : s.write = .Ended ∨ s.connection.peer_ended = true → next.connection.live = false :=
    fun done => Bool.eq_false_iff.mpr (fun live =>
      Bool.false_ne_true ((post.2.1 done).symm.trans (rest.stays_live live)))
  refine ⟨closed, forced, fun live => ?_⟩
  have room : s.wire.len.val < WIRE.val := by
    have space := enabled.2.1
    cases write : s.write <;> cases peer : s.connection.peer_ended <;>
      simp [write, peer] at space <;> omega
  have info := stop_result aR aM cB hH kK cC room halted
  have read := (info.2 (rest.stays_live live)).1
  obtain ⟨_, front, wire⟩ := rest.barrier aR aM cB hH kK cC post.1 read live
  have openWrite : s.write ≠ .Ended :=
    fun h => Bool.false_ne_true ((forced (.inl h)).symm.trans live)
  have peer := Bool.eq_false_iff.mpr (fun h => Bool.false_ne_true ((forced (.inr h)).symm.trans live))
  rw [front, wire]
  exact post.2.2 openWrite peer

theorem final_stop (turn : Turn driver Checked s did next)
    (enabled : CanStop s) (stop : Stops aR aM cB hH kK cC s) :
    did = true ∧ FinalStop s next := by
  obtain ⟨_, move, post, halted⟩ := stop
  obtain ⟨yes, _, rest⟩ := turn.tail_of_move move
  exact ⟨yes, stopped_after aR aM cB hH kK cC rest enabled post halted⟩

theorem final_release {w : Sending} (turn : Turn calls Checked s did next)
    (move : calls.advance s = ok (true,mid))
    (tick : TickEffect s mid w) : did = true ∧ FinalRelease s next w.number := by
  obtain ⟨yes, _, rest⟩ := turn.tail_of_move move
  obtain ⟨writer, es, sent⟩ := turn_writer rest
  obtain ⟨old, body, eq, cleared⟩ := tick.released.1
  have state : ∃ v, s.write = .Body v ∧ v.number = w.number ∧
      (next.write = .Body { v with waiting := none } ∨ next.write = .Ended) :=
    ⟨old, body, eq, writer.released cleared rfl⟩
  exact ⟨yes, state, es, tick.sent.trans sent⟩

inductive Outcome (s next : Engine) : Prop where
  | stopped (post : FinalStop s next)
  | blocked (mid : Engine) (w : Sending) (move : (driver).advance s = ok (true, mid))
      (space : Space s 4) (tick : TickEffect s mid w) (lack : ¬ CanStop mid)

theorem idle_outcome {now : Time} {due duration : U64}
    (turn : Turn driver Checked {s with now := max s.now now.micros} did next)
    (live : s.connection.live = true) (below : s.below ≠ .Failed)
    (held : RetryQueues s) (enabled : CanStop s) (duty : IdleTurn s)
    (set : s.config.idle_timeout = some duration)
    (sum : due.val = s.last_activity.val + duration.val) (late : due ≤ now.micros) :
    let timed := {s with now := max s.now now.micros}
    did = true ∧ Outcome aR aM cB hH kK cC timed next := by
  intro timed
  cases idle_choice aR aM cB hH kK cC live below held enabled duty set sum late with
  | stop direct =>
    obtain ⟨yes, stop⟩ := final_stop aR aM cB hH kK cC turn enabled direct
    exact ⟨yes, .stopped stop⟩
  | release mid w move space tick after =>
    obtain ⟨yes, _, rest⟩ := turn.tail_of_move move
    by_cases room : CanStop mid
    · have post := (final_stop aR aM cB hH kK cC rest room (after room)).2
      refine ⟨yes, .stopped ⟨post.1, fun done => post.2.1 ?_, ?_⟩⟩
      · obtain ⟨_, body, _⟩ := tick.released.1
        refine .inr ?_
        rw [tick.live]
        exact done.resolve_left (by change s.write = _ at body; simp [timed, body])
      · simpa only [tick.wire] using post.2.2
    exact ⟨yes, .blocked mid w move space tick room⟩

end Http1Timeout
