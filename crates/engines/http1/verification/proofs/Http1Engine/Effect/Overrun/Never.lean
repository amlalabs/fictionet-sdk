import Http1Engine.Effect.Overrun.Command
import Http1Engine.Effect.Overrun.Turns
import Http1Engine.Effect.Timeout.Delivery
import Http1Engine.Overrun

/-! # What was reserved is enough -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EnginePorts Http1EnginePortIntake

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

private theorem Calm.initial {opened cfg server knowledge clock}
    (made : Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC opened cfg server knowledge clock =
      ok (some s)) : Calm aR s := by
  have wide := (opening_room aR aM cB hH kK cC made).2
  cases (http1_new_iff aR aM cB hH kK cC _ _ _ _ _ _).mp made with
  | unfit _ eq | noDecoder _ _ eq => cases eq
  | created _ _ _ _ encoder _ _ _ _ _ _ _ _ _ eq fields =>
    cases Option.some.inj eq
    obtain ⟨_, new, _, rest⟩ :=
      Http1Bridge.Encoder.new_spec (LINES := LINES) kK knowledge cfg.decoder.limits
    cases Result.ok_injective (new.symm.trans encoder)
    exact {
      agrees := ⟨fun _ => by rw [fields.encoder_eq, rest.2.1], by simp [fields.write_eq]⟩
      whole := by simp [Whole, fields.segment_eq]
      wide
      calm := fields.overrun_eq }

private theorem Calm.clear {cfg opened turns} (calm : Calm aR s)
    (run : Run driver cfg opened turns s) : Clear aR s where
  toCalm := calm
  inv := Http1EngineReturns.public_invariant aR aM cB hH kK cC run
  queues := (history_of_run aR aM cB hH kK cC run).safe.1
  writer := (history_of_run aR aM cB hH kK cC run).safe.2
  safe := public_safe aR aM cB hH kK cC run

private theorem Clear.command {t cmd} (clear : Clear aR s)
    (call : Http1.take_above aR aM cB hH kK cC s t cmd = ok (.Ok (), next)) : Calm aR next := by
  obtain ⟨room, timed, time, action⟩ :=
    Http1EngineOverPipe.take_above_readback aR aM cB hH kK cC _ _ _ _ call
  rw [time_max, ok.injEq] at time
  subst timed
  have timed := clear.time aR aM cB hH kK cC t
  have calm : next.overrun = false := by
    refine Eq.trans ?_ clear.calm
    cases live : s.connection.live with
    | true =>
      obtain ⟨events, writes⟩ := command_space aR aM cB hH kK cC live room
      exact (command_fits aR aM cB hH kK cC timed.inv timed.writer timed.agrees action
        (by dsimp only; omega) (by dsimp only; omega)).1
    | false =>
      rw [rules.Http1.room_above, takes_command_eq, live] at room
      have room := (room_count aR aM cB hH kK cC).mp room
      cases (command_iff ..).mp action with
      | dead _ told => exact (emit_fits aR aM cB hH kK cC told room.1 room.2).1
      | accepted up | refused up => cases live.symm.trans up
  have seen := WriterSafe.command (origin := { begun aR _ with request := true }) aR aM cB hH kK cC
    rfl action (by cases cmd <;> simp [WriterSafe.MayStart])
    (timed.observed aR timed.writer true false)
  exact {
    agrees := command_agrees aR aM cB hH kK cC timed.agrees action calm
    whole := whole_of aR seen rfl
    wide := clear.wide
    calm }

private theorem Clear.input {cfg opened turns t ev} (clear : Clear aR s)
    (run : Run driver cfg opened turns s) (agreed : Agreed aR cfg ev)
    (call : Http1.take_below aR aM cB hH kK cC s t ev = ok (.Ok (), next)) : Clear aR next := by
  obtain ⟨_, _, record⟩ := (history_of_run aR aM cB hH kK cC run).trace
  cases checked_input aR aM cB hH kK cC run call
  rename_i empty feed turn
  exact ((clear.time aR aM cB hH kK cC t).feed aR aM cB hH kK cC empty
    (by rw [← record.settings] at agreed; exact agreed) feed).turn aR aM cB hH kK cC turn

/-- In every engine the constructor makes, the room it keeps is enough for
all it puts out, as long as the ranges from the stream are as agreed. -/
theorem http1_never_overruns : NeverOverruns driver := by
  intro cfg opened turns s run agreed
  suffices Calm aR s from this.calm
  induction run with
  | start made => exact .initial aR aM cB hH kK cC made
  | @more _ _ action next prior ran ih =>
    have calm := ih fun _ _ _ before => agreed _ _ _ (.tail _ before)
    have clear := calm.clear aR aM cB hH kK cC prior
    cases action with
    | above => exact clear.command aR aM cB hH kK cC ran
    | below => exact (clear.input aR aM cB hH kK cC prior (agreed _ _ _ (.head _)) ran).toCalm
    | step =>
      have turn := checked_step aR aM cB hH kK cC prior ran
      exact ((clear.time aR aM cB hH kK cC _).turn aR aM cB hH kK cC turn).toCalm
    | rest =>
      rw [rest_frame aR aM cB hH kK cC ran]
      split
      · exact ⟨calm.agrees, by simp [Whole], calm.wide, calm.calm⟩
      · exact calm
    | refusedAbove => rwa [(take_above_refused aR aM cB hH kK cC ran).1]
    | refusedBelow => rwa [(take_below_refused aR aM cB hH kK cC ran).2]
    | giveAbove =>
      rw [(drain aR aM cB hH kK cC ran).2]
      exact ⟨calm.agrees, calm.whole, calm.wide, calm.calm⟩
    | giveBelow =>
      cases (give_down_iff aR aM cB hH kK cC _ _ _).mp ran <;> subst next <;>
        exact ⟨calm.agrees, calm.whole, calm.wide, calm.calm⟩

end Http1Timeout
