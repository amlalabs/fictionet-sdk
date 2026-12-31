import Http1Engine.Effect.Http1.RetryWriterRead
import Http1Engine.Effect.Rules.New

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok)
open Http1EngineRuns

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

theorem settle_preserves (P : Engine → Prop)
    (step : ∀ {before after : Engine} {more},
      rules.Http1.advance aR aM cB hH kK cC before = ok (more, after) → P before → P after)
    {did} (run : Http1.settle aR aM cB hH kK cC s = ok (did, next)) :
    P s → P next := by
  rw [Http1EngineLengthBody.settle_eq] at run
  let keeps (before : Engine) (_ : Nat) (_ : Bool) (after : Engine) :=
    P before → P after
  obtain ⟨_, turns, kinds⟩ := Http1EngineLengthBody.settle_loop_run aR aM cB hH kK cC keeps id
    (fun _ _ _ ran => step ran) s false _ run
  change Http1EngineLengthBody.Run keeps s _ next at turns
  clear run kinds
  induction turns with
  | nil => exact id
  | cons keep _ ih => exact fun h => ih (keep h)

theorem input_preserves (P : Engine → Prop)
    (tickStep : ∀ {before after : Engine} {now},
      rules.Http1.time aR aM cB hH kK cC before now = ok after → P before → P after)
    (feed : ∀ {before after : Engine} {event},
      rules.Http1.receive_stream aR aM cB hH kK cC before event = ok after → P before → P after)
    (settleStep : ∀ {before after : Engine} {did},
      Http1.settle aR aM cB hH kK cC before = ok (did, after) → P before → P after)
    (issue : ∀ {before after : Engine} {cmd},
      rules.Http1.command aR aM cB hH kK cC before cmd = ok after → P before → P after)
    (call : RetryQueueInput aR aM cB hH kK cC s next) : P s → P next := by
  cases call with
  | step run =>
    unfold Http1.step at run
    obtain ⟨_, tick, settled⟩ := bind_eq_ok.mp run
    intro h
    exact settleStep settled (tickStep tick h)
  | below run =>
    unfold Http1.take_below at run
    obtain ⟨room, _, run⟩ := bind_eq_ok.mp run
    cases room with
    | false => cases Result.ok_injective run; exact id
    | true =>
      obtain ⟨_, tick, run⟩ := bind_eq_ok.mp run
      obtain ⟨_, received, run⟩ := bind_eq_ok.mp run
      obtain ⟨pair, result, done⟩ := bind_eq_ok.mp run
      obtain ⟨_, after⟩ := pair
      cases Result.ok_injective done
      intro h
      exact settleStep result (feed received (tickStep tick h))
  | above run =>
    unfold Http1.take_above at run
    obtain ⟨room, _, run⟩ := bind_eq_ok.mp run
    cases room with
    | false => cases Result.ok_injective run; exact id
    | true =>
      obtain ⟨short, _, run⟩ := bind_eq_ok.mp run
      cases short with
      | some _ => cases Result.ok_injective run; exact id
      | none =>
        obtain ⟨_, tick, run⟩ := bind_eq_ok.mp run
        obtain ⟨_, called, done⟩ := bind_eq_ok.mp run
        cases Result.ok_injective done
        intro h
        exact issue called (tickStep tick h)

namespace WriterSafe

theorem initial {opened config server knowledge clock}
    (made : Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC opened config server knowledge clock =
      ok (some s)) : WriterSafe s := by
  cases (http1_new_iff aR aM cB hH kK cC opened _ _ _ _ _).mp made with
  | unfit _ none | noDecoder _ _ none => cases none
  | created fits _ decoder _ enc _ rules _ table _ _ _ _ start eq fields =>
    have same := Option.some.inj eq
    subst start
    rw [WriterSafe, EncoderReady, fields.rules_eq, fields.encoder_eq, fields.config_eq, fields.exchanges_eq, fields.decoder_eq]
    have empty := Http1EngineRules.rules_new_post rules
    refine (Http1Bridge.Encoder.new_spec (LINES := LINES) kK knowledge config.decoder.limits).elim
      fun e spec => ?_
    have newEnc := spec.1
    have idle := (And.right (And.right (And.right spec))).1
    rw [Result.ok_injective (enc.symm.trans newEnc)]
    have capacity := http1_fits_pending_pos aR aM cB hH kK cC fits
    have reader : ReaderSafe _ s.connection.live s.handed :=
      ⟨DecoderPath.initial decoder, fun _ => fields.handed_eq⟩
    refine ⟨?_, ?_, Offers.empty table, reader⟩
    · simp [PendingFits, Replied, empty.start, empty.pending, empty.rows, capacity,
        connection.Info.IDLE]
    · exact ⟨by simp [EncoderSafe, idle], spec.2.2.1⟩

theorem time {now} (run : rules.Http1.time aR aM cB hH kK cC s now = ok next) :
    WriterSafe s → WriterSafe next := by
  rw [http1_time_eq, ok.injEq] at run
  subst next
  split <;> exact id

def originOf (s : Engine) (request : Bool := false) : Origin B where
  config := s.config
  clock := s.now
  last := s.last_activity
  writer := s.write
  request := request

theorem watch {request : Bool} (h : WriterSafe s) : Observed (originOf s request) s :=
  ⟨h, by grind only [Tracks, Outgoing, originOf], by simp [Incoming, originOf]⟩

theorem settle {origin : Origin B} {did} (run : Http1.settle aR aM cB hH kK cC s = ok (did, next)) :
    Observed origin.reading s → Observed origin.reading next :=
  settle_preserves aR aM cB hH kK cC (Observed origin.reading) (fun ran => advance aR aM cB hH kK cC (origin := origin) ran) run

theorem stream {event} (run : rules.Http1.receive_stream aR aM cB hH kK cC s event = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (http1_take_below_iff aR aM cB hH kK cC _ _ _).mp run <;> subst next <;> exact id

theorem input (call : RetryQueueInput aR aM cB hH kK cC s next) : WriterSafe s → WriterSafe next := by
  refine input_preserves aR aM cB hH kK cC WriterSafe (fun ran => time aR aM cB hH kK cC ran)
    (fun ran => stream aR aM cB hH kK cC ran) ?_ ?_ call
  · intro before _ _ ran h
    exact (settle aR aM cB hH kK cC (origin := originOf before) ran (watch (request := false) h)).1
  · intro _ _ _ ran h
    exact (command aR aM cB hH kK cC rfl ran (by unfold MayStart; split <;> simp [originOf])
      (watch (request := true) h)).1

theorem unpark (run : rules.Http1.unpark aR aM cB hH kK cC s = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (unpark_iff aR aM cB hH kK cC _ _).mp run <;> subst next <;> exact id

theorem giveAbove {out} (run : Http1.give_above aR aM cB hH kK cC s = ok (out, next)) :
    WriterSafe s → WriterSafe next := by
  unfold Http1.give_above at run
  obtain ⟨pair, _, run⟩ := bind_eq_ok.mp run
  obtain ⟨item, q⟩ := pair
  cases item with
  | none => ok_simp run; grind only [WriterSafe, EncoderReady]
  | some event =>
    cases event <;> ok_simp run
    case' EndMessage => split at run <;> ok_simp run
    all_goals grind only [WriterSafe, EncoderReady, → unpark]

theorem giveBelow {out} (run : Http1.give_below aR aM cB hH kK cC s = ok (out, next)) :
    WriterSafe s → WriterSafe next := by
  cases (give_down_iff aR aM cB hH kK cC _ _ _).mp run <;> subst next <;> exact id

end WriterSafe
end Http1EnginePorts
