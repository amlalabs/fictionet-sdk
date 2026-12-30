import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.Rank
import Http1Engine.Effect.Http1.Drive

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EngineRuns
open Http1EngineLengthBody (ok_eq_ok bind_eq_ok uadd_ok usub_ok usize_saturating_sub_val)
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s} {next : Http1 B H K C HEAD LINES PENDING USER WIRE}

theorem tick_less (due : writeTickDue s.now s.write = true)
    (run : rules.Http1.tick aR aM cB hH kK cC s = ok next) : Less next s := by
  cases (tick_iff ..).mp run with
  | other absent _ =>
    cases state : s.write with
    | Body w => exact absurd state (absent w)
    | Ready | Ended => simp [writeTickDue, state] at due
  | body w body sent =>
    have core := (emit_core aR aM cB hH kK cC _ _ _ sent).1
    refine Less.write core.segment core.carry core.reading (by rw [core.read]) ?_
    cases wait : w.waiting
    · simp [writeTickDue, body, wait] at due
    · simp [writeLeft, core.write, body, wait]

theorem finish_kept {waited : Bool} (live : next.connection.live = true)
    (ended : s.write = .Ended)
    (run : rules.Http1.finish_closure aR aM cB hH kK cC s waited = ok next) :
    next = s ∧ waited = false := by
  cases (finish_closure_iff ..).mp run with
  | close _ _ shut =>
    have dead := (close_core aR aM cB hH kK cC _ _ shut).not_live
    rw [dead] at live
    contradiction
  | keep stay eq =>
    refine ⟨eq, ?_⟩
    cases waited
    · rfl
    · exact (stay ⟨by simp, ended⟩).elim

theorem finish_server_less (live : next.connection.live = true) (ready : s.write = .Ready)
    (run : rules.Http1.finish_server aR aM cB hH kK cC s = ok next) : Less next s := by
  obtain ⟨mid, half, finish⟩ := (finish_server_iff ..).mp run
  have post := half_close_core aR aM cB hH kK cC _ _ half
  rw [(finish_kept aR aM cB hH kK cC live post.write finish).1]
  refine Less.write post.segment post.carry post.reading (by rw [messages_done post.read]; omega) ?_
  simp only [writeLeft, post.write, ready]
  split <;> decide

theorem timeout_less (live : next.connection.live = true)
    (run : rules.Http1.stop aR aM cB hH kK cC s = ok next) : Less next s := by
  obtain ⟨stop⟩ := stop_effect aR aM cB hH kK cC _ _ run
  have before := (abandon_response_core aR aM cB hH kK cC _ _ stop.abandon).1
  have post := half_close_core aR aM cB hH kK cC _ _ stop.half_close
  obtain ⟨eq, openWrite⟩ := finish_kept aR aM cB hH kK cC live post.write stop.finish_closure
  rw [eq]
  refine Less.write (post.segment.trans before.segment) (post.carry.trans before.carry)
    (post.reading.trans before.reading) (by rw [messages_done post.read]; omega) ?_
  cases state : s.write
  case Ended => simp [writeEnded, state] at openWrite
  all_goals simp only [writeLeft, post.write, state]; split <;> decide

end Http1EngineReturns
