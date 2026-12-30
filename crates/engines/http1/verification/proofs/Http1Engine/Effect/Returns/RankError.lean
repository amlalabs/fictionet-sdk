import Http1Engine.PublicReturns
import Http1Engine.Effect.Http1.DropOldest
import Http1Engine.Effect.Http1.ResumeAfterConnect
import Http1Engine.Effect.Http1.StartResponse
import Http1Engine.Effect.Returns.RankTime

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

structure InputSame (s next : Engine) : Prop where
  segment : next.segment = s.segment
  carry : next.carry = s.carry
  reading : next.reading = s.reading

theorem InputSame.trans {mid : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (first : InputSame s mid) (last : InputSame mid next) : InputSame s next :=
  ⟨last.segment.trans first.segment, last.carry.trans first.carry, last.reading.trans first.reading⟩

private theorem error_end {asked : fictionet_proto_http1.http1.head.Asked} {number bytes}
    (live : next.connection.live = true)
    (run : rules.Http1.start_response aR aM cB hH kK cC s number true
      (match asked with | .Head => .None | _ => .Length 0#u64) true bytes = ok next) :
    InputSame s next ∧ next.write = .Ended ∧ readingMessages next.read = 0 := by
  cases (start_response_iff ..).mp run with
  | emptyKeep => contradiction
  | body =>
    rename_i _ _ _ _ _ empty _ _
    have yes : rules.empty_body (match (generalizing := false) asked with | .Head => .None | _ => .Length 0#u64) = ok true := by
      cases asked <;> rfl
    cases ok_eq_ok.mp (yes.symm.trans empty)
  | emptyClose =>
    rename_i before sent mid active _ wire _ half finish
    have initial := (active_core aR aM cB hH kK cC _ _ active).1
    have pushed := (send_core aR aM cB hH kK cC _ _ _ wire).1
    have post := half_close_core aR aM cB hH kK cC _ _ half
    rw [(finish_kept aR aM cB hH kK cC live post.write finish).1]
    refine ⟨?_, And.intro post.write (messages_done post.read)⟩
    exact {
      segment := post.segment.trans (pushed.segment.trans initial.segment)
      carry := post.carry.trans (pushed.carry.trans initial.carry)
      reading := post.reading.trans (pushed.reading.trans initial.reading) }

/-- The error response ends writing. The only live exception is failure
to find the request in the separate table of saved exchanges. -/
theorem error_less {ex : connection.Info} (live : next.connection.live = true)
    (ready : s.write = .Ready) (error : ex.error.isSome = true)
    (run : rules.Http1.send_error aR aM cB hH kK cC s ex = ok next) :
    Less next s ∨ (s.exchanges.get s.oldest = ok none ∧ next = s) := by
  cases (send_error_iff ..).mp run with
  | noError no _ => simp [no] at error
  | noExchange =>
    rename_i _ _ _ get eq
    exact .inr ⟨get, eq⟩
  | encodeNone =>
    rename_i close
    rw [(close_core aR aM cB hH kK cC _ _ close).not_live] at live
    contradiction
  | commit =>
    rename_i encoder empty s1 s2 s3 _ r _ _ _ _ _ prefixRun _ _ resumed drop start
    have first : InputSame s s1 := by
      split at prefixRun
      · cases ok_eq_ok.mp prefixRun
        exact ⟨rfl, rfl, rfl⟩
      · have core := (send_core aR aM cB hH kK cC _ _ _ prefixRun).1
        exact ⟨core.segment, core.carry, core.reading⟩
    have middle := resume_after_connect_effect aR aM cB hH kK cC s1 s2 r _ resumed
    have second : InputSame s1 s2 := ⟨middle.segment, middle.carry, middle.reading⟩
    have dropped := drop_oldest_meta aR aM cB hH kK cC _ _ drop
    have third : InputSame s2 s3 := ⟨dropped.segment, dropped.carry, dropped.reading⟩
    obtain ⟨last, ended, done⟩ := error_end aR aM cB hH kK cC (asked := ex.asked) live start
    have frame := ((first.trans second).trans third).trans last
    left
    refine Less.write frame.segment frame.carry frame.reading (by omega) ?_
    simp only [writeLeft, ended, ready]
    split <;> decide

end Http1EngineReturns
