import Http1Engine.PublicReturns
import Http1Engine.Effect.Http1.TimeoutDeadline
import Http1Engine.Effect.Http1.ServerFinal
import Http1Engine.Effect.Http1.RetryCountedFields

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EnginePorts Http1EngineRuns

private theorem field_count (calls : HeadCalls hH) (h : H) (n : Usize) (bytes : Slice U8)
    (total : Option Usize) (i : Usize) :
    Returns (rules.fields_room_loop hH h n bytes total i) := by
  rw [rules.fields_room_loop.eq_1]
  split
  · split
    · obtain ⟨j, inc, greater⟩ := Http1Bridge.usize_add_ok i 1#usize (by scalar_tac)
      obtain ⟨row, entry⟩ := calls.field h i
      cases total with
      | none => simp [core.option.Option.is_some] at *
      | some total =>
        cases row with
        | none =>
          simp only [entry, inc, bind_ok]
          exact field_count calls h n bytes none j
        | some field =>
          obtain ⟨_, nm⟩ := part_returns bytes field.name.start field.name.end
          obtain ⟨_, value⟩ := part_returns bytes field.value.start field.value.end
          simp only [entry, nm, value, lift, inc, bind_ok]
          exact field_count calls h n bytes _ j
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
termination_by n.val - i.val
decreasing_by all_goals scalar_tac

private theorem fields_room (calls : HeadCalls hH) (h : H) (lines : Usize) :
    Returns (rules.fields_room hH h lines) := by
  obtain ⟨_, count⟩ := calls.count h
  obtain ⟨_, view⟩ := calls.octets h
  simp only [rules.fields_room, count, view, lift, bind_ok]
  split
  · exact ⟨_, rfl⟩
  · exact field_count hH calls h _ _ _ _

/-- Measuring a response returns even if a field is missing or the count overflows. -/
theorem response_length_returns (calls : HeadCalls hH) (h : H)
    (version : fictionet_proto_http1.http1.start.Version) (status : U16)
    (reason : fictionet_codec.parse.Span) (kind : fictionet_proto_http1.http1.head.BodyKind) (drain : Bool) :
    Returns (rules.Http1.response_length aR aM cB hH kK cC s h version status reason kind drain) := by
  obtain ⟨bytes, view⟩ := calls.octets h
  obtain ⟨_, part⟩ := part_returns bytes reason.start reason.end
  obtain ⟨_, facts⟩ := CountedFields.facts_returns calls h
  obtain ⟨_, first⟩ := Http1Timeout.oldest_returns s
  simp only [rules.Http1.response_length, view, part, facts, first, lift, bind_ok]
  refine CodecInputProofs.bind_total _ _ ?_ fun extra => ?_
  · repeat' first | exact ⟨_, rfl⟩ | split | simp only [closes_response_body, bind_ok, uncurry_apply_pair]
  · refine CodecInputProofs.bind_total _ _ (fields_room hH calls _ _) fun counted => ?_
    cases counted <;> exact ⟨_, rfl⟩

theorem short_room_returns (calls : HeadCalls hH)
    (reads : ∀ b, Returns (aR.as_ref b)) (cmd : Command B H) :
    Returns (rules.Http1.short_room aR aM cB hH kK cC s cmd) := by
  unfold rules.Http1.short_room
  split
  case isFalse => exact ⟨_, rfl⟩
  cases cmd
  case Request h _ method target _ room _ _ =>
    obtain ⟨bytes, view⟩ := calls.octets h
    obtain ⟨_, m⟩ := part_returns bytes method.start method.end
    obtain ⟨_, t⟩ := part_returns bytes target.start target.end
    obtain ⟨_, read⟩ := reads room
    obtain ⟨_, count⟩ := fields_room hH calls h LINES
    simp only [view, m, t, lift, read, count, bind_ok]
    repeat' first | exact ⟨_, rfl⟩ | split
  case FinishWith h room =>
    obtain ⟨_, read⟩ := reads room
    obtain ⟨_, count⟩ := fields_room hH calls h LINES
    simp only [lift, read, count, bind_ok]
    repeat' first | exact ⟨_, rfl⟩ | split
  case Response h _ version status reason room kind drain =>
    obtain ⟨_, measured⟩ := response_length_returns aR aM cB hH kK cC s calls h version status reason kind drain
    obtain ⟨_, read⟩ := reads room
    simp only [measured, read, bind_ok]
    repeat' first | exact ⟨_, rfl⟩ | split
  all_goals exact ⟨_, rfl⟩

end Http1EngineReturns
