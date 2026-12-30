import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.Events
import Http1Engine.Effect.Http1.ReadMessage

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
open Http1EnginePorts Http1EngineRules

open fictionet_proto_http1 http1.decoder
open Http1EngineLengthBody (tailSlice tail_eq)

private theorem dispatch (ops : Supplied aR aM cB hH kK cC) (space : ReadSpace s)
    (path : DecoderPath s.decoder) (side : s.decoder.server = s.server)
    (piece : Held B) (bytes : Slice U8) (cursor : Usize) {st d}
    (run : s.decoder.step (tailSlice bytes piece.at) = ok (st, d)) :
    ∃ next, StepDispatchOutcome aR aM cB hH kK cC s next piece cursor d st
      (core.option.Option.is_none st.stop) := by
  let mid := { s with
    decoder := d, segment := some { piece with «at» := cursor }
    reading := { s.reading with
      started := core.option.Option.is_none st.stop
      again := core.option.Option.is_some st.event && core.option.Option.is_none st.stop } }
  have held : ReadSpace mid := {
    queues := space.queues, fit := space.fit, free := space.free
    request := space.request, body := space.body }
  cases event : st.event with
  | none =>
    by_cases stop : st.stop = some .Close
    · obtain ⟨_, result⟩ := gave_up_returns aR aM cB hH kK cC held.queues
      exact ⟨_, .noneGaveUp event stop result⟩
    exact ⟨_, .noneStay event stop rfl⟩
  | some ev =>
    obtain ⟨_, call⟩ := decoded_returns aR aM cB hH kK cC ops held path side bytes piece.at run event
    exact ⟨_, .someEvent ev event call⟩

/-- The same read follows a fresh request, a fresh response, or a previous step. -/
theorem read_current (ops : Supplied aR aM cB hH kK cC) (space : ReadSpace s)
    (path : DecoderPath s.decoder) (side : s.decoder.server = s.server)
    {base : Http1 B H K C HEAD LINES PENDING USER WIRE} {piece : Held B}
    (input : base.segment = some piece)
    (finish : ∀ next bytes rest st d cursor started,
      ReadMsgStepPost aR aM cB hH kK cC base s next piece bytes rest st d cursor started →
      ReadMessageRun aR aM cB hH kK cC base (true, next)) :
    Returns (rules.Http1.read_message aR aM cB hH kK cC base) := by
  refine (read_segment aR path ops.read piece).elim fun bytes segment => ?_
  have view := segment.left
  have decoded := segment.right
  obtain ⟨⟨st, d⟩, run⟩ := decoded
  have limit := (step_within path run).1
  obtain ⟨cursor, add, _⟩ := Http1Bridge.usize_add_ok piece.at st.consumed (offset_fits bytes piece.at limit)
  obtain ⟨next, done⟩ := dispatch aR aM cB hH kK cC ops space path side piece bytes cursor run
  exact ⟨_, (read_message_iff ..).mpr (finish next bytes _ st d cursor _ {
    seg_eq := input, bytes0 := view, tail := tail_eq _ _, dec_step := run
    consumed_add := add, b3_eq := rfl, disp := done })⟩

end Http1EngineReturns
