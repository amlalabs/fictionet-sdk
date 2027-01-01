import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.Live
import Http1Engine.Effect.Returns.Overrun
import Http1Engine.Effect.Returns.Request
import Http1Engine.Effect.Returns.Response
import Http1Engine.Effect.Returns.Fields
import Http1Engine.Effect.Returns.Field
import Http1Engine.Effect.Returns.FieldValue
import Http1Engine.Effect.Returns.Octets
import Http1Engine.Effect.Returns.Admits
import Http1Engine.Effect.Returns.HoldsUp
import Http1Engine.Effect.Returns.HoldsDown
import Http1Engine.Effect.Returns.RoomBelow
import Http1Engine.Effect.Returns.RoomAbove
import Http1Engine.Effect.Returns.Wake
import Http1Engine.Effect.Returns.Rest
import Http1Engine.Effect.Returns.GiveAbove
import Http1Engine.Effect.Returns.GiveBelow
import Http1Engine.Effect.Returns.TakeAbove
import Http1Engine.Effect.Returns.Loop
import Http1Engine.Effect.Returns.New

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Construction and every next public call return, even after refusals. -/
theorem public_returns (HEAD LINES PENDING USER WIRE : Usize) :
    PublicReturns aR aM cB hH kK cC HEAD LINES PENDING USER WIRE := by
  refine ⟨new_returns aR aM cB hH kK cC HEAD LINES PENDING USER WIRE, ?_⟩
  intro ops cfg opened turns s run
  exact {
    live := live_returns aR aM cB hH kK cC s
    overrun := overrun_returns aR aM cB hH kK cC s
    request := request_returns aR aM cB hH kK cC s
    response := response_returns aR aM cB hH kK cC s
    fields := fields_returns aR aM cB hH kK cC s
    field := field_returns aR aM cB hH kK cC s
    octets := octets_returns aR aM cB hH kK cC s ops.read
    admits := admits_returns aR aM cB hH kK cC s
    holds_up := holds_up_returns aR aM cB hH kK cC s
    holds_down := holds_down_returns aR aM cB hH kK cC s
    room_below := room_below_returns aR aM cB hH kK cC s
    room_above := room_above_returns aR aM cB hH kK cC s
    wake := wake_returns aR aM cB hH kK cC s run
    rest := rest_returns aR aM cB hH kK cC s ops.clone
    give_above := give_above_returns aR aM cB hH kK cC s run
    give_below := give_below_returns aR aM cB hH kK cC s ops run
    take_above := take_above_returns aR aM cB hH kK cC s ops run
    take_below := take_below_returns aR aM cB hH kK cC s ops run
    step := step_returns aR aM cB hH kK cC s ops run }

/-- Both additional read-only calls return in every state, including states
reached by refusals. They need only buffer reads and the head's three queries. -/
theorem read_helpers_return (ops : Supplied aR aM cB hH kK cC)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    (∀ label, Returns (Http1.field_value aR aM cB hH kK cC s label)) ∧
    (∀ h version status reason kind drain,
      Returns (rules.Http1.response_length aR aM cB hH kK cC s h version status reason kind drain)) := by
  exact ⟨field_value_returns aR aM cB hH kK cC s ops.read,
    response_length_returns aR aM cB hH kK cC s
      ⟨fun h => (ops.head h).1, fun h => (ops.head h).2.1, fun h => (ops.head h).2.2⟩⟩

end Http1EngineReturns
