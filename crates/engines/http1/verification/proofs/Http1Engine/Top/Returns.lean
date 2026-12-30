import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.Live
import Http1Engine.Effect.Returns.Overrun
import Http1Engine.Effect.Returns.Request
import Http1Engine.Effect.Returns.Response
import Http1Engine.Effect.Returns.Fields
import Http1Engine.Effect.Returns.Field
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

/-- Return of all public calls is equivalent to the reader
obligations on live iterations reached by those calls. -/
theorem public_returns_iff (HEAD LINES PENDING USER WIRE : Usize) :
    PublicReturns aR aM cB hH kK cC HEAD LINES PENDING USER WIRE ↔
    LoopObligations aR aM cB hH kK cC HEAD LINES PENDING USER WIRE := by
  refine ⟨obligations_of_public aR aM cB hH kK cC, fun proof =>
    ⟨new_returns aR aM cB hH kK cC HEAD LINES PENDING USER WIRE, ?_⟩⟩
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
    take_below := take_below_of_obligations aR aM cB hH kK cC s proof ops run
    step := step_of_obligations aR aM cB hH kK cC s proof ops run }

/-- Construction and every next public call return, even after refusals. -/
theorem public_returns (HEAD LINES PENDING USER WIRE : Usize) :
    PublicReturns aR aM cB hH kK cC HEAD LINES PENDING USER WIRE :=
  (public_returns_iff aR aM cB hH kK cC HEAD LINES PENDING USER WIRE).mpr
    (selected_returns aR aM cB hH kK cC HEAD LINES PENDING USER WIRE)

end Http1EngineReturns
