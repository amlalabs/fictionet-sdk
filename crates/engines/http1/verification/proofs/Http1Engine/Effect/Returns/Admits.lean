import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.RoomAbove

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

theorem admits_returns : Returns (Http1.admits aR aM cB hH kK cC s) :=
  by
    obtain ⟨_, room⟩ := command_room_returns aR aM cB hH kK cC s
    simp only [Http1.admits, room, bind_ok]
    split <;> first | exact ⟨_, rfl⟩ | split <;> exact ⟨_, rfl⟩

end Http1EngineReturns
