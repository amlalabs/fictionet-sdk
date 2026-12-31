import Http1Engine.PublicReturns

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

theorem fields_returns : Returns (Http1.fields aR aM cB hH kK cC s) :=
  by
    simp only [Http1.fields, fictionet_proto_http1.http1.decoder.Decoder.impl.fields, bind_ok]
    cases s.hidden_field <;> exact ⟨_, rfl⟩

end Http1EngineReturns
