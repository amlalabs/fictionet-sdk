import TcpLayer.Effect.Output.ProbeStep

/-! # The state a window probe timeout leaves

`probe_timeout_state`: on a row that probes the peer's window (`probing`), a run of
`Conn::probe_timeout` that ends the row (R2) leaves it CLOSED or back in LISTEN. One that
goes on keeps the row's state and its TIME-WAIT clock. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopDataTick

theorem probe_timeout_state {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {c out : conn.Conn B E} {now : U64} {b : Bool}
    (probing : TcpEffect.probing c = true)
    (run : output.Conn.probe_timeout bR bM eR eM c now = ok (b, out)) :
    (b = true → out.incarnation.state = .Closed ∨ out.incarnation.state = .Listen) ∧
    (b = false → out.incarnation.state = c.incarnation.state ∧
      out.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
      out.incarnation.tw_at_far = c.incarnation.tw_at_far) := by
  rcases TcpEffect.probe_timeout_cases probing run with ⟨rfl, -, counted⟩ | ⟨rfl, -, rfl⟩
  · exact ⟨fun _ => TcpEffect.state_of_ended counted, fun no => Bool.noConfusion no⟩
  · exact ⟨fun no => Bool.noConfusion no, fun _ => ⟨rfl, rfl, rfl⟩⟩

end TcpLayerTopDataTick
