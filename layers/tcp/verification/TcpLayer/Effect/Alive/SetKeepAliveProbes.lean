import FictionetLayerTcp.Groups.alive_Conn_set_keep_alive_probes

/-! # `Conn::set_keep_alive_probes`, the one place proofs read it

`set_keep_alive_probes` clamps `probes` into `[2, 127]` and stores it in
`settings.keep_alive_probes`. `set_keep_alive_probes_eq` is the only proof
that unfolds `alive.Conn.set_keep_alive_probes`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- Clamp `probes` into `[2, 127]`. -/
def clampedKeepAliveProbes (probes : U8) : U8 :=
  if probes < 2#u8 then 2#u8
  else if probes > 127#u8 then 127#u8
  else probes

/-- Effect lemma for `Conn::set_keep_alive_probes`. -/
theorem set_keep_alive_probes_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (probes : U8) :
    alive.Conn.set_keep_alive_probes iR iM eR eM row probes =
      ok { row with settings := { row.settings with keep_alive_probes := clampedKeepAliveProbes probes } } := by
  unfold alive.Conn.set_keep_alive_probes clampedKeepAliveProbes
  split_ifs <;> rfl

end TcpEffect
