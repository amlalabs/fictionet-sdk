import FictionetLayerTcp

/-! Opening a connection restores its configurable settings, protocol limits,
and congestion control defaults. The active and passive paths initialize
their runtime state separately. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

def settingsReset (self : conn.Conn B E) : conn.Conn B E :=
  { self with
    incarnation :=
      { self.incarnation with
        retrans := conn.RetransLimits.DEFAULT,
        challenge := conn.ChallengeLimit.DEFAULT,
        ecn := conn.EcnState.OFF,
        cc := conn.Cc.DEFAULT },
    settings := conn.Settings.DEFAULT }

theorem reset_settings_eq (self : conn.Conn B E) :
    user.Conn.reset_settings iR iM eR eM self =
      ok (settingsReset self) := rfl

end TcpEffect
