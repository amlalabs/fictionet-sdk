import FictionetLayerTcp

/-! # `Conn::reset_settings`, the one place proofs read it

OPEN starts a row from the default settings: its idle timer off, no
keep-alive owed or due, no user-timeout deadline, no soft error, the default
retransmission and challenge limits, ECN off and the default congestion
control; then its cold mask is refreshed (`refresh_cold_mask`).

`reset_settings_eq` states the call as `refresh_cold_mask` of
`settingsReset`. It is the only proof that unfolds
`user.Conn.reset_settings`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row `refresh_cold_mask` gets: the default settings and the row's
idle, keep-alive, user-timeout, error, limit, ECN and congestion-control state
cleared. -/
def settingsReset (self : conn.Conn B E) : conn.Conn B E :=
  { self with
    incarnation :=
      { self.incarnation with
        idle := conn.Idle.Off,
        keep_alive_owed := conn.KeepAlive.No,
        keep_alive_at := seq.FAR,
        user_timeout_at := seq.FAR,
        soft_error := none,
        retrans := conn.RetransLimits.DEFAULT,
        challenge := conn.ChallengeLimit.DEFAULT,
        ecn := conn.EcnState.OFF,
        cc := conn.Cc.DEFAULT },
    settings := conn.Settings.DEFAULT }

theorem reset_settings_eq (self : conn.Conn B E) :
    user.Conn.reset_settings iR iM eR eM self =
      conn.Conn.refresh_cold_mask iR iM eR eM (settingsReset self) := by
  unfold user.Conn.reset_settings settingsReset
  rfl

end TcpEffect
