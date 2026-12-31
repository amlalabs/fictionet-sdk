module

public import FictionetLayerTcp.Groups.conn_DEFAULT_R2_MS
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import all FictionetLayerTcp.Groups.conn_DEFAULT_R2_MS

/-! # `Settings::DEFAULT`, the one place proofs read it

Default settings for a new application connection.

`DEFAULT_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.Settings.DEFAULT`; every other proof rewrites with
it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Settings::DEFAULT`. -/
theorem conn.Settings.DEFAULT_eq
   :
  conn.Settings.DEFAULT = (
  {
    nagle := conn.Nagle.On,
    r2_ms := conn.DEFAULT_R2_MS,
    user_timeout_ms := seq.FAR,
    keep_alive_ms := seq.FAR,
    keep_alive_intvl_ms := conn.TCP_KEEPALIVE_INTVL_MS,
    keep_alive_probes := conn.TCP_KEEPALIVE_PROBES,
    fin_timeout_ms := conn.TCP_FIN_TIMEOUT_MS,
    reports := conn.ReportSwitch.On,
    tos := 0#u8,
    listener_tos := 0#u8,
    hop_limit := none,
    offer_timestamps := false,
    offer_ecn := conn.Ecn.Off,
    ack_delay_ms := 0#u64,
    algorithm := congestion.Algorithm.Reno,
    challenge_limit := conn.DEFAULT_CHALLENGE_LIMIT,
    challenge_interval_ms := conn.DEFAULT_CHALLENGE_INTERVAL_MS
  }) := by
  unfold conn.Settings.DEFAULT; rfl

theorem conn.Settings.DEFAULT_keep_alive_bounds :
    (1 ≤ conn.Settings.DEFAULT.keep_alive_intvl_ms.val ∧
      conn.Settings.DEFAULT.keep_alive_intvl_ms.val ≤ seq.FAR.val / 4) ∧
    (2 ≤ conn.Settings.DEFAULT.keep_alive_probes.val ∧
      conn.Settings.DEFAULT.keep_alive_probes.val ≤ 127) := by
  rw [conn.Settings.DEFAULT_eq, conn.TCP_KEEPALIVE_INTVL_MS_eq,
    conn.TCP_KEEPALIVE_PROBES_eq, seq.FAR_val]
  decide

end fictionet_layer_tcp

end
