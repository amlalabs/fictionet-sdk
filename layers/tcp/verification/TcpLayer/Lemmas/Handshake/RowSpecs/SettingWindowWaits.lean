import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsQuiet
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser

/-! # A setting keeps the wait for the window -/

open fictionet_layer_tcp
open TcpLayerTopInv TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopHandshakeRowSpecs

/-- A status, a setting and a RELEASE add neither text nor a CLOSE. -/
theorem waitQuiet_user {M : Type} {time : Nat} {call : UserCall}
    (quiet : TcpLayerTopHandshakeUserTrace.IsStatusOrSetting call ∨ call = .release) :
    WaitQuiet (M := M) (.user time call) := by
  cases call <;> simp_all [WaitQuiet, TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting]

/-- A setting keeps what waits for the window: it changes none of the timers and marks the wait reads. -/
theorem SettingPreserves.window_waits {B E M : Type} {before after : conn.Conn B E} {a : Agreed}
    {log : List (Entry M)} (kept : SettingPreserves before after) (waits : WindowWaits before a log) :
    WindowWaits after a log :=
  waits.of_frame (.imp kept.owes_mono fun put_off => by rw [kept.cold_deferred]; exact put_off)
    (by rw [kept.now]) kept.retrans_una
    (by simp only [TcpEffect.rtoMs_val]; rw [show after.incarnation.rtt = before.incarnation.rtt from kept.rtt])
    kept.ecn_hold (by rw [kept.timer_retx]) (by rw [kept.timer_persist]) kept.retrans_first kept.retrans_retry
    (congrArg (·.ts_bytes_at) kept.send_cold) (kept.state.trans ·)

end TcpLayerTopHandshakeRowSpecs
