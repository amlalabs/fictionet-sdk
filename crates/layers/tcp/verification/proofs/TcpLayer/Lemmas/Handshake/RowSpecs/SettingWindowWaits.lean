import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsQuiet
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser

/-! # A setting keeps the wait for the window -/

open fictionet_layer_tcp
open TcpLayerTopInv TcpProtoSpec
open TcpLayerTopStreamResendGate (R2Blocked)

set_option autoImplicit false

namespace TcpLayerTopHandshakeRowSpecs

/-- A status, a setting and a RELEASE add neither text nor a CLOSE. -/
theorem waitQuiet_user {M : Type} {time : Nat} {call : UserCall}
    (quiet : TcpLayerTopHandshakeUserTrace.IsStatusOrSetting call ∨ call = .release) :
    WaitQuiet (M := M) (.user time call) := by
  cases call <;> simp_all [WaitQuiet, TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting]

/-- A setting keeps what waits for the window: it changes none of the timers and marks the wait reads. What R2 stopped it
leaves stopped, or the row owes it now. -/
theorem SettingPreserves.window_waits {B E M : Type} {before after : conn.Conn B E} {a : Agreed}
    {log : List (Entry M)} (kept : SettingPreserves before after)
    (blocked : R2Blocked before before.now → after.owes = true ∨ R2Blocked after before.now) (waits : WindowWaits before a log) :
    WindowWaits after a log := by
  have probes := kept.retrans_probes
  simp only [probeFields, Prod.mk.injEq] at probes
  exact waits.of_frame kept.still_due
    (by rw [kept.now]) kept.retrans_una
    (by unfold TcpEffect.rtoMs; rw [show after.incarnation.rtt = before.incarnation.rtt from kept.rtt])
    kept.ecn_hold (by rw [kept.timer_retx]) (.inl kept.timer_persist) kept.retrans_first kept.retrans_retry
    probes.1 probes.2.2.2.2 (congrArg (·.ts_bytes_at) kept.send_cold) (kept.state.trans ·) kept.owes_mono
    (fun opens => ⟨kept.state.symm.trans opens, .inl kept.timer_persist⟩)
    (stopped := fun ⟨due, held⟩ => (blocked held).symm.imp
      (⟨due.imp (mt probes.2.2.2.2.symm.trans) kept.retrans_first.trans, ·⟩) .inl)
    (counts := fun ⟨put, begun, counts⟩ =>
      ⟨⟨kept.retrans_first.symm.trans put, probes.2.1 ▸ begun, kept.retrans_count ▸ counts⟩, fun off =>
        ⟨kept.ecn_hold.trans off, (congrArg Aeneas.Std.UScalar.val kept.timer_retx).le⟩⟩)

end TcpLayerTopHandshakeRowSpecs
