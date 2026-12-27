import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Effect.Tcp.StepClock

/-! # A row quiet at the call time is quiet at the stepped clock

The handshake callers state a row's quiet timer at the host form's clock for
the call; the clock step lands on that clock (`ClockInv.clock_eq`), so no
timer of the row is due at the stepped clock either (`wake_of_quiet`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerArriveSynMtu

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type}

/-- No timer of a row quiet at the call's host-form clock is due at the
clock `step_clock` lands on. -/
theorem wake_of_quiet {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (quiet : ¬ (row.timers.wake.val ≤
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR)) :
    ∀ eff s1, Tcp.step_clock mem s now = ok (eff, s1) →
      ¬ (row.incarnation.timers.wake.val ≤ eff.val ∧
        row.incarnation.timers.wake.val < seq.FAR.val) := by
  rintro eff s1 clock ⟨due, finite⟩
  obtain ⟨actual, actualClock, effVal, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  obtain rfl := (Prod.mk.inj (Library.ok_inj (actualClock.symm.trans clock))).1
  have time : actual.val =
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
    change actual.val = max (callTime now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l)
    rw [effVal, ← rel.clock_inv.clock_eq, Nat.max_comm]
  exact quiet ⟨time ▸ due, finite⟩

end TcpLayerArriveSynMtu
