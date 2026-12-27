import TcpLayer.Lemmas.Handshake.Arrive.Base.CeRoute
import TcpLayer.Lemmas.Flow.OneConnection

/-! # `CeRoute` for a row with no timer due at the stepped clock

`ceRoute_of_quiet`: a segment to a found row that is neither LISTEN,
TIME-WAIT nor CLOSED and has no timer due at `max (callTime now) s.clock`
(the clock `step_clock` lands on) is a `CeRoute`. The stepped clock is below
`FAR` (`effNow_lt_far`), so no TIME-WAIT deadline at `FAR` fires either.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly

set_option autoImplicit false

namespace TcpLayerArriveSynMtu

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type}

/-- **A segment to a found row that reads no MTU, with no timer due at the
stepped clock, is a `CeRoute`.** -/
theorem ceRoute_of_quiet {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {b : Bl} {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (target : TargetsRow mem s b i row hasFin)
    (notListen : row.state ≠ .Listen) (notTw : row.state ≠ .TimeWait)
    (notClosed : row.state ≠ .Closed)
    (quiet : ¬ (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR)) :
    CeRoute mem s now b :=
  ceRoute_of_slot laws rel.clock_inv.cookie_ack_mtu_zero target
    (TcpLayerFlow.oneConnection_of_topRel rel) notListen notTw notClosed
    (fun eff s1 clock due => by
      obtain ⟨rfl, -⟩ := TcpLayerStepClock.step_clock_ok mem clock
      rw [TcpLayerStepClock.effNow_val] at due
      exact quiet ⟨due.1, due.2⟩)
    (fun eff s1 clock far => by
      obtain ⟨rfl, -⟩ := TcpLayerStepClock.step_clock_ok mem clock
      have below := TcpLayerStepClock.effNow_lt_far s now rel.clock_inv.clock_lt_far
      rw [far.1] at below
      exact Nat.lt_irrefl _ below)

/-- `ceRoute_of_quiet` with the row quiet at the call's host-form clock, which
is the stepped clock (`clock_eq`). -/
theorem ceRoute_of_hostQuiet {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {b : Bl} {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (target : TargetsRow mem s b i row hasFin)
    (notListen : row.state ≠ .Listen) (notTw : row.state ≠ .TimeWait)
    (notClosed : row.state ≠ .Closed)
    (quiet : ¬ (row.timers.wake.val ≤
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR)) :
    CeRoute mem s now b :=
  ceRoute_of_quiet rel target notListen notTw notClosed fun due => quiet ⟨by
    change _ ≤ max (callTime now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l)
    rw [← rel.clock_inv.clock_eq]
    exact due.1, due.2⟩

end TcpLayerArriveSynMtu
