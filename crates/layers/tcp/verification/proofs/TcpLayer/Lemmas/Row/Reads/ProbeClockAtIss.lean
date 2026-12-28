import TcpLayer.Effect.Output.Probing
import TcpLayer.Inv.TopInv.RowDefs.RowMatchesIncDef

/-! # No probe of a closed window while our SYN is unacknowledged, or with a segment in flight -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32} {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}

namespace TcpLayerTopRowReads

/-- A row with a probe's wait set or a probe owed would be probing (`WindowProbeSync.asks`), and nothing
probes while SND.UNA is not past the ISS. -/
theorem no_probes_of_una_le_iss
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple row.state) (notTimeWait : row.state ≠ .TimeWait)
    (unacked : row.send.una.val ≤ row.send.iss.val) : ¬ Probes row := by
  intro probes
  have probing := (matched.window_probe_sync.asks four notTimeWait).probing probes
  rw [TcpEffect.probing_of_una_le_iss unacked] at probing
  cases probing

theorem probe_ms_zero_of_una_le_iss
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple row.state) (notTimeWait : row.state ≠ .TimeWait)
    (unacked : row.send.una.val ≤ row.send.iss.val) : row.retrans.probe_ms = 0#u64 :=
  not_not.mp fun running => no_probes_of_una_le_iss matched four notTimeWait unacked (.inl running)

/-- A probe goes only with nothing in flight. -/
theorem probe_ms_zero_of_flight
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple row.state) (notTimeWait : row.state ≠ .TimeWait)
    (flight : row.send.una.val < row.send.max.val) : row.retrans.probe_ms = 0#u64 := by
  by_contra running
  have probing := (matched.window_probe_sync.asks four notTimeWait).probing (.inl running)
  rw [TcpEffect.probing_of_max_ne fun e => flight.ne (congrArg UScalar.val e.symm)] at probing
  cases probing

end TcpLayerTopRowReads
