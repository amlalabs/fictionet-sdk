import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict

/-! # Nothing is put off between two probes of a closed window -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

/-- While the wait after a probe runs, no segment waits for the layer below. -/
theorem RowRecovery.probe_apart {deviceMtu : U32} {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (recovery : RowRecovery row inc) (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple row.state) (probed : row.retrans.probe_ms ≠ 0#u64) :
    row.retrans.first_handoff = .None := by
  by_cases closing : row.state = .TimeWait
  · exact (recovery.deferred_origin four).non_live_no_handoff (.inr (.inr closing))
  · exact (matched.window_probe_sync.asks four closing).handoff probed

end TcpLayerTopRowRecovery
