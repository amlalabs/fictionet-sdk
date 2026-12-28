import TcpLayer.Inv.TopInv.RowDefs.WindowProbeSync
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Row.Reads.ProbeClockAtIss

/-! # The probes of a closed window after a crossing `<SYN>`

The crossing `<SYN>` acknowledges nothing: our SYN stays unacknowledged and no window is probed. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopHandshakeSynSentCrossingStep (crossingInc crossingInc_entries)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentCrossingFields

variable {deviceMtu : Aeneas.Std.U32} {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
  {inc : Inc Msg} {a' : Agreed} {x : Rx} {m : RecvMore}

theorem crossing_window_probe_sync (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple row.state) (open_ : row.state ≠ .TimeWait) (una : row.send.una = row.send.iss) (probes : Part.probes.Same row row')
    (unacked : (sndState a' (inc.proto ++ [.received x])).synAcked = false) :
    Fld.window_probe_sync.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  have none_ := TcpLayerTopRowReads.no_probes_of_una_le_iss hm four open_ (congrArg UScalar.val una).le
  have fields := probes.1
  simp only [probeFields, Prod.mk.injEq] at fields
  simp only [Fld.holds, crossingInc_entries]
  refine .of_not_synAcked (by rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx]; exact unacked)
    (fields.1.trans (not_not.mp fun running => none_ (.inl running))) ?_
  rw [fields.2.2.2.2]
  cases owed : row.retrans.probe_owed with
  | No => rfl
  | Owed => exact absurd (.inr owed) none_

end TcpLayerTopHandshakeSynSentCrossingFields

#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_window_probe_sync
