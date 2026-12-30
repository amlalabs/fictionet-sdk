import TcpLayer.Top.Wake.Never
import StackProofs.Top.Glue.PollPublicClockContextObservationsWake
import StackProofs.Top.Glue.PollEntryIpAdmittedClockSpec
import StackProofs.Top.Glue.PollConfiguredBoundaryLessons
import StackProofs.Top.Glue.PollConfiguredNativeAdmissionCore
import StackProofs.Top.Glue.PollCachedGuardsCache
import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge
import StackProofs.Top.Glue.PollPublicUdpLifecycleHandlesCore
import TcpLayer.Top.Calls.HalfOpenArmed
import TcpLayer.Top.Wake.ReachedRow

/-! # What a reached state gives the wake reads

`tcp_host_sound_of_open_resolution` reads the facts the TCP deadline needs from
the reached TCP relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)
open TcpTop (TcpHostSound)

set_option autoImplicit false

namespace StackGlue.Poll

/-- The reached TCP relation gives the facts the TCP deadline needs. -/
theorem tcp_host_sound_of_open_resolution
    {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws mem}
    {tcpCfg : TcpProtoSpec.HostCalls.TcpHostConfig} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {t : fictionet_layer_tcp.Tcp TM B G C O} {g₃ h₃}
    (rel : TcpLayerTopJoin.OpenResolutionRelWithSettle mem tcpLaws tcpCfg tcpKey cookieKey deviceMtu t g₃ h₃) :
    TcpHostSound mem t := by
  have armed := fun count i row counted inside read =>
    TcpTop.half_open_armed (count := count) (at_ := i) (row := row) rel counted inside read
  obtain ⟨_, _, top, _, _, _, _⟩ := rel
  obtain ⟨_, _, hRowsPlus, _, _⟩ := top.witness
  obtain ⟨n, hCnt, _⟩ := hRowsPlus.1.count_ok
  refine ⟨⟨n, hCnt⟩, top.clock_inv.clock_lt_far, ?_, fun i row hRow => ?_, armed⟩
  · exact ⟨_, (TcpLayerTopInv.owedLaw tcpLaws).as_ref t.owed, top.clock_inv.owed_cap_pos⟩
  · have hLt : i.val < n.val := by
      by_contra hGe
      have hNone := tcpLaws.rows.2.2.1 t.rows n i hCnt (by omega)
      rw [hRow] at hNone
      cases Library.ok_inj hNone
    exact TcpTop.row_sound top.toRel ⟨n, hCnt, hLt, hRow⟩

#print axioms tcp_host_sound_of_open_resolution

end StackGlue.Poll
