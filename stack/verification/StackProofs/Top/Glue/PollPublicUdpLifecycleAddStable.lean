import StackProofs.Top.Glue.PollPublicUdpLifecycleAddLayerFrame
import StackProofs.Top.Glue.PollUdpConfiguredStable
import StackProofs.Top.Glue.PollUdpRetainedBundleDeferrals

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage UdpLayerSim UdpLayerTop UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- An actual public add is silent in the existing configured UDP RFC history,
even when it physically clears one or more empty Leaving-row deferrals. -/
theorem UdpAddLayerFrame.configured_udp {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpState}
    (frame : UdpAddLayerFrame udp before after)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {events : List UdpConfiguredEvent} {history : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable (udpMemOf udp) c₀ facts₀ n before events history q tagged) :
    UdpConfiguredStable (udpMemOf udp) c₀ facts₀ n after events history q tagged := by
  exact { st with
    body := st.body.with_deferrals frame.fields frame.count fun i =>
      (frame.row i).imp_right fun ⟨old, read, _, cleared⟩ => ⟨old, false, read, cleared⟩ }

theorem UdpAddLayerFrame.configured_udp_rel
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpState}
    (frame : UdpAddLayerFrame udp before after) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {events : List UdpConfiguredEvent} {history : List UdpPullHistoryItem}
    (st : UdpConfiguredStableRel (udpMemOf udp) c₀ facts₀ n before events history) :
    UdpConfiguredStableRel (udpMemOf udp) c₀ facts₀ n after events history := by
  obtain ⟨q, tagged, state⟩ := st
  exact ⟨q, tagged, frame.configured_udp state⟩

#print axioms UdpAddLayerFrame.configured_udp
#print axioms UdpAddLayerFrame.configured_udp_rel

end StackGlue.Poll
