import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedMark
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullOwedFirst
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietHeads
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullRunFacts
import StackProofs.Top.Glue.PollUdpColdWildcardManySyncLog
import StackProofs.Top.Glue.PollUdpColdWildcardManySyncRead
import StackProofs.Top.Glue.PollUdpSourceCacheIngress
import StackProofs.Top.Glue.PollUdpColdWildcardManyPublicReceive
import StackProofs.Top.Glue.PollNativeUnifiedIpControl
import StackProofs.Top.Glue.PollEntryAdmittedClockClosing

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerRfc Machines Machines.Calls
open StackEffect.StorageSliceVec
open FictionetSpec.Ip.Host IpLayerTop
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The actual stack acquisition switch changes IP only. It records the
exact routed model and API observation at the returned state and keeps the
clock needed by the subsequent native receive. -/
theorem coldWildcardIngress_set_acquiring4
    {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
    {pack : LinkBundlePack linkBase mtu E}
    {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {before after : Stack R MB} {active : Bool}
    (lower : ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor before ll lh il ih)
    (valid : StackUdpSourcesValid before)
    (run : Stack.set_acquiring4 before active = ok after) :
    let enabled := match before.link.medium with | .Ethernet => active | .Ip => false
    StackUdpSourcesValid after ∧ after.link = before.link ∧ after.last_now = before.last_now ∧
    ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor after ll lh
      (il ++ [.evolved (.normal (.setAcquiring4 enabled))]) (ih ++ [.above (.call (.acquiring enabled))]) := by
  intro enabled
  obtain ⟨ip, native, _, reached⟩ := lower.ip.set_acquiring4_step enabled
  have written : after = { before with ip } := by
    unfold Stack.set_acquiring4 at run
    cases medium : before.link.medium <;>
      simp only [enabled, medium, Bool.and_true, Bool.and_false] at native run <;>
      rw [native, Std.bind_ok] at run <;> exact (Library.ok_inj run).symm
  have clock := ip_set_acquiring4_keeps_now native
  rw [written]
  exact ⟨valid.of_cache_eq rfl rfl, rfl, rfl, lower.link, reached, by
    change ip.host.now.val ≤ callTime before.last_now
    rw [clock]
    exact lower.clock⟩

#print axioms coldWildcardIngress_set_acquiring4

end StackGlue.Poll
