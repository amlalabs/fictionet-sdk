import StackProofs.Top.Glue.PollUdpColdWildcardManyPublicPullPhase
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

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The native refresh writes only the socket generation's acquisition flag. -/
theorem refresh_ipv4_bootstrap_udp_frame
    {before after : Socks} {active : Bool}
    (run : sockets.upper.SocketSet.refresh_ipv4_bootstrap tcp udp before = ok (active, after)) :
    after.udp = before.udp := by
  unfold sockets.upper.SocketSet.refresh_ipv4_bootstrap at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2
  rfl

/-- Native acquisition preparation conditionally synchronizes sockets, then
refreshes the flag on that same returned table. -/
theorem coldWildcardMany_prepare_sockets_bootstrap_of_run
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp) {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {n : Usize} {at_ : iface.InterfaceOf R MB} {before after : Socks} {active : Bool}
    {history : ColdWildcardEgressHistory}
    (valid : StackUdpSourcesValid at_.stack)
    (initial : history.At udp c₀ facts₀ n before)
    (run : iface.InterfaceOf.prepare_sockets_bootstrap tcp udp at_ before = ok (active, after)) :
    history.Reaches udp c₀ facts₀ n after := by
  unfold iface.InterfaceOf.prepare_sockets_bootstrap at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨synced, prepare, refresh⟩ := Library.bind_ok_inv run
  have udpEq := refresh_ipv4_bootstrap_udp_frame refresh
  have prepared : history.Reaches udp c₀ facts₀ n synced := by
    split at prepare
    · exact coldWildcardMany_sync_sockets_of_run storage addresses hSendFacts valid initial prepare
    · cases Library.ok_inj prepare
      exact ColdWildcardEgressHistory.reaches_self initial
  obtain ⟨reached, added, live, addedEq⟩ := prepared
  refine ⟨reached, added, ?_, addedEq⟩
  unfold ColdWildcardEgressHistory.At at *
  rw [udpEq]
  exact live

/-- The actual stack acquisition switch changes IP only. It records the
exact routed model and API observation at the returned state and keeps the
clock needed by the subsequent native receive. -/
theorem coldWildcardIngress_set_acquiring4
    {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
    {pack : LinkBundlePack linkBase mtu E}
    {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}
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

#print axioms refresh_ipv4_bootstrap_udp_frame
#print axioms coldWildcardMany_prepare_sockets_bootstrap_of_run
#print axioms coldWildcardIngress_set_acquiring4

end StackGlue.Poll
