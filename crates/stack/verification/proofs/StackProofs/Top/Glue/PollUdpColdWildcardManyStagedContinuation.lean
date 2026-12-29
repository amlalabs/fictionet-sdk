import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollUdpColdWildcardManyPublicAcquisition
import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedPull
import StackProofs.Top.Glue.PollConfiguredNativeHooks

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerRfc UdpLayerTop Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

variable {E : Type} {linkBase : lm.State} {mtu : U32}
variable {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
variable {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize}

private theorem ColdWildcardLowerAt.set_acquiring4
    {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws lm R MB pack.Rel₁}
    {before after : stackOn! lm R MB} {active : Bool} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (lower : ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor before target ll lh il ih)
    (valid : StackUdpSourcesValid before)
    (run : Stack.set_acquiring4 lm.mem before active = ok after) :
    let enabled := match before.link.medium with | .Ethernet => active | .Ip => false
    StackUdpSourcesValid after ∧ after.link = before.link ∧ after.last_now = before.last_now ∧
    ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor after target ll lh
      (il ++ [.evolved (.normal (.setAcquiring4 enabled))]) (ih ++ [.above (.call (.acquiring enabled))]) := by
  intro enabled
  rcases lower with staged | aligned
  · obtain ⟨ip, native, _, reached⟩ := staged.ip.set_acquiring4_step enabled
    have written : after = { before with ip } := by
      unfold Stack.set_acquiring4 at run
      cases medium : before.link.medium <;>
        simp only [enabled, medium, Bool.and_true, Bool.and_false] at native run <;>
        rw [native, Std.bind_ok] at run <;> exact (Library.ok_inj run).symm
    have clock := ip_set_acquiring4_keeps_now native
    rw [written]
    refine ⟨valid.of_cache_eq rfl rfl, rfl, rfl, Or.inl ⟨staged.link, staged.targetTime, reached, ?_⟩⟩
    change ip.host.now.val ≤ callTime before.last_now
    rw [clock]
    exact staged.clock
  · obtain ⟨valid', link, clock, next⟩ := coldWildcardIngress_set_acquiring4 aligned valid run
    exact ⟨valid', link, clock, Or.inr next⟩

end StackGlue.Poll
