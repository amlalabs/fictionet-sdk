import UdpLayer.Top.NewFacts
import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollInitialIface
import StackProofs.Top.Glue.PollStackConfigGen
import TcpLayer.Top.DeviceMtu.Rel
import StackProofs.Top.Glue.PollPublicUdpCheckedBindShadow
import UdpLayer.Step.BindAt
import UdpLayer.Top.SocketBind
import UdpLayer.Effect.RevokeEnded
import UdpLayer.Step.Send
import StackProofs.Top.Glue.PollUdpRetainedBundlePrepare
import UdpLayer.Step.Emit
import UdpLayer.Step.Unsent
import UdpLayer.Step.Deferred
import LayerDeferred
import UdpLayer.Step.Wake
import UdpLayer.Lemmas.NoHangs.Measure
import UdpLayer.Lemmas.Sim.ResolutionFailure
import StackProofs.Top.Glue.PollUdpRetainedBundleNew
import StackProofs.Top.Glue.PollUdpSyncSettings
import StackProofs.Top.Glue.PollEntryUdpConfiguredAdmission
import StackProofs.Top.Glue.PollPublicUdpLifecycleHandlesCore
import StackProofs.Top.Glue.PollStandardOwnedSocketConstructor
import StackProofs.Top.Glue.PollReceivePrep

/-! # Cold builder-order initialization for `InterfaceOf`, `Tcp`, `Udp`, and `SocketSet`

Matches the exact call sequence of the Net builders (`crates/net/src/iface/owned.rs::owned_on`
and `crates/net/src/iface/arenas.rs::set_on`):
1. `InterfaceOf.new` produces an interface with `68 ≤ device_ip_mtu ≤ 65535`,
   `addressing = Addressing.NONE`, `changed = false`, `StackUdpSourcesValid`, and
   `stack.config_gen` having low bit `1` and clear `AUX_GEN_BIT`.
2. `Tcp.new` followed by optional `InstallsCookieKey` passes the TCP host directly
   to `SocketSet.new` without any preceding `Tcp.set_device_mtu`, leaving
   `device_mtu = 0#u32`.
3. `Udp.new` runs with cold `HostConfig` (`source4 = 0`, `source6 = 0`,
   `size4_max = 0`, `size6_max = 0`) and `UdpAddresses.NONE`, passing the UDP
   state directly to `SocketSet.new`.
4. `SocketSet.new` keeps original transport state and metadata (`config_gen = 0`, `tcp.count = 0`,
   `udp.count = 0`), establishes both `OpenResolutionRelWithSettle` /
   `TcpEventMtuOpenRel` at `0#u32` and `UdpConfiguredStableRel` (empty sending
   queue), and guarantees `needs_config_sync = ok true` before the first poll. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpDeviceMtu

set_option autoImplicit false

namespace StackGlue.Poll

section ColdBuilderConstruction

variable {TM TE B G C O : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O}

local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- A fresh TCP host constructed by `Tcp.new` always starts with
`device_mtu = 0#u32`. -/
theorem tcp_new_device_mtu_zero
    {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {tcp₀ : fictionet_layer_tcp.Tcp TM B G C O}
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀)) :
    tcp₀.device_mtu = 0#u32 ∧
    fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₀ 0#u32 = ok tcp₀ := by
  rw [TcpEffect.Tcp.new_eq] at startTcp
  obtain ⟨_, -, startTcp⟩ := Library.bind_ok_inv startTcp
  split at startTcp
  · cases Library.ok_inj startTcp
  obtain ⟨_, -, startTcp⟩ := Library.bind_ok_inv startTcp
  obtain ⟨_, -, startTcp⟩ := Library.bind_ok_inv startTcp
  split at startTcp
  · cases Library.ok_inj startTcp
  obtain ⟨_, -, startTcp⟩ := Library.bind_ok_inv startTcp
  dsimp only at startTcp
  split at startTcp
  · cases Library.ok_inj startTcp
  obtain ⟨_, -, startTcp⟩ := Library.bind_ok_inv startTcp
  split at startTcp
  · obtain ⟨_, -, startTcp⟩ := Library.bind_ok_inv startTcp
    obtain rfl := Option.some.inj (Library.ok_inj startTcp)
    refine ⟨rfl, ?_⟩
    unfold fictionet_layer_tcp.Tcp.set_device_mtu
    rfl
  · cases Library.ok_inj startTcp

/-- Optional `InstallsCookieKey` preserves `device_mtu = 0#u32`, so installing
`0#u32` via `Tcp.set_device_mtu` is a definitional identity on the returned
host. -/
theorem installs_cookie_key_keeps_device_mtu_zero
    {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O} {cookieKey : Option TcpCookieKey}
    (hZero : tcp₀.device_mtu = 0#u32)
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey) :
    tcp₁.device_mtu = 0#u32 ∧
    fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ 0#u32 = ok tcp₁ := by
  have hEq : tcp₁.device_mtu = 0#u32 := by
    cases cookieKey with
    | none =>
      change tcp₁ = tcp₀ at installed
      rw [installed, hZero]
    | some k =>
      change fictionet_layer_tcp.Tcp.set_cookie_key Tcp tcp₀ { seed := k } = ok tcp₁ at installed
      rw [TcpEffect.set_cookie_key_eq] at installed
      obtain rfl := (Library.ok_inj installed).symm
      exact hZero
  refine ⟨hEq, ?_⟩
  unfold fictionet_layer_tcp.Tcp.set_device_mtu
  cases tcp₁
  simp only at hEq
  subst hEq
  rfl

end ColdBuilderConstruction

#print axioms tcp_new_device_mtu_zero
#print axioms installs_cookie_key_keeps_device_mtu_zero
end StackGlue.Poll
