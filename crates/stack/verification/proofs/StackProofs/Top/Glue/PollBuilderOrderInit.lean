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
import StackProofs.Top.Glue.PollUdpRetainedBundleSelect
import UdpLayer.Top.NamedSource
import UdpLayer.Top.PreparedHead
import UdpLayer.Step.Emit
import UdpLayer.Step.Unsent
import UdpLayer.Step.Deferred
import LayerDeferred
import UdpLayer.Step.Wake
import UdpLayer.Lemmas.NoHangs.Measure
import StackProofs.Top.Glue.PollUdpSyncSettings
import StackProofs.Top.Glue.PollEntryUdpConfiguredAdmission
import StackProofs.Top.Glue.PollPublicUdpLifecycleHandlesCore
import StackProofs.Top.Glue.PollStandardOwnedSocketConstructor
import StackProofs.Top.Glue.PollReceivePrep
import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_waiting_for_v6

/-! # A new TCP host has no device MTU yet

`Tcp.new` leaves `device_mtu` 0, and so does installing a cookie key. The socket set is made before the first
`Tcp.set_device_mtu`. -/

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
