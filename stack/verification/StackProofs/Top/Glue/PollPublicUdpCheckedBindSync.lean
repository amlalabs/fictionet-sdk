import StackProofs.Top.Glue.PollUdpColdWildcardManyPublicPullPhase
import FictionetStack.Groups.iface_InterfaceOf_sync_sockets
import StackProofs.Effect.Stack.ConfigGen

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- The clock and interface are prior native values. The generation check
either keeps the exact socket set or runs the real slow configuration sync. -/
theorem public_sync_sockets_of_run
    {ifaceState : iface.InterfaceOf R MB} {before synced : Socks}
    (native : iface.InterfaceOf.sync_sockets tcp udp ifaceState before = ok synced) :
    ∃ needs, facade.needs_config_sync before.config_gen ifaceState.stack.config_gen = ok needs ∧
      (if needs then iface.InterfaceOf.sync_sockets_slow tcp udp ifaceState before else ok before) = ok synced := by
  unfold iface.InterfaceOf.sync_sockets at native
  rw [StackEffect.config_gen_eq, Std.bind_ok] at native
  obtain ⟨needs, tested, done⟩ := Library.bind_ok_inv native
  exact ⟨needs, tested, done⟩

/-- The actual socket sync exposed by the interface and used before public
bind reaches the returned sockets, with the exact indexed history extension. -/
theorem public_bind_sync_reaches_indexed_udp
    (storage : UdpStorageLaws (udpMemOf udp))
    (addresses : UdpAddressesLawful udp)
    {ifaceState : iface.InterfaceOf R MB} {before synced : Socks}
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {history : ColdWildcardEgressHistory}
    (layerFacts : LayerFactsOf cfg facts) (valid : StackUdpSourcesValid ifaceState.stack)
    (live : history.At udp cfg facts n before)
    (native : iface.InterfaceOf.sync_sockets tcp udp ifaceState before = ok synced) :
    ∃ needs, facade.needs_config_sync before.config_gen ifaceState.stack.config_gen = ok needs ∧
      (if needs then iface.InterfaceOf.sync_sockets_slow tcp udp ifaceState before else ok before) = ok synced ∧
      history.Reaches udp cfg facts n synced := by
  obtain ⟨needs, tested, done⟩ := public_sync_sockets_of_run native
  refine ⟨needs, tested, done, ?_⟩
  cases needs with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at done
    cases done
    exact history.reaches_self live
  | true =>
    simp only [↓reduceIte] at done
    exact coldWildcardMany_sync_sockets_of_run storage addresses layerFacts.send_facts valid live done

#print axioms public_sync_sockets_of_run
#print axioms public_bind_sync_reaches_indexed_udp

end StackGlue.Poll
