import StackProofs.Top.Glue.PollUdpPublicPollResolvingPrefixState
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSync
import StackProofs.Top.Glue.PollUdpColdWildcardManyPublicAcquisition

/-! # The places where the poll may sync its sockets, while cold wildcards wait -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : ColdWildcardResolvingHistory}

/-- The optional native `sync_sockets_slow`. -/
theorem coldWildcardResolving_sync_call
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst) (addresses : UdpAddressesLawful udp)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {s : iface.InterfaceOf R MB} {before after : Socks}
    {needs : Bool} (valid : StackUdpSourcesValid s.stack) (initial : history.At udp c₀ facts₀ n before)
    (run : (if needs then iface.InterfaceOf.sync_sockets_slow tcp udp s before else ok before) = ok after) :
    ∃ final reports, ColdWildcardResolvingSyncCall tcp udp c₀ facts₀ n s history before final after reports := by
  cases needs with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain rfl := Library.ok_inj run
    exact ⟨_, _, .kept initial⟩
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨_, _, _, _, _, receipt⟩ :=
      coldWildcardResolving_sync_sockets_slow storage addresses sendFacts valid initial run
    exact ⟨_, _, .synced run receipt⟩

/-- The first socket phase of the poll, whichever of its three ways it goes. -/
theorem FirstSocketSync.resolving
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst) (addresses : UdpAddressesLawful udp)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {s : iface.InterfaceOf R MB} {before after : Socks}
    (valid : StackUdpSourcesValid s.stack) (initial : history.At udp c₀ facts₀ n before)
    (sync : FirstSocketSync tcp udp s before after) :
    ∃ final reports, ColdWildcardResolvingSyncCall tcp udp c₀ facts₀ n s history before final after reports := by
  cases sync with
  | matched _ => exact ⟨_, _, .kept initial⟩
  | regular _ _ run =>
    exact coldWildcardResolving_sync_call (needs := true) storage addresses sendFacts valid initial run
  | bootstrap _ _ _ run => exact coldWildcardResolving_sync_call storage addresses sendFacts valid initial run

/-- The history reads the UDP sockets only, and the refresh writes none. -/
theorem ColdWildcardResolvingHistory.At.refreshed {before after : Socks} {active : Bool}
    (initial : history.At udp c₀ facts₀ n before)
    (run : sockets.upper.SocketSet.refresh_ipv4_bootstrap tcp udp before = ok (active, after)) :
    history.At udp c₀ facts₀ n after := by
  unfold ColdWildcardResolvingHistory.At at *
  rw [refresh_ipv4_bootstrap_udp_frame run]
  exact initial

/-- Native `prepare_sockets_bootstrap`. -/
theorem coldWildcardResolving_prepare_sockets_bootstrap
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst) (addresses : UdpAddressesLawful udp)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {s : iface.InterfaceOf R MB} {before after : Socks}
    {active : Bool} (valid : StackUdpSourcesValid s.stack) (initial : history.At udp c₀ facts₀ n before)
    (run : iface.InterfaceOf.prepare_sockets_bootstrap tcp udp s before = ok (active, after)) :
    ∃ final reports, ColdWildcardResolvingPrepared tcp udp c₀ facts₀ n s history before active final after reports := by
  unfold iface.InterfaceOf.prepare_sockets_bootstrap at run
  obtain ⟨_, generation, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj generation
  obtain ⟨needs, test, run⟩ := Library.bind_ok_inv run
  obtain ⟨synced, native, refresh⟩ := Library.bind_ok_inv run
  obtain ⟨final, reports, call⟩ := coldWildcardResolving_sync_call storage addresses sendFacts valid initial native
  have at_ : final.At udp c₀ facts₀ n synced := by cases call with
    | kept at_ => exact at_
    | synced _ receipt => exact receipt.at_
  exact ⟨final, reports, .mk test native call refresh (at_.refreshed refresh)⟩

#print axioms FirstSocketSync.resolving
#print axioms coldWildcardResolving_prepare_sockets_bootstrap

end StackGlue.Poll
