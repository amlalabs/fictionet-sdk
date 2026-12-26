import StackProofs.Top.Accept.DialNow
import StackProofs.Top.Accept.DialPathReasons
import StackProofs.Top.Accept.PathHeld6Bare
import TcpLayer.Top.Calls.SegmentOnRecord

/-! # Why a bare IP dial can be put off at rest -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {clock : Int} {d : Dial}

theorem put_off_again_bare (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock))
    (dialled : d ∈ g.dials) (bare : s.medium = .Ip) (runs : ¬ Over codeOffsets s r d.nm)
    (put : TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst
      (tcpAtMtu state.sockets.tcp.host m.base.mtu) (tcpNameId d.nm)) :
    NoSyn codeOffsets s r g False state.ifaceState.cx.addressing clock d := by
  obtain ⟨cs, c, log, named, reads, now, took, over | ⟨ends, _⟩⟩ := stood.with_.dial_now dialled
  · exact (runs ⟨cs, c, log, named, reads, now, took, over⟩).elim
  have current : ConnectionNow codeOffsets s r d.nm fun c' _ => c' = c :=
    ⟨cs, c, log, named, reads, now, took, rfl⟩
  obtain ⟨_, time, below⟩ := time_of_ms clock
  obtain ⟨network, tos, from_, to_, service, waits⟩ :=
    stood.connection_waits (time.symm ▸ rest) below current put
  obtain ⟨_, t, b, route, opened⟩ := stood.with_.syns.opened dialled
  obtain ⟨other, same, good⟩ := stood.with_.opens _ _ (TcpTop.mem_subLog_of_entry opened)
    _ d.toFlow.pair.remoteSocket t (some d.toFlow.pair.localSocket.address) b route rfl rfl
  have goodRemote : sockets.tcp_calls.bad_remote d.remote.address = ok false :=
    (tcpToAddr_inj same).symm ▸ good
  have joined := dial_path (r := r) ends
  have causes : NotHeld s r (d.path r).source ∨ ¬ ∃ hop, GoesTo s r (msOf clock) (d.path r) hop := by
    cases network with
    | V4 source destination =>
      have four : d.remote.address = .V4 (core.num.U32.to_be_bytes destination) := by
        refine tcpToAddr_inj ?_
        rw [ends] at to_
        change tcpToAddr d.remote.address = .v4 destination.bv at to_
        simpa [tcpToAddr, AddressOctets.u32_from_to] using to_
      have away := away4_of_good (four ▸ goodRemote)
      rw [AddressOctets.u32_from_to] at away
      have path := path_held4_bare stood (time.symm ▸ rest) bare (waits (fun _ => away))
      have shape : connectionPath r d.nm c = ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩ := by
        simp [connectionPath, from_, to_, service, pathOf, wireOf, TcpLayerTop.localAddrOf, TcpLayerTop.remoteAddrOf]
      rw [← shape, joined, time] at path
      exact path
    | V6 source destination =>
      have six : d.remote.address = .V6 (core.num.U128.to_be_bytes destination) := by
        refine tcpToAddr_inj ?_
        rw [ends] at to_
        change tcpToAddr d.remote.address = .v6 destination.bv at to_
        simpa [tcpToAddr, AddressOctets.u128_from_to] using to_
      have good := six ▸ goodRemote
      simp only [sockets.tcp_calls.bad_remote, lift, Std.bind_ok, Result.ok.injEq, Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at good
      have away : Away6 destination := by
        rw [AddressOctets.u128_from_to] at good
        unfold Away6
        scalar_tac
      have path := path_held6_bare stood (time.symm ▸ rest) bare
        (waits (stood.medium.trans bare) (fun _ => away)) tos.val
      have shape : connectionPath r d.nm c = ⟨true, natBytes 16 source.val, natBytes 16 destination.val, tos.val⟩ := by
        simp [connectionPath, from_, to_, service, pathOf, wireOf, TcpLayerTop.localAddrOf, TcpLayerTop.remoteAddrOf]
      rw [← shape, joined, time] at path
      exact path
  apply NoSyn.unsent
  rcases causes with no | no
  · exact (source_unsent stood no).elim .source .tentative
  · exact .noRoute (no_hop_unsent stood (dial_family ends current) no) no

theorem put_off_again_bare4 (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock))
    (dialled : d ∈ g.dials) (bare : s.medium = .Ip) (runs : ¬ Over codeOffsets s r d.nm)
    {a : Std.Array U8 4#usize} (_four : d.remote.address = .V4 a)
    (put : TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst
      (tcpAtMtu state.sockets.tcp.host m.base.mtu) (tcpNameId d.nm)) :
    NoSyn codeOffsets s r g False state.ifaceState.cx.addressing clock d :=
  put_off_again_bare stood rest dialled bare runs put

#print axioms put_off_again_bare4

end StackAccept
