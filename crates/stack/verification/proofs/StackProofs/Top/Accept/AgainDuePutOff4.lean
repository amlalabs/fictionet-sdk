import StackProofs.Top.Accept.DialNow
import StackProofs.Top.Accept.DialPathReasons
import StackProofs.Top.Accept.PutOffAtRest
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
  obtain ⟨network, tos, from_, to_, service, out, waits⟩ :=
    stood.connection_waits (time.symm ▸ rest) below current put
  have joined := dial_path (r := r) ends
  have causes : NotHeld s r (d.path r).source ∨
      (¬ StaysHere s r (msOf clock) (d.path r).destination ∧ ¬ ∃ hop, GoesTo s r (msOf clock) (d.path r) hop) := by
    cases network with
    | V4 source destination =>
      have path := path_held4_bare stood (time.symm ▸ rest) below bare waits out
      have shape : connectionPath r d.nm c = ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩ := by
        simp [connectionPath, from_, to_, service, pathOf, wireOf, TcpLayerTop.localAddrOf, TcpLayerTop.remoteAddrOf]
      rw [← shape, joined, time] at path
      exact path
    | V6 source destination =>
      have path := path_held6_bare stood (time.symm ▸ rest) below bare waits out tos.val
      have shape : connectionPath r d.nm c = ⟨true, natBytes 16 source.val, natBytes 16 destination.val, tos.val⟩ := by
        simp [connectionPath, from_, to_, service, pathOf, wireOf, TcpLayerTop.localAddrOf, TcpLayerTop.remoteAddrOf]
      rw [← shape, joined, time] at path
      exact path
  apply NoSyn.unsent
  rcases causes with no | ⟨leaves, no⟩
  · exact (source_unsent stood no).elim .source .tentative
  · exact .noRoute (no_hop_unsent stood (dial_family ends current) leaves no) leaves no

#print axioms put_off_again_bare

end StackAccept
