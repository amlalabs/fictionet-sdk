import StackProofs.Top.Accept.DialNow
import StackProofs.Top.Accept.DialPathReasons

/-! # Why a bare IPv4 dial can be put off at rest -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {clock : Int} {d : Dial}

theorem put_off_again_bare4 (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock))
    (dialled : d ∈ g.dials) (bare : s.medium = .Ip) (runs : ¬ Over codeOffsets s r d.nm)
    {a : Std.Array U8 4#usize} (four : d.remote.address = .V4 a)
    (put : TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst
      (tcpAtMtu state.sockets.tcp.host m.base.mtu) (tcpNameId d.nm)) :
    NoSyn codeOffsets s r g False state.ifaceState.cx.addressing clock d := by
  obtain ⟨cs, c, log, named, reads, now, took, over | ⟨ends, _⟩⟩ := stood.with_.dial_now dialled
  · exact (runs ⟨cs, c, log, named, reads, now, took, over⟩).elim
  have current : ConnectionNow codeOffsets s r d.nm fun c' _ => c' = c :=
    ⟨cs, c, log, named, reads, now, took, rfl⟩
  have to_ : c.pair.remoteSocket.address = .v4 (core.num.U32.from_be_bytes a).bv := by
    rw [ends]
    change tcpToAddr d.remote.address = _
    simp only [four, tcpToAddr]
  obtain ⟨_, family⟩ := ends_of_one_family current
  have from_ : ∃ source : U32, c.pair.localSocket.address = .v4 source.bv := by
    unfold TcpProtoSpec.HostForm.network at family
    rw [to_] at family
    cases address : c.pair.localSocket.address with
    | v4 b => exact ⟨⟨b⟩, rfl⟩
    | v6 b => rw [address] at family; cases family
  obtain ⟨source, from_⟩ := from_
  obtain ⟨t, time, small⟩ := time_of_ms clock
  obtain ⟨_, waits, path⟩ := stood.connection_path_waits4 (time.symm ▸ rest) small current put from_ to_
  have joined : connectionPath r d.nm c = d.path r := dial_path ends
  rw [joined] at path
  have causes := path_held4_bare stood (time.symm ▸ rest) bare waits
  rw [← path, time] at causes
  apply NoSyn.unsent
  rcases causes with no | no
  · exact (source_unsent stood no).elim .source .tentative
  · exact .noRoute (no_hop_unsent stood (dial_family ends current) no) no

#print axioms put_off_again_bare4

end StackAccept
