import StackProofs.Acceptance.Late
import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.PutOffAtRest
import TcpLayer.Top.Wake.PutOff

/-! # OPEN: what TCP put off is held, in a stack at rest

NOT PROVED: `put_off_held6`, the paths over IPv6. A connection over IPv4 that is put off is held
(`Stood.connection_held4`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {clock : Int} {nm : fictionet_interface_streams.tcp.TcpName}
  {c : Inc fictionet_interface_datagrams.IcmpMessage}

theorem put_off_held6 (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock))
    (current : ConnectionNow codeOffsets s r nm fun c' _ => c' = c)
    (put : TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst
      (tcpAtMtu state.sockets.tcp.host m.base.mtu) (tcpNameId nm)) {source destination : BitVec 128}
    (from_ : c.pair.localSocket.address = .v6 source) (to_ : c.pair.remoteSocket.address = .v6 destination) :
    Held s r False (msOf clock) (connectionPath r nm c) := sorry

/-- In a stack at rest at `clock`, the path of a connection that TCP put off is held then. -/
theorem put_off_held (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock))
    (current : ConnectionNow codeOffsets s r nm fun c' _ => c' = c)
    (put : TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst
      (tcpAtMtu state.sockets.tcp.host m.base.mtu) (tcpNameId nm)) :
    Held s r False (msOf clock) (connectionPath r nm c) := by
  obtain ⟨_, family⟩ := ends_of_one_family current
  unfold TcpProtoSpec.HostForm.network at family
  cases from_ : c.pair.localSocket.address <;> cases to_ : c.pair.remoteSocket.address <;> rw [from_, to_] at family <;>
    try cases family
  · have small : msOf clock < U64.max := by unfold msOf; have := U64.max_eq; omega
    obtain ⟨t, is⟩ : ∃ t : U64, t.val = msOf clock := ⟨U64.ofNatCore (msOf clock) (by scalar_tac), by simp⟩
    rw [← is] at rest small ⊢
    exact stood.connection_held4 rest small current put (source := ⟨_⟩) (destination := ⟨_⟩) from_ to_
  · exact put_off_held6 stood rest current put from_ to_

end StackAccept
