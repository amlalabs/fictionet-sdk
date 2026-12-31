import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.TcpDestination
import TcpLayer.Top.CallForm.NetworkAddrs
import TcpLayer.Top.Wake.LocalEnd

/-! # The local address of an owed TCP reset or reply is specified -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip (natBytes)
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program} {r : Records}
  {st : OwedState} {q : QueuedReply}

/-- A reply owed after a first part of TCP's record has a specified source. -/
theorem owed_source (reached : PublicReached p state m) (opens : OpensLocal r) (commits : CommitsNonZero6 m)
    (logs : r.tcpLog = m.tcpLog) {done later : List TcpLayerTopJoin.TcpSettleEv} (cut : m.tcpLog = done ++ later)
    (owed : owedState (TcpLayerTopJoin.project done) = some st) (member : q ∈ st.replies ++ st.aborts.map Prod.snd) :
    ¬ ∀ octet ∈ (endsOf q).1, octet = 0 := by
  let local_ := match q, member with
    | .reply a _ _ _, _ => a.destination
    | .conn source _ _ _, _ => source
  have reads : (endsOf q).1 = wireOf local_ := by cases q <;> rfl
  rw [reads]
  rcases TcpTop.TcpRel.owed_local_end reached.tcp.1 ((congrArg _ cut).trans (TcpLayerTopJoin.project_append ..)) owed member with
    ⟨id, x, there, port, remote, t, b, route, kind, entry⟩ | ⟨number, datagram, came, same, delivery⟩
  · obtain ⟨addr, same, specified⟩ := opens id x (logs ▸ there) port remote t local_ b route kind entry
    rw [same]
    exact open_wire_nonzero specified
  · change tcpDgDestination datagram.endpoints = local_ at same
    rw [← same]
    exact tcp_destination_nonzero reached.crossed commits (List.mem_filterMap.mpr ⟨_, came, rfl⟩) delivery

/-- So a packet from its source has one. -/
theorem source_specified {a : Std.Array U8 16#usize} (specified : ¬ ∀ octet ∈ wireOf (tcpToAddr (.V6 a)), octet = 0) :
    core.num.U128.from_be_bytes a ≠ 0#u128 := fun zero => specified (by
  rw [← AddressOctets.u128_to_from a, zero]; simp [tcpToAddr, wireOf, natBytes, AddressOctets.u128_from_to])

/-- The oldest owed reply has a local address from a successful active open or a unicast arrival. -/
theorem reset_source (stood : Stood codeOffsets s n state m g r)
    (owed : owedState (TcpLayerTopJoin.project r.tcpLog) = some st)
    {others : List QueuedReply} (first : st.replies ++ st.aborts.map Prod.snd = q :: others) :
    ¬ ∀ octet ∈ (endsOf q).1, octet = 0 :=
  owed_source stood.with_.reached stood.opensLocal stood.commitsNonZero6 stood.with_.records.tcpLog (List.append_nil _).symm
    (stood.with_.records.tcpLog ▸ owed) (first.symm ▸ List.mem_cons_self)

end StackAccept
