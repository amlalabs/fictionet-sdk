import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.TcpDestination
import TcpLayer.Top.Wake.LocalEnd

/-! # The local address of an owed TCP reset or reply is specified -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program} {r : Records}

/-- The oldest owed reply has a local address from a successful active open or a unicast arrival. -/
theorem reset_source (stood : Stood codeOffsets s n state m g r)
    {st : OwedState} (owed : owedState (TcpLayerTopJoin.project r.tcpLog) = some st)
    {q : QueuedReply} {others : List QueuedReply} (first : st.replies ++ st.aborts.map Prod.snd = q :: others) :
    ¬ ∀ octet ∈ (endsOf q).1, octet = 0 := by
  have rel := stood.with_.reached.tcp.1
  have member : q ∈ st.replies ++ st.aborts.map Prod.snd := first.symm ▸ List.mem_cons_self
  let local_ := match q, member with
    | .reply a _ _, _ => a.destination
    | .conn source _ _ _, _ => source
  have reads : (endsOf q).1 = wireOf local_ := by cases q <;> rfl
  rw [reads]
  rcases TcpTop.TcpRel.owed_local_end rel (stood.with_.records.tcpLog ▸ owed) member with ⟨id, x, there, port, remote, t, b, route,
      kind, entry⟩ |
    ⟨number, datagram, came, same, delivery⟩
  · have logged : x ∈ subLog id (toHostLog (TcpLayerTopJoin.project r.tcpLog)) := by
      rw [stood.with_.records.tcpLog]
      exact there
    obtain ⟨addr, same, specified⟩ := stood.opensLocal id x logged port remote t local_ b route kind entry
    rw [same]
    exact open_wire_nonzero specified
  · change tcpDgDestination datagram.endpoints = local_ at same
    rw [← same]
    exact tcp_destination_nonzero stood.with_.reached.crossed stood.commitsNonZero6
      (List.mem_filterMap.mpr ⟨_, came, rfl⟩) delivery

end StackAccept
