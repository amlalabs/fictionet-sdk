import StackProofs.Top.Accept.PutOffAtRest
import TcpLayer.Top.Wake.FirstReset

/-! # The first reset that TCP put off, in a stack at rest

RFC 9293 3.10.7.1: a segment to a closed port gets a reset, whatever address it came from. So nothing is asked of that
address: where IP has no hop to it, the path is held for want of one. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll
open TcpLayerTop (localAddrOf remoteAddrOf)

/-- The native ends and service of the reply give its recorded path. -/
theorem reset_path {q : QueuedReply} {network : fictionet_proto_tcp.segment.Network} {tos : U8}
    (goes : TcpTop.GoesOver network tos q) :
    pathOf (endsOf q).1 (endsOf q).2 (serviceOf q) =
      pathOf (wireOf (localAddrOf network)) (wireOf (remoteAddrOf network)) tos.val := by
  cases q with
  | reply =>
    obtain ⟨from_, to_, octet⟩ := goes
    dsimp only [endsOf, serviceOf]
    rw [from_, to_, octet]
  | conn =>
    obtain ⟨rfl, rfl, octet⟩ := goes
    rw [octet]
    rfl

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program} {r : Records}
  {clock : Int}

/-- **The first reset that TCP put off is held.** In a stack at rest at `clock`, its path is held then. -/
theorem reset_put_off_held (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock))
    {st : OwedState} (owed : owedState (TcpLayerTopJoin.project r.tcpLog) = some st) {q : QueuedReply}
    {others : List QueuedReply} (first : st.replies ++ st.aborts.map Prod.snd = q :: others)
    (put : TcpTop.ResetPutOff (tcpAtMtu state.sockets.tcp.host m.base.mtu)) :
    Held s r False (msOf clock) (pathOf (endsOf q).1 (endsOf q).2 (serviceOf q)) := by
  obtain ⟨t, is, small⟩ := time_of_ms clock
  rw [← is] at rest ⊢
  have all := (TcpTop.PutOffOnly.at_mtu (mtu := m.base.mtu)).mpr (stood.segments_wait rest small)
  obtain ⟨item, goes, waits, out⟩ :=
    all.first_reset stood.with_.reached.tcp.1 put (stood.with_.records.tcpLog ▸ owed) first
  generalize item.ends.network = network, item.tos = tos at goes waits out
  rw [reset_path goes]
  cases network with
  | V4 => exact path_held4 stood rest small (waits nofun) out
  | V6 => exact path_held6 stood rest small (waits nofun) out _

#print axioms reset_put_off_held

end StackAccept
