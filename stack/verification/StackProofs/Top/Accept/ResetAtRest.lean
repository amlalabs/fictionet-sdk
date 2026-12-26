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

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {t : U64}

/-- **The first reset owed, over IPv4, once it is put off** is held, by the records. -/
theorem Stood.reset_held4 (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t.val)
    (small : t.val < U64.max) {st : OwedState} (owed : owedState (TcpLayerTopJoin.project r.tcpLog) = some st)
    {q : QueuedReply} {others : List QueuedReply} (first : st.replies ++ st.aborts.map Prod.snd = q :: others)
    (put : TcpTop.ResetPutOff (tcpAtMtu state.sockets.tcp.host m.base.mtu)) (four : (endsOf q).2.length ≠ 16) :
    Held s r False t.val (pathOf (endsOf q).1 (endsOf q).2 (serviceOf q)) := by
  have all := (TcpTop.PutOffOnly.at_mtu (mtu := m.base.mtu)).mpr (stood.segments_wait rest small)
  obtain ⟨network, tos, goes, waits⟩ :=
    all.first_reset stood.with_.reached.tcp.1 put (stood.with_.records.tcpLog ▸ owed) first
  cases network with
  | V4 source destination =>
    have held := path_held4 stood rest (waits _ _ rfl nofun)
    cases q with
    | reply a _ _ =>
      obtain ⟨from_, to_, rfl⟩ := goes
      dsimp only [endsOf, serviceOf]
      rw [from_, to_]
      exact held
    | conn _ _ _ more =>
      obtain ⟨rfl, rfl, octet⟩ := goes
      rw [octet] at held
      exact held
  | V6 source destination =>
    refine (four ?_).elim
    cases q with
    | reply a _ _ => dsimp only [endsOf]; rw [goes.2.1]; rfl
    | conn => obtain ⟨-, rfl, -⟩ := goes; rfl

#print axioms Stood.reset_held4

end StackAccept
