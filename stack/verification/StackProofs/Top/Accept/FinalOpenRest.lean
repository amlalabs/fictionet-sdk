import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.ResetAtRest
import TcpLayer.Top.Wake.PutOff

/-! # OPEN: what is left of a stack at rest

NOT PROVED. Each lemma is one field of `NothingLeft` with no frame refused, or what a field rests on, for a stack that
stands and is at rest at the time `clock` (`AtRest`). `nothing_left_at_rest` reads them, and from it come `PollDoes.left`
and `WakesFor.now`. The field `answers` is proved (`answers_at_rest`). `syns` rests on the lemmas of `FinalOpenSyns` and on
`PublicReached.assigned6`, `stream` and `connections` on that one, and `messages` on the lemmas of `FinalOpenMessages`.
Nothing else is in this file. What each waits for:

* `reset_put_off_held6`: the paths over IPv6, as `put_off_held6` does. Over IPv4 the first reset put off is held
  (`Stood.reset_held4`). `resets_at_rest` reads `reset_put_off_held`, which joins the two.
* `datagrams`: that every datagram UDP put off waits for a hop that Link asks for, or may not ask for yet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program} {r : Records}
  {clock : Int}

theorem reset_put_off_held6 (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock))
    {st : OwedState} (owed : owedState (TcpLayerTopJoin.project r.tcpLog) = some st) {q : QueuedReply}
    {others : List QueuedReply} (first : st.replies ++ st.aborts.map Prod.snd = q :: others)
    (put : TcpTop.ResetPutOff (tcpAtMtu state.sockets.tcp.host m.base.mtu)) (six : (endsOf q).2.length = 16) :
    Held s r False (msOf clock) (pathOf (endsOf q).1 (endsOf q).2 (serviceOf q)) := sorry

/-- In a stack at rest at `clock`, the path of the first reset that TCP put off is held then. -/
theorem reset_put_off_held (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock))
    {st : OwedState} (owed : owedState (TcpLayerTopJoin.project r.tcpLog) = some st) {q : QueuedReply}
    {others : List QueuedReply} (first : st.replies ++ st.aborts.map Prod.snd = q :: others)
    (put : TcpTop.ResetPutOff (tcpAtMtu state.sockets.tcp.host m.base.mtu)) :
    Held s r False (msOf clock) (pathOf (endsOf q).1 (endsOf q).2 (serviceOf q)) := by
  by_cases six : (endsOf q).2.length = 16
  · exact reset_put_off_held6 stood rest owed first put six
  · obtain ⟨t, is, small⟩ := time_of_ms clock
    rw [← is] at rest ⊢
    exact stood.reset_held4 rest small owed first put six

theorem datagrams (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) :
    ∀ slot x rest, waiting r slot = x :: rest →
      (∃ from_, GoesFrom s r state.ifaceState.cx.addressing x.2 from_ ∧ WaitsForHop s r (msOf clock)
          (pathOf (RfcFormIpReading.ipAddrOf from_) (RfcFormIpReading.ipAddrOf x.2.to_.remote.address) 0)) ∨
        Tentative s r state.ifaceState.cx.addressing x.2.source ∨
        (isV6 x.2.source = true ∧ Unspecified x.2.source ∧ (heldBy state.ifaceState.cx.addressing true) ≠ [] ∧
          ∀ c ∈ heldBy state.ifaceState.cx.addressing true, NotHeld s r (FictionetSpec.Ip.natBytes 16 c.1)) := sorry

end StackAccept.FinalOpen
