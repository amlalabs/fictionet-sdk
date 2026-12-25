import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.FinalStands
import TcpLayer.Top.Wake.PutOff

/-! # OPEN: what is left of a stack at rest

NOT PROVED. Each lemma is one field of `NothingLeft` with no frame refused, or what a field rests on, for a stack that
stands and is at rest at the time `clock` (`AtRest`). `nothing_left_at_rest` reads them, and from it come `PollDoes.left`
and `WakesFor.now`. The field `answers` is proved (`answers_at_rest`). `connections` rests on `put_off_held`, and `messages`
on the lemmas of `FinalOpenMessages`. Nothing else is in this file. What each waits for:

* `syns`, `stream`: that a SYN in the frames since a dial is on TCP's record, as a part of `Stood`; and `put_off_held`.
* `reset_put_off_held`: the cases that `FinalOpenPutOff` names. `resets_at_rest` reads it.
* `datagrams`: false of the code when the last address goes, and on a host with two IPv4 networks and a router for a
  datagram that names 0.0.0.0. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program} {r : Records}
  {clock : Int}

theorem syns (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) :
    ∀ d ∈ g.dials, SynGone codeOffsets s r g False state.ifaceState.cx.addressing clock d ∧
      SynAgain codeOffsets s r g False state.ifaceState.cx.addressing clock d := sorry

theorem stream (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) :
    ∀ d ∈ g.dials, StreamGone codeOffsets s r g False state.ifaceState.cx.addressing clock d := sorry

theorem reset_put_off_held {t : Nat} (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t)
    {st : OwedState} (owed : owedState (TcpLayerTopJoin.project r.tcpLog) = some st) {q : QueuedReply}
    {others : List QueuedReply} (first : st.replies ++ st.aborts.map Prod.snd = q :: others)
    (put : TcpTop.ResetPutOff (tcpAtMtu state.sockets.tcp.host m.base.mtu)) :
    Held s r False t (pathOf (endsOf q).1 (endsOf q).2 (serviceOf q)) := sorry

theorem datagrams (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) :
    ∀ slot x rest, waiting r slot = x :: rest →
      (∃ from_, GoesFrom s r state.ifaceState.cx.addressing x.2 from_ ∧ WaitsForHop s r (msOf clock)
          (pathOf (RfcFormIpReading.ipAddrOf from_) (RfcFormIpReading.ipAddrOf x.2.to_.remote.address) 0)) ∨
        False ∨ Tentative s r state.ifaceState.cx.addressing x.2.source ∨
        (isV6 x.2.source = true ∧ Unspecified x.2.source ∧ (heldBy state.ifaceState.cx.addressing true) ≠ [] ∧
          ∀ c ∈ heldBy state.ifaceState.cx.addressing true, NotHeld s r (FictionetSpec.Ip.natBytes 16 c.1)) := sorry

end StackAccept.FinalOpen
