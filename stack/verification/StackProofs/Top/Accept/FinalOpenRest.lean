import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.FinalStands

/-! # OPEN: what is left of a stack at rest

NOT PROVED. Each lemma is one field of `NothingLeft` with no frame refused, for a stack that stands and is at rest at the
time `clock` (`AtRest`). `nothing_left_at_rest` reads them, and from it come `PollDoes.left` and `WakesFor.now`. The field
`answers` is proved (`answers_at_rest`); `messages` rests on the lemmas of `AtRestMessagesOpen`. Nothing else is in this
file. What each waits for:

* `syns`, `stream`: `DialSyns` in `Stood` (#865), and that what TCP put off waits for its hop (below).
* `connections`, `resets`: what TCP put off is held. It is false of the code until #583, #590, #901, #1449, #1477, #1483 and
  #1502 are mended, and of the text until #1351.
* `datagrams`: false of the code when the last address goes (#898), and on a host with two IPv4 networks and a router for a
  datagram that names 0.0.0.0 (#897). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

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

theorem connections (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) :
    ∀ nm, ¬ ConnectionNow codeOffsets s r nm fun c log => MayGo c log ∧
      ¬ (0 < queued c.agreed (entries log) ∧ AwaitsTick c.agreed (entries log) (msOf clock)) ∧
      ¬ EcnHeld c.agreed (entries log) (msOf clock) ∧ ¬ Held s r False (msOf clock) (connectionPath r nm c) := sorry

theorem resets (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) :
    ∀ st, owedState (TcpLayerTopJoin.project r.tcpLog) = some st →
      ∀ q rest, st.replies ++ st.aborts.map Prod.snd = q :: rest →
        Held s r False (msOf clock) (pathOf (endsOf q).1 (endsOf q).2 (serviceOf q)) := sorry

theorem datagrams (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) :
    ∀ slot x rest, waiting r slot = x :: rest →
      (∃ from_, GoesFrom s r state.ifaceState.cx.addressing x.2 from_ ∧ WaitsForHop s r (msOf clock)
          (pathOf (RfcFormIpReading.ipAddrOf from_) (RfcFormIpReading.ipAddrOf x.2.to_.remote.address) 0)) ∨
        False ∨ Tentative s r state.ifaceState.cx.addressing x.2.source ∨
        (isV6 x.2.source = true ∧ Unspecified x.2.source ∧ (heldBy state.ifaceState.cx.addressing true) ≠ [] ∧
          ∀ c ∈ heldBy state.ifaceState.cx.addressing true, NotHeld s r (FictionetSpec.Ip.natBytes 16 c.1)) := sorry

end StackAccept.FinalOpen
