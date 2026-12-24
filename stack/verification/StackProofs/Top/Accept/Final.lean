import StackProofs.Top.Accept.FinalCall
import StackProofs.Top.Accept.FinalOpenStart
import StackProofs.Top.Accept.RecordsOfRun
import StackProofs.Top.Glue.PollNetTraceStartReached

/-! # The last join: the whole-stack statement from the law of one call

`programMeetsRfc` is `ProgramMeetsRfc`, the final theorem, put together from: the settings of a made
network (`made_as_run`), a reached model of it (`public_net_constructed_reached`), what stands at the
start (`stands_start`), the law of one call (`callReplays`) and the replay along a program trace
(`Allowed.of_calls`).

It is NOT PROVED: `callReplays` and `stands_start` rest on the open lemmas of the FinalOpen files, each
of which is a `sorry`. The list of them is what the final theorem still lacks. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile}

/-- A made network stands at the ledger and the records of `Replay.nil`. NOT proved: the ledger
(`FinalOpen.programOf_start`). -/
theorem stands_start {initial : p.State} (start : PublicNetStart p initial) {s : Settings}
    (run : MadeAsRun codeOffsets start s) {m : PublicModel p} (made : p.InitialModel start m)
    (reached : PublicReached p initial m) :
    Stands codeOffsets s m.linkLog.length initial.ifaceState initial.sockets
      { limit := s.receiveLimit, now := s.started } {} :=
  ⟨initial.dev, m,
    { with_ :=
        { reached := reached
          records := RecordsOf.start made made.tcpLog made.udpOrdinary
          program := FinalOpen.programOf_start run made reached
          table := start.tcpTableKept reached }
      holds := .of_start run made
      starts := starts_at_station start made reached
      settings := SettingsHeld.start run.asked made reached
      addresses := AddressesHeld.start start
      groups := GroupsSound.start made reached
      addrs := AddrsHeld.start start rfl
      ipMtu := run.asked.ipMtu }⟩

/-- **The whole stack.** NOT PROVED: it rests on the open lemmas of the FinalOpen files. -/
theorem programMeetsRfc : ProgramMeetsRfc := by
  refine ⟨codeOffsets, ?_⟩
  intro p initial start last final calls
  obtain ⟨s, run⟩ := made_as_run start
  obtain ⟨m, made, reached⟩ := public_net_constructed_reached start
  obtain ⟨steps, listed, allowed⟩ :=
    Allowed.of_calls (callReplays s m.linkLog.length) calls (stands_start start run made reached)
  exact ⟨s, steps, run.asked, listed, allowed⟩

#print axioms programMeetsRfc

end StackAccept
