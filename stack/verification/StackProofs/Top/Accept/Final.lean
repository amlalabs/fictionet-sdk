import StackProofs.Top.Accept.FinalCall
import StackProofs.Top.Accept.ProgramOfStart
import StackProofs.Top.Accept.RecordsOfRun
import StackProofs.Top.Glue.PollNetTraceStartReached

/-! # The last join: the whole-stack statement from the law of one call

`runMeetsRfc` is the whole-stack statement for the steps the code made (`RunMeetsRfc`), put together
from: the settings of a made network (`made_as_run`), a reached model of it
(`public_net_constructed_reached`), what stands at the start (`stands_start`), the law of one call
(`callReplays`) and the replay along a program trace (`Allowed.of_calls`). `programMeetsRfc` is
`ProgramMeetsRfc`, the final theorem: it follows, since a step of the run is a step the text shows.

Why over the steps the code made: the text's `StepOf` holds the frames a step wrote and the lengths it
refused only by what the device says it kept, so on a device that keeps nothing a proof could choose
them. `RunStepOf` fixes them to the device calls of the run, and no reader has to wonder.

It is NOT PROVED: `callReplays` rests on the open lemmas of the FinalOpen files, each of which is a
`sorry`. The list of them is what the final theorem still lacks.

COUNTED OPEN beside them: `public_call_saw`. It is proved as typed, but for a poll `Saw` does not say which
events Link, IP and TCP logged, nor that no call of the user is among them; for a call on TCP it does not
say that TCP named an OPEN alone; for `sync_sockets` it does not say that nothing passed UDP's sides. The
open lemmas `tells` and `keepsProgram` need these. They go into `Saw` and are proved there; until then the
count of what is open is the `sorry` lemmas and this one. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile}

/-- A made network stands at the ledger and the records of `Replay.nil`. -/
theorem stands_start {initial : p.State} (start : PublicNetStart p initial) {s : Settings}
    (run : MadeAsRun codeOffsets start s) {m : PublicModel p} (made : p.InitialModel start m)
    (reached : PublicReached p initial m) :
    Stands codeOffsets s m.linkLog.length initial.ifaceState initial.sockets
      { limit := s.receiveLimit, now := s.started } {} :=
  ⟨initial.dev, m,
    { with_ :=
        { reached := reached
          records := RecordsOf.start made made.tcpLog made.udpOrdinary
          program := programOf_start run made reached
          table := start.tcpTableKept reached
          holds := .of_start run made
          unowed := start.udpUnowed
          names := .start start rfl fun _ => rfl }
      settings := .start start run made reached
      sizes := .start run
      idle := start.udp_unbound_idle
      starts := .of_start start made reached
      tcp := .start
      tcpDue := .start start reached
      texts := nofun
      link := .of_start start made
      messages := .start start made rfl rfl rfl
      cause := .start _ _
      stale := .start made reached
      ipHeld := .start made reached _
      stations := .start made rfl }⟩

/-- **The whole stack, for the steps the code made.** NOT PROVED: it rests on the open lemmas of the
FinalOpen files. -/
theorem runMeetsRfc : RunMeetsRfc := by
  refine ⟨codeOffsets, ?_⟩
  intro p initial start last final calls
  obtain ⟨s, run⟩ := made_as_run start
  obtain ⟨m, made, reached⟩ := public_net_constructed_reached start
  obtain ⟨steps, listed, allowed⟩ :=
    Allowed.of_calls (callReplays s m.linkLog.length) calls (stands_start start run made reached)
  exact ⟨s, steps, run.asked, listed, allowed⟩

/-- **The whole stack.** The text's statement follows: a step of the run is a step the text shows. NOT
PROVED, as `runMeetsRfc`. -/
theorem programMeetsRfc : ProgramMeetsRfc := programMeetsRfc_of_run runMeetsRfc

#print axioms programMeetsRfc

end StackAccept
