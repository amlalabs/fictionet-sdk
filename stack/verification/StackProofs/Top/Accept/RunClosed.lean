import StackProofs.Top.Accept.RunSteps
import StackProofs.Top.Accept.RunRecords
import StackProofs.Top.Accept.RunSettings

/-! # The whole-stack statement with nothing left to the proof: the statement

`RunMeetsRfc` (RunSteps.lean) fixes the steps to the run. The text still leaves under an "exists":
the offsets `o`, the settings `s`, and in `Allowed` the ledger, the records, and per call what was
added and what the program was told. `ClosedMeetsRfc` names each of them:

* the steps: `RunStepOf` (RunSteps.lean, part 3);
* the records and the ledger: `RunAllowed` (RunRecords.lean, part 2), in place of `Allowed`;
* the offsets: `codeOffsets`, and the settings: `MadeAsRun` in place of `MadeAsAsked`
  (RunSettings.lean, part 1). The settings are bound before the calls.

THE RECORDS: `RunFrom` takes at each call the step the call's native code made (`PublicCall.Saw`). That
is stated for the calls that call no layer, `setReceiveLimit`, twelve calls on the TCP table
(all but `tcpSendWritten`), eight calls on the UDP table (not `bindUdp`, `udpSendSlice`,
`udpSendWritten`), and seven settings (`setAnyIp`, the four group calls, `setReassemblyTimeout`,
`setHardwareAddr`); for every other call `Saw` has no case yet, so
`ClosedMeetsRfc` as it stands here cannot be proved for a trace that holds one. After a host call on
TCP the steps of TCP's own log are still free. RunRecords.lean says what is fixed and what is not.

STILL UNDER AN EXISTS here: the settings `s` and the list `steps` (one by `MadeAsRun.one` and
`StepsOf.unique`), and inside `RunFrom` the UDP items of a call (one by `UdpItemsOf.unique`) and
`tcpNow`.

`runMeetsRfc_of_closed` is proved: the closed form only adds to the text. `ClosedMeetsRfc` itself is
NOT proved. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- A program trace that runs with the steps `steps` shows them. -/
theorem RunFrom.stepsOf {p : PublicProfile} {o : Offsets} {s : Settings} {shows : ∀ p, Shows p}
    {iface last : p.Iface} {sockets final : p.Sockets}
    (calls : ProgramTrace p iface sockets last final) :
    ∀ {m : PublicModel p} {g : Program} {r : Records} {steps : List Step},
      RunFrom o s shows calls m g r steps → ProgramSteps shows calls steps := by
  induction calls with
  | nil iface sockets =>
    intro m g r steps runs
    obtain rfl : steps = [] := runs
    exact .nil iface sockets
  | cons _ call rest ih =>
    intro m g r steps runs
    obtain ⟨⟨next, seen, saw, valid, reached⟩, all⟩ := runs
    obtain ⟨step, tail, items, told, tcpNow, rfl, shown, _, _, _, _, _, _, more⟩ := all next seen saw valid reached
    exact .cons shown (ih more)

/-- The closed statement. -/
def ClosedMeetsRfc : Prop :=
  ∀ (p : PublicProfile) {initial : p.State} (start : PublicNetStart p initial),
    ∃ s, MadeAsRun codeOffsets start s ∧
      ∀ {last : p.Iface} {final : p.Sockets}
        (calls : ProgramTrace p initial.ifaceState initial.sockets last final),
        ∃ steps, RunAllowed codeOffsets s (fun _ _ _ => RunStepOf) start calls steps

/-- The statement for the steps of the run follows, and with it the text's. -/
theorem runMeetsRfc_of_closed (closed : ClosedMeetsRfc) : RunMeetsRfc := by
  refine ⟨codeOffsets, ?_⟩
  intro p initial last final start calls
  obtain ⟨s, made, all⟩ := closed p start
  obtain ⟨steps, runs⟩ := all calls
  obtain ⟨⟨m, model, reached⟩, each⟩ := id runs
  exact ⟨s, steps, made.asked, RunFrom.stepsOf calls (each m model reached), runs.allowed⟩

#print axioms runMeetsRfc_of_closed

end StackAccept
