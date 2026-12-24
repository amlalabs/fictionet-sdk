import StackProofs.Top.Accept.WakesForTcpRun
import StackProofs.Top.Accept.TcpRulesOfCode
import StackProofs.Top.Accept.BaseAsAsked
import StackProofs.Top.Glue.PollNetTraceStartReached

/-! # Row 31 of the whole-stack statement, TCP, from the start

`WakesFor.tcp` at every call of every trace from a network the public constructor made, with the
offsets of this code. TCP's rules of the text at the start's settings are the form TCP is proved against
(`tcpRules_code`), and the start model's TCP log is empty (`InitialModel.tcpLog`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- **Row 31, TCP, for the running stack.** A network the public constructor made, any settings it was
made as asked with, any trace of public calls from it: the network has a start model it is reached at,
and for every such model the arm holds at every call, from the empty records of `Replay.nil`.
`made_as_asked` gives such settings for every start. -/
theorem wake_tcp_run {initial : p.State} {start : PublicNetStart p initial} {s : Settings}
    (asked : MadeAsAsked codeOffsets start s) {last : p.Iface} {final : p.Sockets}
    (calls : ProgramTrace p initial.ifaceState initial.sockets last final) :
    (∃ m, p.InitialModel start m ∧ PublicReached p initial m) ∧
      ∀ m, p.InitialModel start m → PublicReached p initial m → WakeTcpFrom codeOffsets s calls m {} :=
  ⟨public_net_constructed_reached start, fun _ made reached =>
    WakeTcpFrom.of_reached codeOffsets s calls reached (start.tcpTableKept reached)
      (by
        obtain ⟨tcp, tcpKey, cookieKey⟩ := asked.base_tcp made
        rw [tcpRules_code, tcp, tcpKey, cookieKey, asked.base_mtu made])
      made.tcpLog.symm⟩

#print axioms wake_tcp_run

end StackAcceptJoin
