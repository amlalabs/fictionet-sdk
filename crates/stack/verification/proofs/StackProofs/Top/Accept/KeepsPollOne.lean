import StackProofs.Top.Accept.FinishedPoll

/-! # `poll_ingress_single` keeps the ledger -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before : p.State}

theorem keepsProgram_pollIngressSingle {s : Settings} (asked : fictionet_core.Time) (answer : iface.PollIngressSingleResult)
    (next : p.State)
    (ran : iface.ingress.InterfaceOf.poll_ingress_single p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState asked before.dev
      before.sockets = ok (answer, next.toTuple)) :
    KeepsProgram codeOffsets s (PublicCall.pollIngressSingle (p := p) (before := before) asked answer next ran) :=
  fun stands saw ⟨_, _, ordered⟩ reached ofRun read tells _ clock =>
    stands.program_finished (call := .pollIngressSingle asked answer next ran) trivial saw ordered reached ofRun read tells
      clock (settledOf_after_non_poll_of_tells _ rfl stands.program.settled ofRun.shown tells)

end StackAccept
