import StackProofs.Acceptance.Program
import StackProofs.Top.Accept.RecordOf
import StackProofs.Top.Accept.Outside
import TcpLayer.Top.Calls.AnsweredOnly

/-! # A dial that heard only the answer to its SYN

`AnswersKept s ms g r`: at the millisecond `ms`, where the program knows the answer to a dial and no other frame came, the
record of the dial has nothing of the peer but that answer (`TcpTop.AnsweredOnly`), or the time that the dial could wait
has passed (`WaitedOut`). The start has it, and every call keeps it (`CallRan.answersKept`, AnswersKeptStep.lean). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

/-- At the millisecond `ms`, three minutes passed since the dial, or the time that the program set for it. -/
def WaitedOut (g : Program) (d : Dial) (ms : Nat) : Prop :=
  ∀ clock, ms ≤ msOf clock → d.now + 180000000 ≤ clock ∨
    ∃ wait, g.timeout d.handle = some wait ∧ d.now + ClockEnd.micros wait ≤ clock

/-- It stays so while the clock goes on and the limit is the same. -/
theorem WaitedOut.later {g g' : Program} {d : Dial} {ms ms' : Nat} (passed : WaitedOut g d ms) (later : ms ≤ ms')
    (same : g'.timeout d.handle = g.timeout d.handle) : WaitedOut g' d ms' := fun clock early =>
  same ▸ passed clock (later.trans early)

def AnswersKept (s : Settings) (ms : Nat) (g : Program) (r : Records) : Prop :=
  ∀ d ∈ g.dials, Outside s r d → ∀ window, g.answered d.handle = some window → (g.got.drop d.got).length = 1 →
    WaitedOut g d ms ∨ TcpTop.AnsweredOnly (recordOf r (tcpNameId d.nm))

theorem AnswersKept.start (s : Settings) (ms : Nat) :
    AnswersKept s ms { limit := s.receiveLimit, now := s.started } {} :=
  fun _ dialled => (List.not_mem_nil dialled).elim

end StackAccept
