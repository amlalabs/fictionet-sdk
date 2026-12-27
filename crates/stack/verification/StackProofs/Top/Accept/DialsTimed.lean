import StackProofs.Acceptance.Program
import StackProofs.Top.Accept.RecordOf
import TcpLayer.Top.Calls.WaitStarts

/-! # What a dial sent is no older than the dial

`DialsTimed g r`: no dial is later than the clock, and every segment on the record of a dial that starts the time without an
answer (`TcpTop.StartsWait`) has the time of the dial or a later one. The start has it, and every call keeps it
(`CallRan.dialsTimed`, DialsTimedStep.lean). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

def DialsTimed (g : Program) (r : Records) : Prop :=
  ∀ d ∈ g.dials, d.now ≤ g.now ∧ ∀ x ∈ recordOf r (tcpNameId d.nm), ∀ e, x.ev = .entry e → TcpTop.StartsWait e →
    msOf d.now ≤ e.time

theorem DialsTimed.start (s : Settings) : DialsTimed { limit := s.receiveLimit, now := s.started } {} :=
  fun _ dialled => (List.not_mem_nil dialled).elim

end StackAccept
