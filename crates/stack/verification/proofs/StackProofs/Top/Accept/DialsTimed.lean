import StackProofs.Top.Accept.DialsTold
import StackProofs.Top.Accept.RecordOf
import TcpLayer.Top.Calls.WaitStarts

/-! # What a dial sent is no older than the dial

`DialsDated g`: no dial is later than the clock. `DialsTimed g r`: every segment on the record of a dial that starts the time
without an answer (`TcpTop.StartsWait`) has the time of the dial or a later one. The start has it, and every call keeps it
(`CallRan.dialsTimed`, DialsTimedStep.lean). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

/-- No dial is later than the clock. -/
def DialsDated (g : Program) : Prop := ∀ d ∈ g.dials, d.now ≤ g.now

theorem DialsDated.after {o : Offsets} {s : Settings} {g told : Program} {r more : Records} {step : Step} (dated : DialsDated g)
    (tells : TellsOne o s r more g told step) (later : g.now ≤ step.now) : ∀ d ∈ told.dials, d.now ≤ step.now :=
  fun d dialled => (tells.dials.2.2.2 d dialled).elim (fun old => (dated d old).trans later) (·.2.2.1.le)

def DialsTimed (g : Program) (r : Records) : Prop :=
  ∀ d ∈ g.dials, ∀ x ∈ recordOf r (tcpNameId d.nm), ∀ e, x.ev = .entry e → TcpTop.StartsWait e →
    msOf d.now ≤ e.time

theorem DialsTimed.start (s : Settings) : DialsTimed { limit := s.receiveLimit, now := s.started } {} :=
  fun _ dialled => (List.not_mem_nil dialled).elim

end StackAccept
