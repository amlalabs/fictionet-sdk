import RfcFormTcpReading
import TcpLayer.Top.Calls.WaitStarts
import TcpLayer.Top.Wake.StoppedByR2

/-! # R2 stops a segment no sooner than three minutes after one that went -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpTop

/-- **When R2 stops a segment, a millisecond over three minutes passed since a segment of the log**, unless a call set
another R2. -/
theorem stopped_late {Message Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {nm : Nat}
    (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies) (named : nm ∈ names log) {c : Inc Message}
    (member : c ∈ cs nm) (calls : ∀ e ∈ entries c.log, ∀ t r2, e ≠ .user t (.setR2 r2)) {y : UInt32} {t : Nat}
    (stopped : StoppedByR2 c.agreed (entries c.log) y t) :
    ∃ e ∈ entries c.log, StartsWait e ∧ e.time + 180001 ≤ t := by
  obtain ⟨-, -, -, ⟨_, limit, hit⟩, -⟩ := stopped
  obtain ⟨_, -, -, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 c member
  exact wait_of_r2 trace.1 trace.2.1 (r2_kept calls) limit hit

#print axioms stopped_late

end TcpTop
