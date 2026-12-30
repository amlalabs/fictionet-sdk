/-! # Idle and Continue intervals

RFC 9112 section 9.5 and RFC 9110 section 10.1.1 leave the durations
to the program. Time is measured in ticks of its clock. If a sum is
past the last clock value there is no such instant on that clock. -/

namespace Http1Spec

/-- An idle interval starts at opening or at the most recent transport
activity. The program can disable the idle timer. -/
def IdleAt (idleTimeout : Option Nat) (lastActivity due : Nat) : Prop :=
  ∃ duration, idleTimeout = some duration ∧ due = lastActivity + duration

/-- The wait requested on sending a head runs from that send, even if
other transport activity occurs while waiting. -/
def ContinueAt (continueWait headSent due : Nat) : Prop :=
  due = headSent + continueWait

end Http1Spec
