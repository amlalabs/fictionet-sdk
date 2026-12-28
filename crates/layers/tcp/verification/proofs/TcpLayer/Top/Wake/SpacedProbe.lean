import TcpLayer.Top.Wake.WholeRto
import TcpProtoSpec.Endpoint.RecommendedTimers
import TcpProtoSpec.Endpoint.WindowProbes

/-! # When the next window probe is due by its interval

RFC 9293 3.8.6.1 (SHLD-30): the transmitting host "SHOULD increase exponentially the interval between successive probes". -/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerRtoWhole

variable {Message : Type}

/-- When the window probes went since the window closed, the last one first. -/
def probesSent (a : Agreed) (log : List (Entry Message)) : List Nat :=
  ((prefixes log).filterMap fun pe => match pe.2 with
    | .sent x _ => if isWindowProbe a pe.1 x.seg && (zeroSinceEff a (proj log)).any (fun shut => decide (shut ≤ x.t))
        then some x.t else none
    | _ => none).reverse

/-- When the next window probe is due by its interval, if one has gone since the window closed: the retransmission timeout
after the first, and then twice the last interval after the last one, at most the longest retransmission timeout. -/
def spacedProbe (p : RtoProfile) (a : Agreed) (log : List (Entry Message)) : Rat :=
  match probesSent a log with
  | [] => 0
  | [last] => last + wholeRto p a log
  | last :: before :: _ =>
    let next : Rat := 2 * ((last - before : Nat) : Rat)
    last + p.cap.elim next (min next)

end TcpLayerRtoWhole
