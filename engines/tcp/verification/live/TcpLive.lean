import TcpLive.Course
import TcpLive.Words
import TcpLive.One
import TcpLive.Pair

/-!
# TCP liveness statements (liveness design, unit T0)

The vocabulary and every statement of section 4 of
`crm/ideas/liveness-design-fable-20261119.md`, as definitions over the
connection machine `TcpSpec.shell`, each with the RFC 9293, RFC 6298 or
RFC 1122 section it rests on. Nothing is proved here.

- `TcpLive.Course`: a course of the machine, `Course.Fair`, and the run words
  `Took`, `Restarted`, `OneLife`, `Reads`.
- `TcpLive.Words`: `Told`, `ClosedTold`, `read`, `Holds` and `WroteAt`,
  `WorkLeft`, `Exhausted`, `Opening`, `PastOpening`, `Ended`, `FinAcked`.
- `TcpLive.One`: (A) `OpeningEnds`, `OpeningExit`; (B) `SilenceTimesOut`;
  (C) `TimeWaitEnds`; (D) `KeepAliveEnds`.
- `TcpLive.Pair`: `Path`, `Pair`, `Pair.Fair`, `Flow.Inv` and `Pair.Inv`,
  `ReadPrefix`; (E) `WrittenDelivered`; (F) `FinAcknowledged`,
  `CloseFinishes`; (G) `BothEstablished`.
-/
