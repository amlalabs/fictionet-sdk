import RfcRequirements.Command
import TcpProtoSpec
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Cubic
import TcpProtoSpec.HyStart

/-! # RFC 9438

CUBIC congestion control (sections 4 and 5): every sentence with a BCP 14 MUST, SHALL, SHOULD, REQUIRED or
RECOMMENDED, in the sections listed. Rows as in `RfcRequirements/Command.lean`.
-/

#rfc_document "RFC 9438" "rfc9438.txt" "upper" "4" "5"

#rfc_requirement "RFC 9438" "§4.2 s11"
  "⎧ ⎪cwnd if W (t + RTT) < cwnd ⎪ cubic ⎨1.5 * cwnd if W (t + RTT) > 1.5 * cwnd target = ⎪ cubic ⎪W (t + RTT) otherwise ⎩ cubic The elapsed time _t_ in Figure 1 MUST NOT include periods during which _cwnd_ has not been updated due to application-limited behavior (see Section 5.8)." => stated TcpProtoSpec.Cubic.AppLimitedOk

#rfc_requirement "RFC 9438" "§4.3 s12"
  "If so, CUBIC is in the Reno-friendly region and _cwnd_ SHOULD be set to _W_est_ at each reception of a new ACK." => stated TcpProtoSpec.Cubic.RenoFriendlyOk TcpProtoSpec.CongestionStepOk

#rfc_requirement "RFC 9438" "§4.3 s19"
  "Once _W_est_ has grown to reach the _cwnd_ at the time of most recently setting _ssthresh_ -- that is, _W_est_ >= _cwnd_prior_ -- the sender SHOULD set α__cubic_ to 1 to ensure that it can achieve the same congestion window increment rate as Reno, which uses AIMD(1, 0.5)." => stated TcpProtoSpec.Cubic.WEstStepOk

#rfc_requirement "RFC 9438" "§4.4 s2"
  "In this region, _cwnd_ MUST be incremented by target - cwnd ───────────── cwnd for each received new ACK, where _target_ is calculated as described in Section 4.2." => stated TcpProtoSpec.CongestionStepOk TcpProtoSpec.Cubic.ConcaveStepOk

#rfc_requirement "RFC 9438" "§4.5 s7"
  "In this region, _cwnd_ MUST be incremented by target - cwnd ───────────── cwnd for each received new ACK, where _target_ is calculated as described in Section 4.2." => stated TcpProtoSpec.CongestionStepOk TcpProtoSpec.Cubic.ConvexStepOk

#rfc_requirement "RFC 9438" "§4.6 s2"
  "In the case of packet loss, the sender MUST reduce _cwnd_ and _ssthresh_ immediately upon entering loss recovery, similar to [RFC5681] (and [RFC6675])." => stated TcpProtoSpec.LossRecoveryOk TcpProtoSpec.CongestionStepOk TcpProtoSpec.Cubic.LossDecreaseOk

#rfc_requirement "RFC 9438" "§4.6 s4"
  "The parameter β__cubic_ SHOULD be set to 0.7, which is different from the multiplicative decrease factor used in [RFC5681] (and [RFC6675]) during fast recovery." => stated TcpProtoSpec.CongestionStepOk TcpProtoSpec.LossRecoveryOk TcpProtoSpec.Cubic.LossDecreaseOk

#rfc_requirement "RFC 9438" "§4.6 s11"
  "Implementations that use _cwnd_ MUST use other measures to prevent _cwnd_ from growing when the volume of bytes in flight is smaller than _cwnd_." => not_applicable "RFC 9438 §4.6: binds only 'Implementations that use _cwnd_' to compute ssthresh; the rules compute ssthresh from FlightSize"

#rfc_requirement "RFC 9438" "§4.6 s15"
  "A QUIC sender that uses a _cwnd_ _value_ to calculate new values for _cwnd_ and _ssthresh_ after detecting a congestion event is REQUIRED to apply similar mechanisms [RFC9002]." => not_applicable "RFC 9438 §4.6: a requirement on 'A QUIC sender'; not TCP"

#rfc_requirement "RFC 9438" "§4.6 s19"
  "Note that CUBIC MUST continue to reduce _cwnd_ in response to congestion events detected by ECN-Echo ACKs until it reaches a value of 1 SMSS." => stated TcpProtoSpec.EcnResponseOk TcpProtoSpec.Cubic.EceDecreaseOk

#rfc_requirement "RFC 9438" "§4.6 s20"
  "If congestion events indicated by ECN-Echo ACKs persist, a sender with a _cwnd_ of 1 SMSS MUST reduce its sending rate even further." => stated TcpProtoSpec.EceTimerOk

#rfc_requirement "RFC 9438" "§4.7 s3"
  "To speed up this bandwidth release by existing flows, the following fast convergence mechanism SHOULD be implemented." => stated TcpProtoSpec.Cubic.FastConvergenceOk

#rfc_requirement "RFC 9438" "§4.7 s10"
  "In network environments with only a single CUBIC flow and without any other traffic, fast convergence SHOULD be disabled." => not_applicable "RFC 9438 §4.7: conditioned on 'network environments with only a single CUBIC flow and without any other traffic', which the sender cannot observe"

#rfc_requirement "RFC 9438" "§4.8 s3"
  "In addition, for the Reno-friendly region, _W_est_ SHOULD be set to the congestion window size at the beginning of the current congestion avoidance stage." => stated TcpProtoSpec.Cubic.EpochStartOk TcpProtoSpec.CongestionStepOk

#rfc_requirement "RFC 9438" "§4.9.2 s10"
  "In rare cases, when the detection happens long after a spurious fast retransmit event and the current _cwnd_ is already higher than _cwnd_prior_, CUBIC SHOULD continue to use the current and the most recent values of these variables." => not_applicable "RFC 9438 §4.9.2: applies only after a spurious-event undo, which §4.9 makes optional ('A CUBIC implementation MAY use an algorithm to detect spurious congestion events'). MAY not supported: the stack never undoes a reduction (CongestionStepOk: ssthresh never rises except at a congestion event, cwnd grows only per ACK)"

#rfc_requirement "RFC 9438" "§4.10 s1"
  "When _cwnd_ is no more than _ssthresh_, CUBIC MUST employ a slow start algorithm." => stated TcpProtoSpec.CongestionStepOk TcpProtoSpec.Cubic.SlowStartOk

#rfc_requirement "RFC 9438" "§4.10 s2"
  "In general, CUBIC SHOULD use the HyStart++ slow start algorithm [RFC9406] or MAY use the Reno TCP slow start algorithm [RFC5681] in the rare cases when HyStart++ is not suitable." => stated TcpProtoSpec.HyStart.Vars.exits TcpProtoSpec.Cubic.SlowStartOk

#rfc_requirement "RFC 9438" "§5.1 s20"
  "However, it is NOT RECOMMENDED to set _C_ to a very low value like 0.04, since CUBIC with a low _C_ cannot efficiently use the bandwidth in fast and long- distance networks." => missing

#rfc_requirement "RFC 9438" "§5.1 s22"
  "Therefore, _C_ SHOULD be set to 0.4." => missing

#rfc_requirements "RFC 9438"
