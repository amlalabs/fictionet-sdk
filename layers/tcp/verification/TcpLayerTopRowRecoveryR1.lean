import TcpLayerTopInv
import RfcFormTcpReading
import RfcFormTcpHost

/-!
# The R1 row facts (RFC 9293 3.8.3 (b))

Three `RowRecovery` facts about the stall at SND.UNA that give `R1Ok` at a stream send
(`TcpLayerTopStreamR1.R1AtSend`):

* `R1Advice` (a): when the row may send SND.UNA next (SND.NXT = SND.UNA or a resend owed) and
  R1's three timeouts of SND.UNA are counted with the probes unanswered, a negative-advice entry
  follows the last stream send of SND.UNA. A row whose next send at ISS is the first <SYN,ACK>
  after a crossing SYN is excepted (`SynAckFirst`).
* `R1Report` (b): an expiry of the current stall that reached R1 with reports on has the
  excessive-retransmission report in the stall.
* `R1Guard` (c): a counted timeout of the stall keeps SND.UNA <= recover and the row out of fast
  recovery, so no fast retransmit or SACK resend of SND.UNA comes before the next expiry.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

variable {Bf Rn : Type}

/-- The position R1 counts for: SND.UNA. -/
abbrev r1Pos (row : conn.Conn Bf Rn) : UInt32 := UInt32.ofNat row.send.una.val

/-- The first <SYN,ACK> is still to go on a row whose own SYN went and was crossed by the
peer's: the next send at ISS is that <SYN,ACK>, which `R1Ok` does not count as a transmission
of the SYN (RFC 9293 section 3.8.3 (b), "transmissions of the same segment"). -/
def SynAckFirst (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  row.send.una = row.send.iss ∧ row.send.iss.val < row.send.max.val ∧
    (peerSyn inc.proto).isSome = true ∧ (ourSyns inc.proto).any (·.isSynAck) = false

/-- (a) Negative advice since the last stream send of SND.UNA, once R1 is reached and the row
may send SND.UNA next, unless that send is the first <SYN,ACK> (`SynAckFirst`). -/
def R1Advice (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state →
  (row.send.next = row.send.una ∨ row.incarnation.resend ≠ .No) →
  3 ≤ retransmissionTimeouts inc.agreed (entries inc.log) (r1Pos row) →
  probesAnswered inc.agreed inc.proto = false →
  ¬ SynAckFirst row inc →
  ∀ i s n, (entries inc.log)[i]? = some (.sent s n) →
    streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true →
    occupies s.seg (r1Pos row) = true →
    (∀ k, i < k → k < (entries inc.log).length → ∀ w o, (entries inc.log)[k]? = some (.sent w o) →
      streamSend inc.agreed (proj ((entries inc.log).take k)) w.seg = true →
      occupies w.seg (r1Pos row) = false) →
    ∃ k t, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.negativeAdvice t)

/-- (b) The excessive-retransmission report of the current stall at SND.UNA. -/
def R1Report (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state →
  ∀ k₀ t₀, sameR1Stall inc.agreed (entries inc.log) (r1Pos row) k₀ (entries inc.log).length →
    (entries inc.log)[k₀]? = some (.timerExpired t₀) →
    reached inc.agreed ((entries inc.log).take (k₀ + 1)) (r1Pos row) t₀
      (thresholds tcpEndpointConfig inc.agreed ((entries inc.log).take (k₀ + 1)) (r1Pos row)).1 =
        true →
    reportsOn tcpEndpointConfig ((entries inc.log).take k₀) = true →
    ∃ k t, sameR1Stall inc.agreed (entries inc.log) (r1Pos row) k (entries inc.log).length ∧
      reached inc.agreed ((entries inc.log).take k) (r1Pos row) t
        (thresholds tcpEndpointConfig inc.agreed ((entries inc.log).take k) (r1Pos row)).1 = true ∧
      (entries inc.log)[k]? = some (.report t .excessiveRetransmission)

/-- (c) A counted timeout of the stall keeps the NewReno / SACK re-entry guard. -/
def R1Guard (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state → row.send.una.val < row.send.max.val →
  0 < retransmissionTimeouts inc.agreed (entries inc.log) (r1Pos row) →
  row.send.una.val ≤ row.congestion.recover.val ∧ row.congestion.recovery ≠ .Fast

end TcpLayerTopRowRecovery
