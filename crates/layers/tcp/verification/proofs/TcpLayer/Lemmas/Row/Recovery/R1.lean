import RfcFormTcpReading
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Alive.ResendAnswered
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.NoHangs.Unsent.RetryLe
import TcpLayer.Lemmas.Scoreboard

/-!
# The R1 row facts (RFC 9293 3.8.3 (b))

Three `RowRecovery` facts about the stall at SND.UNA that give `R1Ok` at a stream send
(`TcpLayerTopStreamR1.R1AtSend`):

* `R1Advice` (a): when the row may send SND.UNA next (`MaySendUna`) and
  R1's three timeouts of SND.UNA are counted with the probes unanswered, a negative-advice entry
  follows the last stream send of SND.UNA. A row whose next send at ISS is the first <SYN,ACK>
  after a crossing SYN is excepted (`SynAckFirst`).
* `R1Report` (b): an expiry of the current stall that reached R1 with reports on has the
  excessive-retransmission report in the stall.
* `R1Guard` (c): a counted timeout of the stall keeps SND.UNA <= recover and the row out of fast
  recovery, so no fast retransmit or SACK resend of SND.UNA comes before the next expiry.
* `R1Advised` (d): while the native row marks R1 as reported for the running stall and reports
  are on, the report is in the stall, so a later expiry of the stall that reaches R1 owes none.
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

/-- After the last stream send of `y` in the log there is a negative-advice entry. -/
def AdviceSince (a : Agreed) (tr : List (Entry Msg)) (y : UInt32) : Prop :=
  ∀ i s n, tr[i]? = some (.sent s n) →
    streamSend a (proj (tr.take i)) s.seg = true → occupies s.seg y = true →
    (∀ k, i < k → k < tr.length → ∀ w o, tr[k]? = some (.sent w o) →
      streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false) →
    ∃ k t, i < k ∧ k < tr.length ∧ tr[k]? = some (.negativeAdvice t)

/-- An expiry of the stall of `y` that reached R1 with reports on has the
excessive-retransmission report in the stall. -/
def ReportInStall (a : Agreed) (tr : List (Entry Msg)) (y : UInt32) : Prop :=
  ∀ k₀ t₀, sameR1Stall a tr y k₀ tr.length → tr[k₀]? = some (.timerExpired t₀) →
    reached a (tr.take (k₀ + 1)) y t₀ (thresholds tcpEndpointConfig a (tr.take (k₀ + 1)) y).1 =
      true →
    reportsOn tcpEndpointConfig (tr.take k₀) = true →
    ∃ k t, sameR1Stall a tr y k tr.length ∧
      reached a (tr.take k) y t (thresholds tcpEndpointConfig a (tr.take k) y).1 = true ∧
      tr[k]? = some (.report t .excessiveRetransmission)

/-- The path retry still owes SND.UNA: its cursor is not past it, and it owes the octet there, or
the FIN when that is what is there. -/
def RetryOwesUna (row : conn.Conn Bf Rn) : Prop :=
  row.flight.retry_at.val ≤ row.send.una.val ∧
    ((row.send.fin ≠ .Sent row.send.una ∧ row.send.una.val < row.flight.retry_end.val) ∨
      (row.send.fin = .Sent row.send.una ∧ row.flight.retry_fin = true ∧
        row.flight.retry_end ≠ 0#u64))

/-- The row may send SND.UNA next: the send cursor is at it, or the path retry still owes it. -/
def MaySendUna (row : conn.Conn Bf Rn) : Prop :=
  row.send.next = row.send.una ∨ RetryOwesUna row

/-- A step that keeps or ends the path retry makes it owe no new SND.UNA. -/
theorem RetryOwesUna.of_le {row row' : conn.Conn Bf Rn} (owes : RetryOwesUna row')
    (una : row'.send.una = row.send.una)
    (fin : row'.send.fin = .Sent row.send.una ↔ row.send.fin = .Sent row.send.una)
    (flight : TcpLayerNoHangs.RetryLe row.flight row'.flight) : RetryOwesUna row := by
  unfold RetryOwesUna at owes ⊢
  rw [una, ne_eq, fin] at owes
  obtain ⟨cursor, what⟩ := owes
  rcases flight with stopped | ⟨sameEnd, moved, finOwed⟩
  · rw [stopped] at what
    exact what.elim (fun data => absurd data.2 (Nat.not_lt_zero _)) (fun fin => absurd rfl fin.2.2)
  · rw [sameEnd] at what
    exact ⟨moved.trans cursor, what.imp_right fun ⟨at_, owed, on⟩ => ⟨at_, finOwed owed, on⟩⟩

/-- A step that brings the send cursor to no new SND.UNA and keeps or ends the path retry. -/
theorem MaySendUna.of_le {row row' : conn.Conn Bf Rn} (may : MaySendUna row')
    (una : row'.send.una = row.send.una) (next : row'.send.next = row'.send.una → row.send.next = row.send.una)
    (fin : row'.send.fin = row.send.fin)
    (flight : TcpLayerNoHangs.RetryLe row.flight row'.flight) : MaySendUna row :=
  may.imp next (·.of_le una (by rw [fin]) flight)

/-- A step that keeps the send sequence state and the path retry. -/
theorem MaySendUna.of_same {row row' : conn.Conn Bf Rn} (may : MaySendUna row')
    (send : row'.send = row.send) (flight : row'.flight = row.flight) : MaySendUna row := by
  unfold MaySendUna RetryOwesUna at may ⊢
  rwa [send, flight] at may

/-- The row may send SND.UNA next only if it might before: its new row is written as the old one
with other fields changed, or with equations in context. -/
macro "may_keep" : tactic =>
  `(tactic| first | exact id | (subst_vars; exact id) | (unfold MaySendUna RetryOwesUna; simp only [*]; exact id))

/-- (a) Negative advice since the last stream send of SND.UNA, once R1 is reached and the row
may send SND.UNA next, unless that send is the first <SYN,ACK>
(`SynAckFirst`). -/
def R1Advice (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state → MaySendUna row →
  3 ≤ retransmissionTimeouts inc.agreed (entries inc.log) (r1Pos row) →
  probesAnswered inc.agreed inc.proto = false →
  ¬ SynAckFirst row inc →
  AdviceSince inc.agreed (entries inc.log) (r1Pos row)

/-- (b) The excessive-retransmission report of the current stall at SND.UNA. -/
def R1Report (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state → ReportInStall inc.agreed (entries inc.log) (r1Pos row)

/-- (c) A counted timeout of the running stall (data outstanding, or the first segment held)
keeps the NewReno / SACK re-entry guard. -/
def R1Guard (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state →
  (row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred) →
  0 < retransmissionTimeouts inc.agreed (entries inc.log) (r1Pos row) →
  row.send.una.val ≤ row.congestion.recover.val ∧ row.congestion.recovery ≠ .Fast

/-- (d) The native "R1 already reported" mark of a running stall (data outstanding, or the
first segment held), while the row's report switch is on: the report is in the stall. -/
def R1Advised (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state →
  (row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred) →
  row.retrans.r1_advised = true →
  row.settings.reports = .On →
  ∃ k t, sameR1Stall inc.agreed (entries inc.log) (r1Pos row) k (entries inc.log).length ∧
    reached inc.agreed ((entries inc.log).take k) (r1Pos row) t
      (thresholds tcpEndpointConfig inc.agreed ((entries inc.log).take k) (r1Pos row)).1 = true ∧
    (entries inc.log)[k]? = some (.report t .excessiveRetransmission)

/-- (e) No timeout is counted for a running stall whose zero-window probe clock is off or
whose probes were answered (`retransmit_timeout` counts neither; the acknowledgment that
stopped the clock or answered the probes restarted the count). -/
def R1Clock (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state →
  (row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred) →
  row.send.una ≠ row.send.iss → row.send.window = 0#u64 →
  (row.retrans.probe_since = seq.FAR ∨ TcpEffect.resendAnswered row = true) →
  row.retrans.retransmissions.val = 0

/-- The R1 facts of a row. -/
structure R1Row (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  guard : R1Guard row inc
  advice : R1Advice row inc
  report : R1Report row inc
  advised : R1Advised row inc
  clock : R1Clock row

/-- The clock clause for a row that keeps the parts it reads. -/
theorem R1Clock.of_same {row row' : conn.Conn Bf Rn} (h : R1Clock row)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (iss : row'.send.iss = row.send.iss) (una : row'.send.una = row.send.una)
    (smax : row'.send.max = row.send.max)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff)
    (window : row'.send.window = row.send.window)
    (probeSince : row'.retrans.probe_since = row.retrans.probe_since)
    (answered : TcpEffect.resendAnswered row' = TcpEffect.resendAnswered row)
    (count : (row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred) →
      row'.retrans.retransmissions = row.retrans.retransmissions) : R1Clock row' := by
  intro f run acked zero stopped
  rw [una, smax, handoff] at run
  rw [una, iss] at acked
  rw [window] at zero
  rw [probeSince, answered] at stopped
  rw [count run]
  exact h (four f) run acked zero stopped

end TcpLayerTopRowRecovery
