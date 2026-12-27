import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Return.Run

/-! # Phase 4 (`TcpLayerTopTimersTickReturnRows`): the rows an R2 return passes through

On an R2 return (`TcpLayerTopTimersTickReturnRun`) `Conn::tick` first runs `idle_due`, which
keeps the row (`IdleKept`), then `retransmit_timeout`, which takes the R1 marks (`R1Marked`)
before it returns the row to LISTEN or TIME-WAIT. This module names those rows:

* `r1Hit_of_r2Hit`: R2 requires the current expiry to reach R1.
* `idleKept_eq`: the row `idle_due` keeps differs from its input only in the keep-alive
  fields, the idle deadlines and the idle and wake timers.
* `r1Reports`, `r1Fresh`: the reports after the R1 marks, and whether they raised the
  excessive-retransmission report (the first time R1 is reached with reports on).
* `rmi_r1`: `RowMatchesInc` does not read the R1 marks (`r1_advised`, negative advice owed,
  the reports other than `enabled`, the cold mask) of a row with nothing outstanding or no
  four-tuple, which is what the LISTEN and TIME-WAIT rows of a return are.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleRearmDeadlines)
open TcpLayerTopTimersTickReturnRun

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickReturnRows

variable {B E : Type}

/-- A close at R2 requires the current retransmission expiry to reach R1. -/
theorem r1Hit_of_r2Hit {row : conn.Conn B E} {now : U64}
    (hit : R2Hit row now) : R1Hit row now :=
  ⟨hit.1, Nat.le_of_lt hit.2.1, hit.2.2.2.2⟩

/-- The row `idle_due` keeps differs from its input only in the keep-alive fields, the delayed
ACK fields, the idle deadlines and the idle and wake timers. -/
theorem idleKept_eq {row row' : conn.Conn B E} {now : U64} (h : IdleKept row row' now) :
    ∃ (kao : conn.KeepAlive) (kaf : U64) (ackOwed : Bool) (ackAt : U64)
      (deadlines : IdleRearmDeadlines),
      TcpEffect.DelayedAck row row' ∧
      row' = { row with
        incarnation.keep_alive_owed := kao, incarnation.keep_alive_from := kaf,
        incarnation.ack_owed := ackOwed,
        incarnation.timers :=
          { row.timers with ack := ackAt, idle := deadlines.idle_at, wake := deadlines.wake_at },
        incarnation.keep_alive_at := deadlines.keep_alive_at,
        incarnation.user_timeout_at := deadlines.user_timeout_at } := by
  rcases h with h0 | ⟨r1, deadlines, rfl, rearmed⟩
  · exact ⟨row.keep_alive_owed, row.keep_alive_from, row.ack_owed, row.timers.ack,
      { keep_alive_at := row.keep_alive_at, user_timeout_at := row.user_timeout_at,
        idle_at := row.timers.idle, wake_at := row.timers.wake },
      .kept (by rw [h0]) (by rw [h0]), h0⟩
  · rcases rearmed.row_change with h1 | ⟨_, _, run⟩
    · subst r1
      exact ⟨row.keep_alive_owed, row.keep_alive_from, row.ack_owed, row.timers.ack,
        deadlines, .kept rfl rfl, rfl⟩
    · match run with
      | .owed .. =>
        exact ⟨conn.KeepAlive.Owed, row.keep_alive_from, row.ack_owed, row.timers.ack,
          deadlines, .kept rfl rfl, rfl⟩
      | .owedAck (eligible := e) (flight_empty := f) (delayed_ack := d) .. =>
        exact ⟨conn.KeepAlive.Owed, row.keep_alive_from, true, seq.FAR,
          deadlines, .owedNow e f d rfl rfl, rfl⟩
      | .restart .. =>
        exact ⟨row.keep_alive_owed, now, row.ack_owed, row.timers.ack,
          deadlines, .kept rfl rfl, rfl⟩

/-- The reports after `retransmit_timeout`'s R1 marks. -/
def r1Reports (r : conn.Conn B E) : conn.Reports :=
  match r.retrans.r1_advised, r.settings.reports with
  | false, conn.ReportSwitch.On => { r.reports with r1 := true, pending := true }
  | _, _ => r.reports

/-- Whether the R1 marks raise the excessive-retransmission report: the first time R1 is
reached, with reports on. -/
def r1Fresh (r : conn.Conn B E) : Bool :=
  match r.retrans.r1_advised, r.settings.reports with
  | false, conn.ReportSwitch.On => true
  | _, _ => false

theorem r1Reports_close (r : conn.Conn B E) : (r1Reports r).close = r.reports.close := by
  unfold r1Reports; split <;> rfl

theorem r1Reports_urgent (r : conn.Conn B E) : (r1Reports r).urgent = r.reports.urgent := by
  unfold r1Reports; split <;> rfl

theorem r1Reports_urgent_remaining (r : conn.Conn B E) :
    (r1Reports r).urgent_remaining = r.reports.urgent_remaining := by
  unfold r1Reports; split <;> rfl

theorem r1Reports_icmp (r : conn.Conn B E) : (r1Reports r).icmp = r.reports.icmp := by
  unfold r1Reports; split <;> rfl

theorem r1Reports_r1 (r : conn.Conn B E) :
    (r1Reports r).r1 = (r.reports.r1 || r1Fresh r) := by
  unfold r1Reports r1Fresh; split <;> simp

theorem r1Reports_pending (r : conn.Conn B E) :
    (r1Reports r).pending = (r.reports.pending || r1Fresh r) := by
  unfold r1Reports r1Fresh; split <;> simp

/-- The R1 flags can change without altering the recorded connection when
the row has no outstanding text or SYN to match. -/
theorem rmi_r1 {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : RowMatchesInc deviceMtu lwB lwE l nm r inc)
    (hq : HasFourTuple r.state → r.send.una.val < r.send.max.val → False)
    (a b : Bool) (rep : conn.Reports) (cm : U8) :
    RowMatchesInc deviceMtu lwB lwE l nm
      { r with
        incarnation.retrans := { r.retrans with r1_advised := a, negative_advice_owed := b },
        reports := rep, incarnation.cold_mask := cm } inc :=
  { h with retrans_sync := fun hft hlt => (hq hft hlt).elim }

end TcpLayerTopTimersTickReturnRows
