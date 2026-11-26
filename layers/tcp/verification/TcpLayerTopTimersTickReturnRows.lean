import TcpLayerTopTimersTickReturnRun
import TcpLayerTopClosePullStep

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
open TcpLayerTopTimersTickCalmIdle (IdleKept)
open TcpLayerTopTimersTickReturnRun

set_option autoImplicit false

namespace TcpLayerTopTimersTickReturnRows

variable {B E : Type}

/-- A close at R2 requires the current retransmission expiry to reach R1. -/
theorem r1Hit_of_r2Hit {row : conn.Conn B E} {now : U64}
    (hit : R2Hit row now) : R1Hit row now :=
  ⟨hit.1, hit.2.1, hit.2.2.2.2⟩

/-- The row `idle_due` keeps differs from its input only in the keep-alive fields, the idle
deadlines and the idle and wake timers. -/
theorem idleKept_eq {row row' : conn.Conn B E} {now : U64} (h : IdleKept row row' now) :
    ∃ (kao : conn.KeepAlive) (kaf ka ut it wt : U64),
      row' = { row with
        keep_alive_owed := kao, keep_alive_from := kaf,
        timers := { row.timers with idle := it, wake := wt },
        keep_alive_at := ka, user_timeout_at := ut } := by
  rcases h with h0 | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
  · subst h0
    exact ⟨_, _, _, _, _, _, rfl⟩
  · rcases hr1 with h1 | ⟨_, _, ⟨_, _, h1⟩ | h1⟩ <;> subst h1 <;>
      exact ⟨_, _, ka, ut, it, wt, rfl⟩

/-- The reports after `retransmit_timeout`'s R1 marks. -/
def r1Reports (r : conn.Conn B E) : conn.Reports :=
  match r.retrans.r1_advised, r.reports.enabled with
  | false, conn.ReportSwitch.On => { r.reports with r1 := true, pending := true }
  | _, _ => r.reports

/-- Whether the R1 marks raise the excessive-retransmission report: the first time R1 is
reached, with reports on. -/
def r1Fresh (r : conn.Conn B E) : Bool :=
  match r.retrans.r1_advised, r.reports.enabled with
  | false, conn.ReportSwitch.On => true
  | _, _ => false

theorem r1Reports_enabled (r : conn.Conn B E) : (r1Reports r).enabled = r.reports.enabled := by
  unfold r1Reports; split <;> rfl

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

/-- `RowMatchesInc` does not read the R1 marks of a row that has no four-tuple or nothing
outstanding: `r1_advised` is read only while SND.UNA < SND.MAX (`retrans_sync`), the reports
only through `enabled`, and neither the advice flag nor the cold mask at all. -/
theorem rmi_r1 {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : RowMatchesInc lwB lwE l nm r inc)
    (hq : HasFourTuple r.state → r.send.una.val < r.send.max.val → False)
    (a b : Bool) (rep : conn.Reports) (hen : rep.enabled = r.reports.enabled) (cm : U8) :
    RowMatchesInc lwB lwE l nm
      { r with
        retrans := { r.retrans with r1_advised := a, negative_advice_owed := b },
        reports := rep, cold_mask := cm } inc := by
  have h1 : RowMatchesInc lwB lwE l nm
      { r with
        retrans := { r.retrans with r1_advised := a, negative_advice_owed := b },
        cold_mask := cm } inc :=
    { h with retrans_sync := fun hft hlt => (hq hft hlt).elim }
  exact TcpLayerTopClosePullStep.rmi_reports (l' := l) (rs := rep)
    (r := { r with
      retrans := { r.retrans with r1_advised := a, negative_advice_owed := b },
      cold_mask := cm }) hen h1 rfl

end TcpLayerTopTimersTickReturnRows
