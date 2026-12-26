import CoreProofs.Lemmas.Loop.For
import StackProofs.Effect.Sockets.TcpLeaving
import StackProofs.Effect.Sockets.TcpRows
import StackProofs.Effect.Sockets.TcpSweepLeaving
import StackProofs.Top.Glue.PollClosingSweepSettle
import TcpLayer.Top.Calls.Pull
import TcpLayer.Top.Wake.Reads
import TcpLayer.Lemmas.Close.ReportDrain
import FictionetStack.Groups.sockets_tcp_TcpSockets_sweep_leaving_loop
import FictionetStack.Groups.sockets_tcp_TcpSockets_settle_pending

/-! Row-agreement coupling for `sockets.tcp.TcpSockets.{pull_reports,
sweep_leaving, settle_pending}` and closing wake invariants. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp fictionet_stack
open TcpLayerTopClosePull

set_option autoImplicit false

open Machines.Storage (RowsAgree)

namespace StackGlue.Poll

section TcpSocketsSweep

variable {TM Entries B G C O : Type}
variable {tcp : sockets.TcpMemory TM Entries B G C O}

local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "rowOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "TS" => sockets.tcp.TcpSockets TM Entries B G C O

/-- `keep_report` modifies only `entries` and preserves every bookkeeping field. -/
private theorem keep_report_frame {s s' : TS}
    {socketName : fictionet_interface_streams.tcp.TcpName}
    {report : fictionet_interface_streams.tcp.TcpReport}
    (run : sockets.tcp.TcpSockets.keep_report tcp s socketName report = ok s') :
    s'.host = s.host ∧ s'.count = s.count ∧ s'.now = s.now ∧
    s'.pending = s.pending ∧ s'.touched = s.touched ∧
    s'.called = s.called ∧ s'.reported = s.reported := by
  obtain ⟨_, _, _, rfl⟩ := StackEffect.tcpSockets_keep_report_iff.mp run
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem pull_one_rows
    (law : Machines.Storage.RowsLawful rowOps)
    {s s' : TS} {other : C} {now : U64} {got : Bool}
    (same : RowsAgree rowOps s.host.rows other)
    (run : sockets.tcp.TcpSockets.pull_one tcp s now = ok (got, s')) :
    ∃ report outRows,
      (tcpTakesOf Tcp).pull s.host now = ok (report, s'.host) ∧
      (tcpTakesOf Tcp).pull { s.host with rows := other } now =
        ok (report, { s'.host with rows := outRows }) ∧
      RowsAgree rowOps s'.host.rows outRows ∧
      (got = false ↔ report = .Nothing) ∧
      s'.count = s.count ∧ s'.now = s.now ∧ s'.pending = s.pending ∧
      s'.touched = s.touched ∧ s'.called = s.called ∧ s'.reported = s.reported := by
  obtain ⟨p, t, hpull, told⟩ := StackEffect.tcpSockets_pull_one_iff.mp run
  obtain ⟨outRows, hpull', hagree⟩ := tcp_pull_rows law same hpull
  cases p with
  | Nothing =>
    obtain ⟨rfl, rfl⟩ := told
    exact ⟨.Nothing, outRows, hpull, hpull', hagree, by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | Taken =>
    obtain ⟨rfl, rfl⟩ := told
    exact ⟨.Taken, outRows, hpull, hpull', hagree, by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | Up notice =>
    cases notice with
    | Readable _ | Refused _ =>
      obtain ⟨rfl, rfl⟩ := told
      exact ⟨_, outRows, hpull, hpull', hagree, by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | Report trr =>
      obtain ⟨rfl, hkeep⟩ := told
      obtain ⟨hH, hC, hN, hP, hT, hCa, hR⟩ := keep_report_frame hkeep
      dsimp only at hH hC hN hP hT hCa hR
      rw [← hH] at hpull hpull' hagree
      exact ⟨.Up (.Report trr), outRows, hpull, hpull', hagree, by simp, hC, hN, hP, hT, hCa, hR⟩

private theorem reports_taken_rows
    (law : Machines.Storage.RowsLawful rowOps)
    {count : Usize} {s out : TS} {other : C} {now : U64}
    (countRead : (rowOps).count s.host.rows = ok count)
    (same : RowsAgree rowOps s.host.rows other)
    (taken : StackEffect.ReportsTaken tcp now s out) :
    ∃ outRows reports,
      TcpPullSteps Tcp now { s.host with rows := other } reports { out.host with rows := outRows } ∧
      RowsAgree rowOps out.host.rows outRows ∧
      out.host.reports_owed = false ∧
      out.count = s.count ∧ out.now = s.now ∧ out.pending = s.pending ∧
      out.touched = s.touched ∧ out.called = s.called ∧ out.reported = s.reported := by
  induction taken generalizing other with
  | last one =>
    obtain ⟨rep, r1, hpull, hpull', hagree1, hgot, hC1, hN1, hP1, hT1, hCa1, hR1⟩ :=
      pull_one_rows law same one
    obtain ⟨p', t', hpullSpec, _, hcase⟩ := takes_pull_report_progress Tcp law _ now countRead
    obtain ⟨hp, ht⟩ := Library.ok_pair_inj (hpullSpec.symm.trans hpull)
    obtain rfl := hgot.mp rfl
    subst hp ht
    rcases hcase with ⟨_, hquiet⟩ | ⟨_, up, _⟩
    · exact ⟨r1, [.Nothing], .cons hpull' (.nil _), hagree1, hquiet,
        hC1, hN1, hP1, hT1, hCa1, hR1⟩
    · cases up
  | more one _ ih =>
    obtain ⟨rep, r1, hpull, hpull', hagree1, hgot, hC1, hN1, hP1, hT1, hCa1, hR1⟩ :=
      pull_one_rows law same one
    obtain ⟨p', t', hpullSpec, hcnt1, _⟩ := takes_pull_report_progress Tcp law _ now countRead
    obtain ⟨hp, ht⟩ := Library.ok_pair_inj (hpullSpec.symm.trans hpull)
    subst hp ht
    obtain ⟨outRows, rest, hsteps, hagree, hquiet, hC2, hN2, hP2, hT2, hCa2, hR2⟩ :=
      ih hcnt1 hagree1
    exact ⟨outRows, _ :: rest, .cons hpull' hsteps, hagree, hquiet,
      hC2.trans hC1, hN2.trans hN1, hP2.trans hP1, hT2.trans hT1, hCa2.trans hCa1, hR2.trans hR1⟩

/-- Row-agreement coupling for `sockets.tcp.TcpSockets.pull_reports`:
couples with a finite `TcpPullSteps` sequence on `{ s.host with rows := other }`,
preserves `RowsAgree` and all socket bookkeeping fields, and leaves `reports_owed = false`. -/
theorem tcp_pull_reports_rows
    (law : Machines.Storage.RowsLawful rowOps)
    {s out : TS} {other : C} {now : U64} {pulled : Bool}
    (same : RowsAgree rowOps s.host.rows other)
    (run : sockets.tcp.TcpSockets.pull_reports tcp s now = ok (pulled, out)) :
    ∃ outRows reports,
      TcpPullSteps Tcp now { s.host with rows := other } reports { out.host with rows := outRows } ∧
      RowsAgree rowOps out.host.rows outRows ∧
      out.host.reports_owed = false ∧
      out.count = s.count ∧ out.now = s.now ∧ out.pending = s.pending ∧
      out.touched = s.touched ∧ out.called = s.called ∧ out.reported = s.reported := by
  cases howed : s.host.reports_owed with
  | false =>
    have none_ := StackEffect.tcpSockets_pull_one_iff.mpr ⟨_, _, TcpTop.pull_nothing Tcp (now := now) howed, rfl, rfl⟩
    rcases StackEffect.tcpSockets_pull_reports_iff.mp run with ⟨rfl, one⟩ | ⟨_, _, one, _⟩
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj (none_.symm.trans one)
      exact ⟨other, [.Nothing], .cons (TcpTop.pull_nothing Tcp howed) (.nil _), same, howed, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases (Library.ok_pair_inj (none_.symm.trans one)).1
  | true =>
    have taken := StackEffect.tcpSockets_pull_reports_taken run
    obtain ⟨_, _, one⟩ : ∃ got mid, sockets.tcp.TcpSockets.pull_one tcp s now = ok (got, mid) := by
      cases taken with
      | last one => exact ⟨_, _, one⟩
      | more one _ => exact ⟨_, _, one⟩
    obtain ⟨_, _, hpull, _⟩ := StackEffect.tcpSockets_pull_one_iff.mp one
    obtain ⟨count, hcount⟩ : ∃ count, (rowOps).count s.host.rows = ok count := by
      rw [takes_pull_spec, howed, ite_eq_left rfl, TcpEffect.Tcp.pull_report_eq] at hpull
      obtain ⟨count, hcount, _⟩ := Library.bind_ok_inv hpull
      exact ⟨count, by rw [← hcount]; split <;> rfl⟩
    exact reports_taken_rows law hcount same taken

/-- The walk of `sweep_leaving` preserves `RowsAgree` and couples settled entries with
`TcpSettleSteps`. -/
theorem tcp_swept_rows
    (law : Machines.Storage.RowsLawful rowOps)
    {s out : TS} {other : C} {rows at_ : Usize}
    (same : RowsAgree rowOps s.host.rows other)
    (walk : StackEffect.Swept tcp rows at_ s out) :
    ∃ outRows settled,
      TcpSettleSteps Tcp { s.host with rows := other } settled { out.host with rows := outRows } ∧
      RowsAgree rowOps out.host.rows outRows ∧
      out.host.reports_owed = s.host.reports_owed ∧
      out.count = s.count ∧ out.now = s.now ∧ out.pending = s.pending ∧
      out.touched = s.touched ∧ out.called = s.called ∧ out.reported = s.reported := by
  induction walk generalizing other with
  | over _ => exact ⟨other, [], .nil _, same, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | stays _ _ _ _ ih => exact ih same
  | owes _ _ _ settle _ ih =>
    obtain ⟨_, _, _, _, unchanged⟩ := tcp_settle_rows law same settle
    obtain ⟨rfl, rfl⟩ := unchanged rfl
    exact ih same
  | frees _ _ _ settle _ _ ih =>
    obtain ⟨_, settled, agrees, owed, _⟩ := tcp_settle_rows law same settle
    obtain ⟨outRows, rest, steps, agrees, kept, fields⟩ := ih agrees
    exact ⟨outRows, _ :: rest, .cons settled steps, agrees, kept.trans owed, fields⟩

/-- Row-agreement coupling for `sockets.tcp.TcpSockets.sweep_leaving`:
couples `pull_reports` with `TcpPullSteps` and `sweep_leaving_loop` with `TcpSettleSteps`. -/
theorem tcp_sweep_leaving_rows
    (law : Machines.Storage.RowsLawful rowOps)
    {s out : TS} {other : C} {now : U64} {told : Bool}
    (same : RowsAgree rowOps s.host.rows other)
    (run : sockets.tcp.TcpSockets.sweep_leaving tcp s now = ok (told, out)) :
    ∃ midHost : fictionet_layer_tcp.Tcp TM B G C O, ∃ midRows outRows reports settled,
      TcpPullSteps Tcp now { s.host with rows := other } reports { midHost with rows := midRows } ∧
      TcpSettleSteps Tcp { midHost with rows := midRows } settled { out.host with rows := outRows } ∧
      RowsAgree rowOps out.host.rows outRows ∧
      midHost.reports_owed = false ∧
      out.host.reports_owed = false ∧
      out.count = s.count ∧ out.now = s.now ∧ out.pending = s.pending ∧
      out.touched = s.touched ∧ out.called = s.called ∧ out.reported = s.reported := by
  obtain ⟨s1, rows, hpull, _, walk⟩ := StackEffect.tcpSockets_sweep_leaving_iff.mp run
  obtain ⟨midRows, reports, pulls, agrees, quiet, hC1, hN1, hP1, hT1, hCa1, hR1⟩ := tcp_pull_reports_rows law same hpull
  obtain ⟨outRows, settled, settles, agrees, owed, hC2, hN2, hP2, hT2, hCa2, hR2⟩ := tcp_swept_rows law agrees walk
  exact ⟨s1.host, midRows, outRows, reports, settled, pulls, settles, agrees, quiet, owed.trans quiet,
    hC2.trans hC1, hN2.trans hN1, hP2.trans hP1, hT2.trans hT1, hCa2.trans hCa1, hR2.trans hR1⟩

/-- Row-agreement coupling and closing wake invariant for
`sockets.tcp.TcpSockets.settle_pending`. -/
theorem tcp_settle_pending_rows
    (law : Machines.Storage.RowsLawful rowOps)
    {s out : TS} {other : C} {told : Bool}
    (same : RowsAgree rowOps s.host.rows other)
    (run : sockets.tcp.TcpSockets.settle_pending tcp s = ok (told, out)) :
    ∃ midHost : fictionet_layer_tcp.Tcp TM B G C O, ∃ midRows outRows reports settled,
      TcpPullSteps Tcp s.now { s.host with rows := other } reports { midHost with rows := midRows } ∧
      TcpSettleSteps Tcp { midHost with rows := midRows } settled { out.host with rows := outRows } ∧
      RowsAgree rowOps out.host.rows outRows ∧
      midHost.reports_owed = false ∧
      out.host.reports_owed = false ∧
      out.count = s.count ∧ out.now = s.now ∧
      out.touched = s.touched ∧ out.called = s.called ∧ out.reported = s.reported ∧
      (out.pending = false →
        sockets.tcp.TcpSockets.any_leaving tcp out = ok false ∧
        (out.count = 0#usize →
          Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake Tcp out.host =
            ok core.num.U64.MAX ∧
          Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake Tcp
            { out.host with rows := outRows } = ok core.num.U64.MAX)) := by
  obtain ⟨s1, anyLv, hsweep, hany, marked⟩ := StackEffect.tcpSockets_settle_pending_iff.mp run
  obtain ⟨midHost, midRows, outRows, reports, settled, hpull, hsettle, hagree, hq1, hq2,
    hC, hN, _, hT, hCa, hR⟩ := tcp_sweep_leaving_rows law same hsweep
  -- Whether an entry is leaving does not depend on the mark.
  have marks : ∀ (pending : Bool), anyLv = false →
      sockets.tcp.TcpSockets.any_leaving tcp { s1 with pending } = ok false := by
    rintro _ rfl
    obtain ⟨rows, count, asked⟩ := StackEffect.tcpSockets_any_leaving_iff.mp hany
    rw [StackEffect.tcpSockets_rows_eq] at count
    exact StackEffect.tcpSockets_any_leaving_iff.mpr
      ⟨rows, (StackEffect.tcpSockets_rows_eq _).trans count, asked⟩
  rcases marked with ⟨_, rfl⟩ | ⟨none_, _, w, hwake, rfl⟩ | ⟨none_, some_, rfl⟩
  · exact ⟨midHost, midRows, outRows, reports, settled, hpull, hsettle, hagree, hq1, hq2,
      hC, hN, hT, hCa, hR, fun hp => by cases hp⟩
  · refine ⟨midHost, midRows, outRows, reports, settled, hpull, hsettle, hagree, hq1, hq2,
      hC, hN, hT, hCa, hR, fun hp => ?_⟩
    obtain rfl : w = core.num.U64.MAX := by simpa [bne_eq_false_iff_eq] using hp
    refine ⟨marks _ none_, fun _ => ⟨hwake, ?_⟩⟩
    rw [← TcpLayerTop.wake_rows hagree]
    exact hwake
  · exact ⟨midHost, midRows, outRows, reports, settled, hpull, hsettle, hagree, hq1, hq2,
      hC, hN, hT, hCa, hR, fun _ => ⟨marks _ none_, fun h0 => absurd h0 some_⟩⟩

#print axioms tcp_pull_reports_rows
#print axioms tcp_sweep_leaving_rows
#print axioms tcp_settle_pending_rows

end TcpSocketsSweep

end StackGlue.Poll
