import CoreProofs.Lemmas.Loop.For
import StackProofs.Effect.Sockets.TcpLeaving
import StackProofs.Effect.Sockets.TcpRows
import StackProofs.Effect.Sockets.TcpSweepLeaving
import StackProofs.Top.Glue.PollClosingSweepSettle
import StackProofs.Top.Glue.PollTcpWakeRows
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

private theorem list_set_opt_none {α : Type} (l : List α) (i : Nat) : l.set_opt i none = l := by
  induction l generalizing i with
  | nil => simp
  | cons _ _ ih => cases i <;> simp_all

private theorem list_set_opt_some {α : Type} (l : List α) (i : Nat) (x : α) :
    l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons _ _ ih => cases i <;> simp_all

/-- Under `SliceLawful` on `entries`, `keep_report` preserves `leaving` at every index. -/
theorem keep_report_leaving_eq
    (entriesLaw : Machines.Storage.SliceLawful
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {s s' : TS} {socketName : fictionet_interface_streams.tcp.TcpName}
    {report : fictionet_interface_streams.tcp.TcpReport}
    (run : sockets.tcp.TcpSockets.keep_report tcp s socketName report = ok s')
    (i : Usize) :
    sockets.tcp.TcpSockets.leaving tcp s' i = sockets.tcp.TcpSockets.leaving tcp s i := by
  obtain ⟨sl, back, lent, rfl⟩ := StackEffect.tcpSockets_keep_report_iff.mp run
  obtain ⟨sl', back', hRef, hMut, hBack⟩ := entriesLaw s.entries
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hMut.symm.trans lent)
  have asked := (StackEffect.tcpSockets_leaving_iff (i := i)).mpr ⟨_, hRef, rfl⟩
  have told := (StackEffect.tcpSockets_leaving_iff (s := { s with entries := _ }) (i := i)).mpr ⟨_, hBack (sl'.set_opt socketName.row
    (sl'[socketName.row]?.map fun e => StackEffect.entryReported e socketName report))
    (by simp [Slice.length, List.length_set_opt]), rfl⟩
  rw [asked, told]
  congr 1
  cases here : sl'[socketName.row]? with
  | none =>
    have same : sl'.set_opt socketName.row none = sl' := by
      rw [Slice.eq_iff]
      simp [list_set_opt_none]
    rw [Option.map_none, same]
  | some e =>
    have hereVal : sl'.val[socketName.row.val]? = some e := by simpa using here
    have there : socketName.row.val < sl'.val.length := (List.getElem?_eq_some_iff.mp hereVal).1
    rw [Option.map_some]
    by_cases at_ : i.val = socketName.row.val
    · have next : (sl'.set_opt socketName.row (some (StackEffect.entryReported e socketName report)))[i]? =
          some (StackEffect.entryReported e socketName report) := by
        simp [list_set_opt_some, at_, there]
      have prior : sl'[i]? = some e := by simpa [at_] using hereVal
      rw [next, prior, Option.any_some, Option.any_some]
      unfold StackEffect.isLeaving
      rw [StackEffect.entryReported_state]
    · have ne : socketName.row.val ≠ i.val := fun same => at_ same.symm
      have next : (sl'.set_opt socketName.row (some (StackEffect.entryReported e socketName report)))[i]? =
          sl'[i]? := by
        simp [list_set_opt_some, List.getElem?_set_ne ne]
      rw [next]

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
      s'.touched = s.touched ∧ s'.called = s.called ∧ s'.reported = s.reported ∧
      (Machines.Storage.SliceLawful
          tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
          tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst →
        ∀ (i : Usize),
          sockets.tcp.TcpSockets.leaving tcp s' i = sockets.tcp.TcpSockets.leaving tcp s i) := by
  obtain ⟨p, t, hpull, told⟩ := StackEffect.tcpSockets_pull_one_iff.mp run
  obtain ⟨outRows, hpull', hagree⟩ := tcp_pull_rows law same hpull
  cases p with
  | Nothing =>
    obtain ⟨rfl, rfl⟩ := told
    exact ⟨.Nothing, outRows, hpull, hpull', hagree, by simp, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ _ => rfl⟩
  | Taken =>
    obtain ⟨rfl, rfl⟩ := told
    exact ⟨.Taken, outRows, hpull, hpull', hagree, by simp, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ _ => rfl⟩
  | Up notice =>
    cases notice with
    | Readable _ | Refused _ =>
      obtain ⟨rfl, rfl⟩ := told
      exact ⟨_, outRows, hpull, hpull', hagree, by simp, rfl, rfl, rfl, rfl, rfl, rfl,
        fun _ _ => rfl⟩
    | Report trr =>
      obtain ⟨rfl, hkeep⟩ := told
      obtain ⟨hH, hC, hN, hP, hT, hCa, hR⟩ := keep_report_frame hkeep
      dsimp only at hH hC hN hP hT hCa hR
      rw [← hH] at hpull hpull' hagree
      refine ⟨.Up (.Report trr), outRows, hpull, hpull', hagree, by simp, hC, hN, hP, hT, hCa, hR, ?_⟩
      intro entriesLaw i
      exact keep_report_leaving_eq entriesLaw hkeep i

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
      out.touched = s.touched ∧ out.called = s.called ∧ out.reported = s.reported ∧
      (Machines.Storage.SliceLawful
          tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
          tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst →
        ∀ (i : Usize),
          sockets.tcp.TcpSockets.leaving tcp out i = sockets.tcp.TcpSockets.leaving tcp s i) := by
  induction taken generalizing other with
  | last one =>
    obtain ⟨rep, r1, hpull, hpull', hagree1, hgot, hC1, hN1, hP1, hT1, hCa1, hR1, hLv1⟩ :=
      pull_one_rows law same one
    obtain ⟨p', t', hpullSpec, _, hcase⟩ := takes_pull_report_progress Tcp law _ now countRead
    obtain ⟨hp, ht⟩ := Library.ok_pair_inj (hpullSpec.symm.trans hpull)
    obtain rfl := hgot.mp rfl
    subst hp ht
    rcases hcase with ⟨_, hquiet⟩ | ⟨_, up, _⟩
    · exact ⟨r1, [.Nothing], .cons hpull' (.nil _), hagree1, hquiet,
        hC1, hN1, hP1, hT1, hCa1, hR1, hLv1⟩
    · cases up
  | more one _ ih =>
    obtain ⟨rep, r1, hpull, hpull', hagree1, hgot, hC1, hN1, hP1, hT1, hCa1, hR1, hLv1⟩ :=
      pull_one_rows law same one
    obtain ⟨p', t', hpullSpec, hcnt1, _⟩ := takes_pull_report_progress Tcp law _ now countRead
    obtain ⟨hp, ht⟩ := Library.ok_pair_inj (hpullSpec.symm.trans hpull)
    subst hp ht
    obtain ⟨outRows, rest, hsteps, hagree, hquiet, hC2, hN2, hP2, hT2, hCa2, hR2, hLv2⟩ :=
      ih hcnt1 hagree1
    exact ⟨outRows, _ :: rest, .cons hpull' hsteps, hagree, hquiet,
      hC2.trans hC1, hN2.trans hN1, hP2.trans hP1, hT2.trans hT1, hCa2.trans hCa1, hR2.trans hR1,
      fun el i => (hLv2 el i).trans (hLv1 el i)⟩

/-- Row-agreement coupling for `sockets.tcp.TcpSockets.pull_reports`:
couples with a finite `TcpPullSteps` sequence on `{ s.host with rows := other }`,
preserves `RowsAgree` and all socket bookkeeping fields, leaves `reports_owed = false`,
and reduces to a 0-step identity when `s.host.reports_owed = false`. -/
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
      out.touched = s.touched ∧ out.called = s.called ∧ out.reported = s.reported ∧
      (s.host.reports_owed = false → pulled = false ∧ out = s ∧ reports = [] ∧ outRows = other) ∧
      (Machines.Storage.SliceLawful
          tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
          tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst →
        ∀ (i : Usize),
          sockets.tcp.TcpSockets.leaving tcp out i = sockets.tcp.TcpSockets.leaving tcp s i) := by
  cases howed : s.host.reports_owed with
  | false =>
    have hquiet : (tcpTakesOf Tcp).pull s.host now = ok (.Nothing, s.host) := by
      dsimp only [tcpTakesOf]
      rw [TcpEffect.Tcp.takes_pull_eq]
      simp only [howed, Bool.false_eq_true, ↓reduceIte]
    have none_ : sockets.tcp.TcpSockets.pull_one tcp s now = ok (false, s) :=
      StackEffect.tcpSockets_pull_one_iff.mpr ⟨_, _, hquiet, rfl, rfl⟩
    rcases StackEffect.tcpSockets_pull_reports_iff.mp run with ⟨rfl, one⟩ | ⟨_, _, one, _⟩
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj (none_.symm.trans one)
      exact ⟨other, [], .nil _, same, howed, rfl, rfl, rfl, rfl, rfl, rfl,
        fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
    · cases (Library.ok_pair_inj (none_.symm.trans one)).1
  | true =>
    have taken := StackEffect.tcpSockets_pull_reports_taken run
    obtain ⟨_, _, one⟩ : ∃ got mid, sockets.tcp.TcpSockets.pull_one tcp s now = ok (got, mid) := by
      cases taken with
      | last one => exact ⟨_, _, one⟩
      | more one _ => exact ⟨_, _, one⟩
    obtain ⟨_, _, hpull, _⟩ := StackEffect.tcpSockets_pull_one_iff.mp one
    have hcnt : ∃ count, (rowOps).count s.host.rows = ok count := by
      have hp := hpull
      rw [TcpEffect.Tcp.takes_pull_eq] at hp
      simp only [howed, ↓reduceIte, TcpEffect.Tcp.pull_report_at_eq,
        TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq, Std.bind_ok,
        Std.uncurry_apply_pair, TcpEffect.Tcp.pull_report_eq] at hp
      obtain ⟨count, hcount, _⟩ := Library.bind_ok_inv hp
      exact ⟨count, hcount⟩
    obtain ⟨count, hcount⟩ := hcnt
    obtain ⟨outRows, reports, hsteps, hagree, hquiet, hC, hN, hP, hT, hCa, hR, hLv⟩ :=
      reports_taken_rows law hcount same taken
    exact ⟨outRows, reports, hsteps, hagree, hquiet, hC, hN, hP, hT, hCa, hR,
      (fun hc => by cases hc), hLv⟩

private theorem swept_freed {s out : TS} {rows at_ : Usize} {had freed : Bool}
    (walk : StackEffect.Swept tcp rows had at_ s freed out) : had = true → freed = true := by
  induction walk with
  | over _ => exact id
  | stays _ _ _ _ ih | owes _ _ _ _ _ ih => exact ih
  | frees _ _ _ _ _ _ ih => exact fun _ => ih rfl

/-- The walk of `sweep_leaving` preserves `RowsAgree` and couples settled entries with
`TcpSettleSteps`. -/
private theorem swept_rows
    (law : Machines.Storage.RowsLawful rowOps)
    {s out : TS} {other : C} {freedIn freedOut : Bool} {rows at_ : Usize}
    (same : RowsAgree rowOps s.host.rows other)
    (walk : StackEffect.Swept tcp rows freedIn at_ s freedOut out) :
    ∃ outRows settled,
      TcpSettleSteps Tcp { s.host with rows := other } settled { out.host with rows := outRows } ∧
      RowsAgree rowOps out.host.rows outRows ∧
      out.host.reports_owed = s.host.reports_owed ∧
      out.count = s.count ∧ out.now = s.now ∧ out.pending = s.pending ∧
      out.touched = s.touched ∧ out.called = s.called ∧ out.reported = s.reported ∧
      (freedIn = false → freedOut = false → settled = [] ∧ out.host = s.host ∧ outRows = other) ∧
      ((∀ i : Usize, at_.val ≤ i.val → i.val < rows.val →
          sockets.tcp.TcpSockets.leaving tcp s i = ok false) →
        freedOut = freedIn ∧ settled = [] ∧ out = s ∧ outRows = other) := by
  induction walk generalizing other with
  | over _ =>
    exact ⟨other, [], .nil _, same, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  | stays inside add _ _ ih =>
    obtain ⟨_, hadd, hnextVal⟩ := Loop.loopIndex_next _ _ inside
    obtain rfl := Library.ok_inj (add.symm.trans hadd)
    obtain ⟨outRows, settled, hsteps, hagree, hrep, hC, hN, hP, hT, hCa, hR, hnf, hnl⟩ := ih same
    exact ⟨outRows, settled, hsteps, hagree, hrep, hC, hN, hP, hT, hCa, hR, hnf,
      fun hall => hnl fun i hge hi => hall i (by omega) hi⟩
  | owes inside _ leaving settle _ ih =>
    obtain ⟨r1, _, _, _, hfalse1⟩ := tcp_settle_rows law same settle
    obtain ⟨rfl, rfl⟩ := hfalse1 rfl
    obtain ⟨outRows, settled, hsteps, hagree, hrep, hC, hN, hP, hT, hCa, hR, hnf, _⟩ := ih same
    refine ⟨outRows, settled, hsteps, hagree, hrep, hC, hN, hP, hT, hCa, hR, hnf, fun hall => ?_⟩
    cases Library.ok_inj (leaving.symm.trans (hall _ (Nat.le_refl _) inside))
  | frees inside _ leaving settle _ rest ih =>
    obtain ⟨r1, hset', hagree1, hrep1, _⟩ := tcp_settle_rows law same settle
    obtain ⟨outRows, settled, hsteps, hagree, hrep, hC, hN, hP, hT, hCa, hR, _, _⟩ := ih hagree1
    refine ⟨outRows, _ :: settled, .cons hset' hsteps, hagree, hrep.trans hrep1,
      hC, hN, hP, hT, hCa, hR, fun _ hfo => ?_, fun hall => ?_⟩
    · cases hfo.symm.trans (swept_freed rest rfl)
    · cases Library.ok_inj (leaving.symm.trans (hall _ (Nat.le_refl _) inside))

/-- Row-agreement coupling for `sockets.tcp.TcpSockets.sweep_leaving`:
couples `pull_reports` with `TcpPullSteps` and `sweep_leaving_loop` with `TcpSettleSteps`. -/
theorem tcp_sweep_leaving_rows
    (law : Machines.Storage.RowsLawful rowOps)
    {s out : TS} {other : C} {now : U64} {freed : Bool}
    (same : RowsAgree rowOps s.host.rows other)
    (run : sockets.tcp.TcpSockets.sweep_leaving tcp s now = ok (freed, out)) :
    ∃ midHost midRows outRows reports settled,
      TcpPullSteps Tcp now { s.host with rows := other } reports { midHost with rows := midRows } ∧
      TcpSettleSteps Tcp { midHost with rows := midRows } settled { out.host with rows := outRows } ∧
      RowsAgree rowOps out.host.rows outRows ∧
      midHost.reports_owed = false ∧
      out.host.reports_owed = false ∧
      out.count = s.count ∧ out.now = s.now ∧ out.pending = s.pending ∧
      out.touched = s.touched ∧ out.called = s.called ∧ out.reported = s.reported ∧
      (freed = false → settled = [] ∧ out.host = midHost ∧ outRows = midRows) ∧
      (s.host.reports_owed = false → reports = [] ∧ midHost = s.host ∧ midRows = other) ∧
      (Machines.Storage.SliceLawful
          tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
          tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst →
        (∀ rows, sockets.tcp.TcpSockets.rows tcp s = ok rows →
          ∀ i : Usize, i.val < rows.val → sockets.tcp.TcpSockets.leaving tcp s i = ok false) →
        freed = false ∧ settled = [] ∧ out.host = midHost ∧ outRows = midRows) := by
  obtain ⟨pulled, s1, rows, hpull, hrows, walk⟩ := StackEffect.tcpSockets_sweep_leaving_iff.mp run
  obtain ⟨midRows, reports, hpullSteps, hagree1, hquiet1, hC1, hN1, hP1, hT1, hCa1, hR1, hnoOwed, hLv1⟩ :=
    tcp_pull_reports_rows law same hpull
  obtain ⟨outRows, settled, hsettleSteps, hagree2, hrep2, hC2, hN2, hP2, hT2, hCa2, hR2, hnf, hnl⟩ :=
    swept_rows law hagree1 walk
  refine ⟨s1.host, midRows, outRows, reports, settled, hpullSteps, hsettleSteps, hagree2,
    hquiet1, hrep2.trans hquiet1,
    hC2.trans hC1, hN2.trans hN1, hP2.trans hP1, hT2.trans hT1, hCa2.trans hCa1, hR2.trans hR1,
    (fun hf => hnf rfl hf),
    (fun ho => by
      obtain ⟨_, hs1Eq, hrep0, hmr0⟩ := hnoOwed ho
      exact ⟨hrep0, by rw [hs1Eq], hmr0⟩),
    ?_⟩
  intro entriesLaw hnoLv
  have hrows0 : sockets.tcp.TcpSockets.rows tcp s = ok rows := by
    rw [StackEffect.tcpSockets_rows_eq] at hrows ⊢
    have hcntEq : (rowOps).count s.host.rows = (rowOps).count s1.host.rows := by
      have h1 := hagree1.count
      have h0 := same.count
      have hpullCnt : ∀ {st1 st2 : fictionet_layer_tcp.Tcp TM B G C O} {reps},
          TcpPullSteps Tcp now st1 reps st2 → (rowOps).count st1.rows = (rowOps).count st2.rows := by
        intro st1 st2 reps hst
        induction hst with
        | nil _ => rfl
        | @cons a b c r rs hs _ ih =>
          have ha : (rowOps).count a.rows = (rowOps).count b.rows := by
            cases hr0 : a.reports_owed with
            | false =>
              dsimp only [tcpTakesOf] at hs
              rw [TcpEffect.Tcp.takes_pull_eq] at hs
              simp only [hr0, Bool.false_eq_true, ↓reduceIte] at hs
              cases Library.ok_inj hs; rfl
            | true =>
              have hsc := hs
              dsimp only [tcpTakesOf] at hsc
              rw [TcpEffect.Tcp.takes_pull_eq] at hsc
              simp only [hr0, ↓reduceIte, TcpEffect.Tcp.pull_report_at_eq,
                TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq, Std.bind_ok,
                Std.uncurry_apply_pair, TcpEffect.Tcp.pull_report_eq] at hsc
              obtain ⟨cnt, hcntA, _⟩ := Library.bind_ok_inv hsc
              obtain ⟨p', t', hps, hcntB, _⟩ := takes_pull_report_progress Tcp law a now hcntA
              have hEq := (Prod.mk.inj (Library.ok_inj (hps.symm.trans hs))).2
              subst hEq
              exact hcntA.trans hcntB.symm
          exact ha.trans ih
      have hstCnt := hpullCnt hpullSteps
      exact h0.trans (hstCnt.trans h1.symm)
    exact hcntEq.trans hrows
  obtain ⟨hf, hs, hout, hmr⟩ := hnl (fun i _ hi => (hLv1 entriesLaw i).trans (hnoLv rows hrows0 i hi))
  exact ⟨hf, hs, by rw [hout], hmr⟩

/-- Row-agreement coupling and closing wake invariant for
`sockets.tcp.TcpSockets.settle_pending`. -/
theorem tcp_settle_pending_rows
    (law : Machines.Storage.RowsLawful rowOps)
    {s out : TS} {other : C}
    (same : RowsAgree rowOps s.host.rows other)
    (run : sockets.tcp.TcpSockets.settle_pending tcp s = ok out) :
    ∃ midHost midRows outRows reports settled,
      TcpPullSteps Tcp s.now { s.host with rows := other } reports { midHost with rows := midRows } ∧
      TcpSettleSteps Tcp { midHost with rows := midRows } settled { out.host with rows := outRows } ∧
      RowsAgree rowOps out.host.rows outRows ∧
      midHost.reports_owed = false ∧
      out.host.reports_owed = false ∧
      out.count = s.count ∧ out.now = s.now ∧
      out.touched = s.touched ∧ out.called = s.called ∧ out.reported = s.reported ∧
      (s.host.reports_owed = false → reports = [] ∧ midHost = s.host ∧ midRows = other) ∧
      (out.pending = false →
        sockets.tcp.TcpSockets.any_leaving tcp out = ok false ∧
        (out.count = 0#usize →
          Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake Tcp out.host =
            ok core.num.U64.MAX ∧
          Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake Tcp
            { out.host with rows := outRows } = ok core.num.U64.MAX)) ∧
      (Machines.Storage.SliceLawful
          tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
          tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst →
        (∀ rows, sockets.tcp.TcpSockets.rows tcp s = ok rows →
          ∀ i : Usize, i.val < rows.val → sockets.tcp.TcpSockets.leaving tcp s i = ok false) →
        settled = [] ∧ out.host = midHost ∧ outRows = midRows) := by
  obtain ⟨freed, s1, anyLv, hsweep, hany, marked⟩ := StackEffect.tcpSockets_settle_pending_iff.mp run
  obtain ⟨midHost, midRows, outRows, reports, settled, hpull, hsettle, hagree, hq1, hq2,
    hC, hN, _, hT, hCa, hR, _, hnoOwed, hnoLv⟩ := tcp_sweep_leaving_rows law same hsweep
  -- Whether an entry is leaving does not depend on the mark.
  have marks : ∀ (pending : Bool), anyLv = false →
      sockets.tcp.TcpSockets.any_leaving tcp { s1 with pending } = ok false := by
    rintro _ rfl
    obtain ⟨rows, count, asked⟩ := StackEffect.tcpSockets_any_leaving_iff.mp hany
    rw [StackEffect.tcpSockets_rows_eq] at count
    exact StackEffect.tcpSockets_any_leaving_iff.mpr
      ⟨rows, (StackEffect.tcpSockets_rows_eq _).trans count, asked⟩
  have quiet := fun el hnl => (hnoLv el hnl).2
  rcases marked with ⟨_, rfl⟩ | ⟨none_, _, w, hwake, rfl⟩ | ⟨none_, some_, rfl⟩
  · exact ⟨midHost, midRows, outRows, reports, settled, hpull, hsettle, hagree, hq1, hq2,
      hC, hN, hT, hCa, hR, hnoOwed, (fun hp => by cases hp), quiet⟩
  · refine ⟨midHost, midRows, outRows, reports, settled, hpull, hsettle, hagree, hq1, hq2,
      hC, hN, hT, hCa, hR, hnoOwed, fun hp => ?_, quiet⟩
    obtain rfl : w = core.num.U64.MAX := by simpa [bne_eq_false_iff_eq] using hp
    refine ⟨marks _ none_, fun _ => ⟨hwake, ?_⟩⟩
    rw [← tcp_wake_rows hagree]
    exact hwake
  · exact ⟨midHost, midRows, outRows, reports, settled, hpull, hsettle, hagree, hq1, hq2,
      hC, hN, hT, hCa, hR, hnoOwed, (fun _ => ⟨marks _ none_, fun h0 => absurd h0 some_⟩), quiet⟩

#print axioms keep_report_leaving_eq
#print axioms tcp_pull_reports_rows
#print axioms tcp_sweep_leaving_rows
#print axioms tcp_settle_pending_rows

end TcpSocketsSweep

end StackGlue.Poll
