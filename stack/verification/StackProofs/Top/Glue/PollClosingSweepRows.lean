import CoreProofs.Lemmas.Loop.For
import StackProofs.Top.Glue.PollClosingSweepSettle
import StackProofs.Top.Glue.PollTcpWakeRows
import StackProofs.Top.Glue.SocketTcpReport
import TcpLayer.Lemmas.Close.ReportDrain
import FictionetStack.Groups.sockets_tcp_TcpSockets_sweep_leaving_loop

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
  unfold sockets.tcp.TcpSockets.keep_report at run
  obtain ⟨⟨sl, _⟩, -, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨o, _⟩, -, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases o with
  | none => dsimp only at run; cases Library.ok_inj run; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some entry =>
    dsimp only at run
    obtain ⟨b, -, run⟩ := Library.bind_ok_inv run
    cases b with
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at run
      cases Library.ok_inj run
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | true =>
      rw [ite_eq_left rfl] at run
      cases report with
      | Icmp _ _ _ =>
        dsimp only at run
        obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | Abandoned _ =>
        dsimp only at run
        simp only [lift, Std.bind_ok] at run
        cases Library.ok_inj run
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | ClosedNormally | Aborted | Refused | UserTimeout | Closing | ExcessiveRetransmission | Urgent _ =>
        dsimp only at run
        cases Library.ok_inj run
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
  obtain ⟨sl, back, hRef, hMut, hBack⟩ := entriesLaw s.entries
  unfold sockets.tcp.TcpSockets.keep_report at run
  rw [hMut, Std.bind_ok] at run
  simp only [Std.uncurry_apply_pair] at run
  simp only [core.slice.Slice.get_mut, Std.bind_ok, Std.uncurry_apply_pair] at run
  have hSameState : ∀ (e1 : sockets.TcpEntry),
      (∀ e0, sl.val[socketName.row.val]? = some e0 → e1.state = e0.state) →
      sockets.tcp.TcpSockets.leaving tcp { s with entries := back (sl.set_opt socketName.row (some e1)) } i =
        sockets.tcp.TcpSockets.leaving tcp s i := by
    intro e1 hst
    have hlen : (sl.set_opt socketName.row (some e1)).length = sl.length := by
      simp [Slice.length, List.length_set_opt]
    have hRef' := hBack _ hlen
    unfold sockets.tcp.TcpSockets.leaving
    rw [hRef, hRef', Std.bind_ok, Std.bind_ok]
    simp only [core.slice.Slice.get, core.slice.index.Usize.get, Std.bind_ok]
    by_cases hlt : i.val < sl.val.length
    · by_cases heq : i.val = socketName.row.val
      · have hnr : socketName.row.val < sl.val.length := by omega
        have h1 : (sl.set_opt socketName.row (some e1))[i]? = some e1 := by
          simp [list_set_opt_some, heq, hnr]
        have h2 : sl[i]? = sl.val[i.val]? := by simp
        rw [h1, h2]
        cases hg : sl.val[i.val]? with
        | none =>
          have := List.getElem?_eq_none_iff.mp hg
          omega
        | some e0 =>
          have h0 : sl.val[socketName.row.val]? = some e0 := by rw [← heq]; exact hg
          simp [hst e0 h0]
      · have hne : socketName.row.val ≠ i.val := fun h => heq h.symm
        have h1 : (sl.set_opt socketName.row (some e1))[i]? = sl[i]? := by
          simp [list_set_opt_some, List.getElem?_set_ne hne]
        rw [h1]
    · have hle : sl.val.length ≤ i.val := by omega
      have h1 : (sl.set_opt socketName.row (some e1))[i]? = none := by
        simp [list_set_opt_some, hle]
      have h2 : sl[i]? = none := by
        simp [List.getElem?_eq_none hle]
      rw [h1, h2]
  have hUnchanged : sockets.tcp.TcpSockets.leaving tcp
      { s with entries := back (sl.set_opt socketName.row none) } i =
      sockets.tcp.TcpSockets.leaving tcp s i := by
    have hlen : (sl.set_opt socketName.row none).length = sl.length := by
      simp [Slice.length, List.length_set_opt]
    have hs : sl.set_opt socketName.row none = sl := by
      rw [Slice.eq_iff]
      simp [list_set_opt_none]
    have hRef' := hBack _ hlen
    unfold sockets.tcp.TcpSockets.leaving
    rw [hRef, hRef', Std.bind_ok, Std.bind_ok, hs]
  cases hget : sl[socketName.row]? with
  | none =>
    simp only [hget] at run
    cases Library.ok_inj run
    exact hUnchanged
  | some entry =>
    simp only [hget] at run
    have hgetVal : sl.val[socketName.row.val]? = some entry := by
      simpa using hget
    obtain ⟨b, -, run⟩ := Library.bind_ok_inv run
    cases b with
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at run
      cases Library.ok_inj run
      exact hSameState entry (fun e0 h0 => by rw [hgetVal, Option.some.injEq] at h0; rw [h0])
    | true =>
      rw [ite_eq_left rfl] at run
      cases report with
      | Icmp _ _ _ =>
        dsimp only at run
        obtain ⟨im, -, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        exact hSameState { entry with icmp := some im }
          (fun e0 h0 => by rw [hgetVal, Option.some.injEq] at h0; rw [h0])
      | Abandoned _ =>
        dsimp only at run
        simp only [lift, Std.bind_ok] at run
        cases Library.ok_inj run
        exact hSameState { entry with abandoned := core.num.U64.saturating_add entry.abandoned _ }
          (fun e0 h0 => by rw [hgetVal, Option.some.injEq] at h0; rw [h0])
      | ClosedNormally | Aborted | Refused | UserTimeout | Closing | ExcessiveRetransmission | Urgent _ =>
        dsimp only at run
        cases Library.ok_inj run
        exact hSameState entry (fun e0 h0 => by rw [hgetVal, Option.some.injEq] at h0; rw [h0])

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
  unfold sockets.tcp.TcpSockets.pull_one at run
  obtain ⟨⟨p, t⟩, hpull, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨outRows, hpull', hagree⟩ := tcp_pull_rows law same hpull
  cases p with
  | Nothing =>
    dsimp only at run
    cases Library.ok_inj run
    exact ⟨.Nothing, outRows, hpull, hpull', hagree, by simp, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ _ => rfl⟩
  | Taken =>
    dsimp only at run
    cases Library.ok_inj run
    exact ⟨.Taken, outRows, hpull, hpull', hagree, by simp, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ _ => rfl⟩
  | Up notice =>
    dsimp only at run
    cases notice with
    | Readable _ =>
      dsimp only at run
      cases Library.ok_inj run
      exact ⟨.Up (.Readable _), outRows, hpull, hpull', hagree, by simp, rfl, rfl, rfl, rfl, rfl, rfl,
        fun _ _ => rfl⟩
    | Refused _ =>
      dsimp only at run
      cases Library.ok_inj run
      exact ⟨.Up (.Refused _), outRows, hpull, hpull', hagree, by simp, rfl, rfl, rfl, rfl, rfl, rfl,
        fun _ _ => rfl⟩
    | Report trr =>
      dsimp only at run
      obtain ⟨s1, hkeep, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      obtain ⟨hH, hC, hN, hP, hT, hCa, hR⟩ := keep_report_frame hkeep
      dsimp only at hH hC hN hP hT hCa hR
      rw [← hH] at hpull hpull' hagree
      refine ⟨.Up (.Report trr), outRows, hpull, hpull', hagree, by simp, hC, hN, hP, hT, hCa, hR, ?_⟩
      intro entriesLaw i
      exact keep_report_leaving_eq entriesLaw hkeep i

private theorem keep_reports_loop_rows
    (law : Machines.Storage.RowsLawful rowOps)
    {count : Usize} {s out : TS} {other : C} {now : U64}
    (countRead : (rowOps).count s.host.rows = ok count)
    (same : RowsAgree rowOps s.host.rows other)
    (run : sockets.tcp.TcpSockets.keep_reports_loop tcp s now = ok out) :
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
  suffices ∀ rank (st : TS) (oth : C),
      pendingReportCount Tcp st.host.rows = rank →
      (rowOps).count st.host.rows = ok count →
      RowsAgree rowOps st.host.rows oth →
      sockets.tcp.TcpSockets.keep_reports_loop tcp st now = ok out →
      ∃ outRows reports,
        TcpPullSteps Tcp now { st.host with rows := oth } reports { out.host with rows := outRows } ∧
        RowsAgree rowOps out.host.rows outRows ∧
        out.host.reports_owed = false ∧
        out.count = st.count ∧ out.now = st.now ∧ out.pending = st.pending ∧
        out.touched = st.touched ∧ out.called = st.called ∧ out.reported = st.reported ∧
        (Machines.Storage.SliceLawful
            tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
            tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst →
          ∀ (i : Usize),
            sockets.tcp.TcpSockets.leaving tcp out i = sockets.tcp.TcpSockets.leaving tcp st i) by
    exact this _ s other rfl countRead same run
  intro rank
  induction rank using Nat.strong_induction_on with
  | h rank ih =>
    intro st oth hrank hcnt hsame hloop
    rw [sockets.tcp.TcpSockets.keep_reports_loop.eq_def] at hloop
    obtain ⟨⟨got, st1⟩, hone, hloop⟩ := Library.bind_ok_inv hloop
    simp only [Std.uncurry_apply_pair] at hloop
    obtain ⟨rep, r1, hpull, hpull', hagree1, hgot, hC1, hN1, hP1, hT1, hCa1, hR1, hLv1⟩ :=
      pull_one_rows law hsame hone
    obtain ⟨p', t', hpullSpec, hcnt1, hcase⟩ := takes_pull_report_progress Tcp law st.host now hcnt
    have hpt := Prod.mk.inj (Library.ok_inj (hpullSpec.symm.trans hpull))
    cases hpt.1
    cases hpt.2
    rcases hcase with ⟨rfl, hquiet⟩ | ⟨notice, rfl, hlt⟩
    · have hgf : got = false := hgot.mpr rfl
      rw [hgf, ite_eq_right Bool.false_ne_true] at hloop
      cases Library.ok_inj hloop
      exact ⟨r1, [.Nothing], .cons hpull' (.nil _), hagree1, hquiet,
        hC1, hN1, hP1, hT1, hCa1, hR1, hLv1⟩
    · have hgt : got = true := by
        cases hgv : got with
        | true => rfl
        | false => cases hgot.mp hgv
      rw [hgt, ite_eq_left rfl] at hloop
      rw [hrank] at hlt
      obtain ⟨outRows, rest, hsteps, hagree, hquiet, hC2, hN2, hP2, hT2, hCa2, hR2, hLv2⟩ :=
        ih _ hlt st1 r1 rfl hcnt1 hagree1 hloop
      exact ⟨outRows, (.Up notice) :: rest, .cons hpull' hsteps, hagree, hquiet,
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
  unfold sockets.tcp.TcpSockets.pull_reports at run
  obtain ⟨⟨got, s1⟩, hone, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases howed : s.host.reports_owed with
  | false =>
    have hquiet : (tcpTakesOf Tcp).pull s.host now = ok (.Nothing, s.host) := by
      dsimp only [tcpTakesOf]
      rw [TcpEffect.Tcp.takes_pull_eq]
      simp only [howed, Bool.false_eq_true, ↓reduceIte]
    unfold sockets.tcp.TcpSockets.pull_one at hone
    dsimp only [tcpTakesOf] at hquiet
    rw [hquiet, Std.bind_ok] at hone
    simp only [Std.uncurry_apply_pair] at hone
    cases Library.ok_inj hone
    rw [ite_eq_right Bool.false_ne_true] at run
    cases Library.ok_inj run
    exact ⟨other, [], .nil _, same, howed, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
  | true =>
    obtain ⟨rep, r1, hpull, hpull', hagree1, hgot, hC1, hN1, hP1, hT1, hCa1, hR1, hLv1⟩ :=
      pull_one_rows law same hone
    have hcnt : ∃ count, (rowOps).count s.host.rows = ok count := by
      have hp := hpull
      dsimp only [tcpTakesOf] at hp
      rw [TcpEffect.Tcp.takes_pull_eq] at hp
      simp only [howed, ↓reduceIte, TcpEffect.Tcp.pull_report_at_eq,
        TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq, Std.bind_ok,
        Std.uncurry_apply_pair, TcpEffect.Tcp.pull_report_eq] at hp
      obtain ⟨count, hcount, _⟩ := Library.bind_ok_inv hp
      exact ⟨count, hcount⟩
    obtain ⟨count, hcount⟩ := hcnt
    obtain ⟨p', t', hpullSpec, hcnt1, hcase⟩ := takes_pull_report_progress Tcp law s.host now hcount
    have hpt := Prod.mk.inj (Library.ok_inj (hpullSpec.symm.trans hpull))
    cases hpt.1
    cases hpt.2
    rcases hcase with ⟨rfl, hquiet⟩ | ⟨notice, rfl, _⟩
    · have hgf : got = false := hgot.mpr rfl
      rw [hgf, ite_eq_right Bool.false_ne_true] at run
      cases Library.ok_inj run
      exact ⟨r1, [.Nothing], .cons hpull' (.nil _), hagree1, hquiet,
        hC1, hN1, hP1, hT1, hCa1, hR1, (fun hc => by cases hc), hLv1⟩
    · have hgt : got = true := by
        cases hgv : got with
        | true => rfl
        | false => cases hgot.mp hgv
      rw [hgt, ite_eq_left rfl] at run
      obtain ⟨s2, hkeep, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      obtain ⟨outRows, rest, hsteps, hagree, hquiet, hC2, hN2, hP2, hT2, hCa2, hR2, hLv2⟩ :=
        keep_reports_loop_rows law hcnt1 hagree1 hkeep
      exact ⟨outRows, (.Up notice) :: rest, .cons hpull' hsteps, hagree, hquiet,
        hC2.trans hC1, hN2.trans hN1, hP2.trans hP1, hT2.trans hT1, hCa2.trans hCa1, hR2.trans hR1,
        (fun hc => by cases hc),
        fun el i => (hLv2 el i).trans (hLv1 el i)⟩

private theorem sweep_leaving_loop_freed_true
    {s out : TS} {rows at_ : Usize} {freedOut : Bool}
    (hl : sockets.tcp.TcpSockets.sweep_leaving_loop tcp s true rows at_ = ok (freedOut, out)) :
    freedOut = true := by
  generalize hdist : rows.val - at_.val = m
  induction m using Nat.strong_induction_on generalizing s at_ with
  | h m ihm =>
    subst m
    rw [sockets.tcp.TcpSockets.sweep_leaving_loop.eq_def] at hl
    by_cases hlt' : at_ < rows
    · rw [ite_eq_left hlt'] at hl
      obtain ⟨bl, -, hl⟩ := Library.bind_ok_inv hl
      obtain ⟨⟨st1, f1⟩, hst1, hl⟩ := Library.bind_ok_inv hl
      simp only [Std.uncurry_apply_pair] at hl
      obtain ⟨idx1, hidx1, hl⟩ := Library.bind_ok_inv hl
      obtain ⟨nx, hnx, hnxv⟩ := Loop.loopIndex_next at_ rows hlt'
      have hx := Library.ok_inj (hidx1.symm.trans hnx)
      subst hx
      have hf1 : f1 = true := by
        cases bl with
        | false =>
          rw [ite_eq_right Bool.false_ne_true] at hst1
          exact (Prod.mk.inj (Library.ok_inj hst1)).2.symm
        | true =>
          rw [ite_eq_left rfl] at hst1
          obtain ⟨⟨bs, _⟩, -, hst1⟩ := Library.bind_ok_inv hst1
          simp only [Std.uncurry_apply_pair] at hst1
          obtain ⟨⟨_, _, b2'⟩, hb2', hst1⟩ := Library.bind_ok_inv hst1
          simp only [Std.uncurry_apply_pair] at hst1
          have hfEq := (Prod.mk.inj (Library.ok_inj hst1)).2.symm
          cases bs with
          | false =>
            rw [ite_eq_right Bool.false_ne_true] at hb2'
            have hb2 := (Prod.mk.inj (Prod.mk.inj (Library.ok_inj hb2')).2).2.symm
            exact hfEq.trans hb2
          | true =>
            rw [ite_eq_left rfl] at hb2'
            obtain ⟨⟨_, _⟩, -, hb2'⟩ := Library.bind_ok_inv hb2'
            simp only [Std.uncurry_apply_pair] at hb2'
            obtain ⟨⟨_, _⟩, -, hb2'⟩ := Library.bind_ok_inv hb2'
            simp only [Std.uncurry_apply_pair] at hb2'
            obtain ⟨_, -, hb2'⟩ := Library.bind_ok_inv hb2'
            have hb2 := (Prod.mk.inj (Prod.mk.inj (Library.ok_inj hb2')).2).2.symm
            exact hfEq.trans hb2
      rw [hf1] at hl
      exact ihm _ (by change at_.val < rows.val at hlt'; omega) hl rfl
    · rw [ite_eq_right hlt'] at hl
      exact (Prod.mk.inj (Library.ok_inj hl)).1.symm

/-- `sweep_leaving_loop` preserves `RowsAgree` and couples settled entries with
`TcpSettleSteps`. -/
private theorem sweep_leaving_loop_rows
    (law : Machines.Storage.RowsLawful rowOps)
    {s out : TS} {other : C} {freedIn freedOut : Bool} {rows at_ : Usize}
    (same : RowsAgree rowOps s.host.rows other)
    (run : sockets.tcp.TcpSockets.sweep_leaving_loop tcp s freedIn rows at_ = ok (freedOut, out)) :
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
  generalize hdist : rows.val - at_.val = n
  induction n using Nat.strong_induction_on generalizing s other freedIn at_ with
  | h n ih =>
    subst n
    rw [sockets.tcp.TcpSockets.sweep_leaving_loop.eq_def] at run
    by_cases hlt : at_ < rows
    · rw [ite_eq_left hlt] at run
      obtain ⟨b, hlv, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨s1, freed1⟩, hstep, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨at1, hat1, run⟩ := Library.bind_ok_inv run
      obtain ⟨nextIdx, hadd, hnextVal⟩ := Loop.loopIndex_next at_ rows hlt
      have hatEq : at1 = nextIdx := Library.ok_inj (hat1.symm.trans hadd)
      subst hatEq
      have hless : rows.val - at1.val < rows.val - at_.val := by
        change at_.val < rows.val at hlt
        omega
      cases b with
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at hstep
        cases Library.ok_inj hstep
        obtain ⟨outRows, settled, hsteps, hagree, hrep, hC, hN, hP, hT, hCa, hR, hnf, hnl⟩ :=
          ih _ hless same run rfl
        refine ⟨outRows, settled, hsteps, hagree, hrep, hC, hN, hP, hT, hCa, hR, hnf, ?_⟩
        intro hall
        exact hnl (fun i hge hi => hall i (by omega) hi)
      | true =>
        rw [ite_eq_left rfl] at hstep
        obtain ⟨⟨b1, t⟩, hset, hstep⟩ := Library.bind_ok_inv hstep
        simp only [Std.uncurry_apply_pair] at hstep
        obtain ⟨r1, hset', hagree1, hrep1, hfalse1⟩ := tcp_settle_rows law same hset
        obtain ⟨⟨t1, t2, b2⟩, hbr, hstep⟩ := Library.bind_ok_inv hstep
        simp only [Std.uncurry_apply_pair] at hstep
        cases Library.ok_inj hstep
        cases b1 with
        | false =>
          rw [ite_eq_right Bool.false_ne_true] at hbr
          cases Library.ok_inj hbr
          obtain ⟨htEq, hrEq⟩ := hfalse1 rfl
          subst htEq hrEq
          have hsEq : ({ s with host := s.host, entries := s.entries } : TS) = s := rfl
          rw [hsEq] at run
          obtain ⟨outRows, settled, hsteps, hagree, hrep, hC, hN, hP, hT, hCa, hR, hnf, _⟩ :=
            ih _ hless same run rfl
          refine ⟨outRows, settled, hsteps, hagree, hrep, hC, hN, hP, hT, hCa, hR, hnf, ?_⟩
          intro hall
          have hcontra := hall at_ (le_refl _) hlt
          rw [hlv] at hcontra
          cases Library.ok_inj hcontra
        | true =>
          rw [ite_eq_left rfl] at hbr
          obtain ⟨⟨_, _⟩, -, hbr⟩ := Library.bind_ok_inv hbr
          simp only [Std.uncurry_apply_pair] at hbr
          obtain ⟨⟨_, _⟩, -, hbr⟩ := Library.bind_ok_inv hbr
          simp only [Std.uncurry_apply_pair] at hbr
          obtain ⟨_, -, hbr⟩ := Library.bind_ok_inv hbr
          cases Library.ok_inj hbr
          obtain ⟨outRows, settled, hsteps, hagree, hrep, hC, hN, hP, hT, hCa, hR, _, _⟩ :=
            ih _ hless hagree1 run rfl
          have hft : freedOut = true := sweep_leaving_loop_freed_true run
          refine ⟨outRows, at_ :: settled, .cons hset' hsteps, hagree, hrep.trans hrep1,
            hC, hN, hP, hT, hCa, hR,
            (fun _ hfo => by rw [hft] at hfo; cases hfo),
            (fun hall => by
              have hcontra := hall at_ (le_refl _) hlt
              rw [hlv] at hcontra
              cases Library.ok_inj hcontra)⟩
    · rw [ite_eq_right hlt] at run
      cases Library.ok_inj run
      exact ⟨other, [], .nil _, same, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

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
  unfold sockets.tcp.TcpSockets.sweep_leaving at run
  obtain ⟨⟨pulled, s1⟩, hpull, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨rows, hrows, run⟩ := Library.bind_ok_inv run
  obtain ⟨midRows, reports, hpullSteps, hagree1, hquiet1, hC1, hN1, hP1, hT1, hCa1, hR1, hnoOwed, hLv1⟩ :=
    tcp_pull_reports_rows law same hpull
  obtain ⟨outRows, settled, hsettleSteps, hagree2, hrep2, hC2, hN2, hP2, hT2, hCa2, hR2, hnf, hnl⟩ :=
    sweep_leaving_loop_rows law hagree1 run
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
    unfold sockets.tcp.TcpSockets.rows at hrows ⊢
    obtain ⟨t, ht, hc⟩ := Library.bind_ok_inv hrows
    have hmem : Tcp.memory Tcp s1.host = ok s1.host.rows := rfl
    rw [hmem, ok.injEq] at ht
    subst ht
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
    change (do let t ← ok s.host.rows; (rowOps).count t) = ok rows
    rw [Std.bind_ok, hcntEq]
    exact hc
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
  unfold sockets.tcp.TcpSockets.settle_pending at run
  obtain ⟨⟨freed, s1⟩, hsweep, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨midHost, midRows, outRows, reports, settled, hpull, hsettle, hagree, hq1, hq2,
    hC, hN, _, hT, hCa, hR, _, hnoOwed, hnoLv⟩ := tcp_sweep_leaving_rows law same hsweep
  obtain ⟨anyLv, hany, run⟩ := Library.bind_ok_inv run
  have hanyPending : ∀ (p : Bool),
      sockets.tcp.TcpSockets.any_leaving tcp { s1 with pending := p } =
        sockets.tcp.TcpSockets.any_leaving tcp s1 := by
    intro p
    have hloop : ∀ (rows at_ : Usize),
        sockets.tcp.TcpSockets.any_leaving_loop tcp { s1 with pending := p } rows at_ =
          sockets.tcp.TcpSockets.any_leaving_loop tcp s1 rows at_ := by
      intro rows at_
      generalize hdist : rows.val - at_.val = m
      induction m using Nat.strong_induction_on generalizing at_ with
      | h m ihm =>
        subst m
        rw [sockets.tcp.TcpSockets.any_leaving_loop.eq_def,
          sockets.tcp.TcpSockets.any_leaving_loop.eq_def]
        by_cases hlt : at_ < rows
        · rw [ite_eq_left hlt, ite_eq_left hlt]
          have hlv : sockets.tcp.TcpSockets.leaving tcp { s1 with pending := p } at_ =
              sockets.tcp.TcpSockets.leaving tcp s1 at_ := rfl
          rw [hlv]
          congr 1
          funext b
          cases b with
          | true => rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨nx, hnx, hnxv⟩ := Loop.loopIndex_next at_ rows hlt
            rw [hnx, Std.bind_ok, Std.bind_ok]
            exact ihm _ (by change at_.val < rows.val at hlt; omega) nx rfl
        · rw [ite_eq_right hlt, ite_eq_right hlt]
    unfold sockets.tcp.TcpSockets.any_leaving
    have hrows : sockets.tcp.TcpSockets.rows tcp { s1 with pending := p } =
        sockets.tcp.TcpSockets.rows tcp s1 := rfl
    rw [hrows]
    congr 1
    funext rows
    exact hloop rows 0#usize
  cases anyLv with
  | true =>
    rw [ite_eq_left rfl] at run
    cases Library.ok_inj run
    exact ⟨midHost, midRows, outRows, reports, settled, hpull, hsettle, hagree, hq1, hq2,
      hC, hN, hT, hCa, hR, hnoOwed,
      (fun hp => by cases hp),
      (fun el hnl => by
        obtain ⟨_, hs, hh, hr⟩ := hnoLv el hnl
        exact ⟨hs, hh, hr⟩)⟩
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at run
    by_cases hzero : s1.count = 0#usize
    · rw [ite_eq_left hzero] at run
      obtain ⟨w, hwake, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      refine ⟨midHost, midRows, outRows, reports, settled, hpull, hsettle, hagree, hq1, hq2,
        hC, hN, hT, hCa, hR, hnoOwed, ?_,
        (fun el hnl => by
          obtain ⟨_, hs, hh, hr⟩ := hnoLv el hnl
          exact ⟨hs, hh, hr⟩)⟩
      intro hp
      have hwMax : w = core.num.U64.MAX := by
        simpa [bne_eq_false_iff_eq] using hp
      subst hwMax
      refine ⟨by rw [hanyPending]; exact hany, fun _ => ⟨hwake, ?_⟩⟩
      rw [← tcp_wake_rows hagree]
      exact hwake
    · rw [ite_eq_right hzero] at run
      cases Library.ok_inj run
      exact ⟨midHost, midRows, outRows, reports, settled, hpull, hsettle, hagree, hq1, hq2,
        hC, hN, hT, hCa, hR, hnoOwed,
        (fun _ => ⟨by rw [hanyPending]; exact hany, fun h0 => absurd h0 hzero⟩),
        (fun el hnl => by
          obtain ⟨_, hs, hh, hr⟩ := hnoLv el hnl
          exact ⟨hs, hh, hr⟩)⟩

#print axioms keep_report_leaving_eq
#print axioms tcp_pull_reports_rows
#print axioms tcp_sweep_leaving_rows
#print axioms tcp_settle_pending_rows

end TcpSocketsSweep

end StackGlue.Poll
