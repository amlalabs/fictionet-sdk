import TcpLayer.Lemmas.NoHangs.Measure
import TcpLayer.Lemmas.NoHangs.RowSums
import TcpLayer.Lemmas.Close.Pull

/-! # A report handed up lowers `nhWork`

`pull` answering `Up` steps the clock (`takes_pull_spec`): when the clock
moves on, `retryBurst` falls (`burst_lt_of_clock_gt`). Otherwise the walk
(`pull_report_spec`, `LoopOut`) changes only the reports of the rows: it
clears the pending flag of rows with none to hand up and takes one report
off one row (`take_report_spec`). Nothing `retryBurst`, `owedLive` or
`coldOwes` read changes, and `reportsOwed` falls by one. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- A skimmed slot agrees with the slot it was under a function that does not read reports. -/
theorem skim_map {f : conn.Conn Bf Rn → Nat}
    (hf : ∀ (r : conn.Conn Bf Rn) (X : conn.Reports), f { r with reports := X } = f r)
    (o : Option (conn.Conn Bf Rn)) :
    (TcpLayerTopClosePull.skim o).map f = o.map f := by
  cases o with
  | none => rfl
  | some r =>
    simp only [TcpLayerTopClosePull.skim]
    split
    · simp only [Option.map_some, Option.some.injEq]
      exact hf r _
    · rfl

theorem rowReports_pending {Bf Rn : Type} (r : conn.Conn Bf Rn) (b : Bool) :
    rowReports { r with reports := { r.reports with pending := b } } = rowReports r := rfl

theorem skim_reports (o : Option (conn.Conn Bf Rn)) :
    (TcpLayerTopClosePull.skim o).map rowReports = o.map rowReports := by
  cases o with
  | none => rfl
  | some r =>
    simp only [TcpLayerTopClosePull.skim]
    split
    · simp only [Option.map_some, Option.some.injEq]
      exact rowReports_pending r false
    · rfl

theorem up_work_lt {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64)
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hpull : ∃ x, (tcpTakes mem).pull s now = ok (.Up x, s')) :
    nhWork mem now s' < nhWork mem now s := by
  obtain ⟨x, hpull⟩ := hpull
  obtain ⟨cs, _, hRows, _, _⟩ := rel.toRel.witness
  obtain ⟨n, hcnt, _⟩ := hRows.count_ok
  have spec := TcpLayerTopClosePull.takes_pull_spec mem s now
  change (tcpTakes mem).pull s now = _ at spec
  rw [spec] at hpull
  by_cases hro : s.reports_owed = true
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hro), ok.injEq, Prod.mk.injEq] at hpull
    cases hpull.1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hro)] at hpull
    by_cases hlt : s.clock.val < (TcpLayerStepClock.clockAt now).val
    · -- The clock moved on: `retryBurst` falls.
      rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hpull
      obtain ⟨p, t, b', e, -⟩ := TcpLayerTopClosePull.pull_report_spec mem laws.rows
        { s with clock := TcpLayerStepClock.clockAt now } n hcnt
      rw [e] at hpull
      simp only [ok.injEq, Prod.mk.injEq] at hpull
      obtain ⟨-, rfl⟩ := hpull
      exact nhWork_lt_of_burst mem (retryBurst_lt_of_burst mem (burst_lt_of_clock_gt mem hlt))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)] at hpull
      obtain ⟨p, t, b', e, out⟩ := TcpLayerTopClosePull.pull_report_spec mem laws.rows s n hcnt
      rw [e] at hpull
      simp only [ok.injEq, Prod.mk.injEq] at hpull
      obtain ⟨rfl, rfl⟩ := hpull
      rcases out with ⟨hn, -, -⟩ | ⟨i, r, rep, rs, tr, -, hi, hsk, hr, hpend, hfirst, htake, hct,
        hrow', -, -⟩
      · cases hn
      obtain ⟨hctr, hsk⟩ := hsk
      have hctr' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count tr = ok n :=
        hctr.trans hcnt
      have hct' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t = ok n :=
        hct.trans hctr'
      -- The slot `i` read before the walk passed it.
      have hri : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row tr i = ok (some r) := by
        rw [(hsk i).2 (by omega)]; exact hr
      -- The walk keeps every function that does not read reports.
      have skimSum : ∀ f : conn.Conn Bf Rn → Nat,
          (∀ o : Option (conn.Conn Bf Rn), (TcpLayerTopClosePull.skim o).map f = o.map f) →
          sumRows mem tr f = sumRows mem s.rows f := by
        intro f hskim
        apply sumRows_congr mem s.rows tr f n hcnt hctr'
        intro u hu
        obtain ⟨o, back, ho, -⟩ := laws.rows.1 s.rows u
        by_cases hin : 0 ≤ u.val ∧ u.val < i.val
        · obtain ⟨o', ho', -, htr⟩ := (hsk u).1 hin.1 hin.2
          rw [ho, ok.injEq] at ho'
          subst ho'
          exact ⟨o, _, ho, htr, (hskim o).symm⟩
        · exact ⟨o, o, ho, by rw [(hsk u).2 hin]; exact ho, rfl⟩
      have keeps : ∀ f : conn.Conn Bf Rn → Nat,
          (∀ (r : conn.Conn Bf Rn) (X : conn.Reports), f { r with reports := X } = f r) →
          sumRows mem t f = sumRows mem s.rows f := by
        intro f hf
        have := sumRows_update mem tr t f n i r { r with reports := rs } hctr' hct' hi hri
          (by rw [hrow' i]; simp) (fun j hj => by rw [hrow' j]; simp [hj])
        rw [hf r rs] at this
        rw [← skimSum f (fun o => skim_map hf o)]
        omega
      -- Taking the report lowers the row's count by one.
      obtain ⟨o, rs', htake', -, hpt⟩ := TcpLayerTopCloseSpec.take_report_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst r
      rw [htake] at htake'
      simp only [ok.injEq, Prod.mk.injEq] at htake'
      obtain ⟨ho, hrs⟩ := htake'
      have hrs' : rs = rs' := congrArg conn.Conn.reports hrs
      obtain ⟨-, -, hcount⟩ := hpt hpend
      have hdrop := (hcount (by rw [← ho]; simp)).1
      rw [← hrs'] at hdrop
      have hone : rowReports { r with reports := rs } + 1 = rowReports r := hdrop
      have hreports : reportsOwed mem { s with rows := t, reports_owed := b' } + 1 =
          reportsOwed mem s := by
        have := sumRows_update mem tr t rowReports n i r { r with reports := rs } hctr' hct' hi hri
          (by rw [hrow' i]; simp) (fun j hj => by rw [hrow' j]; simp [hj])
        have hsk' := skimSum rowReports skim_reports
        show sumRows mem t rowReports + 1 = sumRows mem s.rows rowReports
        omega
      have hburst : retryBurst mem { s with rows := t, reports_owed := b' } = retryBurst mem s := by
        unfold retryBurst burst L1 L2 L3 L4 L5 L6 mssBudget repairBudget
        dsimp only
        rw [keeps rowSendProgress (fun _ _ => rfl), keeps resetBit (fun _ _ => rfl),
          keeps (tickingCount s.clock) (fun _ _ => rfl), keeps probeAnsBit (fun _ _ => rfl),
          keeps rowMssBudget (fun _ _ => rfl),
          keeps (fun row => TcpLayerFlight.flightRetryWork row.flight) (fun _ _ => rfl)]
      have hL2 : L2 mem { s with rows := t, reports_owed := b' } = L2 mem s := by
        unfold L2; dsimp only; rw [keeps resetBit (fun _ _ => rfl)]
      have htail : tail mem { s with rows := t, reports_owed := b' } < tail mem s := by
        have hcold : coldOwes mem { s with rows := t, reports_owed := b' } = coldOwes mem s := by
          unfold coldOwes; dsimp only; rw [keeps coldOwesBit (fun _ _ => rfl)]
        have hlive : owedLive mem { s with rows := t, reports_owed := b' } = owedLive mem s := by
          unfold owedLive TcpEffect.chosenOwed; rw [hL2]
        unfold tail
        rw [hcold, hlive]
        omega
      exact nhWork_lt_of_tail mem hburst.le htail

#print axioms up_work_lt

end TcpLayerNoHangs
