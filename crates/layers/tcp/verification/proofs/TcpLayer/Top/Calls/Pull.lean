import TcpLayer.Lemmas.Close.ReportDrain
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal
import TcpLayer.Top.Join.SettleReports

/-! # Pulling a report when none is owed -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) {s : Tcp M Bf Rn Rw Ow} {now : U64}

/-- With no report owed, a pull answers nothing and changes the clock at most. -/
theorem pull_nothing (quiet : s.reports_owed = false) :
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull
      mem s now = ok (.Nothing, { s with clock := TcpLayerTopClosePull.quietClock s now }) := by
  rw [TcpLayerTopClosePull.takes_pull_spec, quiet]
  rfl

/-- With nothing put off either, or at a time that the clock has reached, the host is the same. -/
theorem pull_nothing_same (quiet : s.reports_owed = false)
    (still : s.deferred_mask = 0#u8 ∨ Machines.callTime now ≤ s.clock.val) :
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull
      mem s now = ok (.Nothing, s) := by
  rw [pull_nothing mem quiet, TcpLayerTopClosePull.quietClock]
  rcases still with free | reached
  · rw [ite_eq_left free]
  · rw [TcpLayerStepClock.effNow_of_le s now reached, ite_self]

/-- After a pull TCP's clock is not before it, while something is put off. -/
theorem pull_clock {next : Tcp M Bf Rn Rw Ow} {report}
    (read : Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull
      mem s now = ok (report, next)) (put : next.deferred_mask ≠ 0#u8) : Machines.callTime now ≤ next.clock.val := by
  rw [TcpLayerTopClosePull.takes_pull_spec] at read
  split at read
  · rw [TcpEffect.Tcp.pull_report_eq] at read
    obtain ⟨_, _, read⟩ := Library.bind_ok_inv read
    obtain ⟨⟨_, _, _⟩, _, read⟩ := Library.bind_ok_inv read
    cases Library.ok_inj read
    dsimp only
    rw [← TcpLayerStepClock.clockAt_val]
    split
    · exact le_rfl
    · omega
  · cases Library.ok_inj read
    rw [TcpLayerTopClosePull.quietClock, ite_eq_right put, TcpLayerStepClock.effNow_val]
    exact Nat.le_max_left _ _

/-- A pull answers a report, or that there is none. -/
theorem pull_not_taken {next : Tcp M Bf Rn Rw Ow} :
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull
      mem s now ≠ ok (.Taken, next) :=
  TcpLayerTopTimersPlan.pull_ne_taken mem

section

variable {mem} {next : Tcp M Bf Rn Rw Ow}
  (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
include rows

/-- A pull that found nothing left the host as the next pull at that time leaves it. -/
theorem pull_nothing_again (read : Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull
      mem s now = ok (.Nothing, next)) :
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull
      mem next now = ok (.Nothing, next) :=
  pull_nothing_same mem (TcpLayerTopClosePull.pull_nothing_owed mem rows read) (or_iff_not_imp_left.mpr (pull_clock mem read))

end

variable {mem} in
/-- Settling a row gives no report: where a pull finds nothing and leaves the host, so does one after it. -/
theorem settle_keeps_none {next : Tcp M Bf Rn Rw Ow} (laws : TcpLayerTopInv.TcpStorageLaws mem) {memoryOf slot sizes did}
    (none_ : Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull
      mem s now = ok (.Nothing, s))
    (settled : TcpLayerTopJoin.settleWith mem memoryOf s slot sizes = ok (did, next)) :
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull
      mem next now = ok (.Nothing, next) := by
  obtain ⟨owed, clock, put⟩ := TcpLayerTopJoin.settleWith_reports laws settled
  refine pull_nothing_same mem (owed.trans (TcpLayerTopClosePull.pull_nothing_owed mem laws.rows none_)) ?_
  rw [clock, put]
  exact or_iff_not_imp_left.mpr (pull_clock mem none_)

end TcpTop
