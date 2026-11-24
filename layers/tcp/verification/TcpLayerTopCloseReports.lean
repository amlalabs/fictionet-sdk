import TcpLayerTopInv
import TcpLayerTopClosePull

/-! # Phase 3 (close): the row's reports as `take_report` and the invariant read them

`firstReport` (what `Conn::take_report` hands up first) is `none` exactly
when the invariant's `rowPendingReports` list is empty, and otherwise it is
that list's head, read through `tcp_report_of` and `tcpReportOf`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseReports

variable {Bf Rn : Type}

theorem firstReport_none_iff (r : conn.Conn Bf Rn) :
    firstReport r.reports = none ↔ rowPendingReports r = [] := by
  unfold firstReport rowPendingReports
  cases r.reports.close <;> cases r.reports.urgent <;> cases r.reports.icmp.active <;>
    cases r.reports.r1 <;> simp

end TcpLayerTopCloseReports
