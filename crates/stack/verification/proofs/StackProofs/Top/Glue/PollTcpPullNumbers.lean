import StackProofs.Effect.Sockets.ReportsTaken
import TcpLayer.Top.Calls.NumbersFrom
import TcpLayer.Top.Calls.NoneEnds
import TcpLayer.Top.Join.HoldersSteps
import TcpLayer.Top.Wake.NeverCalls

/-! # Taking the reports of the TCP layer numbers no row, ends no connection and gives no work -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopInv (TcpStorageLaws)
open TcpLayerTopJoin (RunsKept)
open TcpTop (Counted NumbersFrom NumbersKept NoneEnds TcpHostSound)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type}

variable {tcp : sockets.TcpMemory TM TE B G C O} {one two : sockets.tcp.TcpSockets TM TE B G C O} {now : U64} {pulled : Bool}
  (run : sockets.tcp.TcpSockets.pull_reports tcp one now = ok (pulled, two))

local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

include run

theorem tcp_pull_reports_numbered (laws : TcpStorageLaws Mem) : RunsKept Mem one.host two.host :=
  (StackEffect.reports_taken_keep (fun kept pull => RunsKept.trans kept (.of_pull laws pull))
    (StackEffect.tcpSockets_pull_reports_taken run) (.refl _)).1

theorem tcp_pull_reports_chosen (laws : TcpStorageLaws Mem) {start : Nat} (counted : Counted Mem one.host) :
    NumbersFrom Mem start one.host two.host :=
  (StackEffect.reports_taken_keep (fun kept pull => NumbersKept.trans kept (.of_pull laws (kept.counted counted) pull))
    (StackEffect.tcpSockets_pull_reports_taken run) (.refl _)).1

theorem tcp_pull_reports_none_ends (laws : TcpStorageLaws Mem) : NoneEnds Mem one.host two.host :=
  (StackEffect.reports_taken_keep (fun kept pull => NoneEnds.trans kept (.of_pull laws pull))
    (StackEffect.tcpSockets_pull_reports_taken run) (.refl _)).1

theorem tcp_pull_reports_never_wakes
    (rows : Machines.Storage.RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (idle : TcpHostSound Mem one.host ∧ (TcpLayerTopInv.tcpTakes Mem).LayerInst.wake one.host = ok core.num.U64.MAX)
    (low : now.val < fictionet_layer_tcp.seq.FAR.val / 2) :
    TcpHostSound Mem two.host ∧ (TcpLayerTopInv.tcpTakes Mem).LayerInst.wake two.host = ok core.num.U64.MAX :=
  (StackEffect.reports_taken_keep (fun idle pull => TcpTop.never_wakes_pull rows idle low pull)
    (StackEffect.tcpSockets_pull_reports_taken run) idle).1

end StackGlue.Poll
