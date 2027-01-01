import StackProofs.Top.Glue.PollEntryPrefixPullRuns
import TcpLayer.Top.Calls.NumbersFrom
import TcpLayer.Top.Calls.OverBack
import TcpLayer.Top.Join.HoldersSteps
import TcpLayer.Top.Wake.NeverCalls

/-! # Taking the reports of the TCP layer numbers no row, ends no connection and gives no work -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopInv (TcpStorageLaws)
open TcpLayerTopJoin (RunsKept)
open TcpTop (Counted NumbersFrom NumbersKept OverBack TcpHostSound)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type}

theorem TcpPullRun.numbered {mem : fictionet_layer_tcp.memory.Memory TM B G C O} (laws : TcpStorageLaws mem) {now : U64}
    {host last : fictionet_layer_tcp.Tcp TM B G C O} (run : TcpPullRun mem now host last) :
    RunsKept mem host last := by
  induction run with
  | stop empty => exact .of_pull laws empty
  | step _ pull _ ih => exact (RunsKept.of_pull laws pull).trans ih

theorem TcpPullRun.chosen {mem : fictionet_layer_tcp.memory.Memory TM B G C O} (laws : TcpStorageLaws mem) {start : Nat}
    {now : U64} {host last : fictionet_layer_tcp.Tcp TM B G C O} (run : TcpPullRun mem now host last)
    (counted : Counted mem host) : NumbersFrom mem start host last := by
  induction run with
  | stop empty => exact .of_pull laws counted empty
  | step _ pull _ ih =>
    have first := NumbersKept.of_pull (scope := ⟨start, False, True, True⟩) laws counted pull
    exact first.trans (ih (first.counted counted))

theorem TcpPullRun.over_back {mem : fictionet_layer_tcp.memory.Memory TM B G C O} (laws : TcpStorageLaws mem)
    {now : U64} {host last : fictionet_layer_tcp.Tcp TM B G C O} (run : TcpPullRun mem now host last) :
    OverBack mem host last := by
  induction run with
  | stop empty => exact .of_pull laws empty
  | step _ pull _ ih => exact (OverBack.of_pull laws pull).trans ih

theorem TcpPullRun.never_wakes {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst) {now : U64}
    {host last : fictionet_layer_tcp.Tcp TM B G C O} (run : TcpPullRun mem now host last)
    (idle : TcpHostSound mem host ∧ (TcpLayerTopInv.tcpTakes mem).LayerInst.wake host = ok core.num.U64.MAX)
    (low : now.val < fictionet_layer_tcp.seq.FAR.val / 2) :
    TcpHostSound mem last ∧ (TcpLayerTopInv.tcpTakes mem).LayerInst.wake last = ok core.num.U64.MAX := by
  induction run with
  | stop empty => exact TcpTop.never_wakes_pull rows idle low empty
  | step _ pull _ ih => exact ih (TcpTop.never_wakes_pull rows idle low pull)

theorem tcp_pull_reports_numbered {tcp : sockets.TcpMemory TM TE B G C O}
    (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst) {one two : sockets.tcp.TcpSockets TM TE B G C O}
    {now : U64} {pulled : Bool} (run : sockets.tcp.TcpSockets.pull_reports tcp one now = ok (pulled, two)) :
    RunsKept tcp.fictionet_layer_tcpmemoryMemoryInst one.host two.host :=
  (tcp_pull_reports_to_run tcp run).1.numbered laws

end StackGlue.Poll
