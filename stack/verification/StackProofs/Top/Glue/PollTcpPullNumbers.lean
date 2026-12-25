import StackProofs.Top.Glue.PollEntryPrefixPullRuns
import TcpLayer.Top.Calls.OverBack
import TcpLayer.Top.Join.HoldersSteps

/-! # Taking the reports of the TCP layer numbers no row and ends no connection -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopInv (TcpStorageLaws)
open TcpLayerTopJoin (HoldersKept)
open TcpTop (OverBack)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type}

theorem TcpPullRun.numbered {mem : fictionet_layer_tcp.memory.Memory TM B G C O} (laws : TcpStorageLaws mem) {now : U64}
    {host last : fictionet_layer_tcp.Tcp TM B G C O} (run : TcpPullRun mem now host last) :
    HoldersKept mem host last := by
  induction run with
  | stop empty => exact .of_pull laws empty
  | step _ pull _ ih => exact (HoldersKept.of_pull laws pull).trans ih

theorem TcpPullRun.over_back {mem : fictionet_layer_tcp.memory.Memory TM B G C O} (laws : TcpStorageLaws mem)
    {now : U64} {host last : fictionet_layer_tcp.Tcp TM B G C O} (run : TcpPullRun mem now host last) :
    OverBack mem host last := by
  induction run with
  | stop empty => exact .of_pull laws empty
  | step _ pull _ ih => exact (OverBack.of_pull laws pull).trans ih

theorem tcp_pull_reports_numbered {tcp : sockets.TcpMemory TM TE B G C O}
    (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst) {one two : sockets.tcp.TcpSockets TM TE B G C O}
    {now : U64} {pulled : Bool} (run : sockets.tcp.TcpSockets.pull_reports tcp one now = ok (pulled, two)) :
    HoldersKept tcp.fictionet_layer_tcpmemoryMemoryInst one.host two.host :=
  (tcp_pull_reports_to_run tcp run).1.numbered laws

end StackGlue.Poll
