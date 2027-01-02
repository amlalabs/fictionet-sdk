import StackProofs.Effect.Sockets.TcpPullReports
import StackProofs.Top.Glue.PollClosingSweepSettle
import TcpLayer.Top.Calls.Pull

/-! # Every native read of `TcpSockets.pull_reports`

`TcpPullReportReads` lists the reports in native order, each with the socket
table after it was kept, and ends with the read that found nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- What native TCP hands its user. -/
abbrev TcpNotice :=
  fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport
    fictionet_interface_streams.tcp.TcpError

/-- The reports pulled from `s` to `out`. `one` is the native call that pulled a
report and wrote it to its socket's entry. `last` is the read that answered
`Nothing`. -/
inductive TcpPullReportReads (tcp : sockets.TcpMemory TM TE B G C O) (now : U64) :
    TcpSocks → List (TcpNotice × TcpSocks) → TcpSocks → Prop
  | last {s : TcpSocks} {host : fictionet_layer_tcp.Tcp TM B G C O}
      (read : (TcpLayerTopInv.tcpTakes tcp.fictionet_layer_tcpmemoryMemoryInst).pull s.host now = ok (.Nothing, host)) :
      TcpPullReportReads tcp now s [] { s with host }
  | step {s mid out : TcpSocks} {notice : TcpNotice} {reads : List (TcpNotice × TcpSocks)}
      (read : (TcpLayerTopInv.tcpTakes tcp.fictionet_layer_tcpmemoryMemoryInst).pull s.host now = ok (.Up notice, mid.host))
      (one : sockets.tcp.TcpSockets.pull_one tcp s now = ok (true, mid))
      (rest : TcpPullReportReads tcp now mid reads out) :
      TcpPullReportReads tcp now s ((notice, mid) :: reads) out

/-- The host's reads of a run of reports. -/
private theorem TcpPullReportReads.steps {tcp : sockets.TcpMemory TM TE B G C O} {s out : TcpSocks} {now : U64}
    {reads : List (TcpNotice × TcpSocks)} (run : TcpPullReportReads tcp now s reads out) :
    TcpPullSteps tcp.fictionet_layer_tcpmemoryMemoryInst now s.host
      (reads.map (fun r => .Up r.1) ++ [.Nothing]) out.host := by
  induction run with
  | last read => exact .cons read (.nil _)
  | step read _ _ ih => exact .cons read ih

/-- What native `pull_reports` read. -/
theorem tcp_pull_report_reads (tcp : sockets.TcpMemory TM TE B G C O)
    {s out : TcpSocks} {now : U64} {pulled : Bool}
    (run : sockets.tcp.TcpSockets.pull_reports tcp s now = ok (pulled, out)) :
    ∃ reads, TcpPullReportReads tcp now s reads out ∧ pulled = !reads.isEmpty ∧
      TcpPullSteps tcp.fictionet_layer_tcpmemoryMemoryInst now s.host
        (reads.map (fun r => .Up r.1) ++ [.Nothing]) out.host := by
  suffices ∃ reads, TcpPullReportReads tcp now s reads out ∧ pulled = !reads.isEmpty from
    let ⟨reads, run, some_⟩ := this; ⟨reads, run, some_, run.steps⟩
  have last {a b : TcpSocks} (one : sockets.tcp.TcpSockets.pull_one tcp a now = ok (false, b)) :
      TcpPullReportReads tcp now a [] b := by
    obtain ⟨up, _, read, told⟩ := StackEffect.tcpSockets_pull_one_iff.mp one
    rcases up with (_ | _ | _) | _ | _ <;> obtain ⟨none_, is⟩ := told <;> cases none_
    subst is
    exact .last read
  have more {a mid b : TcpSocks} {reads} (one : sockets.tcp.TcpSockets.pull_one tcp a now = ok (true, mid))
      (rest : TcpPullReportReads tcp now mid reads b) : ∃ notice, TcpPullReportReads tcp now a ((notice, mid) :: reads) b := by
    obtain ⟨up, _, read, told⟩ := StackEffect.tcpSockets_pull_one_iff.mp one
    rcases up with (_ | _ | _) | _ | _
    case Nothing => cases told.1
    case Taken => exact (TcpTop.pull_not_taken _ read).elim
    case Up.Report =>
      obtain ⟨_, _, _, is⟩ := StackEffect.tcpSockets_keep_report_iff.mp told.2
      exact ⟨_, .step (by rw [is]; exact read) one rest⟩
    all_goals exact ⟨_, .step (by rw [told.2]; exact read) one rest⟩
  have all {a b : TcpSocks} (taken : StackEffect.ReportsTaken tcp now a b) : ∃ reads, TcpPullReportReads tcp now a reads b := by
    induction taken with
    | last one => exact ⟨_, last one⟩
    | more one _ ih => exact ⟨_, (more one ih.choose_spec).choose_spec⟩
  rcases StackEffect.tcpSockets_pull_reports_iff.mp run with ⟨rfl, one⟩ | ⟨rfl, _, one, rest⟩
  · exact ⟨_, last one, rfl⟩
  · exact ⟨_, (more one (all rest).choose_spec).choose_spec, rfl⟩

#print axioms tcp_pull_report_reads

end StackGlue.Poll
