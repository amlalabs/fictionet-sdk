import StackProofs.Top.Glue.SocketTcpReport
import StackProofs.Top.Glue.TransportReportDrain

/-! The typed TCP socket drain publishes the pair's TCP report prefix. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_core fictionet_interface_streams

set_option autoImplicit false

namespace StackGlue

variable {TM UM Entries B G C O U P D A : Type}
variable (tcp : sockets.TcpMemory TM Entries B G C O)
variable (udp : fictionet_layer_udp.memory.Memory UM U P D A)

private abbrev tcpMemory (tcp : sockets.TcpMemory TM Entries B G C O) :=
  tcp.fictionet_layer_tcpmemoryMemoryInst

private abbrev tcpTakes (tcp : sockets.TcpMemory TM Entries B G C O) :=
  fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
    (tcpMemory tcp)

private theorem socket_tcp_pull_one_report
    (law : Machines.Storage.SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (s : sockets.tcp.TcpSockets TM Entries B G C O) (now : U64) (notice : _)
    (next : fictionet_layer_tcp.Tcp TM B G C O)
    (read : (tcpTakes tcp).pull s.host now = ok (.Up notice, next)) :
    ∃ entries, sockets.tcp.TcpSockets.pull_one tcp s now =
      ok (true, { s with host := next, entries }) := by
  unfold sockets.tcp.TcpSockets.pull_one
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
    (tcpMemory tcp) s.host now = ok (.Up notice, next) at read
  simp only [read, Std.bind_ok, uncurry_apply_pair]
  cases notice with
  | Readable | Refused => exact ⟨_, rfl⟩
  | Report report =>
    obtain ⟨entries, kept⟩ := socket_tcp_keep_report_returns tcp law
      { s with host := next } report.name report.report
    exact ⟨entries, by simp only [kept, Std.bind_ok]⟩

open TcpLayerTopClosePull in
/-- The typed socket drain consumes exactly the pair's TCP report prefix.
The returned TCP state includes the final empty pull's writeback, and
the Boolean records whether the prefix contained a report. -/
theorem socket_tcp_pull_reports_eq
    (entriesLaw : Machines.Storage.SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (rowsLaw : Machines.Storage.RowsLawful (tcpMemory tcp).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : sockets.tcp.TcpSockets TM Entries B G C O)
    (u : fictionet_layer_udp.Udp UM U P D A)
    (now : U64) (turn holder : layer.Turn) {count : Usize}
    (countRead : (tcpMemory tcp).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.host.rows = ok count) :
    ∃ out reports,
      sockets.tcp.TcpSockets.pull_reports tcp s now = ok (!reports.isEmpty, out) ∧
      TcpReportPrefix (tcpMemory tcp) udp now turn holder ⟨s.host, u⟩ reports ⟨out.host, u⟩ ∧
      out.host.reports_owed = false := by
  suffices ∀ rank (state : sockets.tcp.TcpSockets TM Entries B G C O),
      pendingReportCount (tcpMemory tcp) state.host.rows = rank →
      (tcpMemory tcp).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count state.host.rows = ok count →
      ∃ out reports,
        sockets.tcp.TcpSockets.keep_reports_loop tcp state now = ok out ∧
        sockets.tcp.TcpSockets.pull_reports tcp state now = ok (!reports.isEmpty, out) ∧
        TcpReportPrefix (tcpMemory tcp) udp now turn holder ⟨state.host, u⟩ reports ⟨out.host, u⟩ ∧
        out.host.reports_owed = false by
    obtain ⟨out, reports, _, pull, pair, quiet⟩ := this _ s rfl countRead
    exact ⟨out, reports, pull, pair, quiet⟩
  intro rank
  induction rank using Nat.strong_induction_on with
  | h rank ih =>
    intro state rankEq rowCount
    obtain ⟨p, next, read, nextCount, ⟨rfl, quiet⟩ | ⟨notice, rfl, shrinks⟩⟩ :=
      takes_pull_report_progress (tcpMemory tcp) rowsLaw state.host now rowCount
    · have empty : sockets.tcp.TcpSockets.pull_one tcp state now =
          ok (false, { state with host := next }) := by
        unfold sockets.tcp.TcpSockets.pull_one
        simp only [read, Std.bind_ok, uncurry_apply_pair]
      refine ⟨{ state with host := next }, [], ?_, ?_, .done read, quiet⟩
      · rw [sockets.tcp.TcpSockets.keep_reports_loop.eq_def]
        simp only [empty, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ite_false]
      · unfold sockets.tcp.TcpSockets.pull_reports
        simp only [empty, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ite_false, List.isEmpty_nil,
          Bool.not_true]
    · obtain ⟨entries, taken⟩ := socket_tcp_pull_one_report tcp entriesLaw state now notice next read
      let mid := { state with host := next, entries }
      rw [rankEq] at shrinks
      obtain ⟨out, reports, loop, _, trace, quiet⟩ := ih _ shrinks mid rfl nextCount
      have fromPair := pair_pulls_tcp_report (tcpMemory tcp) udp now turn holder
        (s := ⟨state.host, u⟩) read
      refine ⟨out, notice :: reports, ?_, ?_, .step fromPair trace, quiet⟩
      · conv_lhs => rw [sockets.tcp.TcpSockets.keep_reports_loop.eq_def]
        simp only [taken, Std.bind_ok, uncurry_apply_pair, ↓reduceIte]
        exact loop
      · unfold sockets.tcp.TcpSockets.pull_reports
        simp only [taken, Std.bind_ok, uncurry_apply_pair, ↓reduceIte,
          sockets.tcp.TcpSockets.keep_reports, List.isEmpty_cons, Bool.not_false]
        rw [loop, Std.bind_ok]

#print axioms socket_tcp_pull_reports_eq

end StackGlue
