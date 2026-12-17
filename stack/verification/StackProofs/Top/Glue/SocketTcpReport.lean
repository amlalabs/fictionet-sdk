import StorageLaws
import FictionetStack.Groups.sockets_tcp_icmp_message

/-! The typed TCP set records host reports in the socket entries. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_interface_streams

set_option autoImplicit false

namespace StackGlue

variable {TM Entries B Runs Rows Owed : Type}
variable (tcp : sockets.TcpMemory TM Entries B Runs Rows Owed)

/-- A report updates only the entry storage. Reading the indicated row
and its generation prevents a report from being delivered to a reused
socket. -/
theorem socket_tcp_keep_report_returns
    (law : Machines.Storage.SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (s : sockets.tcp.TcpSockets TM Entries B Runs Rows Owed)
    (socketName : fictionet_interface_streams.tcp.TcpName) (report : fictionet_interface_streams.tcp.TcpReport) :
    ∃ entries, sockets.tcp.TcpSockets.keep_report tcp s socketName report =
      ok { s with entries := entries } := by
  obtain ⟨old, back, _, write, _⟩ := law s.entries
  unfold sockets.tcp.TcpSockets.keep_report
  rw [write, Std.bind_ok, uncurry_apply_pair]
  simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair]
  cases read : old[socketName.row]? with
  | none => exact ⟨_, rfl⟩
  | some entry =>
    cases opened : entry.opened with
    | none =>
      simp only [opened, Std.bind_ok]
      exact ⟨_, rfl⟩
    | some generation =>
      by_cases same : generation = socketName.generation
      · simp only [opened, same, ↓reduceIte, Std.bind_ok]
        cases report <;> simp [sockets.tcp.icmp_message, lift]
      · simp only [opened, same, ↓reduceIte, Std.bind_ok]
        exact ⟨_, rfl⟩

#print axioms socket_tcp_keep_report_returns

end StackGlue
