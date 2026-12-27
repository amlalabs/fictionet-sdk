import StackProofs.Top.Accept.ProgramOf
import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollPublicTcpReportReadsState

/-! # The frame of the TCP table's number of places

A call that writes one entry of the TCP table and nothing else of it leaves TCP's row count and the
number of entries as they were.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- One entry written, nothing else of the table changed: the places are as many as before. -/
theorem TcpPlaces.written {s : Settings} {a b : p.TcpTable} {slot : Usize} {entry next : sockets.TcpEntry}
    (places : TcpPlaces s a) (written : TcpEntryWritten p.tcp a b slot entry next) : TcpPlaces s b := by
  obtain ⟨⟨n, rows, count⟩, ⟨es, read, length⟩, small⟩ := places
  obtain ⟨old, new, ro, rn, -, value⟩ := written.table
  obtain rfl := Library.ok_inj (read.symm.trans ro)
  have host : b.host = a.host := congrArg (fun t => t.host) written.frame
  have length' : new.length = es.length := by simp only [Slice.length, value, List.length_set]
  exact ⟨⟨n, by rw [tcpSockets_rows_of_host host]; exact rows, count⟩, ⟨new, rn, length'.trans length⟩, small⟩

#print axioms TcpPlaces.written

end StackAccept
