import StackProofs.Acceptance.Reads
import StackProofs.Top.Accept.ProgramOf
import StackProofs.Top.Glue.PollPublicTcpReportReads

/-! # The whole-stack statement, `CallShows.reads`: a refused status of a TCP socket

One arm of `ReadsTrue`: `tcpStatus` refuses only a handle the program does not hold. The arm for the
status it answers (`TcpStatusOf`) is NOT here.

An arm of the clause, not the clause. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}

private theorem row_val (x : U32) : (UScalar.cast .Usize x : Usize).val = x.val := by
  have bound : x.val < 2 ^ 32 := x.hBounds
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  cases System.Platform.numBits_eq with
  | inl h => simp [UScalarTy.numBits, h]; omega
  | inr h => simp [UScalarTy.numBits, h]; omega

theorem readsTrue_tcpStatus_refused (program : ProgramOf o s before g r) {handle : sockets.TcpHandle}
    {e : sockets.InvalidHandle}
    (ran : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp handle = ok (.Err e)) (r' : Records)
    (step : Step) : ReadsTrue o s r' g step (.tcpStatus handle (.Err e)) := by
  intro held
  obtain ⟨entry, -, ⟨es, read, here⟩, tag⟩ := (program.tcps handle).mp held
  obtain ⟨entries, read', other⟩ := tcpSockets_row_of_err_iff.mp (tcpSockets_status_err_spec ran)
  cases Library.ok_inj (read.symm.trans read')
  refine other entry ?_ tag
  show es.val[(UScalar.cast .Usize handle.row : Usize).val]? = some entry
  rw [row_val]; exact here

#print axioms readsTrue_tcpStatus_refused

end StackAccept
