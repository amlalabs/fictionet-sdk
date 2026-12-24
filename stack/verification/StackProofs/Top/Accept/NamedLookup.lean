import StackProofs.Top.Accept.ProgramOf
import StackProofs.Top.Glue.PollPublicTcpReportReads

/-! # The handles the program holds and the lookup of the TCP table

What `row_of` answers for a handle, against `ProgramOf.tcps`: it refuses no handle the program holds, and
the entry it selects for a minted handle is the one the handle names.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}

theorem u32_max_val : core.num.U32.MAX.val = U32.max := by simp [core.num.U32.MAX, U32.max, U32.numBits]; rfl

/-- A handle's row as an index. -/
theorem handleRow_val (x : U32) : (UScalar.cast .Usize x : Usize).val = x.val := by
  have bound : x.val < 2 ^ 32 := x.hBounds
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  cases System.Platform.numBits_eq with
  | inl h => simp [UScalarTy.numBits, h]; omega
  | inr h => simp [UScalarTy.numBits, h]; omega

/-- The lookup refuses no handle the program holds. -/
theorem ProgramOf.tcp_not_refused (program : ProgramOf o s before g r) {handle : sockets.TcpHandle}
    (held : handle ∈ g.tcps)
    (refused : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Err ())) : False := by
  obtain ⟨entry, -, ⟨es, read, here⟩, tag⟩ := (program.tcps handle).mp held
  obtain ⟨entries, read', other⟩ := tcpSockets_row_of_err_iff.mp refused
  cases Library.ok_inj (read.symm.trans read')
  refine other entry ?_ tag
  show es.val[(UScalar.cast .Usize handle.row : Usize).val]? = some entry
  rw [handleRow_val]; exact here

/-- The entry the lookup selects for a minted handle is the one the handle names. -/
theorem tcpNamed_of_selected {set : p.Sockets} {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {slot : Usize}
    {entry : sockets.TcpEntry} (at_ : StackGlue.Poll.TcpEntryAt p.tcp set.tcp handle slot entry) :
    TcpNamed set handle entry := by
  obtain ⟨es, read, here⟩ := at_.read
  refine ⟨minted, ⟨es, read, ?_⟩, at_.tag⟩
  rw [← at_.row]; exact here

end StackAccept
