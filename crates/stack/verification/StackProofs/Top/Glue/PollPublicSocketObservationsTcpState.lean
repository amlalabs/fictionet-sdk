import StackProofs.Lemmas.StackStorageSliceVec
import FictionetStack.Groups.sockets_InvalidHandle
import FictionetStack.Groups.sockets_tcp_TcpSockets_leave
/-! # Which entry a TCP handle selects -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- `handle` selects `entry`, on row `slot` of `table`, in the current table only. -/
structure TcpSocketAt (tcp : sockets.TcpMemory TM TE B G C O) (table : TcpSocks)
    (handle : sockets.TcpHandle) (slot : Usize) (entry : sockets.TcpEntry) : Prop where
  selected : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok slot)
  place : slot.val = handle.row.val
  entryAt : ∃ entries, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref table.entries = ok entries ∧
    entries.val[slot.val]? = some entry
  tag : entry.tag = handle.tag

/-- A handle's row as an index. -/
private theorem socketRow_val (x : U32) : (UScalar.cast .Usize x : Usize).val = x.val := by
  have bound : x.val < 2 ^ 32 := x.hBounds
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  cases System.Platform.numBits_eq with
  | inl h => simp [UScalarTy.numBits, h]; omega
  | inr h => simp [UScalarTy.numBits, h]; omega

/-- Every lookup on lawful storage refuses the handle or selects an entry. -/
theorem tcpSocketAt_or_refused {tcp : sockets.TcpMemory TM TE B G C O}
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst) (table : TcpSocks) (handle : sockets.TcpHandle) :
    sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Err ()) ∨
      ∃ slot entry, TcpSocketAt tcp table handle slot entry := by
  obtain ⟨entries, _, read, _, _⟩ := entriesLaw table.entries
  have row := socketRow_val handle.row
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) entries
      (UScalar.cast .Usize handle.row) = ok entries.val[handle.row.val]? := by rw [← row]; rfl
  have run : sockets.tcp.TcpSockets.row_of tcp table handle = (match entries.val[handle.row.val]? with
      | none => ok (.Err ())
      | some entry => if entry.tag = handle.tag then ok (.Ok (UScalar.cast .Usize handle.row)) else ok (.Err ())) := by
    unfold sockets.tcp.TcpSockets.row_of
    simp only [lift, Std.bind_ok, read, get]
    cases entries.val[handle.row.val]? <;> rfl
  cases found : entries.val[handle.row.val]? with
  | none => rw [found] at run; exact .inl run
  | some entry =>
    rw [found] at run
    by_cases tag : entry.tag = handle.tag
    · exact .inr ⟨_, entry, run.trans (ite_eq_left tag), row, ⟨entries, read, by rw [row]; exact found⟩, tag⟩
    · exact .inl (run.trans (ite_eq_right tag))

end StackGlue.Poll
