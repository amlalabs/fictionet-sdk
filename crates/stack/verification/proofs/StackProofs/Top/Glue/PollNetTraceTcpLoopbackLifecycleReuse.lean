import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleRefused
import StackProofs.Effect.Sockets.TcpAddFirst
import StackProofs.Top.Glue.PollPublicNetListenerAdd

/-! # The row of an old handle, given out again

`old` was given out for this row at the entry's generation, and the entry no longer names it. Then
no call takes `old`, before the add and after it. The add gives the row the next generation, and
the new handle names it. This holds for any sockets and any row, so for both ends of the
connection. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.StorageSliceVec (vecTcpStorageLaws)

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

/-- The same row under a new handle. The old one is refused on both sides of the add, by every call,
with any octets, any buffer and any count. -/
structure RowAgain {old client : sockets.TcpHandle} {data out : Slice U8} {ss : Net.Sockets}
    (r : Reuse old client data out ss) : Prop where
  refusedBefore : ∀ data' out', Refused old data' out' ss
  refusedAfter : ∀ data' out', Refused old data' out' r.reused
  row : r.handle.row = old.row
  names : sockets.tcp.TcpSockets.row_of Net.tcp r.reused.tcp r.handle = ok (.Ok (UScalar.cast .Usize old.row))
  tag : r.handle.tag ≠ old.tag
  handle : r.handle ≠ old
  generation : ∃ before after, ss.tcp.entries.val[old.row.val]? = some before ∧
    r.reused.tcp.entries.val[old.row.val]? = some after ∧ after.generation.val = before.generation.val + 1 ∧
    after.tag = r.handle.tag

theorem Reuse.rowAgain {old client : sockets.TcpHandle} {data out : Slice U8} {ss : Net.Sockets}
    (r : Reuse old client data out ss) {before : sockets.TcpEntry}
    {rows : Usize} (counted : sockets.tcp.TcpSockets.rows Net.tcp ss.tcp = ok rows)
    (entry : ss.tcp.entries.val[old.row.val]? = some before)
    (given : sockets.tag_of ss.tcp.set before.generation = ok old.tag) (unnamed : before.tag ≠ old.tag)
    (row : r.handle.row = old.row) : RowAgain r := by
  have read (sockets_ : Net.Sockets) :
      Net.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref sockets_.tcp.entries =
        ok sockets_.tcp.entries.slice := rfl
  have cast : (UScalar.cast .Usize old.row : Usize).val = old.row.val := u32_cast_usize_val _
  have at_ (s : Slice sockets.TcpEntry) :
      s[(UScalar.cast .Usize old.row : Usize)]? = s.val[old.row.val]? := by
    rw [← cast]; rfl
  have entry_ : ss.tcp.entries.slice[(UScalar.cast .Usize old.row : Usize)]? = some before := (at_ _).trans entry
  have notBefore : sockets.tcp.TcpSockets.row_of Net.tcp ss.tcp old = ok (.Err ()) := by
    refine tcpSockets_row_of_err_of_ne (read ss) fun e here => ?_
    cases Option.some.inj (entry_.symm.trans here)
    exact unnamed
  obtain ⟨is, _, _, _, _, taken⟩ := StackEffect.add_tcp_took vecTcpStorageLaws Net.storage.tcpEntries rfl counted r.add
  obtain ⟨tag, names, notAfter, _⟩ := taken.fresh (old := old) (by
    cases Library.ok_inj ((read ss).symm.trans taken.read)
    cases Option.some.inj (entry_.symm.trans (row ▸ taken.was))
    rw [is]; exact given) row
  cases Library.ok_inj ((read ss).symm.trans taken.read)
  cases Option.some.inj (entry_.symm.trans (row ▸ taken.was))
  have now := taken.now
  rw [← Library.ok_inj ((read r.reused).symm.trans taken.left), row] at now
  exact ⟨refused_of_names r.stale.minted notBefore, refused_of_names r.stale.minted notAfter, row, row ▸ names, tag,
    fun same => tag (congrArg (·.tag) same), _, _, entry, (at_ _).symm.trans now, taken.grown, rfl⟩

#print axioms Reuse.rowAgain

end StackGlue.Poll.TcpLoopback
