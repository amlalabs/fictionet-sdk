import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapTable
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapSend
import StackProofs.Top.Glue.PollPublicUdpSplitSendRoom

/-! # Reservations from 0.0.0.0

A reservation `send_room` made from 0.0.0.0 stands only while its row has the
permission: `end_ipv4_bootstrap` takes it back, a bound row cannot be bound again, and a
close takes every reservation. So `send_written` needs no premise about it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpQueue Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}

/-- Every standing reservation goes between addresses of one family, is not revoked,
and, when it is from 0.0.0.0, is on a row with the permission. -/
structure UdpRoomsPlain (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (table : sockets.udp.UdpSockets UM UE U P Rows Addr) : Prop where
  room : ∀ es i entry, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref table.entries = ok es →
    es.val[i]? = some entry → entry.pending.len ≠ core.num.Usize.MAX →
    same_family entry.pending.local entry.pending.remote = ok true ∧ entry.pending.source ≠ .Revoked ∧
      (entry.pending.source = .Unspecified → UdpBootstrapReserved entry.pending ∧
        ∃ slot : Usize, ∃ row, slot.val = i ∧
          udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row table.udp.rows slot =
            ok (some row) ∧ row.bootstrap = .Acquiring)

/-- A reservation carried over: every one that still stands was there, and every row one
from 0.0.0.0 is on kept its permission. -/
theorem UdpRoomsPlain.carried {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} (rooms : UdpRoomsPlain udp before)
    (entries : ∀ es' (i : Nat) (entry' : sockets.UdpEntry), udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries = ok es' →
      es'.val[i]? = some entry' → entry'.pending.len ≠ core.num.Usize.MAX →
      ∃ es, ∃ entry : sockets.UdpEntry, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok es ∧
        es.val[i]? = some entry ∧ entry'.pending = entry.pending)
    (rows : ∀ (slot : Usize) row es' (entry' : sockets.UdpEntry),
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row before.udp.rows slot =
        ok (some row) → row.bootstrap = .Acquiring →
      udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries = ok es' →
      es'.val[slot.val]? = some entry' → entry'.pending.len ≠ core.num.Usize.MAX →
      entry'.pending.source = .Unspecified → ∃ row',
        udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row after.udp.rows slot =
          ok (some row') ∧ row'.bootstrap = .Acquiring) : UdpRoomsPlain udp after := by
  refine ⟨fun es' i entry' read at_ stands => ?_⟩
  obtain ⟨es, entry, read₀, at₀, same_⟩ := entries es' i entry' read at_ stands
  obtain ⟨family, live, boot⟩ := rooms.room es i entry read₀ at₀ (by rw [← same_]; exact stands)
  refine ⟨by rw [same_]; exact family, by rw [same_]; exact live, fun is_ => ?_⟩
  obtain ⟨reserved, slot, row, rfl, readRow, held⟩ := boot (by rw [← same_]; exact is_)
  obtain ⟨row', now, held'⟩ := rows slot row es' entry' readRow held read at_ stands is_
  exact ⟨by rw [same_]; exact reserved, slot, row', rfl, now, held'⟩

/-- One entry written: any other keeps its reservation. -/
theorem UdpSplitEntryWritten.pending_kept {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UE}
    {slot : Usize} {entry next : sockets.UdpEntry} (written : UdpSplitEntryWritten udp before after slot entry next)
    (own : next.pending.len ≠ core.num.Usize.MAX → next.pending = entry.pending) :
    ∀ es' (i : Nat) (entry' : sockets.UdpEntry), udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after = ok es' →
      es'.val[i]? = some entry' → entry'.pending.len ≠ core.num.Usize.MAX →
      ∃ es, ∃ entry : sockets.UdpEntry, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before = ok es ∧
        es.val[i]? = some entry ∧ entry'.pending = entry.pending := by
  intro es' i entry' read at_ stands
  obtain ⟨old, new, readOld, readNew, here, is_⟩ := written
  obtain rfl := Library.ok_inj (readNew.symm.trans read)
  rw [is_] at at_
  by_cases same_ : slot.val = i
  · subst same_
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1] at at_
    obtain rfl := Option.some.inj at_
    exact ⟨old, entry, readOld, here, own stands⟩
  · rw [List.getElem?_set_ne same_] at at_
    exact ⟨old, entry', readOld, at_, rfl⟩

end StackGlue.Poll
