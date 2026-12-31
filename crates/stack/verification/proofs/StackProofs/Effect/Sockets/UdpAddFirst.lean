import FictionetStack.Groups.sockets_SocketSet_add_udp
import FictionetStack.Groups.sockets_udp_UdpSockets_add
import StackProofs.Effect.Sockets.UdpFreeRow
import StackProofs.Effect.Sockets.UdpName
import StackProofs.Lemmas.EffectSupport
import StackProofs.Lemmas.StackStorageSliceVec
import UdpLayer.Top.RefitRow

/-! # `add_udp` of a table whose rows keep their memory

Such a table does not grow. With no closed socket waiting to leave, `add_udp` names the first free row whose queues have
exactly the sizes asked for. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage StackGlue.Poll

set_option autoImplicit false

namespace StackEffect

variable {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {buffers : sockets.layout.UdpBuffers}

/-- The first free row, where its queues have the sizes asked for, is the one that `add_udp` names. -/
theorem add_udp_first (laws : StorageSliceVec.UdpStorageLaws (udpMemOf udp)) (keeps : udp.AT_OPEN = ok false)
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {rows at_ count : Usize} {row generation : U32}
    {tag : U64} {entries : Slice sockets.UdpEntry} {back} {old : sockets.UdpEntry}
    (fits : fictionet_layer_udp.memory.QueueSizes.fit ⟨buffers.datagrams, buffers.bytes⟩ = ok true)
    (settled : ss.udp.leaving = 0#usize) (counted : sockets.udp.UdpSockets.rows udp ss.udp = ok rows)
    (inside : at_.val < rows.val) (exact_ : fictionet_layer_udp.Udp.queue_sizes (udpMemOf udp) ss.udp.udp at_ =
      ok (some ⟨buffers.datagrams, buffers.bytes⟩))
    (read : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref ss.udp.entries = ok entries)
    (lent : udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst.as_mut ss.udp.entries = ok (entries, back))
    (used : ∀ i : Usize, i.val < at_.val → ∃ e, entries[i]? = some e ∧ e.state ≠ .Free)
    (was : entries[at_]? = some old) (free : old.state = .Free) (width : sockets.row_u32 at_ = ok (some row))
    (grown : old.generation + 1#u32 = ok generation) (tagged : sockets.tag_of ss.udp.set generation = ok tag)
    (more : ss.udp.count + 1#usize = ok count) :
    sockets.SocketSet.add_udp tcp udp ss buffers = ok (.Ok ⟨tag, row⟩, { ss with
      udp := { ss.udp with entries := back (entries.set_opt at_ (some (newUdpEntry generation tag))), count } }) := by
  have looked : sockets.udp.UdpSockets.free_row udp ss.udp ⟨buffers.datagrams, buffers.bytes⟩ = ok (some at_) := by
    obtain ⟨found, looked, picked⟩ := udpSockets_free_row_spec
      (fun i => UdpLayerTop.queue_sizes_answers (udpMemOf udp) laws.metas laws.payload laws.rows ss.udp.udp i)
      counted read (least := ⟨buffers.datagrams, buffers.bytes⟩)
    have small : UdpSmaller ⟨buffers.datagrams, buffers.bytes⟩ ⟨core.num.Usize.MAX, core.num.Usize.MAX⟩ := by
      obtain ⟨_, again, whether⟩ := UdpLayerTop.sizes_fit_iff ⟨buffers.datagrams, buffers.bytes⟩
      have most := (whether.mp (Library.ok_inj (again.symm.trans fits))).2.octets
      have : 0 < core.num.Usize.MAX.val := by scalar_tac
      refine .inl (Nat.lt_of_le_of_lt most (Nat.div_lt_self this (by decide)))
    have suits : UdpRowSuits udp ss.udp ⟨buffers.datagrams, buffers.bytes⟩ at_ ⟨buffers.datagrams, buffers.bytes⟩ := by
      refine ⟨⟨rows, counted, inside⟩, ?_, exact_, le_rfl, le_rfl, small⟩
      obtain ⟨yes, asked, whether⟩ := udpSockets_free_iff (at_ := at_) read
      have : generation.val = old.generation.val + 1 := Library.add_val grown
      have : generation.val < 2 ^ 32 := generation.hBounds
      refine asked.trans (congrArg ok (whether.mpr ⟨_, was, free, ?_⟩))
      show old.generation.val < 2 ^ 32 - 1
      omega
    cases found with
    | none => exact absurd suits (picked _ _)
    | some j =>
      obtain ⟨size, chosen, best⟩ := picked
      have early : ¬ j.val < at_.val := fun before => by
        obtain ⟨_, here, state⟩ := used j before
        obtain ⟨_, asked, whether⟩ := udpSockets_free_iff (at_ := j) read
        obtain ⟨_, again, isFree, -⟩ := whether.mp (Library.ok_inj (asked.symm.trans chosen.free))
        cases here.symm.trans again
        exact state isFree
      have late : ¬ at_.val < j.val := fun after => by
        have less := (best _ _ suits).2 after
        have entries := chosen.entries
        have octets := chosen.octets
        simp only [UdpSmaller] at less entries octets
        omega
      rw [looked, UScalar.eq_of_val_eq (show j.val = at_.val by omega)]
  simp only [sockets.SocketSet.add_udp, sockets.udp.UdpSockets.add, sockets.layout.queue_sizes, fits, settled, keeps,
    show ¬ (0#usize : Usize) > 0#usize by decide, looked, sockets.udp.UdpSockets.name, lent, core.slice.Slice.get_mut,
    was, width, grown, tagged, more, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Two `add_udp`s in a row on an unused table of two rows whose queues have the sizes asked for: each names the next
row. `wrap` is how the storage keeps a slice of entries. -/
theorem add_udp_pair (laws : StorageSliceVec.UdpStorageLaws (udpMemOf udp)) (keeps : udp.AT_OPEN = ok false)
    {wrap : Slice sockets.UdpEntry → UE}
    (reads : ∀ es, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref (wrap es) = ok es)
    (lends : ∀ es, udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst.as_mut (wrap es) = ok (es, wrap))
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {entries : Slice sockets.UdpEntry} {tag : U64}
    (fits : fictionet_layer_udp.memory.QueueSizes.fit ⟨buffers.datagrams, buffers.bytes⟩ = ok true)
    (settled : ss.udp.leaving = 0#usize) (counted : sockets.udp.UdpSockets.rows udp ss.udp = ok 2#usize)
    (exact_ : ∀ i : Usize, i.val < 2 → fictionet_layer_udp.Udp.queue_sizes (udpMemOf udp) ss.udp.udp i =
      ok (some ⟨buffers.datagrams, buffers.bytes⟩))
    (holds : ss.udp.entries = wrap entries) (unused : entries.val = [sockets.UdpEntry.EMPTY, sockets.UdpEntry.EMPTY])
    (none_ : ss.udp.count = 0#usize) (tagged : sockets.tag_of ss.udp.set 1#u32 = ok tag) :
    ∃ e₁ e₂ : Slice sockets.UdpEntry, e₁.val = [newUdpEntry 1#u32 tag, sockets.UdpEntry.EMPTY] ∧
      e₂.val = [newUdpEntry 1#u32 tag, newUdpEntry 1#u32 tag] ∧
      sockets.SocketSet.add_udp tcp udp ss buffers =
        ok (.Ok ⟨tag, 0#u32⟩, { ss with udp := { ss.udp with entries := wrap e₁, count := 1#usize } }) ∧
      sockets.SocketSet.add_udp tcp udp
          { ss with udp := { ss.udp with entries := wrap e₁, count := 1#usize } } buffers =
        ok (.Ok ⟨tag, 1#u32⟩, { ss with udp := { ss.udp with entries := wrap e₂, count := 2#usize } }) := by
  let e₁ := entries.set_opt 0#usize (some (newUdpEntry 1#u32 tag))
  let e₂ := e₁.set_opt 1#usize (some (newUdpEntry 1#u32 tag))
  have first : e₁.val = [newUdpEntry 1#u32 tag, sockets.UdpEntry.EMPTY] := by
    rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some, unused]; rfl
  have second : e₂.val = [newUdpEntry 1#u32 tag, newUdpEntry 1#u32 tag] := by
    rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some, first]; rfl
  have free : sockets.UdpEntry.EMPTY.state = .Free := by rw [sockets.UdpEntry.EMPTY]
  have grown : sockets.UdpEntry.EMPTY.generation + 1#u32 = ok 1#u32 := by
    rw [sockets.UdpEntry.EMPTY]
    obtain ⟨n, step, value⟩ := Library.ok_of_spec (U32.add_spec (x := 0#u32) (y := 1#u32) (by scalar_tac))
    rwa [show n = 1#u32 from UScalar.eq_of_val_eq value] at step
  have width (n : Usize) (row : U32) (small : n = 0#usize ∨ n = 1#usize) (same_ : n.val = row.val) :
      sockets.row_u32 n = ok (some row) := by
    obtain rfl : UScalar.cast .U32 n = row := UScalar.eq_of_val_eq (by
      rw [UScalar.cast_val_eq, same_]; exact Nat.mod_eq_of_lt row.hBounds)
    unfold sockets.row_u32
    simp [lift]
    rcases small with rfl | rfl <;> decide
  refine ⟨e₁, e₂, first, second, ?_, ?_⟩
  · exact add_udp_first laws keeps fits settled counted (by decide) (exact_ _ (by decide)) (by rw [holds, reads])
      (by rw [holds, lends]) (fun _ before => absurd before (Nat.not_lt_zero _))
      (by rw [slice_getElem?_eq_val, unused]; rfl) free (width _ _ (.inl rfl) rfl) grown tagged
      (by rw [none_]; exact StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl)
  · refine add_udp_first (ss := { ss with udp := { ss.udp with entries := wrap e₁, count := 1#usize } }) laws keeps fits
      settled counted (by decide) (exact_ _ (by decide)) (reads _) (lends _) (fun i before => ?_)
      (by rw [slice_getElem?_eq_val, first]; rfl) free (width _ _ (.inr rfl) rfl) grown tagged
      (StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl)
    obtain rfl : i = 0#usize := UScalar.eq_of_val_eq (Nat.lt_one_iff.mp before)
    exact ⟨_, by rw [slice_getElem?_eq_val, first]; rfl, show sockets.Use.Named ≠ .Free from nofun⟩

end StackEffect
