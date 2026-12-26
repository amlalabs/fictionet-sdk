import Library
import FictionetLayerTcp.Groups.assemble_Runs
import FictionetLayerTcp.Groups.conn_COLD_DEFERRED
import TcpLayer.Lemmas.Walk

/-! # What a call on a row keeps of it

`RowKept after before`: the row `after` has the send buffer's storage of `before`, and is put off by the layer below
(`Marked`) only if `before` was, between the same ends and with the same type of service octet, which are what its next
hop goes by. Every function of a row keeps it (`Effect/RowKept/`) but `put_off`, which writes the mark, and
`reset_settings`, which an OPEN calls on a row that is not put off. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

variable {B E : Type} {a b c : conn.Conn B E}

/-- The layer below put the row off. -/
def Marked (row : conn.Conn B E) : Prop := (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0

/-- A row that is put off was put off before, between the same ends and with the same type of service octet. -/
def MarkKept (after before : conn.Conn B E) : Prop :=
  Marked after → Marked before ∧ after.incarnation.ends = before.incarnation.ends ∧ after.settings.tos = before.settings.tos

structure RowKept (after before : conn.Conn B E) : Prop where
  storage : after.send_buffer.storage = before.send_buffer.storage
  mark : MarkKept after before

theorem MarkKept.trans (h : MarkKept a b) (k : MarkKept b c) : MarkKept a c := fun marked =>
  have ⟨mark, ends, tos⟩ := h marked
  have ⟨mark', ends', tos'⟩ := k mark
  ⟨mark', ends.trans ends', tos.trans tos'⟩

theorem MarkKept.same (mask : a.incarnation.cold_mask = b.incarnation.cold_mask)
    (ends : a.incarnation.ends = b.incarnation.ends) (tos : a.settings.tos = b.settings.tos := by rfl) : MarkKept a b :=
  fun marked => ⟨by unfold Marked at *; rwa [mask] at marked, ends, tos⟩

theorem RowKept.trans (h : RowKept a b) (k : RowKept b c) : RowKept a c :=
  ⟨h.storage.trans k.storage, h.mark.trans k.mark⟩

theorem RowKept.same (storage : a.send_buffer.storage = b.send_buffer.storage)
    (mask : a.incarnation.cold_mask = b.incarnation.cold_mask) (ends : a.incarnation.ends = b.incarnation.ends)
    (tos : a.settings.tos = b.settings.tos := by rfl) : RowKept a b := ⟨storage, .same mask ends tos⟩

/-- A row written from one that kept it, with the storage, the mark and the ends as they were. -/
theorem RowKept.written (h : RowKept b c) (storage : a.send_buffer.storage = b.send_buffer.storage)
    (mask : a.incarnation.cold_mask = b.incarnation.cold_mask) (ends : a.incarnation.ends = b.incarnation.ends)
    (tos : a.settings.tos = b.settings.tos := by rfl) : RowKept a c := (RowKept.same storage mask ends tos).trans h

/-- A row kept from one written with the storage, the mark and the ends of `c`. -/
theorem RowKept.from_written (h : RowKept a b) (storage : b.send_buffer.storage = c.send_buffer.storage)
    (mask : b.incarnation.cold_mask = c.incarnation.cold_mask) (ends : b.incarnation.ends = c.incarnation.ends)
    (tos : b.settings.tos = c.settings.tos := by rfl) :
    RowKept a c := h.trans (.same storage mask ends tos)

/-- The mark is bit 2 of `cold_mask`. -/
theorem marked_iff : Marked a ↔ a.incarnation.cold_mask.bv.getLsbD 2 = true := by
  unfold Marked
  rw [show conn.COLD_DEFERRED.val = 2 ^ 2 by simp [conn.COLD_DEFERRED], Nat.and_two_pow, BitVec.getLsbD]
  show _ ↔ Nat.testBit a.incarnation.cold_mask.val 2 = true
  cases Nat.testBit a.incarnation.cold_mask.val 2 <;> simp

theorem MarkKept.bits
    (mask : a.incarnation.cold_mask.bv.getLsbD 2 = true → b.incarnation.cold_mask.bv.getLsbD 2 = true)
    (ends : a.incarnation.ends = b.incarnation.ends) (tos : a.settings.tos = b.settings.tos) : MarkKept a b :=
  fun marked => ⟨marked_iff.mpr (mask (marked_iff.mp marked)), ends, tos⟩

end TcpRowKept
