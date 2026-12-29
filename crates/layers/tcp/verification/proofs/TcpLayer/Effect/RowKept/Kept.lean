import Library
import FictionetLayerTcp.Groups.assemble_Runs
import FictionetLayerTcp.Groups.conn_COLD_DEFERRED
import TcpLayer.Effect.Assemble.Places
import TcpLayer.Lemmas.Walk

/-! # What a call on a row keeps of it

`RowKept after before`: the row `after` has the send buffer's storage of `before`, and is put off by the layer below
(`Marked`) only if `before` was, between the same ends and with the same type of service octet, which are what its next
hop goes by, and listens only if `before` did. It is plain (`PlainRow`) if `before` was, and its scoreboard has the places
of the one of `before` (`runsPlaces`). Every function of a row
keeps it (`Effect/RowKept/`) but `put_off`, which writes the mark, `reset_settings`, which an OPEN calls on a row that is
not put off, and `set_ecn`, which may offer ECN. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect (runsPlaces)

set_option autoImplicit false

namespace TcpRowKept

variable {B E : Type} {eM : core.convert.AsMut E (Slice assemble.Run)} {a b c : conn.Conn B E}

/-- The layer below put the row off. -/
def Marked (row : conn.Conn B E) : Prop := (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0

/-- A row that is put off was put off before, between the same ends and with the same type of service octet. If it listens,
it listened then. -/
def MarkKept (after before : conn.Conn B E) : Prop :=
  Marked after → Marked before ∧ after.incarnation.ends = before.incarnation.ends ∧
    after.settings.tos = before.settings.tos ∧ (after.incarnation.state = .Listen → before.incarnation.state = .Listen)

/-- A segment with the type of service octet `tos` and the hop limit `hop` has no mark of ECN, and may be forwarded. -/
def PlainSend (tos : U8) (hop : Option U8) : Prop := tos.val % 4 = 0 ∧ hop ≠ some 0#u8

theorem PlainSend.default : PlainSend 0#u8 none := ⟨rfl, nofun⟩

/-- The reset that a row owes, if any, is a plain one. -/
def PlainReset : conn.Reset → Prop
  | .None => True
  | .Owed _ _ tos hop _ _ _ => PlainSend tos hop

theorem PlainReset.none_ : PlainReset .None := trivial

/-- The row does not offer ECN and does not use it, nor does the reset it owes, and neither names a hop limit of zero. -/
structure PlainRow (row : conn.Conn B E) : Prop where
  offers : row.settings.offer_ecn = .Off
  enabled : row.incarnation.ecn.enabled = .Off
  agreed : row.incarnation.agreed.ecn = .Off
  lives : row.settings.hop_limit ≠ some 0#u8
  reset : PlainReset row.reset

/-- A row is plain if it was. -/
def PlainKept (after before : conn.Conn B E) : Prop := PlainRow before → PlainRow after

structure RowKept (eM : core.convert.AsMut E (Slice assemble.Run)) (after before : conn.Conn B E) : Prop where
  storage : after.send_buffer.storage = before.send_buffer.storage
  mark : MarkKept after before
  plain : PlainKept after before
  runs : runsPlaces eM after.sacked.rows = runsPlaces eM before.sacked.rows

/-- A state is `Listen` only where the one it was read from is, by the `match` that answered it. -/
macro "listens_by " read:ident : tactic => `(tactic|
  (intro is; subst is; split at $read:ident <;> first | assumption | cases Library.ok_inj $read))

theorem MarkKept.trans (h : MarkKept a b) (k : MarkKept b c) : MarkKept a c := fun marked =>
  have ⟨mark, ends, tos, listens⟩ := h marked
  have ⟨mark', ends', tos', listens'⟩ := k mark
  ⟨mark', ends.trans ends', tos.trans tos', listens' ∘ listens⟩

theorem MarkKept.same (mask : a.incarnation.cold_mask = b.incarnation.cold_mask)
    (ends : a.incarnation.ends = b.incarnation.ends) (tos : a.settings.tos = b.settings.tos := by rfl)
    (listens : a.incarnation.state = .Listen → b.incarnation.state = .Listen := by first | exact id | (intro h; cases h)) :
    MarkKept a b :=
  fun marked => ⟨by unfold Marked at *; rwa [mask] at marked, ends, tos, listens⟩

/-- What `PlainRow` reads. -/
def plainReads (row : conn.Conn B E) : conn.Ecn × conn.Ecn × conn.Ecn × Option U8 × conn.Reset :=
  (row.settings.offer_ecn, row.incarnation.ecn.enabled, row.incarnation.agreed.ecn, row.settings.hop_limit,
    row.reset)

theorem PlainKept.trans (h : PlainKept a b) (k : PlainKept b c) : PlainKept a c := h ∘ k

theorem PlainKept.same (reads : plainReads a = plainReads b) : PlainKept a b := fun plain => by
  simp only [plainReads, Prod.mk.injEq] at reads
  obtain ⟨offers, enabled, agreed, hop, reset⟩ := reads
  exact ⟨offers ▸ plain.offers, enabled ▸ plain.enabled, agreed ▸ plain.agreed, hop ▸ plain.lives,
    reset ▸ plain.reset⟩

theorem RowKept.trans (h : RowKept eM a b) (k : RowKept eM b c) : RowKept eM a c :=
  ⟨h.storage.trans k.storage, h.mark.trans k.mark, h.plain.trans k.plain, h.runs.trans k.runs⟩

theorem RowKept.same (storage : a.send_buffer.storage = b.send_buffer.storage)
    (mask : a.incarnation.cold_mask = b.incarnation.cold_mask) (ends : a.incarnation.ends = b.incarnation.ends)
    (tos : a.settings.tos = b.settings.tos := by rfl) (reads : plainReads a = plainReads b := by rfl)
    (listens : a.incarnation.state = .Listen → b.incarnation.state = .Listen := by first | exact id | (intro h; cases h))
    (runs : a.sacked.rows = b.sacked.rows := by rfl) :
    RowKept eM a b :=
  ⟨storage, .same mask ends tos listens, .same reads, congrArg _ runs⟩

/-- A row written from one that kept it, with the storage, the mark and the ends as they were. -/
theorem RowKept.written (h : RowKept eM b c) (storage : a.send_buffer.storage = b.send_buffer.storage)
    (mask : a.incarnation.cold_mask = b.incarnation.cold_mask) (ends : a.incarnation.ends = b.incarnation.ends)
    (tos : a.settings.tos = b.settings.tos := by rfl) (reads : plainReads a = plainReads b := by rfl)
    (listens : a.incarnation.state = .Listen → b.incarnation.state = .Listen := by first | exact id | (intro h; cases h))
    (runs : a.sacked.rows = b.sacked.rows := by rfl) :
    RowKept eM a c :=
  (RowKept.same storage mask ends tos reads listens runs).trans h

/-- A row kept from one written with the storage, the mark and the ends of `c`. -/
theorem RowKept.from_written (h : RowKept eM a b) (storage : b.send_buffer.storage = c.send_buffer.storage)
    (mask : b.incarnation.cold_mask = c.incarnation.cold_mask) (ends : b.incarnation.ends = c.incarnation.ends)
    (tos : b.settings.tos = c.settings.tos := by rfl) (reads : plainReads b = plainReads c := by rfl)
    (listens : b.incarnation.state = .Listen → c.incarnation.state = .Listen := by first | exact id | (intro h; cases h))
    (runs : b.sacked.rows = c.sacked.rows := by rfl) :
    RowKept eM a c := h.trans (.same storage mask ends tos reads listens runs)

/-- The mark is bit 2 of `cold_mask`. -/
theorem marked_iff : Marked a ↔ a.incarnation.cold_mask.bv.getLsbD 2 = true := by
  unfold Marked
  rw [show conn.COLD_DEFERRED.val = 2 ^ 2 by simp [conn.COLD_DEFERRED], Nat.and_two_pow, BitVec.getLsbD]
  show _ ↔ Nat.testBit a.incarnation.cold_mask.val 2 = true
  cases Nat.testBit a.incarnation.cold_mask.val 2 <;> simp

theorem MarkKept.bits
    (mask : a.incarnation.cold_mask.bv.getLsbD 2 = true → b.incarnation.cold_mask.bv.getLsbD 2 = true)
    (ends : a.incarnation.ends = b.incarnation.ends) (tos : a.settings.tos = b.settings.tos)
    (listens : a.incarnation.state = .Listen → b.incarnation.state = .Listen := by first | exact id | (intro h; cases h)) :
    MarkKept a b :=
  fun marked => ⟨marked_iff.mpr (mask (marked_iff.mp marked)), ends, tos, listens⟩

/-- A row whose mark was cleared. -/
theorem MarkKept.cleared (mask : a.incarnation.cold_mask.bv.getLsbD 2 = true → False) : MarkKept a b :=
  fun marked => (mask (marked_iff.mp marked)).elim

end TcpRowKept
