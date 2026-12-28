import UdpLayer.Inv.Sim
import UdpLayer.Inv.SocketWaits
import UdpLayer.Top.EachSocket

/-! Readback for updates that keep every socket's send queue, or what its
datagrams wait for. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

def SameSendQueues (mem : memory.Memory X M P R AD) (before after : R) : Prop :=
  ∀ i, (mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i = ok none ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok none) ∨
    ∃ old new, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i = ok (some old) ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok (some new) ∧
      new.tx = old.tx

theorem SameSendQueues.refl (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (table : R) : SameSendQueues mem table table := by
  intro i
  obtain ⟨slot, _, read⟩ := rows.law.agree table i
  cases slot with
  | none => exact Or.inl ⟨read.row, read.row⟩
  | some sock => exact Or.inr ⟨sock, sock, read.row, read.row, rfl⟩

theorem SameSendQueues.of_row_eq (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {before after : R}
    (sameRows : ∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i =
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i) :
    SameSendQueues mem before after := by
  intro i
  rcases SameSendQueues.refl rows before i with ⟨read, _⟩ | ⟨old, _, read, _, _⟩
  · exact .inl ⟨read, (sameRows i).trans read⟩
  · exact .inr ⟨old, old, read, (sameRows i).trans read, rfl⟩

theorem SameSendQueues.write (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {table : R} {hd : Usize} {old new : Socket M P} {put : Option (Socket M P) → R}
    (readOld : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table hd = ok (some old))
    (edit : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut table hd = ok (some old, put))
    (tx : new.tx = old.tx) :
    SameSendQueues mem table (put (some new)) := by
  have read := (rows.law.write table hd old put edit new).2
  intro i
  by_cases selected : i = hd
  · subst i
    exact .inr ⟨old, new, readOld, by rw [read, ite_eq_left rfl], tx⟩
  · rcases SameSendQueues.refl rows table i with ⟨before, after⟩ | ⟨before, after, readBefore, readAfter, tx⟩
    · exact .inl ⟨before, by rw [read, ite_eq_right selected, after]⟩
    · exact .inr ⟨before, after, readBefore, by rw [read, ite_eq_right selected, readAfter], tx⟩

/-- Each of the first `n` rows of `after` holds a socket exactly where `before`
does, its queued datagrams waiting for the same lookups. -/
def SameWaits (mem : memory.Memory X M P R AD) (before after : R) (n : Usize) : Prop :=
  ∀ i, i.val < n.val → (mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i = ok none ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok none) ∨
    ∃ old new, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i = ok (some old) ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok (some new) ∧
      ∀ packets, SocketWaits mem old.tx packets → SocketWaits mem new.tx packets

theorem SameSendQueues.waits {before after : R} (h : SameSendQueues mem before after) (n : Usize) :
    SameWaits mem before after n := by
  intro i _
  rcases h i with h | ⟨old, new, r0, r1, tx⟩
  · exact .inl h
  · exact .inr ⟨old, new, r0, r1, fun _ w => tx ▸ w⟩

/-- A step on each socket that keeps its send queue, seen at every row. -/
theorem EachSocket.sendQueues {E : Socket M P → Socket M P → Prop} {before after : R} {n : Usize}
    (h : EachSocket mem E before after n) (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count before = ok n) (tx : ∀ new old, E new old → new.tx = old.tx) :
    SameSendQueues mem before after := by
  intro i
  by_cases inside : i.val < n.val
  · exact (h.row i inside).imp id fun ⟨old, new, r0, r1, edited⟩ => ⟨old, new, r0, r1, tx new old edited⟩
  · have past := Nat.le_of_not_lt inside
    exact .inl ⟨rows.past before n i count past, rows.past after n i (h.count.trans count) past⟩

/-- A step on each socket that keeps its send queue. -/
theorem EachSocket.waits {E : Socket M P → Socket M P → Prop} {before after : R} {n : Usize}
    (h : EachSocket mem E before after n) (tx : ∀ new old, E new old → new.tx = old.tx) :
    SameWaits mem before after n := fun i inside =>
  (h.row i inside).imp id fun ⟨old, new, r0, r1, edited⟩ => ⟨old, new, r0, r1, fun _ w => tx new old edited ▸ w⟩

theorem SameWaits.trans {a b c : R} {n : Usize} (h1 : SameWaits mem a b n) (h2 : SameWaits mem b c n) :
    SameWaits mem a c n := by
  intro i inside
  rcases h1 i inside with ⟨a0, b0⟩ | ⟨x, y, ax, by', first⟩
  · rcases h2 i inside with ⟨_, c0⟩ | ⟨y', _, by'', _, _⟩
    · exact .inl ⟨a0, c0⟩
    · rw [b0, Result.ok.injEq] at by''; cases by''
  · rcases h2 i inside with ⟨b0, _⟩ | ⟨y', z, by'', cz, second⟩
    · rw [by', Result.ok.injEq] at b0; cases b0
    · rw [by', Result.ok.injEq, Option.some.injEq] at by''
      subst by''
      exact .inr ⟨x, z, ax, cz, fun packets w => second packets (first packets w)⟩

end UdpLayerSim
