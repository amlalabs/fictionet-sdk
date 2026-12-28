import TcpLayer.Top.Join.ResolutionHost.CallRows
import TcpLayer.Top.Join.ResolutionHost.OpenWaiter
import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Effect.Tcp.ResetsFirst
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.HostOpenActive
import TcpLayer.Effect.Tcp.HostOpenPassive

/-! # Passive OPEN takes its place or keeps the rows -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem rowsKept_flush_row_reset (laws : TcpStorageLaws mem) {s s1 : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    (flush : Tcp.flush_row_reset mem s at_ = ok s1) :
    RowsKept mem s s1 ∧ s1.generation = s.generation ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := by
  cases (TcpLayerFlushRowReset.flush_row_reset_effect mem s at_ s1).mp flush with
  | vacant slot => exact ⟨.of_vacant laws slot rfl, rfl, congrArg _ (laws.rows.2.2.2 _ _ _ slot)⟩
  | quiet slot _ => exact ⟨.of_same_back laws slot rfl, rfl, (laws.rows.2.1 _ _ _ _ slot _).1⟩
  | owed slot _ owe =>
    obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem owe
    exact ⟨.of_write laws slot rfl (.of_waiter (by keeps_row)), rfl, (laws.rows.2.1 _ _ _ _ slot _).1⟩

theorem rowsKept_flush_resets_first (laws : TcpStorageLaws mem) {s s1 : Tcp M Bf Rn Rw Ow} {at_ : Usize} {ends : conn.Ends}
    (flush : Tcp.flush_resets_first mem s at_ ends = ok s1) :
    RowsKept mem s s1 ∧ s1.generation = s.generation ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows :=
  TcpEffect.flush_resets_first_induct (P := fun s1 => RowsKept mem s s1 ∧ s1.generation = s.generation ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows) flush
    (fun one ⟨kept, generation, count⟩ =>
      have ⟨kept', generation', count'⟩ := rowsKept_flush_row_reset laws one
      ⟨kept.trans kept', generation'.trans generation, count'.trans count⟩) ⟨.refl s, rfl, rfl⟩

/-- `Tcp::flush_row_reset` changes no other place. -/
theorem flush_row_reset_elsewhere (laws : TcpStorageLaws mem) {s s1 : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    (flush : Tcp.flush_row_reset mem s at_ = ok s1) :
    ∀ i row, i ≠ at_ → (SlotSome mem s1 i row ↔ SlotSome mem s i row) := by
  cases (TcpLayerFlushRowReset.flush_row_reset_effect mem s at_ s1).mp flush with
  | vacant slot => exact fun _ _ _ => by simp only [SlotSome, laws.rows.2.2.2 _ _ _ slot]
  | quiet slot _ => exact (slot_write laws slot rfl).1
  | owed slot _ owe =>
    obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem owe
    exact (slot_write laws slot rfl).1

theorem waiter_flush_row_reset (laws : TcpStorageLaws mem) {s s1 : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    (flush : Tcp.flush_row_reset mem s at_ = ok s1) : WaiterKept mem s s1 :=
  .of_rowsKept (rowsKept_flush_row_reset laws flush).1

/-- The row an OPEN took, in the next generation of the host. -/
theorem CallRows.of_open (laws : TcpStorageLaws mem) {s s1 after : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {g : U64} {call answer} {old row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (flushed : RowsKept mem s s1 ∧ s1.generation = s.generation ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows) (next : s1.generation + 1#u64 = ok g)
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s1.rows at_ =
      ok (some old, back))
    (written : after.rows = back (some row)) (holder : TcpEffect.waiter row = (g.val, 0#u128, false))
    (listening : TcpEffect.ListenEmpty row) (front : row.recv_buffer.start = 0#usize)
    (answered : answer = .Named { row := at_, generation := g })
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n) :
    CallRows mem s after call answer := by
  obtain ⟨kept, generation, count⟩ := flushed
  obtain ⟨_, _, read, edit⟩ := laws.rows.1 s1.rows at_
  obtain rfl := congrArg Prod.fst (Library.ok_inj (edit.symm.trans select))
  have mid := slotSome_of_read laws (counted.imp fun _ => count.trans) read
  refine .opened answered ?_ ((kept.but at_).trans (.of_write laws select written))
    ((slot_write laws select written).2.2 _ mid).2 holder listening front
  have grown := TcpLayerScoreboard.add_ok _ _ _ next
  rw [generation] at grown
  exact grown

theorem callRows_host_open_passive (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {at_ : Usize} {port : U16} {bound : fictionet_interface_streams.tcp.TcpBound}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer} {call}
    (run : Tcp.host_open_passive mem s at_ port bound = ok (x, s')) : CallRows mem s s' call x := by
  cases (TcpLayerHostOpenPassive.host_open_passive_effect mem s at_ port bound x s').mp run with
  | vacant | refused | busy => exact .of_rowsKept (.refl s) (fun _ _ named => by cases named) fun _ _ taken => by cases taken
  | gone _ _ _ flush _ slot =>
    exact .of_rowsKept ((rowsKept_flush_row_reset laws flush).1.trans (.of_vacant laws slot rfl))
      (fun _ _ named => by cases named) fun _ _ taken => by cases taken
  | opened _ _ _ flush next slot _ opened =>
    exact .of_open laws (rowsKept_flush_row_reset laws flush) next slot rfl ((TcpEffect.open_passive_waiter opened).2 rfl)
      (TcpEffect.open_passive_listening opened).1 (TcpEffect.open_passive_listening opened).2 rfl counted
  | failed _ _ _ flush _ slot _ failed _ =>
    have same := (TcpEffect.open_passive_waiter failed).1 _ rfl
    exact .of_rowsKept ((rowsKept_flush_row_reset laws flush).1.trans
      (.of_write laws slot rfl (.of_waiter (TcpEffect.Keeps.of_eq same))))
      (fun _ _ named => by cases named) fun _ _ taken => by cases taken

end TcpLayerTopJoin
