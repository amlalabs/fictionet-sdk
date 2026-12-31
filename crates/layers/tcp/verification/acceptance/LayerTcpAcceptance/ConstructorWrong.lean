import LayerTcpAcceptance.Constructor
import LayerTcpAcceptance.HeapStorage

/-! # Constructors that `GivesHosts` refuses

* `never_gives_refused`: false of a constructor that gives no host.
* `refuses_rows_refused`: false of one that gives none for a host with connections.
* `checks_nothing_refused`: false of one that gives a host with fewer rows than connections.
* `heap_taken`: `net`'s heap storage is taken; `few_not_taken`: one row for two connections is not. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

/-! ## An input that is taken, and one that is not -/

private theorem buffer_length : buffer4096.length = 4096 := by
  rw [← Slice.len_val, buffer4096_len]
  rfl

theorem heap_taken : Taken heapMem heapInit.config heapInit.arenas := by
  have fits : buffer4096.length ≤ Usize.max / 2 := by rw [buffer_length]; scalar_tac
  refine
    { rows := ⟨1#usize, heapArenas_count, by decide, fun i below => ?_⟩
      resets := ⟨owed4, rfl, ?_⟩ }
  · obtain rfl : i = 0#usize := UScalar.eq_of_val_eq (Nat.lt_one_iff.mp below)
    exact ⟨heapRow, heapArenas_row,
      { receive := ⟨buffer4096, rfl, fits⟩, send := ⟨buffer4096, rfl, fits⟩ }⟩
  · have four : owed4.length = 4 := by
      rw [Slice.length, owed4, Slice.from_val, List.length_replicate]
    rw [four]
    exact ⟨by decide, by decide, by scalar_tac⟩

/-- `heapInit` for two connections, on its one row. -/
def fewInit : TcpInit Unit (alloc.vec.Vec U8) (alloc.vec.Vec assemble.Run)
    (alloc.vec.Vec HeapRow) (alloc.vec.Vec Owed) :=
  { heapInit with config := { borrowConfig with connections := 2#usize } }

theorem few_not_taken : ¬ Taken heapMem fewInit.config fewInit.arenas := by
  intro taken
  obtain ⟨n, count, enough, -⟩ := taken.rows
  obtain rfl := Library.ok_inj (heapArenas_count.symm.trans count)
  exact absurd enough (by decide)

/-! ## Constructors that are refused -/

/-- Gives no host, whatever it is given. -/
def neverGives : Constructor := fun _ _ => ok none

theorem never_gives_refused : ¬ GivesHosts neverGives := by
  intro claim
  obtain ⟨o, made, gives⟩ := claim heapMem heap_laws heap_counts heapInit
  obtain rfl : none = o := Library.ok_inj made
  exact Bool.false_ne_true (gives.mpr heap_taken)

/-- The constructor, but no host is given that has a place for a connection. -/
def refusesRows : Constructor := fun mem c => do
  let n ← mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count c.arenas.rows
  if n = 0#usize then startTcp mem c else ok none

theorem refuses_rows_refused : ¬ GivesHosts refusesRows := by
  intro claim
  obtain ⟨o, made, gives⟩ := claim heapMem heap_laws heap_counts heapInit
  have refused : refusesRows heapMem heapInit = ok none := by
    show (heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count heapArenas.rows >>=
      fun n => if n = 0#usize then startTcp heapMem heapInit else ok none) = ok none
    rw [heapArenas_count, bind_tc_ok, ite_eq_right (by decide)]
  obtain rfl := Library.ok_inj (refused.symm.trans made)
  exact Bool.false_ne_true (gives.mpr heap_taken)

/-- Gives a host on whatever it is given, and checks nothing. -/
def checksNothing : Constructor := fun _ c =>
  ok (some { topHost with
    rows := c.arenas.rows, owed := c.arenas.owed, key := c.key, device_mtu := c.deviceMtu.val })

theorem checks_nothing_refused : ¬ GivesHosts checksNothing := by
  intro claim
  obtain ⟨o, made, gives⟩ := claim heapMem heap_laws heap_counts fewInit
  obtain rfl := Library.ok_inj made
  exact few_not_taken (gives.mp rfl)

end TcpLayerAcceptance
