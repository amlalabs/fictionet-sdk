import StackProofs.Lemmas.SameVec
import TcpLayer.Top.Calls.NewHost

/-! # TCP on the heap: when `Tcp::new` takes the rows -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open SameVec

set_option autoImplicit false

namespace StackEffect

/-- `Tcp::new` on `config.connections` rows, each on two buffers it takes, and on `config.resets` owed places
always answers: a host exactly when there is an owed place, and their count is not over half the address space. The
buffers are vectors, and the rows may be any table that reads as those rows. -/
theorem tcp_new_answers {M Rows : Type}
    {mem : memory.Memory M (alloc.vec.Vec U8) (alloc.vec.Vec assemble.Run) Rows (alloc.vec.Vec Owed)}
    (laws : TcpLayerTopInv.TcpStorageLaws mem) (counts : TcpTop.Counts mem)
    (byteRef : mem.coreconvertAsRefSelf_BufferSliceU8Inst = alloc.vec.Vec.Insts.CoreConvertAsRefSlice U8)
    (owedRef : mem.coreconvertAsRefSelf_OwedSliceOwedInst = alloc.vec.Vec.Insts.CoreConvertAsRefSlice Owed)
    {config : memory.Config} {rows : Rows} {table : List (conn.Conn (alloc.vec.Vec U8) (alloc.vec.Vec assemble.Run))}
    (each : ∀ row ∈ table, row.recv_buffer.storage.slice.length ≤ Usize.max / 2 ∧
      row.send_buffer.storage.slice.length ≤ Usize.max / 2) (length : table.length = config.connections.val)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows = ok config.connections)
    (read : ∀ i, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i = ok table[i.val]?)
    (key : Std.Array U8 32#usize) :
    ∃ made, Tcp.new mem config { rows, owed := same NO_RESET config.resets } key = ok made ∧
      (made.isSome ↔ config.resets.val ≠ 0 ∧ config.resets.val ≤ Usize.max / 2) ∧
      ∀ s, made = some s → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok config.connections := by
  have places := same_length NO_RESET config.resets
  have fits : TcpTop.Fits mem config { rows, owed := same NO_RESET config.resets } ↔
      config.resets.val ≠ 0 ∧ config.resets.val ≤ Usize.max / 2 := by
    constructor
    · intro fits
      obtain ⟨-, some_owed, half⟩ := fits.owed (same NO_RESET config.resets).slice (by rw [owedRef]; rfl)
      omega
    · rintro ⟨some_owed, half⟩
      refine
        { places := fun n is => ?_, owed := fun o is => ?_, populated := fun n is i below => ?_
          rows := fun _ _ i _ row is => ?_ }
      · rw [Library.ok_inj (counted.symm.trans is)]
      · rw [owedRef] at is
        obtain rfl : (same NO_RESET config.resets).slice = o := Library.ok_inj is
        omega
      · rw [← Library.ok_inj (counted.symm.trans is)] at below
        exact ⟨_, (read i).trans (congrArg ok (List.getElem?_eq_getElem (length ▸ below)))⟩
      · have ⟨receive, send⟩ := each row (List.mem_of_getElem? (Library.ok_inj ((read i).symm.trans is)))
        refine { receive := fun b is => ?_, send := fun b is => ?_ } <;> rw [byteRef] at is
        · exact Library.ok_inj is ▸ receive
        · exact Library.ok_inj is ▸ send
  by_cases takes : TcpTop.Fits mem config { rows, owed := same NO_RESET config.resets }
  · obtain ⟨host, run, new⟩ := TcpTop.new_host laws counts takes key
    exact ⟨some host, run, ⟨fun _ => fits.mp takes, fun _ => rfl⟩, by rintro _ ⟨⟩; exact new.count.trans counted⟩
  · exact ⟨none, TcpTop.new_refuses laws counts takes key, by simpa using fun some_owed half => takes (fits.mpr ⟨some_owed, half⟩),
      nofun⟩

end StackEffect
