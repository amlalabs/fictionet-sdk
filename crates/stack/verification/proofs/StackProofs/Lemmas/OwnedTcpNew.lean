import StackProofs.Lemmas.SameVec
import StackProofs.Lemmas.StackStorageSliceVec
import TcpLayer.Top.Calls.ClosedWithFlight
import TcpLayer.Top.Calls.NewHost

/-! # TCP on the heap: a new row, and when `Tcp::new` takes the rows -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open StackEffect.StorageSliceVec SameVec

set_option autoImplicit false

namespace StackEffect

/-- A TCP row on the heap. -/
abbrev VecTcpRow := conn.Conn (alloc.vec.Vec U8) (alloc.vec.Vec assemble.Run)

/-- A row lies on fresh buffers of the sizes `config` gives. -/
def OnFresh (config : memory.Config) (row : VecTcpRow) : Prop :=
  TcpEffect.RowOn (same 0#u8 config.receive_bytes) (same 0#u8 config.send_bytes)
    (same assemble.Run.EMPTY config.early_runs) (same assemble.Run.EMPTY config.runs) row

/-- New rows and owed places of `config`'s sizes are what `Tcp::new` asks for exactly when neither buffer, nor the
count of owed places, is over half the address space, and there is an owed place. -/
theorem vec_tcp_fits {config : memory.Config} {row : VecTcpRow} (fresh : OnFresh config row) :
    TcpTop.Fits vecTcpMemory config
        { rows := same row config.connections, owed := same NO_RESET config.resets } ↔
      config.receive_bytes.val ≤ Usize.max / 2 ∧ config.send_bytes.val ≤ Usize.max / 2 ∧
        config.resets.val ≠ 0 ∧ config.resets.val ≤ Usize.max / 2 := by
  have places := same_length NO_RESET config.resets
  constructor
  · intro fits
    obtain ⟨-, some_owed, half⟩ := fits.owed (same NO_RESET config.resets).slice rfl
    exact ⟨fits.receive_bytes, fits.send_bytes, by omega, by omega⟩
  · rintro ⟨receive, send, some_owed, half⟩
    refine
      { receive_bytes := receive, send_bytes := send
        places := fun n counted => ?_, owed := fun o read => ?_,
        populated := fun n counted i below => ?_,
        rows := fun _ _ i _ row' read => ?_ }
    · obtain rfl := Library.ok_inj ((vec_count (same row config.connections)).symm.trans counted)
      rw [same_len]
    · obtain rfl : (same NO_RESET config.resets).slice = o := Library.ok_inj read
      omega
    · obtain rfl := Library.ok_inj ((vec_count (same row config.connections)).symm.trans counted)
      rw [same_len] at below
      exact ⟨row, by
        change (vecRows VecTcpRow).row (same row config.connections) i = ok (some row)
        rw [vec_row, same_val, List.getElem?_replicate, ite_eq_left below]⟩
    · obtain rfl : row' = row := same_row read
      refine
        { receive := fun b read => ?_, send := fun b read => ?_
          early := fun r read => ?_, sacked := fun r read => ?_ }
      · rw [fresh.receive] at read
        obtain rfl := Library.ok_inj read
        exact same_length _ _
      · rw [fresh.send] at read
        obtain rfl := Library.ok_inj read
        exact same_length _ _
      · rw [fresh.early] at read
        obtain rfl := Library.ok_inj read
        rw [same_length]
      · rw [fresh.sacked] at read
        obtain rfl := Library.ok_inj read
        rw [same_length]

/-- `Tcp::new` on `config.connections` new rows and `config.resets` owed places always answers: a host exactly
when neither buffer, nor the count of owed places, is over half the address space, and there is an owed
place. -/
theorem vec_tcp_new_answers {config : memory.Config} {row : VecTcpRow} (fresh : OnFresh config row)
    (key : Std.Array U8 32#usize) :
    ∃ made, Tcp.new vecTcpMemory config
        { rows := same row config.connections, owed := same NO_RESET config.resets } key = ok made ∧
      (made.isSome ↔ config.receive_bytes.val ≤ Usize.max / 2 ∧ config.send_bytes.val ≤ Usize.max / 2 ∧
        config.resets.val ≠ 0 ∧ config.resets.val ≤ Usize.max / 2) ∧
      ∀ s, made = some s → s.rows.slice.len = config.connections := by
  by_cases fits : TcpTop.Fits vecTcpMemory config
      { rows := same row config.connections, owed := same NO_RESET config.resets }
  swap
  · exact ⟨none, TcpTop.new_refuses vecTcpStorageLaws TcpTop.vecs_count fits key,
      by simpa using fun h => fits ((vec_tcp_fits fresh).mpr h), nofun⟩
  obtain ⟨host, run, new⟩ := TcpTop.new_host vecTcpStorageLaws TcpTop.vecs_count fits key
  refine ⟨some host, run, ⟨fun _ => (vec_tcp_fits fresh).mp fits, fun _ => rfl⟩, ?_⟩
  rintro _ ⟨⟩
  have count := (vec_count host.rows).symm.trans (new.count.trans (vec_count _))
  rw [Library.ok_inj count, same_len]

end StackEffect
