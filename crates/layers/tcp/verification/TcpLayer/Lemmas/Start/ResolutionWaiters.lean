import TcpLayer.Effect.Tcp.New
import TcpLayer.Lemmas.Start.ResetClosedInPlaceSpec
import TcpLayer.Top.CallForm.TopRel
import TcpLayer.Effect.Tcp.SetDeviceMtu

/-! The TCP constructor clears the resolution marker and the generation of every seated row. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- The constructor's rows are the arena's, each reset in place. -/
theorem new_rows
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {config : memory.Config} {arenas : memory.Arenas M Bf Rn Rw Ow}
    {key : Std.Array U8 32#usize} {s : Tcp M Bf Rn Rw Ow}
    (start : Tcp.new mem config arenas key = ok (some s)) {i : Usize} {row : conn.Conn Bf Rn}
    (present : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row)) :
    ∃ original,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row arenas.rows i = ok (some original) ∧
      conn.Conn.reset_closed_in_place mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst original = ok row := by
  obtain ⟨-, -, ⟨count, counted, -⟩, -, -, ⟨table, reset, rfl⟩⟩ := (TcpEffect.Tcp.new_some _ _ _ _ _).mp start
  obtain ⟨countRead, seated⟩ := TcpLayerTopStart.reset_rows_spec rows counted reset
  by_cases inside : i.val < count.val
  · exact seated i inside row present
  · have empty := rows.2.2.1 table count i countRead (Nat.le_of_not_gt inside)
    rw [empty] at present
    cases Library.ok_inj present

/-- Every present row has no waiter and no generation after the constructor's
in-place reset pass. This uses the row storage law only. -/
theorem RowsUntagged.of_new
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {config : memory.Config} {arenas : memory.Arenas M Bf Rn Rw Ow}
    {key : Std.Array U8 32#usize} {s : Tcp M Bf Rn Rw Ow}
    (start : Tcp.new mem config arenas key = ok (some s)) : RowsUntagged mem s.rows := by
  intro i row present
  obtain ⟨original, _, cleared⟩ := new_rows rows start present
  have fields := TcpLayerTopStart.reset_closed_in_place_spec _ _ _ _ original row cleared
  have generation : row.generation = 0#u64 ∧ row.orphaned = false := by
    rw [conn.Conn.reset_closed_in_place_eq] at cleared
    iterate 6 (obtain ⟨_, _, cleared⟩ := Library.bind_ok_inv cleared)
    obtain rfl := Library.ok_inj cleared
    exact ⟨rfl, rfl⟩
  exact ⟨by tauto, generation⟩

theorem RowsUntagged.on_device {s next : Tcp M Bf Rn Rw Ow} {mtu : U32}
    (untagged : RowsUntagged mem s.rows) (run : Tcp.set_device_mtu mem s mtu = ok next) :
    RowsUntagged mem next.rows := by
  rw [TcpEffect.Tcp.set_device_mtu_eq] at run
  obtain rfl := Library.ok_inj run
  exact untagged

#print axioms RowsUntagged.of_new
#print axioms RowsUntagged.on_device

end TcpLayerTop
