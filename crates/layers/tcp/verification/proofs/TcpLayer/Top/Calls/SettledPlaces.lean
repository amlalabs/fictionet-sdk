import TcpLayer.Effect.Tcp.SettleWritten
import TcpLayer.Lemmas.Start.ResetClosedInPlaceSpec
import TcpLayer.Lemmas.Start.RowPlaces
import TcpLayer.Top.Join.ResolutionHost.HostOpen

/-! # A settlement that comes without memory leaves each row the memory it has -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin
open TcpLayerTopStart (placesOf reset_closed_in_place_spec rowPlaces_of_none rowPlaces_of_read)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before after : Tcp M Bf Rn Rw Ow} {at_ i : Usize}
  {did : Bool} (laws : TcpStorageLaws mem)
include laws

private theorem flush_places (flush : Tcp.flush_row_reset mem before at_ = ok after) :
    RowsRel mem (fun _ old row => placesOf laws row = placesOf laws old) before after := by
  cases (TcpLayerFlushRowReset.flush_row_reset_effect mem before at_ after).mp flush with
  | vacant slot => exact .of_rows (fun _ _ => rfl) (laws.rows.2.2.2 _ _ _ slot)
  | quiet slot _ => exact .of_write laws slot rfl (fun _ _ => rfl) rfl
  | owed slot _ owe =>
    obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem owe
    exact .of_write laws slot rfl (fun _ _ => rfl) rfl

private theorem reset_places {row fresh : conn.Conn Bf Rn}
    (reset : conn.Conn.reset_closed_in_place mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok fresh) : placesOf laws fresh = placesOf laws row := by
  obtain ⟨_, _, _, _, _, _, _, _, _, receive, _, _, send, _, _, early, _, sacked, _⟩ :=
    reset_closed_in_place_spec _ _ _ _ row fresh reset
  simp only [placesOf, receive, send, early, sacked]

private theorem settled_places (run : Tcp.settle mem before at_ = ok (did, after)) :
    RowsRel mem (fun _ old row => placesOf laws row = placesOf laws old) before after := by
  rcases TcpEffect.Tcp.settle_written run with rfl | ⟨mid, _, _, flushed, select, wrote⟩
  · exact .of_rows (fun _ _ => rfl) rfl
  have moved : RowsRel mem (fun _ old row => placesOf laws row = placesOf laws old) before mid := by
    rcases flushed with rfl | flush
    · exact .of_rows (fun _ _ => rfl) rfl
    · exact flush_places laws flush
  refine moved.comp ?_ fun _ _ _ _ first second => Eq.trans second first
  rcases wrote with ⟨rfl, wrote⟩ | ⟨_, _, rfl, reset, wrote⟩
  · exact .of_rows (fun _ _ => rfl) (wrote.trans (laws.rows.2.2.2 _ _ _ select))
  · exact .of_write laws select wrote (fun _ _ => rfl) (reset_places laws reset)

/-- A settlement that comes without memory gives none to a row that has none. -/
theorem settle_bare (run : Tcp.settle mem before at_ = ok (did, after))
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    (bare : ¬ (rowPlaces mem before.rows i.val).HasMemory) : ¬ (rowPlaces mem after.rows i.val).HasMemory := by
  have rows := settled_places laws run
  obtain ⟨_ | row, _, read, _⟩ := laws.rows.1 after.rows i
  · rw [rowPlaces_of_none read]; simp [RowPlaces.HasMemory]
  · obtain ⟨old, prior, same⟩ := rows.back i row (slotSome_of_read laws (rows.count ▸ counted) read)
    rwa [rowPlaces_of_read laws read, same, ← rowPlaces_of_read laws prior.choose_spec.2.2]

#print axioms settle_bare

end TcpTop
