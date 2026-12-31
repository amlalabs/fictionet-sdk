import RfcFormTcpRowPlaces
import TcpLayer.Effect.Tcp.HasMemory
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowDefs.SlotWf

/-! # The memory of a row, as the text reads it (`rowPlaces`) -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv
open TcpProtoSpec.HostCalls (MemoryHas RowHas RowPlaces nameRow rowPlaces tcpNameId)

set_option autoImplicit false

namespace TcpLayerTopStart

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)

/-- The size of the memory of `row`. -/
noncomputable def placesOf (row : conn.Conn Bf Rn) : RowPlaces where
  receive_bytes := Slice.len ((bufLaw laws).view row.recv_buffer.storage)
  send_bytes := Slice.len ((bufLaw laws).view row.send_buffer.storage)
  early_runs := Slice.len ((runsLaw laws).view row.early.rows)
  runs := Slice.len ((runsLaw laws).view row.sacked.rows)

theorem memoryHas_placesOf (row : conn.Conn Bf Rn) :
    MemoryHas mem row.recv_buffer.storage row.send_buffer.storage row.early.rows row.sacked.rows (placesOf laws row) :=
  ⟨⟨_, (bufLaw laws).as_ref _, rfl⟩, ⟨_, (bufLaw laws).as_ref _, rfl⟩, ⟨_, (runsLaw laws).as_ref _, rfl⟩,
    _, (runsLaw laws).as_ref _, rfl⟩

/-- A row has memory of one size only. -/
theorem _root_.TcpProtoSpec.HostCalls.MemoryHas.eq_placesOf {row : conn.Conn Bf Rn} {places : RowPlaces}
    (has : MemoryHas mem row.recv_buffer.storage row.send_buffer.storage row.early.rows row.sacked.rows places) :
    places = placesOf laws row := by
  obtain ⟨⟨_, receive, a⟩, ⟨_, send, b⟩, ⟨_, early, c⟩, _, scoreboard, d⟩ := has
  cases Library.ok_inj (((bufLaw laws).as_ref _).symm.trans receive)
  cases Library.ok_inj (((bufLaw laws).as_ref _).symm.trans send)
  cases Library.ok_inj (((runsLaw laws).as_ref _).symm.trans early)
  cases Library.ok_inj (((runsLaw laws).as_ref _).symm.trans scoreboard)
  rw [placesOf, a, b, c, d]

include laws in
/-- `Tcp::has_memory` returns. -/
theorem _root_.TcpEffect.Tcp.has_memory_returns (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) :
    ∃ filled, Tcp.has_memory mem s at_ = ok filled := by
  obtain ⟨_ | row, _, read, -⟩ := laws.rows.1 s.rows at_
  · exact ⟨_, TcpEffect.Tcp.has_memory_none read⟩
  · exact (TcpEffect.Tcp.has_memory_some read (memoryHas_placesOf laws row)).imp fun _ => And.left

/-- `rowPlaces` is the size of the row's memory. -/
theorem rowPlaces_of_read {t : Rw} {i : Usize} {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t i = ok (some row)) :
    rowPlaces mem t i.val = placesOf laws row := by
  have known : ∃ places, RowHas mem t i.val places :=
    ⟨placesOf laws row, i, row, rfl, read, memoryHas_placesOf laws row⟩
  rw [rowPlaces, dite_eq_left known]
  obtain ⟨at_, other, same, found, has⟩ := Classical.choose_spec known
  obtain rfl := UScalar.eq_of_val_eq same
  cases Library.ok_inj (read.symm.trans found)
  exact has.eq_placesOf laws

/-- A place without a row has no memory. -/
theorem rowPlaces_of_none {t : Rw} {i : Usize}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t i = ok none) :
    rowPlaces mem t i.val = ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ := by
  refine dite_eq_right ?_
  rintro ⟨_, at_, _, same, found, -⟩
  obtain rfl := UScalar.eq_of_val_eq same
  cases Library.ok_inj (read.symm.trans found)

/-- A well-formed slot has the memory its configuration says. -/
theorem _root_.TcpLayerTopInv.RowSlotWfWith.places {laws : TcpStorageLaws mem} {places : RowPlaces} {matched : Prop}
    {row : conn.Conn Bf Rn} (wf : RowSlotWfWith laws places matched row) : places = placesOf laws row := by
  have same {T : Type} {b : Slice T} {n : Usize} (length : b.length = n.val) : n = Slice.len b :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val, length])
  rw [placesOf, ← same wf.recv_storage, ← same wf.send_storage, ← same wf.early_rows, ← same wf.sacked_rows]

end TcpLayerTopStart

namespace TcpLayerTopJoin

theorem tcpNameId_row (given : fictionet_interface_streams.tcp.TcpName) :
    nameRow (tcpNameId given) = given.row.val := by
  have small : given.generation.val < 2 ^ 64 := given.generation.hBounds
  unfold nameRow tcpNameId
  omega

theorem slotRecordId_row {Bf Rn : Type} (i : Usize) (row : conn.Conn Bf Rn) : nameRow (slotRecordId i row) = i.val :=
  tcpNameId_row ⟨i, row.generation⟩

end TcpLayerTopJoin
