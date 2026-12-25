import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeReread
import StackProofs.Top.Glue.PollUdpConfiguredSizeStep
import UdpLayer.Lemmas.Sim.BindFrame

/-! # The receive queues over a bind

A bind writes the port, the address and the send queue of one row. Every receive queue stays. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
local notation "RowsInst" => mem.fictionet_corelayerRowsSelf_RowsSocketInst

theorem udpBindRow_queue (storage : UdpStorageLaws mem) {before after : Udp UM U P Rows Addr} {slot : Usize}
    {request : fictionet_interface_datagrams_with_ports.BindRequest}
    {outcome : fictionet_interface_datagrams_with_ports.BindOutcome} {row : Socket U P}
    (run : BindRowRun mem before slot request outcome after)
    (read : (RowsInst).row before.rows slot = ok (some row)) :
    ∃ next, (RowsInst).row after.rows slot = ok (some next) ∧ UdpRxGrown mem row.rx next.rx := by
  obtain ⟨_, _, read', mutable⟩ := storage.rows.1 before.rows slot
  cases Library.ok_inj (read.symm.trans read')
  cases run with
  | missing none_ => cases (Prod.mk.inj (Library.ok_inj (mutable.symm.trans none_))).1
  | @wrote _ sock bound checked _ write bind check =>
    obtain ⟨is, rfl⟩ := Prod.mk.inj (Library.ok_inj (mutable.symm.trans write))
    cases is
    have rx : bound.rx = row.rx := by
      by_cases zero : request.port = 0#u16
      · rw [(socket_bind_zero zero bind).2]
      · rw [← (Prod.mk.inj (Library.ok_inj ((socket_bind_bound _ _ _ _ row request zero).symm.trans bind))).2]
    exact ⟨checked, ((storage.rows.2.1 _ _ _ _ mutable checked).2 slot).trans (ite_eq_left rfl),
      rx ▸ (udpCheckSource_aged storage check).1.rx⟩

theorem udpBindAt_queues (storage : UdpStorageLaws mem) {before after : Udp UM U P Rows Addr} {slot : Usize}
    {request : fictionet_interface_datagrams_with_ports.BindRequest}
    {outcome : fictionet_interface_datagrams_with_ports.BindOutcome}
    (run : Udp.bind_at mem before slot request = ok (outcome, after)) (j : Usize) (row : Socket U P)
    (read : (RowsInst).row before.rows j = ok (some row)) :
    ∃ next, (RowsInst).row after.rows j = ok (some next) ∧ UdpRxGrown mem row.rx next.rx := by
  by_cases is : j = slot
  · subst is
    cases (bind_at_effect mem _ _ _ _ _).mp run with
    | invalid | missing | occupied | noPort | inUse => exact ⟨row, read, .refl _⟩
    | named _ _ _ _ _ write => exact udpBindRow_queue storage write read
    | drawn _ _ _ _ _ _ write => exact udpBindRow_queue storage (before := drewPort before) write read
  · exact ⟨row, ((bind_at_frame (udpRowsOkOfLawful storage.rows) run).others j is).trans read, .refl _⟩

end StackGlue.Poll
