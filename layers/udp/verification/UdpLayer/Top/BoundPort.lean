import StorageLaws
import UdpLayer.Effect.BindAt
import UdpLayer.Effect.CheckSource
import UdpLayer.Effect.SocketBind

/-! # The port a taken bind answers, and the socket it leaves -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open fictionet_interface_datagrams_with_ports UdpLayerSim

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD) {before after : Udp X M P R AD}
  {slot : Usize} {request : BindRequest} {port : ReceivePort}

/-- A row that took a bind is on the port and the address the bind named, and its port is not 0. -/
private theorem row_bound (wrote : BindRowRun mem before slot request (.Bound port) after) :
    port.port ≠ 0#u16 ∧ port.port = request.port ∧ port.address = request.address ∧
      (Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst →
        ∃ row, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after.rows slot = ok (some row) ∧
          row.port = request.port ∧ row.address = request.address) := by
  cases wrote with
  | wrote place bind check =>
    have nonzero : request.port ≠ 0#u16 := fun zero => by cases (socket_bind_zero zero bind).1
    obtain ⟨same, rfl⟩ := Prod.mk.inj (Library.ok_inj (bind.symm.trans (socket_bind_bound _ _ _ _ _ request nonzero)))
    cases same
    obtain ⟨onPort, onAddress⟩ := socket_check_source_keeps_name check
    exact ⟨nonzero, rfl, rfl, fun rows => ⟨_, by simpa using (rows.2.1 _ _ _ _ place _).2 slot, onPort, onAddress⟩⟩

/-- The port a bind answers is not 0, and it is the one asked for when one was. Its address is the one asked for. -/
theorem bind_at_port (ran : Udp.bind_at mem before slot request = ok (.Bound port, after)) :
    port.port ≠ 0#u16 ∧ (request.port ≠ 0#u16 → port.port = request.port) ∧ port.address = request.address := by
  cases (bind_at_effect mem _ _ _ _ _).mp ran with
  | named _ _ _ _ _ write =>
    obtain ⟨nonzero, same, address, -⟩ := row_bound mem write
    exact ⟨nonzero, fun _ => same, address⟩
  | drawn _ _ _ zero _ _ write =>
    obtain ⟨nonzero, -, address, -⟩ := row_bound mem write
    exact ⟨nonzero, fun named => absurd zero named, address⟩

/-- After a bind that was taken, the socket is on the port the bind answered and on the address asked for. -/
theorem bind_at_leaves (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (ran : Udp.bind_at mem before slot request = ok (.Bound port, after)) :
    ∃ row, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after.rows slot = ok (some row) ∧
      row.port = port.port ∧ row.address = request.address := by
  cases (bind_at_effect mem _ _ _ _ _).mp ran with
  | named _ _ _ _ _ write | drawn _ _ _ _ _ _ write =>
    obtain ⟨-, same, -, leaves⟩ := row_bound mem write
    obtain ⟨row, read, onPort, onAddress⟩ := leaves rows
    exact ⟨row, read, onPort.trans same.symm, onAddress⟩

#print axioms bind_at_port
#print axioms bind_at_leaves

end UdpLayerTop
