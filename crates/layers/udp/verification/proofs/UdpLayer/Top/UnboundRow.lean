import UdpLayer.Effect.SocketClose
import UdpLayer.Top.QueuesFit

/-! # A row that is not bound, on queues of a size -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {M P : Type} (refM : core.convert.AsRef M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))

/-- `row` has no port, no address and no peer, no datagram waits, and both queues are empty; the queues have the
sizes `sizes`. -/
structure UnboundRow (sizes : memory.QueueSizes) (row : Socket M P) : Prop where
  unbound : row = { UdpQueue.closed row with waiting := 0#usize, tx := UdpQueue.cleared row.tx }
  queues : ∃ limit slices, QueuesFit refM refP row sizes.entries.val sizes.payload_bytes.val limit slices

variable {refM refP} in
theorem UnboundRow.off {sizes : memory.QueueSizes} {row : Socket M P} (fresh : UnboundRow refM refP sizes row) :
    row.port = 0#u16 ∧ row.bootstrap = .Off := by
  rw [fresh.unbound]
  exact ⟨rfl, rfl⟩

variable {refM refP} in
theorem UnboundRow.nameless {sizes : memory.QueueSizes} {row : Socket M P} (fresh : UnboundRow refM refP sizes row) :
    row.address = none ∧ row.port = 0#u16 := by
  rw [fresh.unbound]
  exact ⟨rfl, rfl⟩

variable {refM refP} in
theorem UnboundRow.idle {sizes : memory.QueueSizes} {row : Socket M P} (fresh : UnboundRow refM refP sizes row) :
    row.waiting = 0#usize ∧ row.tx.len = 0#usize := by
  rw [fresh.unbound]
  exact ⟨rfl, rfl⟩

end UdpLayerSim
