import UdpLayer.Effect.SocketClose
import UdpLayer.Top.QueuesFit

/-! # A row that is not bound, on queues of the sizes a configuration asks for -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {M P : Type} (refM : core.convert.AsRef M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))

/-- `row` has no port, no address and no peer, no datagram waits, and both queues are empty; the queues have the
sizes in `config`. -/
structure UnboundRow (config : memory.Config) (row : Socket M P) : Prop where
  unbound : row = { UdpQueue.closed row with waiting := 0#usize, tx := UdpQueue.cleared row.tx }
  queues : ∃ limit slices, QueuesFit refM refP row config.entries.val config.payload_bytes.val limit slices

variable {refM refP} in
theorem UnboundRow.off {config : memory.Config} {row : Socket M P} (fresh : UnboundRow refM refP config row) :
    row.port = 0#u16 ∧ row.bootstrap = .Off := by
  rw [fresh.unbound]
  exact ⟨rfl, rfl⟩

variable {refM refP} in
theorem UnboundRow.nameless {config : memory.Config} {row : Socket M P} (fresh : UnboundRow refM refP config row) :
    row.address = none ∧ row.port = 0#u16 := by
  rw [fresh.unbound]
  exact ⟨rfl, rfl⟩

variable {refM refP} in
theorem UnboundRow.idle {config : memory.Config} {row : Socket M P} (fresh : UnboundRow refM refP config row) :
    row.waiting = 0#usize ∧ row.tx.len = 0#usize := by
  rw [fresh.unbound]
  exact ⟨rfl, rfl⟩

end UdpLayerSim
