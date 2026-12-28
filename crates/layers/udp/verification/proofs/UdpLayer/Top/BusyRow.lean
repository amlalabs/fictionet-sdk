import FictionetLayerUdp

/-! # Rows whose sockets hold datagrams to send -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- Row `i`, one of the first `n` of the rows `t`, holds `sock`, whose send
queue is not empty. -/
structure BusyRow (t : R) (n i : Usize) (sock : Socket M P) : Prop where
  /-- The row is one of the first `n`. -/
  lt : i.val < n.val
  /-- It holds `sock`. -/
  row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some sock)
  /-- Its send queue is not empty. -/
  nonempty : sock.tx.len ≠ 0#usize

/-- No socket of the first `n` rows of `t` holds a datagram to send. -/
def NoneQueued (t : R) (n : Usize) : Prop :=
  ∀ i sock, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some sock) →
    sock.tx.len = 0#usize

end UdpLayerSim
