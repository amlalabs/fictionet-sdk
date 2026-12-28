import FictionetLayerUdp

/-! # A row with a datagram to send -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerRfc

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- Row `j` of `t`, below `count`, holds a socket with a queued datagram that
does not wait for the layer below. -/
structure QueuedAt (t : R) (count j : Usize) : Prop where
  /-- Below the count. -/
  below : j.val < count.val
  /-- Its socket's send queue holds more than the datagrams that wait. -/
  queued : ∃ s, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some s) ∧
    s.waiting < s.tx.len

end UdpLayerRfc
