import FictionetLayerUdpCounted.Udp_new_loop
import UdpWork.Rows
import UdpWork.Holds
import UdpWork.Loops.UdpNewLoop

/-! # The work of `new` and of the bootstrap calls

`new` checks the configuration and the host's addresses (a look-up in each
list), the arenas (one scan of the rows) and closes every row (a second
scan). -/

open Aeneas Aeneas.Std Result

counted_work fictionet_layer_udp.Counted.Udp.new {n : Usize} {A : Nat}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count arenas.rows = ok n)
  (hA4 : ∀ s, memoryMemoryInst.AddressListInst.ipv4 arenas.addresses = ok s →
    (Slice.len s).val ≤ A)
  (hA6 : ∀ s, memoryMemoryInst.AddressListInst.ipv6 arenas.addresses = ok s →
    (Slice.len s).val ≤ A)

#check @fictionet_layer_udp.Counted.Udp.new.work
