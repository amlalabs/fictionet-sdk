import FictionetLayerUdpCounted.Udp_find_acquiring_loop
import FictionetLayerUdpCounted.Udp_sender_loop
import FictionetLayerUdpCounted.Udp_find_free_row_loop
import FictionetLayerUdpCounted.port_family
import FictionetLayerUdpCounted.Udp_wake_deferred_loop
import FictionetLayerUdpCounted.Udp_clear_deferred_loop
import FictionetLayerUdpCounted.Udp_next_sender_loop
import FictionetLayerUdpCounted.Udp_next_sender_deferred_loop
import FictionetLayerUdpCounted.Udp_refuse
import FictionetLayerUdpCounted.Udp_port_shared_loop
import FictionetLayerUdpCounted.memory_Layout
import FictionetLayerUdpCounted.Udp_boots
import UdpWork.Loops.UdpFindAcquiringLoop
import UdpWork.Loops.UdpSenderLoop
import UdpWork.Loops.UdpFindFreeRowLoop
import UdpWork.Loops.UdpPortOverlapsLoop
import UdpWork.Loops.UdpWakeDeferredLoop
import UdpWork.Loops.UdpClearDeferredLoop
import UdpWork.Loops.UdpNextSenderLoop
import UdpWork.Loops.UdpNextSenderDeferredLoop
import UdpWork.Loops.UdpDropUnfitLoop
import UdpWork.Loops.UdpPortSharedLoop
import UdpWork.Loops.MemoryQueuesFitLoop
import FictionetLayerUdpCounted.Udp_port_overlaps_loop
import FictionetLayerUdpCounted.Udp_drop_unfit_loop
import FictionetLayerUdpCounted.Udp_set_sizes
import FictionetLayerUdpCounted.Udp_first_boots

/-! # The work of the calls that scan the socket rows once

Each reads the row count `n` and runs one scan: its work is a numeral times
`n` plus a numeral. -/

open Aeneas Aeneas.Std Result

counted_work fictionet_layer_udp.Counted.Udp.find_acquiring {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
counted_work fictionet_layer_udp.Counted.Udp.sender {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
counted_work fictionet_layer_udp.Counted.Udp.find_free_row {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
counted_work fictionet_layer_udp.Counted.Udp.port_overlaps {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
counted_work fictionet_layer_udp.Counted.Udp.wake_deferred {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
counted_work fictionet_layer_udp.Counted.Udp.clear_deferred {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
counted_work fictionet_layer_udp.Counted.Udp.next_sender {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
counted_work fictionet_layer_udp.Counted.Udp.next_sender_deferred {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
counted_work fictionet_layer_udp.Counted.Udp.drop_unfit {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
counted_work fictionet_layer_udp.Counted.Udp.port_shared {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
counted_work fictionet_layer_udp.Counted.memory.queues_fit {n : Usize}
  (hc : fictionet_corelayerRowsRSocketInst.count rows = ok n)
counted_work fictionet_layer_udp.Counted.Udp.boots {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
counted_work fictionet_layer_udp.Counted.Udp.first_boots {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
counted_work fictionet_layer_udp.Counted.Udp.set_sizes {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
