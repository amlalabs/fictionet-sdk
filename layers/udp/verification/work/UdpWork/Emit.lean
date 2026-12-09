import FictionetLayerUdpCounted.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_emit
import UdpWork.Rows
import CodecWork.Copy
import ProtoUdpWork.Datagram

/-! # The work of `emit`

`emit` writes the datagram `prepare` chose into `out`: its payload copied
(and summed when the checksum is computed), the header sealed. Its work is
twice `out`'s length and a one scan of the rows (whether the datagram
bootstraps). -/

open Aeneas Aeneas.Std Result

counted_work fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
  {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)

#check @fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit.work
