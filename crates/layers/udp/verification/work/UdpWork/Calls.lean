import FictionetLayerUdpCounted.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_wake
import FictionetLayerUdpCounted.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_unblocked
import FictionetLayerUdpCounted.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_unsent
import UdpWork.Rows
import UdpWork.Values

/-! # The work of `wake`, `unblocked` and `unsent`

`wake` scans the rows at most twice, `unblocked` once; `unsent` takes one
datagram out of its queue. -/

open Aeneas Aeneas.Std Result

counted_work fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake
  {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
counted_work fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked
  {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
counted_work fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent
  {T E : Nat} (reads : fictionet_layer_udp.Counted.SendQueues memoryMemoryInst self.rows T E)
