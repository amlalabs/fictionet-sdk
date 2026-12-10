import IpWork.Loops.VariableScan
import IpWork.ReportFromSend
import IpWork.ProtocolHelpers
import FictionetLayerIpCounted.v6_Problem

/-! # Work composition for report preparation

The storage write operation retains its explicit cost. -/

open Aeneas Aeneas.Std Result Counted

namespace fictionet_layer_ip.Counted

theorem v6.packet_payload_len.work (p : Slice U8) (fixed_next : U8) (fixed_pl : U16) :
    Bounded (v6.packet_payload_len p fixed_next fixed_pl) (10 + p.length + fixed_pl.val) := by
  unfold v6.packet_payload_len
  bound_done_split

end fictionet_layer_ip.Counted

counted_work fictionet_layer_ip.Counted.v6.parameter {S : Nat}
  (hSend : ∀ state ends message data room,
    Bounded (fictionet_layer_ip.Counted.v6.send memoryMemoryInst state ends message data room) S)
