import IpWork.Loops.VariableScan
import IpWork.ReportFromSend
import IpWork.ProtocolHelpers
import FictionetLayerIpCounted.v6_Problem

/-! # Work composition for report preparation

The storage write operation retains its explicit cost. -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_ip.Counted.v6.packet_payload_len

counted_work fictionet_layer_ip.Counted.v6.parameter {S : Nat}
  (hSend : ∀ state ends message data room,
    Bounded (fictionet_layer_ip.Counted.v6.send memoryMemoryInst state ends message data room) S)
