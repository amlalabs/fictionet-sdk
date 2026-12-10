import IpWork.NestedAddressCalls
import IpWork.ReadV6Helpers
import FictionetLayerIpCounted.v4_report
import FictionetLayerIpCounted.v6_multicast

/-! # Work of report call composition

Only the common storage write operation has a supplied cost. -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_ip.Counted.v4.report {S : Nat}
  (hSend : ∀ state ends message data,
    Bounded (fictionet_layer_ip.Counted.v4.send memoryMemoryInst state ends message data) S)

counted_work fictionet_layer_ip.Counted.v6.report {S : Nat}
  (hSend : ∀ state ends message data room,
    Bounded (fictionet_layer_ip.Counted.v6.send memoryMemoryInst state ends message data room) S)
