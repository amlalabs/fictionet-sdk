import IpWork.ReadV4
import FictionetLayerIpCounted.v6_refused

/-! # Composition of refusal call work

The report cost, and for the second reader the decode cost, remain
explicit until their independent bounds are supplied. -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_ip.Counted.v4.refused {W : Nat}
  (hReport : ∀ s t c h d e,
    Bounded (fictionet_layer_ip.Counted.v4.report memoryMemoryInst s t c h d e) W)

counted_work fictionet_layer_ip.Counted.v6.refused {D W : Nat}
  (hDecode : ∀ bytes, Bounded (fictionet_proto_ip.Counted.ipv6.decode
    fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes bytes) D)
  (hReport : ∀ s t c invoking report,
    Bounded (fictionet_layer_ip.Counted.v6.report memoryMemoryInst s t c invoking report) W)
