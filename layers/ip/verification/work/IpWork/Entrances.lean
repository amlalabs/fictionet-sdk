import FictionetLayerIpCounted
import CoreProofs.Lemmas.CountedBound

/-! # Composition of public interface call work

The abstract bounds of the version-specific callees remain explicit.
This file does not assert those independent bounds. -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive {A4 A6 U : Nat}
  (h4 : ∀ ip t l p, Bounded (fictionet_layer_ip.Counted.v4.arrive memoryMemoryInst ip t l p) A4)
  (h6 : ∀ ip t l p, Bounded (fictionet_layer_ip.Counted.v6.arrive memoryMemoryInst ip t l p) A6)
  (hU : ∀ ip hop, Bounded (fictionet_layer_ip.Counted.Ip.unreachable memoryMemoryInst ip hop) U)

counted_work fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held {H4 H6 : Nat}
  (h4 : ∀ host cast unit, Bounded (fictionet_layer_ip.Counted.v4.held memoryMemoryInst host cast unit) H4)
  (h6 : ∀ cast unit, Bounded (fictionet_layer_ip.Counted.v6.held cast unit) H6)

counted_work fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused {R4 R6 : Nat}
  (h4 : ∀ host t cast p why,
    Bounded (fictionet_layer_ip.Counted.v4.refused memoryMemoryInst host t cast p why) R4)
  (h6 : ∀ host t cast p why,
    Bounded (fictionet_layer_ip.Counted.v6.refused memoryMemoryInst host t cast p why) R6)

counted_work fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release {R4 R6 L : Nat}
  (h4 : ∀ host t cast p why,
    Bounded (fictionet_layer_ip.Counted.v4.refused memoryMemoryInst host t cast p why) R4)
  (h6 : ∀ host t cast p why,
    Bounded (fictionet_layer_ip.Counted.v6.refused memoryMemoryInst host t cast p why) R6)
  (hRelease : ∀ r, Bounded (fictionet_layer_ip.Counted.reasm.Reassembly.release memoryMemoryInst r) L)

