import FictionetLayerIpCounted.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_prepare
import CoreProofs.Lemmas.CountedBound

/-! # Composition of preparation work

The bounds of queue settlement and expiry remain explicit until their
storage and per-entry bounds are supplied. -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
  {E S : Nat}
  (hExpire : ∀ st t, Bounded (fictionet_layer_ip.Counted.Ip.expire memoryMemoryInst st t) E)
  (hSettle : ∀ h t, Bounded (fictionet_layer_ip.Counted.Host.settle_owed memoryMemoryInst h t) S)
