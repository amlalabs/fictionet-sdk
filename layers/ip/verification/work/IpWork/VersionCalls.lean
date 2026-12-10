import FictionetLayerIpCounted
import CoreProofs.Lemmas.CountedBound

/-! # Composition of version-specific interface work

The independent reader, subcall and storage costs are explicit. -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_ip.Counted.v4.arrive {A B C D E : Nat}
  (hA : ∀ s source destination link,
    Bounded (fictionet_layer_ip.Counted.v4.Host.addressed4 memoryMemoryInst s source destination link) A)
  (hB : ∀ s link p,
    Bounded (fictionet_layer_ip.Counted.v4.acquired memoryMemoryInst s link p) B)
  (hC : ∀ s t h arrived d,
    Bounded (fictionet_layer_ip.Counted.v4.deliver memoryMemoryInst s t h arrived d) C)
  (hD : ∀ s t link p,
    Bounded (fictionet_layer_ip.Counted.v4.fragment memoryMemoryInst s t link p) D)
  (hE : ∀ p, Bounded (fictionet_layer_ip.Counted.v4.taken_ingress p) E)

counted_work fictionet_layer_ip.Counted.v6.arrive {A B C D E F G : Nat}
  (hA : ∀ s t, Bounded (fictionet_layer_ip.Counted.Host.settle_owed memoryMemoryInst s t) A)
  (hB : ∀ bytes, Bounded (fictionet_proto_ip.Counted.ipv6.decode
    fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes bytes) B)
  (hC : ∀ host destination,
    Bounded (fictionet_layer_ip.Counted.v6.Host.for_us6 memoryMemoryInst host destination) C)
  (hD : ∀ host t h link fragments d,
    Bounded (fictionet_layer_ip.Counted.v6.deliver memoryMemoryInst host t h link fragments d) D)
  (hE : ∀ decoded p, Bounded (fictionet_layer_ip.Counted.v6.ends decoded p) E)
  (hF : ∀ ip t cast p h atF,
    Bounded (fictionet_layer_ip.Counted.v6.gather memoryMemoryInst ip t cast p h atF) F)
  (hG : ∀ host t cast p problem,
    Bounded (fictionet_layer_ip.Counted.v6.parameter memoryMemoryInst host t cast p problem) G)

counted_work fictionet_layer_ip.Counted.v6.held {D M Q : Nat}
  (hDecode : ∀ bytes, Bounded (fictionet_proto_ip.Counted.ipv6.decode
    fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes bytes) D)
  (hMessage : ∀ h j d, Bounded (fictionet_layer_ip.Counted.v6.message_of h j d) M)
  (hQuoted : ∀ h j fragments d,
    Bounded (fictionet_layer_ip.Counted.v6.quoted h j fragments d) Q)
