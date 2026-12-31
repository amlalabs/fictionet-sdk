import IpLayer.Lemmas.V4.Base.V4IcmpWriteOk

/-! # An IPv4 datagram from another host to an address the host holds -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- It is addressed to the host, whatever the host's networks are, unless its source is one that no host may have:
a loopback address, a group, the limited broadcast address, the one of the Link-Local prefix, or the directed
broadcast address of a network of the host (RFC 1122 3.2.1.3, RFC 3927 2.6.2). -/
theorem addressed4_from_outside {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    (valid : ConfigOk c e4 e6 g4 g6) {w : List UInt8} (long : 20 ≤ w.length) {s d : U32} (source : s.val = v4Src w)
    (destination : d.val = v4Dst w) (held : IsLocal4 e4 d) (other : ¬ IsLocal4 e4 s)
    (single : s.val / 2 ^ 24 ≠ 127 ∧ s.val / 2 ^ 28 ≠ 14 ∧ s.val ≠ 2 ^ 32 - 1 ∧ s.val ≠ 0xA9FEFFFF)
    (narrow : ¬ ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val) :
    Addressed4 (hostOf c e4 e6 g4 g6) w .unicast := by
  obtain ⟨-, -, -, notLoop⟩ := local4_facts c e4 e6 g4 g6 valid d held
  have good : ¬ SrcBad4 e4 c.loopback s d := by
    rintro ((high | all | linkLocal) | loop | loop | ⟨e, member, net | ⟨-, same⟩⟩)
    · exact single.2.1 high
    · exact single.2.2.1 all
    · exact single.2.2.2 linkLocal
    · exact single.1 loop
    · exact notLoop loop
    · exact narrow ⟨e, member, net⟩
    · exact other ⟨e, member, same⟩
  refine (addressed4_iff_spec c e4 e6 g4 g6 valid w long s d source destination .Unicast).1.mp ?_
  simp [good, held, final4F]

end IpLayerTop
