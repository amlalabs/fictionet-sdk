import TcpProtoSpec

/-! # Window Scale on our SYNs (RFC 7323 section 2.2) -/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopInv

/-- Our SYNs all have Window Scale or all lack it, unless the SYNs crossed; and one lacks it only when the
peer's initial SYN did, since an active open always offers it and a SYN,ACK repeats the peer's offer. -/
def OurSynsWs (p : List Event) : Prop :=
  (crossingSyns p = false →
    ∀ s1 ∈ ourSyns p, ∀ s2 ∈ ourSyns p, s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
  ∀ s ∈ ourSyns p, s.wsValues.isEmpty = true →
    ∃ syn, peerInitialSyn p = some syn ∧ syn.wsValues.isEmpty = true

end TcpLayerTopInv
