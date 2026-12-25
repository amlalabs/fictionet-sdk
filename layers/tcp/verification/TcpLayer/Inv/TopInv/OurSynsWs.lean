import TcpProtoSpec

/-! # Window Scale, Timestamps and text on our SYNs (RFC 7323 sections 2.2 and 3.2) -/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopInv

/-- Our SYNs all have an option or all lack it, unless the SYNs crossed. -/
def OurSynsAlike (lacks : Segment → Bool) (p : List Event) : Prop :=
  crossingSyns p = false → ∀ s1 ∈ ourSyns p, ∀ s2 ∈ ourSyns p, lacks s1 = lacks s2

/-- Our SYNs are alike in Window Scale and in Timestamps; and one lacks Window Scale only when the peer's
initial SYN did, since an active open always offers it and a SYN,ACK repeats the peer's offer. None has text. -/
def OurSynsWs (p : List Event) : Prop :=
  OurSynsAlike (·.wsValues.isEmpty) p ∧
  (∀ s ∈ ourSyns p, s.wsValues.isEmpty = true →
    ∃ syn, peerInitialSyn p = some syn ∧ syn.wsValues.isEmpty = true) ∧
  OurSynsAlike (·.tsValues.isEmpty) p ∧
  ∀ s ∈ ourSyns p, s.data = []

end TcpLayerTopInv
