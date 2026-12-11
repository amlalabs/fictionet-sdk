import LinkLayer.Lemmas.Arp.Hint.Nd
import LinkLayer.Lemmas.Arp.Hint.Entry

/-! # Reachable-state hint coherence across ND and composite `Link` entry points

Complements `LinkLayer.Lemmas.Arp.HintCoherence`: `Hint/Nd.lean` (every IPv6
Neighbor Discovery mutator keeps the ARP table, `Effect/Discovery/ArpKept*`)
and `Hint/Entry.lean` (the composite `Link`, `Layer` and `Takes` entry
points). Together they keep `LinkCoherent` across every public
state-mutating entry point of `Link`. -/
