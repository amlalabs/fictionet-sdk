import LinkLayer.Lemmas.Arp.Hint.Witness
import LinkLayer.Lemmas.Arp.Hint.Coherent
import LinkLayer.Lemmas.Arp.Hint.Broadcasts
import LinkLayer.Lemmas.Arp.Hint.Learn
import LinkLayer.Lemmas.Arp.Hint.Request
import LinkLayer.Lemmas.Arp.Hint.Calls

/-! # IPv4 neighbour-hint coherence: necessity, establishment, and preservation

The cached IPv4 neighbour hint (`Link.neighbour_hint`) and the used prefix
(`Link.neighbours_used`), one topic per file under `Hint/`:

1. `Hint/Witness.lean`: without coherence the old `wrap_sends` statement is
   false (`wrap_sends_needs_coherent_hint`).
2. `Hint/Coherent.lean`: the invariant `LinkCoherent`, its frame, and
   `Link::new` establishing it.
3. `Hint/Broadcasts.lean`, `Hint/Learn.lean`, `Hint/Request.lean`,
   `Hint/Calls.lean`: every neighbour-mutating and public entry point keeps
   it. -/
