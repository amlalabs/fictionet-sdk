import TcpLayer.Lemmas.PeerFirstSyn
import TcpLayer.Lemmas.AgreedSame.Base

/-! # The first SYN's values under a new agreement

An arrival after the peer's first SYN may change the agreed values only to values that read the log as before
(`TcpLayerTopAgreedSameBase.Same`), and those keep the first SYN's MSS, its Window Scale when it has one, and
timestamps on or off. -/

open TcpProtoSpec
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopFrameFirsts

/-- Values that read the log as the old ones did keep what the peer's first SYN gave. -/
theorem of_same {net : Network} {cfg : LocalConfig} {a a' b : Agreed} {p more : List Event} {r : Rx}
    (old : TakesFirst a p) (valid : ∀ pe ∈ withPrefix p, EventOk net cfg b pe) (first : peerSyn p = some r)
    (same : TcpLayerTopAgreedSameBase.Same a a' p) : TakesFirst a' (p ++ more) := by
  intro r' first'
  rw [peerSyn_append first] at first'
  cases first'
  refine ⟨fun m value => same.mss ▸ (old r first).1 m value, fun s value => ?_, same.ts ▸ (old r first).2.2⟩
  rcases same.ws with ⟨_, shift⟩ | absent
  · exact shift ▸ (old r first).2.1 s value
  · have member : r.seg ∈ peerSyns p :=
      List.mem_of_mem_head? (TcpLayerPeerFirstSyn.peerSyns_head valid first)
    have empty := List.any_eq_false.mp absent r.seg member
    cases values : r.seg.wsValues with
    | nil => rw [values] at value; cases value
    | cons _ _ => rw [values] at empty; exact absurd rfl empty

end TcpLayerTopFrameFirsts
