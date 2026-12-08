import FictionetLayerLink

/-! # `nd::place_rank`, the one place proofs read it

`place_rank` ranks a Neighbor Cache entry for eviction: `5` for a failed entry,
`1` for an idle `Stale` entry, `2` for `Incomplete`, `3` for `Reachable`, and
`4` for `Delay`, `Probe`, or a `Stale` entry with a solicitation owed. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- The pure value `nd::place_rank` returns. -/
def placeRankValue (n : nd.Neighbour6) : U8 :=
  if n.failed then 5#u8
  else match n.entry.reach with
    | .Incomplete => 2#u8
    | .Reachable => 3#u8
    | .Stale =>
      match n.want_ns with
      | .Nothing => 1#u8
      | .Multicast | .Unicast => 4#u8
    | .Delay | .Probe => 4#u8

/-- The effect lemma of `nd::place_rank`, the only proof that unfolds it. -/
theorem place_rank_eq (n : nd.Neighbour6) :
    nd.place_rank n = ok (placeRankValue n) := by
  unfold nd.place_rank placeRankValue
  cases n.failed
  · cases n.want_ns <;> cases n.entry.reach <;> simp
  · simp

end LinkEffect
