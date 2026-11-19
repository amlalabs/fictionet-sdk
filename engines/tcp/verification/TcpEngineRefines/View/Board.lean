import TcpEngineRefines.View.Tcb

/-! # The SACK scoreboard as the spec's `peerSacks`

RFC 2018 and RFC 6675 section 3. The spec keeps the peer's SACK ranges
(`Tcb.peerSacks`) and reads them only through `currentBoard` (the ranges
ending in `(SND.UNA, SND.NXT]`): which positions they cover, and whether a
reported block is inside one of them. The engine keeps a bitmap of the
covered positions (`send.Scoreboard`): position `p` is bit `p mod 64 W`.
Every position in flight has its own bit, since `valid` requires
`send_capacity + 2 <= 64 W` and at most that many positions are in flight.

`BoardView b una next sacks`: for every sending position in
`[una, next)`, its bit is set exactly when a range of `currentBoard`
covers it; no other bit is set; `count` is the number of set bits.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp

namespace TcpEngineRefines

/-- The bit of position `p` in a bitmap of `64 W` bits. -/
def boardBit (words : List U64) (bits : Nat) (p : Nat) : Bool :=
  bitOf words (p % bits)

/-- Whether a spec range covers position `p`. -/
def covered (ranges : List (Int × Int)) (p : Int) : Prop := ∃ b ∈ ranges, b.1 ≤ p ∧ p < b.2

/-- The scoreboard holds the spec's ranges in flight. -/
structure BoardView {W : Usize} (b : send.Scoreboard W) (t : TcpSpec.Tcb) : Prop where
  words : b.words.val.length = W.val
  /-- Every position in flight has its own bit. -/
  span : t.sndNext - t.sndUna ≤ 64 * W.val
  una : 0 ≤ t.sndUna
  /-- RFC 6675 section 3: a position in flight is marked exactly when a
  current range covers it. -/
  marked : ∀ p : Nat, t.sndUna ≤ p → (p : Int) < t.sndNext →
    (boardBit b.words.val (64 * W.val) p = true ↔ covered (TcpSpec.currentBoard t) p)
  /-- No bit outside the positions in flight is set. -/
  clear : ∀ i < 64 * W.val, bitOf b.words.val i = true →
    ∃ p : Nat, t.sndUna ≤ p ∧ (p : Int) < t.sndNext ∧ p % (64 * W.val) = i
  count : b.count.val = ((List.range (64 * W.val)).filter fun i => bitOf b.words.val i).length

end TcpEngineRefines
