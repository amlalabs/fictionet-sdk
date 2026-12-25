import TcpLayer.Top.Wake.WholeRto

/-! # The hold an ECN-Echo starts

At a congestion window of one segment an ECN-Echo holds new data for one retransmission timeout
(RFC 3168 section 6.1.2), once for a window of data. -/

open TcpProtoSpec TcpProtoSpec.HostForm
set_option autoImplicit false

namespace TcpLayerEcnEcho
open TcpLayerRtoWhole
variable {Message : Type}

/-- An ECN-Echo at a congestion window of one segment, with no reduction yet for its window of data. -/
def EchoAtOne (a : Agreed) (before : List (Entry Message)) (x : Rx) : Prop :=
  x.d.action = .process ∧ x.seg.header.flags.ece = true ∧ ecnMayMark (proj before) = true ∧
    reducedThisWindow a before = false ∧ ∃ w, congestionNow before = some w ∧ w.cwnd ≤ w.smss

/-- The echo is the first of its window: since every earlier one new data went, and all that had gone
by then is acknowledged. -/
def EchoAtOneSegment (a : Agreed) (before : List (Entry Message)) (x : Rx) : Prop :=
  EchoAtOne a before x ∧ ∀ j y m, before[j]? = some (.received y m) → EchoAtOne a (before.take j) y →
    sentNew a (before.take j) < sentNew a before ∧
      sentNew a (before.take j) ≤ ackedStreamOffset a (proj before)

/-- An echo of the log, the first of its window, started a hold that ends no later than `ends`, and no
timer ran out since. -/
def EchoHoldsUntil (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) (ends : Rat) : Prop :=
  ∃ i x m, tr[i]? = some (.received x m) ∧ EchoAtOneSegment a (tr.take i) x ∧
    ends ≤ (x.t : Rat) + wholeRto p a (tr.take (reactionEnd tr i)) ∧
    ∀ k, i < k → tr[k]?.bind Entry.ecnHoldExpiry? = none

end TcpLayerEcnEcho
