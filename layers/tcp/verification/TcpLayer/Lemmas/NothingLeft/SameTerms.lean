import RfcFormTcpUniqPaws

/-! # Two agreements that take the first MSS of the peer's SYN have the same send MSS

A SYN may have an option more than once, and `AgreedOk` lets an agreement have any one of the values. The send shift
is in `Late/Scale.lean`. -/

open TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerNothingLeft

variable {v : IpVersion} {r r₁ r₂ : Nat} {a a₁ a₂ : Agreed} {p p₁ p₂ : List Event}

/-- What a log allows, a log of the same segments allows. -/
theorem agreedOk_protoRel (rel : Uniq.ProtoRel p₁ p₂) (ok : AgreedOk v r p₂ a) : AgreedOk v r p₁ a := by
  have settled : crossingOptionsSettled p₁ = crossingOptionsSettled p₂ := by
    unfold crossingOptionsSettled
    rw [Uniq.crossingAckSeen_protoRel rel, Uniq.ourSyns_protoRel rel, Uniq.peerSyns_protoRel rel]
  refine ⟨fun ps found => ?_, ?_⟩
  · have seg := Uniq.peerSyn_seg_protoRel rel
    rw [found] at seg
    obtain ⟨ps₂, found₂, is⟩ := Option.map_eq_some_iff.mp seg.symm
    have := ok.1 ps₂ found₂
    rwa [is] at this
  · rw [Uniq.handshakeSeen_protoRel rel, Uniq.crossingSyns_protoRel rel, Uniq.windowScaleSeen_protoRel rel, settled,
      Uniq.peerSyns_protoRel rel, Uniq.ourSyns_protoRel rel]
    exact ok.2

/-- Two agreements with the first MSS of the peer's SYN, where it has one, have the same send MSS. -/
theorem same_sendMss (ok₁ : AgreedOk v r₁ p a₁) (ok₂ : AgreedOk v r₂ p a₂) {syn : Rx} (first : peerSyn p = some syn)
    (takes₁ : ∀ m, syn.seg.mssValues.head? = some m → a₁.sendMss = flooredMss m)
    (takes₂ : ∀ m, syn.seg.mssValues.head? = some m → a₂.sendMss = flooredMss m) : a₁.sendMss = a₂.sendMss := by
  have mss₁ := (ok₁.1 syn first).2
  have mss₂ := (ok₂.1 syn first).2
  cases values : syn.seg.mssValues with
  | nil => rw [values] at mss₁ mss₂; exact mss₁.trans mss₂.symm
  | cons m ms => rw [values] at takes₁ takes₂; exact (takes₁ m rfl).trans (takes₂ m rfl).symm

end TcpLayerNothingLeft
