import TcpLayer.Lemmas.Close.Spec.SlotEnds

/-! # Where the spec's `emptySeq` is SND.NXT

Facts of the log alone, without a row. -/

set_option autoImplicit false

open TcpProtoSpec

namespace TcpLayerTopEmptySeq

/-- With nothing outstanding `emptySeq` is SND.NXT. -/
theorem emptySeq_of_idle {a : Agreed} {p : List Event}
    (idle : (sndState a p).una = (sndState a p).nxt) : emptySeq a p = (sndState a p).nxt := by
  unfold emptySeq; dsimp only; split
  · exact idle
  · rfl

/-- Before our SYN is acknowledged `emptySeq` is SND.NXT. -/
theorem emptySeq_of_syn {a : Agreed} {p : List Event}
    (syn : (sndState a p).synAcked = false) : emptySeq a p = (sndState a p).nxt := by
  unfold emptySeq; simp [syn]

/-- With no octet outstanding (`earliestOutstanding`) `emptySeq` is SND.NXT. -/
theorem emptySeq_of_none_outstanding {a : Agreed} {p : List Event}
    (none : earliestOutstanding a p = none) : emptySeq a p = (sndState a p).nxt := by
  by_cases idle : (sndState a p).una = (sndState a p).nxt
  · exact emptySeq_of_idle idle
  · refine emptySeq_of_syn (TcpLayerTopCloseRowEnd.synAcked_of_iss_none a p ?_)
    cases iss : (sndState a p).iss with
    | none => rfl
    | some _ => simp [earliestOutstanding, iss, idle] at none

end TcpLayerTopEmptySeq
