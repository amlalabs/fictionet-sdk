import RfcFormTcpCalls

/-! # Which refused segments TCP may keep unsent

A segment that IP refused for want of a route is still to be sent (`kept_is_not_sent`), while the retransmission timer runs:
a put-off starts it (`put_off_starts_timer`), and a host that keeps the segment without it is refused
(`no_timer_refuted`). One that is too large, or whose next hop did not answer, may not be kept so. -/

namespace TcpProtoSpec.HostCalls.UnsentKept

open HostForm

variable {Message : Type} (lcfg : LocalConfig) (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)) (nm : Nat)
  (pair : Lookup.Pair Address) (tx : Tx) (more : SendMore)

/-- It may be kept while the timer runs, and TCP's log does not say that it went. -/
theorem kept_is_not_sent (timer : timerRuns cs pre nm) :
    sizeRefusalOk lcfg cs pre (.unsentSeg nm pair tx more (.refused .noRoute) false) ∧
      toHostLog (Message := Message) [.unsentSeg nm pair tx more (.refused .noRoute) false] = [] :=
  ⟨⟨.inl rfl, .inr timer⟩, rfl⟩

/-- A put-off starts the timer when nothing is in flight, so R1 and R2 count from it. -/
theorem put_off_starts_timer (a : Agreed) (log : List (Entry Message)) (t : Nat) (y : UInt32) (syn : Bool)
    (none_ : earliestOutstanding a (proj log) = none) (idle : deferredRtoOrigin a log = none) :
    earliestRtoPosition a (log ++ [.lowerDeferred t y syn]) = some y :=
  earliestRtoPosition_snoc_lowerDeferred a log t y syn none_ idle

/-- A host that keeps a SYN, and no timer runs, is refused: its dial could stay open for ever. -/
theorem no_timer_refuted (some_ : tx.seg.segLen ≠ 0) (idle : timerRuns cs pre nm = false) (reason : IpRefusal) :
    ¬ sizeRefusalOk lcfg cs pre (.unsentSeg nm pair tx more reason false) := by
  cases reason <;> simp [sizeRefusalOk, some_, idle]

/-- A host that keeps a segment that is too large is refused. -/
theorem too_large_refuted (limit : Nat) : ¬ sizeRefusalOk lcfg cs pre (.unsentSeg nm pair tx more (.tooLarge limit) false) :=
  fun ok => by cases ok.1

/-- So is one that keeps a segment whose next hop did not answer. -/
theorem no_answer_refuted : ¬ sizeRefusalOk lcfg cs pre (.unsentSeg nm pair tx more (.refused .localNetwork) false) := by
  rintro ⟨no | no, -⟩ <;> cases no

end TcpProtoSpec.HostCalls.UnsentKept
