import TcpProtoSpec.Endpoint

/-! Last-send evidence across the endpoint entries that record a path-MTU cut. -/

set_option autoImplicit false

namespace TcpProtoSpec

variable {Message : Type}

/-- A new stream send changes the latest transmission exactly at positions
it occupies. Other endpoint entries preserve that transmission. -/
theorem lastTxOf_snoc (a : Agreed) (tr : List (Entry Message)) (e : Entry Message)
    (y : UInt32) :
    lastTxOf a (tr ++ [e]) y =
      match e with
      | .sent x _ =>
        if streamSend a (proj tr) x.seg && occupies x.seg y then some x else lastTxOf a tr y
      | _ => lastTxOf a tr y := by
  unfold lastTxOf
  rw [prefixes_append_singleton, List.foldl_append]
  rfl

/-- Appending the ICMP observation and its path reduction puts the cut just
after the observation. Its outstanding and latest-packet reads are those of
the preceding sender trace. -/
theorem pathMtuRetryCut_after_icmp {a : Agreed} {tr : List (Entry Message)}
    {y : UInt32} {limit : Nat} (cut : PathMtuRetryCut a tr y limit)
    (t : Nat) (err : IcmpError Message) :
    PathMtuRetryCut a ((tr ++ [Entry.icmp t err, Entry.wire (Event.pathMtuReduced t limit)]).take
      (tr.length + 1)) y limit := by
  rw [show tr ++ [Entry.icmp t err, Entry.wire (Event.pathMtuReduced t limit)] =
    (tr ++ [Entry.icmp t err]) ++ [Entry.wire (Event.pathMtuReduced t limit)] by
      simp [List.append_assoc]]
  have observationLength : (tr ++ [Entry.icmp t err]).length = tr.length + 1 := by simp
  rw [← observationLength, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  refine ⟨?_, ?_⟩
  · simpa only [proj, List.filterMap_append, List.filterMap_cons, Entry.event?,
      List.filterMap_nil, List.append_nil] using cut.outstandingAtCut
  · rw [lastTxOf_snoc]
    exact cut.oversizedBeforeCut

end TcpProtoSpec
