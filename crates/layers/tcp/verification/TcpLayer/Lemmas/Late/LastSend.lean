import TcpLayer.Inv.TopInv.RowDefs.TimerStart
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived

/-! # The retransmission timer of a position runs from the last segment that took it

"When the segment is put on the retransmission queue, a timer is started" (RFC 9293 3.4). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpLayerTimerStart

set_option autoImplicit false

namespace TcpLayerLate

variable {Message : Type} {a : Agreed} {before after : List (Entry Message)} {x : Tx} {more : SendMore} {y : UInt32}

/-- The last entry of a kind. -/
theorem last_where {tr : List (Entry Message)} (kind : Entry Message → Bool) (some_ : ∃ e ∈ tr, kind e = true) :
    ∃ before e after, tr = before ++ e :: after ∧ kind e = true ∧ ∀ d ∈ after, kind d = false := by
  obtain ⟨e, there, is⟩ := some_
  cases found : tr.reverse.find? kind with
  | none => exact absurd is (List.find?_eq_none.mp found e (List.mem_reverse.mpr there))
  | some e =>
    obtain ⟨is, after, before, split, last⟩ := List.find?_eq_some_iff_append.mp found
    exact ⟨before.reverse, e, after.reverse, by simpa using congrArg List.reverse split, is, fun d there => by
      simpa using last d (List.mem_reverse.mp there)⟩

/-- After the last segment that takes `y`, while `y` is the first position that waits and no segment that came starts its
timer: no timeout came, and what starts the timer is no later than that segment. -/
theorem last_send_starts (times : EntryTimesOk (before ++ .sent x more :: after))
    (answered : RetransmittedOnExpiry a (before ++ .sent x more :: after))
    (live : ended (proj (before ++ .sent x more :: after)) = false)
    (last : ∀ j z m, before.length < j → (before ++ .sent x more :: after)[j]? = some (.sent z m) →
      z.seg.header.flags.rst = false → occupies z.seg y = false)
    (waits : ∀ m, before.length < m →
      earliestOutstanding a (proj ((before ++ .sent x more :: after).take m)) = some y)
    (quiet : ∀ k z m, before.length < k → (before ++ .sent x more :: after)[k]? = some (.received z m) →
      ¬ startsTimer a ((before ++ .sent x more :: after).take k) y (.received z m)) :
    (∀ t, .timerExpired t ∉ after) ∧ ∀ k e, (before ++ .sent x more :: after)[k]? = some e →
      startsTimer a ((before ++ .sent x more :: after).take k) y e → e.time ≤ x.t := by
  have here : (before ++ .sent x more :: after)[before.length]? = some (.sent x more) := by simp
  have none_expired (j t : Nat) (past : before.length < j)
      (at_ : (before ++ .sent x more :: after)[j]? = some (.timerExpired t)) : False := by
    rcases answered j t y at_ (waits j past) with ⟨i, z, m, later, there, stream, takes⟩ | gone | over
    · exact Bool.false_ne_true ((last i z m (past.trans later) there (by simp_all [streamSend])).symm.trans takes)
    · have waits := waits _ (List.getElem?_eq_some_iff.mp here).1
      rw [List.take_length] at waits
      rw [TcpLayerTopDataProcRetransObs.earliestOutstanding_outstanding _ _ _ waits] at gone; cases gone
    · rw [live] at over; cases over
  refine ⟨fun t there => ?_, fun k e at_ starts => ?_⟩
  · obtain ⟨j, at_⟩ := List.getElem?_of_mem there
    exact none_expired (before.length + 1 + j) t (by omega) (by
      rw [List.getElem?_append_right (by omega), show before.length + 1 + j - before.length = j + 1 by omega]
      exact at_)
  rcases Nat.lt_trichotomy k before.length with less | rfl | past
  · exact times k _ less _ _ at_ here
  · obtain rfl := Option.some.inj (here.symm.trans at_); exact le_refl _
  exfalso
  cases e with
  | sent z m => exact Bool.false_ne_true ((last k z m past at_ starts.1).symm.trans starts.2)
  | timerExpired t => exact none_expired k t past at_
  | lowerDeferred t seq s =>
    have none_ := starts.2
    rw [earliestRtoPosition, waits k past] at none_; cases none_
  | received z m => exact quiet k z m past at_ starts
  | _ => exact starts

end TcpLayerLate
