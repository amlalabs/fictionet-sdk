import TcpLayer.Inv.TopInv.RowDefs.EcnEcho
import TcpLayer.Inv.TopInv.RowDefs.WholeRto

/-! # What started the retransmission timer

The timer of a row runs from an entry of its log, for no longer than the timeout in whole
milliseconds after that entry and what it set off (RFC 6298 section 5). Under the hold of an
ECN-Echo that entry is the echo (RFC 3168 section 6.1.2). -/

open TcpProtoSpec TcpProtoSpec.HostForm
set_option autoImplicit false

namespace TcpLayerTimerStart
open TcpLayerEcnEcho TcpLayerRtoWhole
variable {Message : Type}

/-- An acknowledgment that comes while the window is zero, or makes it zero, with nothing outstanding.
It moves the time of a segment that was put off (`deferredRtoOrigin`). -/
def ClosesWindow (a : Agreed) (before : List (Entry Message)) (x : Rx) : Prop :=
  x.seg.header.flags.ack = true ∧ x.d.action = .process ∧
    (zeroWindowRegime a (proj before) = true ∨ zeroWindowRegime a (proj before ++ [.received x]) = true) ∧
    earliestOutstanding a (proj before) = none

/-- The entry starts, or starts again, the retransmission timer of the segment at `y`. A segment put off
starts it only when none runs: "if the timer is not running, start it running" (RFC 6298 5.1). -/
def startsTimer (a : Agreed) (before : List (Entry Message)) (y : UInt32) : Entry Message → Prop
  | .sent x _ => x.seg.header.flags.rst = false ∧ occupies x.seg y = true
  | .lowerDeferred _ seq _ => seq = y ∧ earliestRtoPosition a before = none
  | .received x _ => acksNew a (proj before) x = true ∨ EchoAtOneSegment a before x ∨ ClosesWindow a before x
  | .timerExpired _ => (earliestRtoPosition a before).isSome = true
  | _ => False

/-- No segment among `es`, which come after `log`, acknowledges new data. -/
def NoneNew (a : Agreed) (log es : List (Entry Message)) : Prop :=
  ∀ j x m, es[j]? = some (.received x m) → acksNew a (proj (log ++ es.take j)) x = false

/-- The timer that the entry `k` of the log started still runs: "When an ACK is received that acknowledges new data,
restart the retransmission timer" (RFC 6298 5.3), and none came since. The hold of an ECN-Echo, which a segment that came
starts, goes on over such an ACK. -/
def StillRuns (a : Agreed) (log : List (Entry Message)) (k : Nat) (e : Entry Message) : Prop :=
  (∃ x m, e = .received x m) ∨ NoneNew a (log.take (k + 1)) (log.drop (k + 1))

/-- `timer` runs out at most the whole timeout after an entry of the log that is `P` of what was
before it, and that timer still runs. -/
def StartedBy (p : RtoProfile) (a : Agreed) (log : List (Entry Message))
    (P : List (Entry Message) → Entry Message → Prop) (timer : Rat) : Prop :=
  ∃ k e, log[k]? = some e ∧ P (log.take k) e ∧ StillRuns a log k e ∧
    timer ≤ (e.time : Rat) + wholeRto p a (log.take (reactionEnd log k))

variable {p : RtoProfile} {a : Agreed} {log es : List (Entry Message)}
  {P Q : List (Entry Message) → Entry Message → Prop} {timer timer' : Rat}

theorem NoneNew.of_quiet (quiet : ∀ x m, .received x m ∉ es) : NoneNew a log es :=
  fun _ x m at_ => absurd (List.mem_of_getElem? at_) (quiet x m)

/-- A segment that acknowledges nothing new comes, and no other. -/
theorem NoneNew.arrival {x : Rx} {m : RecvMore} (old : acksNew a (proj log) x = false)
    (quiet : ∀ y n, .received y n ∉ es) : NoneNew a log (.received x m :: es) := fun j y n at_ => by
  cases j with
  | zero => cases at_; simpa using old
  | succ j => exact absurd (List.mem_of_getElem? (List.getElem?_cons_succ.symm.trans at_)) (quiet y n)

theorem StillRuns.append {k : Nat} {e : Entry Message} (runs : StillRuns a log k e) (inside : k < log.length)
    (noNew : NoneNew a log es) : StillRuns a (log ++ es) k e := by
  refine runs.imp_right fun before j x m at_ => ?_
  rw [List.take_append_of_le_length inside, List.drop_append_of_le_length inside] at *
  by_cases old : j < (log.drop (k + 1)).length
  · rw [List.getElem?_append_left old] at at_
    rw [List.take_append_of_le_length old.le]
    exact before j x m at_
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp old)
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at at_
    rw [List.take_length_add_append, ← List.append_assoc, List.take_append_drop]
    exact noNew n x m at_

theorem StartedBy.mono (started : StartedBy p a log P timer) (less : timer' ≤ timer)
    (also : ∀ before e, P before e → Q before e) : StartedBy p a log Q timer' :=
  let ⟨k, e, at_, is_, runs, bound⟩ := started
  ⟨k, e, at_, also _ _ is_, runs, less.trans bound⟩

/-- What an entry sets off does not move the timeout, unless it is a sample. -/
theorem rtoAfter_reaction {e : Entry Message} (reaction : e.isReaction = true) (noSample : e.isRtt = false)
    (tr : List (Entry Message)) : rtoAfter p a (tr ++ [e]) = rtoAfter p a tr := by
  have same : established a (proj (tr ++ [e])) = established a (proj tr) := by
    have quiet : proj (tr ++ [e]) = proj tr ∨ ∃ t, proj (tr ++ [e]) = proj tr ++ [.cwndReduced t] := by
      cases e with
      | wire w => cases w with
        | cwndReduced t => exact Or.inr ⟨t, by simp [proj, Entry.event?, List.filterMap_append]⟩
        | _ => cases reaction
      | congestion | idleRestart | report => exact Or.inl (by simp [proj, Entry.event?, List.filterMap_append])
      | rtt => cases noSample
      | _ => cases reaction
    rcases quiet with same | ⟨t, more⟩
    · rw [same]
    · rw [more]
      unfold established
      rw [Progress.peerSyn_quiet, Progress.sndState_quiet] <;> trivial
  rw [rtoAfter_snoc]
  unfold rtoStep
  cases e with
  | rtt => cases noSample
  | wire | congestion | idleRestart | report => dsimp only; rw [same]; simp
  | _ => cases reaction

theorem rtoAfter_reactions (reactions : ∀ e ∈ es, e.isReaction = true ∧ e.isRtt = false) :
    rtoAfter p a (log ++ es) = rtoAfter p a log := by
  induction es using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton pre e ih =>
    obtain ⟨reaction, noSample⟩ := reactions e (List.mem_append_right _ List.mem_cons_self)
    rw [← List.append_assoc, rtoAfter_reaction reaction noSample,
      ih fun x member => reactions x (List.mem_append_left _ member)]

/-- The timeout after an entry and what it set off is the one after any log that goes on from there
without a sample next. -/
theorem wholeRto_reactionEnd_append {k : Nat} {e : Entry Message} (at_ : log[k]? = some e)
    (noSample : ∀ x ∈ es.takeWhile Entry.isReaction, x.isRtt = false) :
    wholeRto p a ((log ++ es).take (reactionEnd (log ++ es) k)) =
      wholeRto p a (log.take (reactionEnd log k)) := by
  obtain ⟨inside, -⟩ := List.getElem?_eq_some_iff.mp at_
  have rest : (log ++ es).drop (k + 1) = log.drop (k + 1) ++ es := List.drop_append_of_le_length (by omega)
  have size : (log.drop (k + 1)).length = log.length - (k + 1) := List.length_drop
  by_cases all : ∀ x ∈ log.drop (k + 1), x.isReaction = true
  · have here : reactionEnd log k = log.length := by
      unfold reactionEnd
      dsimp only
      rw [← List.append_nil (log.drop (k + 1)), List.takeWhile_append_of_pos all, List.takeWhile_nil,
        List.append_nil, size]
      omega
    have there : reactionEnd (log ++ es) k = log.length + (es.takeWhile Entry.isReaction).length := by
      unfold reactionEnd
      dsimp only
      rw [rest, List.takeWhile_append_of_pos all, List.length_append, size]
      omega
    have part : es.take (es.takeWhile Entry.isReaction).length = es.takeWhile Entry.isReaction :=
      List.prefix_iff_eq_take.mp (List.takeWhile_prefix _) |>.symm
    rw [here, there, List.take_length, List.take_length_add_append, part]
    refine wholeRto_same (rtoAfter_reactions fun x member => ⟨?_, noSample x member⟩) noSample
    exact List.all_eq_true.mp List.all_takeWhile x member
  · have short : (log.drop (k + 1) ++ es).takeWhile Entry.isReaction =
        (log.drop (k + 1)).takeWhile Entry.isReaction := by
      rw [List.takeWhile_append, ite_eq_right]
      intro whole
      exact all (List.all_eq_true.mp ((List.takeWhile_prefix _).eq_of_length whole ▸ List.all_takeWhile))
    have same : reactionEnd (log ++ es) k = reactionEnd log k := by
      unfold reactionEnd
      dsimp only
      rw [rest, short]
    have fits : reactionEnd log k ≤ log.length := by
      unfold reactionEnd
      dsimp only
      have := (List.takeWhile_prefix (l := log.drop (k + 1)) Entry.isReaction).length_le
      omega
    rw [same, List.take_append_of_le_length fits]

/-- The log goes on without a sample next and without an ACK of new data, and the timer is not set later. -/
theorem StartedBy.append (started : StartedBy p a log P timer) (less : timer' ≤ timer)
    (noSample : ∀ x ∈ es.takeWhile Entry.isReaction, x.isRtt = false) (noNew : NoneNew a log es) :
    StartedBy p a (log ++ es) P timer' := by
  obtain ⟨k, e, at_, is_, runs, bound⟩ := started
  obtain ⟨inside, -⟩ := List.getElem?_eq_some_iff.mp at_
  refine ⟨k, e, by rw [List.getElem?_append_left inside]; exact at_, ?_, runs.append inside noNew, ?_⟩
  · rw [List.take_append_of_le_length (by omega)]
    exact is_
  · rw [wholeRto_reactionEnd_append at_ noSample]
    exact less.trans bound

/-- The timer is set by the first entry of a step for the timeout after the whole step: only what the
entry set off has moved that timeout. -/
theorem StartedBy.set {e : Entry Message} (is_ : P log e)
    (quiet : rtoAfter p a (log ++ e :: es) =
      rtoAfter p a (log ++ e :: es.takeWhile Entry.isReaction))
    (noSamples : ∀ x ∈ es.dropWhile Entry.isReaction, x.isRtt = false)
    (runs : (∃ x m, e = .received x m) ∨ ∀ x m, .received x m ∉ es)
    (bound : timer ≤ (e.time : Rat) + wholeRto p a (log ++ e :: es)) :
    StartedBy p a (log ++ e :: es) P timer := by
  refine ⟨log.length, e, by simp, by simpa using is_, runs.imp_right fun quiet => .of_quiet (by simpa using quiet), ?_⟩
  have split : log ++ e :: es = (log ++ e :: es.takeWhile Entry.isReaction) ++ es.dropWhile Entry.isReaction := by
    simp [List.takeWhile_append_dropWhile]
  have cut : (log ++ e :: es).take (reactionEnd (log ++ e :: es) log.length) =
      log ++ e :: es.takeWhile Entry.isReaction := by
    have : reactionEnd (log ++ e :: es) log.length =
        (log ++ e :: es.takeWhile Entry.isReaction).length := by
      unfold reactionEnd
      dsimp only
      rw [show (log ++ e :: es).drop (log.length + 1) = es by simp]
      simp only [List.length_append, List.length_cons]
      omega
    rw [this, split, List.take_left]
  rw [cut]
  rw [split] at quiet bound
  rwa [wholeRto_same quiet noSamples] at bound

end TcpLayerTimerStart
