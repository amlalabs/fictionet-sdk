import StackProofs.Acceptance.OnMemory
import LinkLayer.Top.Form.StartTick
import StackProofs.Top.Accept.LinkDuties

/-! # The link's record without the ticks of its start

A network begins its records empty, but the link's own log begins with the ticks that took it to the time it was
made at. The log without them is one the rules allow, with the same crossings (`kept_left_out`), and each of its
deadlines is one of the whole log (`deadline_left_out`). -/

open Machines Machines.Rfc Machines.Calls LinkLayerForm StackGlue.Poll

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

variable {c : _root_.Link.Calls.Config} {s : Settings} {mtu : Aeneas.Std.U32} {medium : fictionet_layer_link.Medium}
  {k : lm.State} {start l : List LinkConfigEv} {h : List PollLinkEv} {t : Nat}
  {ahead : Prop}

private theorem side_left_out {A : Type} (side : LinkConfigEv → List A) (silent : ∀ t, side (.normal (.tick t)) = [])
    (ticks : OnlyTicks start) : (start ++ l).flatMap side = l.flatMap side := by
  rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr fun e there => ?_, List.nil_append]
  obtain ⟨t, rfl⟩ := ticks e there
  exact silent t

/-- The log without the ticks is kept, with everything that crossed. -/
theorem kept_left_out (ticks : OnlyTicks start) (late : TaughtLate c l)
    (kept : Kept (linkConfigRfc c) _root_.Link.Calls.linkReading (start ++ l) h) :
    Kept (linkConfigRfc c) _root_.Link.Calls.linkReading l h := by
  obtain ⟨cs, runs⟩ := kept.allowed
  obtain ⟨cs', runs', -⟩ := ticks_left_out ticks late runs
  exact
    { allowed := ⟨cs', runs'⟩
      below := (side_left_out _ (fun _ => rfl) ticks).symm.trans kept.below
      above := (side_left_out _ (fun _ => rfl) ticks).symm.trans kept.above
      up := by
        have := kept.up
        rwa [madeUp, side_left_out _ (fun _ => rfl) ticks] at this
      down := by
        have := kept.down
        rwa [madeDown, side_left_out _ (fun _ => rfl) ticks] at this }

/-- The link's clock is not past the last event of its log. -/
theorem link_now_le (rel : configuredLinkLogRelForMedium c mtu medium ahead k l h) :
    k.now.val ≤ (linkConfigRfc c).latest l := by
  unfold configuredLinkLogRelForMedium at rel
  split at rel
  · exact rel.1.now_le_latest
  · split at rel
    · obtain ⟨⟨cs, body⟩, -⟩ := rel; exact (linkConfigRuns_latest body.runs body.inv).ge
    · obtain ⟨⟨cs, body⟩, -⟩ := rel
      rw [← linkConfigRuns_clock_eq_latest body.runs]
      exact body.inv.shadow.clock_eq.ge

/-- From the link's clock on, the log can be finished without the ticks when it can with them, or at any time. -/
private theorem recoverable_left_out {W : Type}
    {duties : Machines.Rfc LinkEvent _root_.Link.Calls.Below _root_.Link.Calls.Up W _root_.Link.Calls.Down}
    (of_ : Duties c duties) (rel : configuredLinkLogRelForMedium c mtu medium ahead k (start ++ l) h) (quiet : NoAddressCall h)
    (ticks : OnlyTicks start) (late : TaughtLate c l) (le : k.now.val ≤ t) :
    ((duties.Recoverable (l.map .of) t ↔ (linkConfigRfc c).Recoverable (start ++ l) t) ∧
        (linkConfigRfc c).latest l = (linkConfigRfc c).latest (start ++ l)) ∨
      (∀ t', duties.Recoverable (l.map .of) t') ∧ (linkConfigRfc c).Finished (start ++ l) := by
  have setters : BySetters l := fun e there =>
    bySetters_of_kept (configured_kept rel) quiet e (List.mem_append_right _ there)
  obtain ⟨cs, runs, settled⟩ := configured_settled rel le
  obtain ⟨cs', runs', same | ⟨all, done, -⟩⟩ := ticks_left_out ticks late runs
  · subst same
    refine .inl ⟨(recoverable_iff of_ setters runs' settled).trans ?_,
      (linkConfigRuns_clock_eq_latest runs').symm.trans (linkConfigRuns_clock_eq_latest runs)⟩
    rcases settled with finishes | late
    · exact iff_of_true (finishes.recoverable runs') (finishes.recoverable runs)
    · exact iff_of_false (late.not_recoverable runs') (late.not_recoverable runs)
  · exact .inr ⟨fun t' => (recoverable_iff of_ setters runs' (.inl (all t'))).mpr ((all t').recoverable runs'), done⟩

/-- A deadline of the link's record, under both forms the text of the whole stack asks, is one of the whole log. -/
theorem deadline_left_out (rel : configuredLinkLogRelForMedium s.link mtu medium ahead k (start ++ l) h) (quiet : NoAddressCall h)
    (ticks : OnlyTicks start) (late : TaughtLate s.link l)
    (due : Deadline (linkRules s) (l.map .of) t ∨ Deadline (linkDuties s) (l.map .of) t) :
    Deadline (linkConfigRfc s.link) (start ++ l) t := by
  have now := link_now_le rel
  have on : ∀ {W : Type} {duties : Machines.Rfc LinkEvent _root_.Link.Calls.Below _root_.Link.Calls.Up W
      _root_.Link.Calls.Down}, Duties s.link duties → Deadline duties (l.map .of) t →
      Deadline (linkConfigRfc s.link) (start ++ l) t := by
    intro W duties of_ ⟨can, missed⟩
    rcases recoverable_left_out of_ rel quiet ticks late now with ⟨here, latest⟩ | ⟨all, -⟩
    · rw [duties_latest of_, latest] at can
      have later : k.now.val ≤ t := by
        by_contra before
        exact missed (can.mono (by omega))
      rcases recoverable_left_out of_ rel quiet ticks late later with ⟨there, -⟩ | ⟨all, -⟩
      · exact ⟨here.mp can, fun still => missed (there.mpr still)⟩
      · exact absurd (all t) missed
    · exact absurd (all t) missed
  rcases due with due | due
  · exact on linkForm_duties due
  · exact on (linkDuties_duties s) due

/-- A call of the link that keeps the whole log in time keeps the one without the ticks in time. -/
theorem onTime_left_out {W : Type} {k' : lm.State} {es : List LinkConfigEv} {h' : List PollLinkEv} {t' : Nat}
    {duties : Machines.Rfc LinkEvent _root_.Link.Calls.Below _root_.Link.Calls.Up W _root_.Link.Calls.Down}
    (of_ : Duties c duties) (before : configuredLinkLogRelForMedium c mtu medium ahead k (start ++ l) h) (quiet : NoAddressCall h)
    (after : configuredLinkLogRelForMedium c mtu medium ahead k' (start ++ l ++ es) h') (quiet' : NoAddressCall h')
    (ticks : OnlyTicks start) (late : TaughtLate c (l ++ es)) (le : k.now.val ≤ t') (le' : k'.now.val ≤ t)
    (onTime : OnTime (linkConfigRfc c) (start ++ l) es t t') : OnTime duties (l.map .of) (es.map .of) t t' := by
  intro can
  rw [← List.map_append]
  have whole : (linkConfigRfc c).Recoverable (start ++ l) t' := by
    rcases recoverable_left_out of_ before quiet ticks late.left le with ⟨here, -⟩ | ⟨-, done⟩
    · exact here.mp can
    · exact .of_finished done t'
  have still := onTime whole
  rw [List.append_assoc] at after still
  rcases recoverable_left_out of_ after quiet' ticks late le' with ⟨here, -⟩ | ⟨all, -⟩
  · exact here.mpr still
  · exact all t

#print axioms kept_left_out
#print axioms deadline_left_out
#print axioms onTime_left_out

end StackAccept
