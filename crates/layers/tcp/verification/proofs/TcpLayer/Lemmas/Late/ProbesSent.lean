import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsQuiet
import TcpLayer.Top.Wake.SpacedProbe

/-! # The probes since the window closed, and those of the wait that stands

`probesSent` leaves out the probes of the log that went before the window closed. All probes of the wait that stands went
after that (`probesSince_after`), so they are the newest of `probesSent`, and the time that `spacedProbe` asks for is
that of the row (`interval_le`). -/

open TcpProtoSpec
open TcpLayerTopInv TcpLayerRtoWhole

set_option autoImplicit false

namespace TcpLayerLate

variable {M : Type} {a : Agreed} {log : List (Entry M)}

theorem probesSent_eq : probesSent a log =
    (probesOf a log).filter fun t => (zeroSinceEff a (proj log)).any fun shut => decide (shut ≤ t) := by
  unfold probesSent probesOf
  rw [List.filter_reverse, List.filter_filterMap]
  congr 2
  funext ⟨before, e⟩
  cases e with
  | sent x => by_cases probe : isWindowProbe a before x.seg = true <;> simp [probe, Option.filter]
  | _ => rfl

private theorem zeroSinceEff_snoc (a : Agreed) (p : List Event) (e : Event) : zeroSinceEff a (p ++ [e]) =
    if adoptedZero a (p ++ [e]) then (zeroSinceEff a p).or (some e.time) else none := by
  rw [zeroSinceEff, Progress.withPrefix_append, List.foldl_append]
  rfl

private theorem event_time {e : Entry M} {ev : Event} (event : e.event? = some ev) : e.time = ev.time := by
  unfold Entry.event? at event
  split at event <;> cases event <;> rfl

/-- The window closed at the time of an entry. -/
private theorem zeroSinceEff_mem {z : Nat} (shut : zeroSinceEff a (proj log) = some z) : ∃ e ∈ log, e.time = z := by
  induction log using List.reverseRecOn with
  | nil => cases shut
  | append_singleton log e ih =>
    have old (shut : zeroSinceEff a (proj log) = some z) : ∃ e' ∈ log ++ [e], e'.time = z :=
      (ih shut).imp fun _ => .imp_left (List.mem_append_left _)
    rw [SendStream.proj_append] at shut
    cases event : e.event? with
    | none => exact old (by simpa [proj, event] using shut)
    | some ev =>
      rw [show proj [e] = [ev] by simp [proj, event], zeroSinceEff_snoc] at shut
      split at shut
      · cases before : zeroSinceEff a (proj log) with
        | some => rw [before] at shut; exact old (before.trans shut)
        | none =>
          rw [before] at shut
          refine ⟨e, List.mem_append_right _ List.mem_cons_self, (event_time event).trans (Option.some.inj shut)⟩
      · cases shut

/-- A probe of the log went at the time of an entry. -/
theorem probe_in_log {t : Nat} (went : t ∈ probesOf a log) : ∃ e ∈ log, e.time = t := by
  obtain ⟨⟨before, e⟩, inside, is⟩ := List.mem_filterMap.mp (List.mem_reverse.mp went)
  obtain ⟨rest, rfl⟩ := SendStream.prefixes_split inside
  refine ⟨e, by simp, ?_⟩
  cases e with
  | sent x =>
    dsimp only at is
    split at is <;> cases is
    rfl
  | _ => cases is

theorem probesSince_after (times : EntryTimesOk log) {t : Nat} (went : t ∈ probesSince a log) :
    (zeroSinceEff a (proj log)).any (fun shut => decide (shut ≤ t)) = true := by
  induction log using List.reverseRecOn with
  | nil => cases went
  | append_singleton log e ih =>
    have old := ih fun i j before x y at_ later => times i j before x y
      (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_)
      (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp later).1]; exact later)
    rw [probesSince_snoc] at went
    split at went
    case isFalse => cases went
    next waits =>
    have shut : adoptedZero a (proj (log ++ [e])) = true := by
      simp only [windowWaits, zeroWindowRegime, Bool.and_eq_true] at waits
      exact waits.1.1.2
    rw [SendStream.proj_append] at shut ⊢
    have grown (went : t ∈ probesSince a log) :
        (zeroSinceEff a (proj log ++ proj [e])).any (fun shut => decide (shut ≤ t)) = true := by
      cases event : e.event? with
      | none => simpa [proj, event] using old went
      | some ev =>
        rw [show proj [e] = [ev] by simp [proj, event]] at shut ⊢
        rw [zeroSinceEff_snoc, shut]
        have := old went
        cases before : zeroSinceEff a (proj log) <;> simp_all
    cases e with
    | sent x m =>
      dsimp only at went
      split at went
      case isFalse => exact grown went
      rcases List.mem_cons.mp went with rfl | went
      · rw [show proj [.sent x m] = [.sent x] from rfl] at shut ⊢
        rw [zeroSinceEff_snoc, shut]
        cases before : zeroSinceEff a (proj log) with
        | none => simp [Event.time]
        | some z =>
          obtain ⟨e, inside, rfl⟩ := zeroSinceEff_mem before
          obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp inside
          have within := (List.getElem?_eq_some_iff.mp at_).1
          simpa [Entry.time] using times i log.length within e (.sent x m) (by rwa [List.getElem?_append_left within]) (by simp)
      · exact grown went
    | _ => exact grown went

/-- The row's wait for its next probe is over by the time that `spacedProbe` gives. -/
theorem interval_le {p : RtoProfile} {last una_since ms : Nat} {earlier older : List Nat} (times : EntryTimesOk log)
    (went : probesSince a log = last :: earlier) (all : probesOf a log = probesSince a log ++ older)
    (before_ : ∀ t ∈ older, t ≤ una_since) (cap : p.cap = some 60000) (capped : ms ≤ 60000)
    (spaced : match (generalizing := false) earlier with
      | [] => (ms : Rat) ≤ wholeRto p a log ∧ ms ≤ 2 * (last - una_since)
      | before :: _ => ms ≤ 2 * (last - before)) : ((last + ms : Nat) : Rat) ≤ spacedProbe p a log := by
  have after {t : Nat} (inside : t ∈ last :: earlier) := probesSince_after times (went ▸ inside)
  have twice {before : Nat} (most : ms ≤ 2 * (last - before)) :
      ((last + ms : Nat) : Rat) ≤ last + min (2 * ((last - before : Nat) : Rat)) 60000 := by
    have capped : (ms : Rat) ≤ 60000 := by exact_mod_cast capped
    have most : (ms : Rat) ≤ 2 * ((last - before : Nat) : Rat) := by exact_mod_cast most
    push_cast
    linarith [le_min most capped]
  unfold spacedProbe
  rw [probesSent_eq, all, went, List.cons_append, List.filter_cons, ite_eq_left (after List.mem_cons_self), cap]
  cases earlier with
  | cons before =>
    rw [List.cons_append, List.filter_cons, ite_eq_left (after (List.mem_cons_of_mem _ List.mem_cons_self))]
    exact twice spaced
  | nil =>
    rw [List.nil_append]
    split
    · next none_ => cases none_
    · next one =>
      obtain ⟨rfl, -⟩ := List.cons.inj one
      push_cast
      linarith [spaced.1]
    · next last' before rest two =>
      obtain ⟨rfl, rest_⟩ := List.cons.inj two
      have := before_ before (List.mem_of_mem_filter (rest_ ▸ List.mem_cons_self))
      exact twice (spaced.2.trans (by omega))

end TcpLayerLate
