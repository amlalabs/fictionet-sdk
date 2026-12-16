import StackProofs.Top.Glue.PollNativeOwedOutputCallbackLedgerStep

/-! Chronological occurrence indices for the native owed-frame history. -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host
open fictionet_layer_ip

set_option autoImplicit false

namespace StackGlue.Poll

abbrev OwedWireOrigin := (List UInt8 × Nat) × Nat

private def originatedWires (log : List IpNativeRoutedEv) : List (List UInt8 × Nat) :=
  (log.flatMap owedMade).map owedWire

/-- Each step extends existing origin indices only with frames made by that
step. The frames sent and still owed read back the same native step. -/
inductive OwedOriginHistory
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) : List IpNativeRoutedEv → IpEvolvedState →
      List OwedWireOrigin → List OwedWireOrigin → Prop where
  | start {state} (initial : ipEvolvedStart c₀ e4₀ six₀ (fun _ => True) state) :
      OwedOriginHistory c₀ e4₀ g4 g6 six₀ [] state [] []
  | snoc {log before after event sent pending emitted remaining}
      (history : OwedOriginHistory c₀ e4₀ g4 g6 six₀ log before sent pending)
      (step : IpNativeRoutedStep c₀ g4 g6 before event after)
      (selection : (emitted ++ remaining).Sublist
        (pending ++ ((owedMade event).map owedWire).zipIdx (originatedWires log).length))
      (emission : emitted.map Prod.fst = (owedSent event).map owedWire)
      (waiting : remaining.map Prod.fst = after.q.owed.map owedWire) :
      OwedOriginHistory c₀ e4₀ g4 g6 six₀ (log ++ [event]) after (sent ++ emitted) remaining

theorem OwedOriginHistory.wire_readback
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {log : List IpNativeRoutedEv} {state : IpEvolvedState}
    {sent pending : List OwedWireOrigin}
    (history : OwedOriginHistory c₀ e4₀ g4 g6 six₀ log state sent pending) :
    sent.map Prod.fst = (log.flatMap owedSent).map owedWire ∧
      pending.map Prod.fst = state.q.owed.map owedWire := by
  induction history with
  | start initial => simp [initial.2.2.2.2.1.2.1]
  | snoc _ _ _ emission waiting ih =>
    refine ⟨?_, waiting⟩
    simp only [List.map_append, List.flatMap_append, List.flatMap_singleton, ih.1, emission]

/-- Lift a reached native run one step at a time. A choice of origin made at
an earlier step remains fixed as the execution continues. -/
theorem ipNativeRoutedRuns_owed_origins
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {log : List IpNativeRoutedEv} {state : IpEvolvedState}
    (run : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log state) :
    ∃ sent pending, OwedOriginHistory c₀ e4₀ g4 g6 six₀ log state sent pending := by
  induction run with
  | nil initial => exact ⟨[], [], .start initial⟩
  | @snoc earlier before after event _ step ih =>
    obtain ⟨sent, pending, history⟩ := ih
    let born := ((owedMade event).map owedWire).zipIdx (originatedWires earlier).length
    have mapped : (pending ++ born).map Prod.fst =
        (before.q.owed ++ owedMade event).map owedWire := by
      simp only [List.map_append, history.wire_readback.2, born, List.zipIdx_map_fst]
    have wireStep := ipNativeRoutedStep_owed step
    rw [← mapped, List.map_append] at wireStep
    obtain ⟨selected, physical, wires⟩ := List.sublist_map_iff.mp wireStep
    obtain ⟨emitted, remaining, split, readEmitted, readRemaining⟩ :=
      List.map_eq_append_iff.mp wires.symm
    rw [split] at physical
    exact ⟨_, _, .snoc history step physical readEmitted readRemaining⟩

private theorem originatedWires_snoc (log : List IpNativeRoutedEv) (event : IpNativeRoutedEv) :
    originatedWires (log ++ [event]) = originatedWires log ++ (owedMade event).map owedWire := by
  simp only [originatedWires, List.flatMap_append, List.flatMap_singleton, List.map_append]

/-- The selected origins are a subsequence of the numbered creation events.
The sent prefix is never selected by another step. -/
theorem OwedOriginHistory.selection
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {log : List IpNativeRoutedEv} {state : IpEvolvedState}
    {sent pending : List OwedWireOrigin}
    (history : OwedOriginHistory c₀ e4₀ g4 g6 six₀ log state sent pending) :
    (sent ++ pending).Sublist (originatedWires log).zipIdx := by
  induction history with
  | start _ => exact .slnil
  | snoc _ _ selected _ _ ih =>
    rw [originatedWires_snoc, List.zipIdx_append, Nat.zero_add, List.append_assoc]
    exact ((List.Sublist.refl _).append selected).trans (by
      rw [← List.append_assoc]
      exact ih.append (.refl _))

/-- Emitted and queued occurrences have distinct origins even for
byte-identical frames. -/
theorem OwedOriginHistory.distinct
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {log : List IpNativeRoutedEv} {state : IpEvolvedState}
    {sent pending : List OwedWireOrigin}
    (history : OwedOriginHistory c₀ e4₀ g4 g6 six₀ log state sent pending) :
    ((sent ++ pending).map Prod.snd).Nodup := by
  have ids := history.selection.map Prod.snd
  rw [List.zipIdx_map_snd] at ids
  exact ids.nodup (List.nodup_range' 1)

private theorem owedMade_at_event
    (log : List IpNativeRoutedEv) {ordinal : Nat} {frame : StackBoundary.Frame}
    (stored : (log.flatMap owedMade)[ordinal]? = some frame) :
    ∃ prior event later localIndex,
      log = prior ++ event :: later ∧
      ordinal = (prior.flatMap owedMade).length + localIndex ∧
      (owedMade event)[localIndex]? = some frame := by
  induction log generalizing ordinal with
  | nil => simp at stored
  | cons event later ih =>
    rw [List.flatMap_cons] at stored
    by_cases inEvent : ordinal < (owedMade event).length
    · rw [List.getElem?_append_left inEvent] at stored
      exact ⟨[], event, later, ordinal, rfl, by simp, stored⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt inEvent)] at stored
      obtain ⟨prior, created, rest, localIndex, chain, index, read⟩ := ih stored
      refine ⟨event :: prior, created, rest, localIndex, congrArg (event :: ·) chain, ?_, read⟩
      simp only [List.flatMap_cons, List.length_append]
      omega

/-- Resolve any emitted or still-queued ordinal to its exact creation event
and frame in the same history. Identical bytes do not identify occurrences. -/
theorem OwedOriginHistory.origin_of_mem
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {log : List IpNativeRoutedEv} {state : IpEvolvedState}
    {sent pending : List OwedWireOrigin}
    (history : OwedOriginHistory c₀ e4₀ g4 g6 six₀ log state sent pending)
    {entry : OwedWireOrigin} (member : entry ∈ sent ++ pending) :
    ∃ prior event later localIndex frame,
      log = prior ++ event :: later ∧
      entry.2 = (prior.flatMap owedMade).length + localIndex ∧
      (owedMade event)[localIndex]? = some frame ∧ owedWire frame = entry.1 := by
  have indexed := List.mem_zipIdx_iff_getElem?.mp (history.selection.subset member)
  unfold originatedWires at indexed
  rw [List.getElem?_map] at indexed
  obtain ⟨frame, stored, bytes⟩ := Option.map_eq_some_iff.mp indexed
  obtain ⟨prior, event, later, localIndex, chain, ordinal, created⟩ := owedMade_at_event log stored
  exact ⟨prior, event, later, localIndex, frame, chain, ordinal, created, bytes⟩

/-- Read a transition on the selected origin history, with its actual
prefix state and the suffix to the same final state. -/
theorem OwedOriginHistory.step_of_split
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {log : List IpNativeRoutedEv} {state : IpEvolvedState}
    {sent pending : List OwedWireOrigin}
    (history : OwedOriginHistory c₀ e4₀ g4 g6 six₀ log state sent pending)
    {prior later : List IpNativeRoutedEv} {event : IpNativeRoutedEv}
    (split : log = prior ++ event :: later) :
    ∃ pre post priorSent priorPending,
      OwedOriginHistory c₀ e4₀ g4 g6 six₀ prior pre priorSent priorPending ∧
      IpNativeRoutedStep c₀ g4 g6 pre event post ∧
      Machines.Rfc.Runs (· = post) (IpNativeRoutedStep c₀ g4 g6) later state := by
  induction history generalizing prior later with
  | start _ =>
    have length := congrArg List.length split
    simp at length
  | @snoc earlier before after last sent waiting _ _ priorRun step _ _ _ ih =>
    cases later using List.reverseRecOn with
    | nil =>
      obtain ⟨priorEq, lastEq⟩ := List.append_inj' split (by rfl)
      subst prior
      have same := List.singleton_inj.mp lastEq
      subst event
      exact ⟨before, after, sent, waiting, priorRun, step, .nil rfl⟩
    | append_singleton residual appended =>
      have split' : earlier ++ [last] = (prior ++ event :: residual) ++ [appended] := by
        simpa only [List.append_assoc, List.cons_append] using split
      obtain ⟨priorEq, lastEq⟩ := List.append_inj' split' (by rfl)
      obtain ⟨pre, post, priorSent, priorPending, reached, creates, finishes⟩ := ih priorEq
      have same := List.singleton_inj.mp lastEq
      subst appended
      exact ⟨pre, post, priorSent, priorPending, reached, creates, .snoc finishes step⟩

/-- Project both the exact creation occurrence and its actual selected routed
step from the origin history. -/
theorem OwedOriginHistory.creation_step
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {log : List IpNativeRoutedEv} {state : IpEvolvedState}
    {sent pending : List OwedWireOrigin}
    (history : OwedOriginHistory c₀ e4₀ g4 g6 six₀ log state sent pending)
    {entry : OwedWireOrigin} (member : entry ∈ sent ++ pending) :
    ∃ prior event later localIndex frame pre post priorSent priorPending,
      log = prior ++ event :: later ∧
      entry.2 = (prior.flatMap owedMade).length + localIndex ∧
      (owedMade event)[localIndex]? = some frame ∧ owedWire frame = entry.1 ∧
      OwedOriginHistory c₀ e4₀ g4 g6 six₀ prior pre priorSent priorPending ∧
      IpNativeRoutedStep c₀ g4 g6 pre event post ∧
      Machines.Rfc.Runs (· = post) (IpNativeRoutedStep c₀ g4 g6) later state := by
  obtain ⟨prior, event, later, localIndex, frame, split, ordinal, created, wire⟩ :=
    history.origin_of_mem member
  obtain ⟨pre, post, priorSent, priorPending, earlier, creates, finishes⟩ :=
    history.step_of_split split
  exact ⟨prior, event, later, localIndex, frame, pre, post, priorSent, priorPending,
    split, ordinal, created, wire, earlier, creates, finishes⟩

#print axioms OwedOriginHistory.wire_readback
#print axioms ipNativeRoutedRuns_owed_origins
#print axioms OwedOriginHistory.selection
#print axioms OwedOriginHistory.distinct
#print axioms OwedOriginHistory.origin_of_mem
#print axioms OwedOriginHistory.step_of_split
#print axioms OwedOriginHistory.creation_step

end StackGlue.Poll
