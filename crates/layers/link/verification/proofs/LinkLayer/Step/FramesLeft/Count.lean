import LinkLayer.Lemmas.WakeProgress.Burst
import LinkLayer.Record.Keeps
import LinkLayer.Top.AsksLeft
import LinkLayer.Top.Learned

/-! # How many frames a link can still send at one time

What it owes, and one for each question that may be asked then: a test of an own address and a solicitation of a
neighbor (`RetransTimer` apart), the Router Solicitations that are left, and an ARP request (a second apart). Each
frame sent takes one away, and no other step at that time adds one. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkRecord LinkLayerState LinkLayerWakeProgress LinkLearn

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {t : U64} {a b c : lm.State} {changed : List Part}

/-- Whether `apart` milliseconds have passed at `t`. -/
def spacedAt (t : U64) (apart : Nat) : When → Bool
  | .Never => true
  | .At last => decide (last.val + apart ≤ t.val)

/-- Whether the test of an own address may ask at `t`. -/
def dadMayAsk (t retrans : U64) (own : nd.Own) : Bool :=
  own.state matches .Tentative && (decide (own.dad.sent = 0#u32) || decide (own.last.val + retrans.val ≤ t.val))

open scoped Classical in
/-- Whether a request may go for a row of the ARP table at `t`. -/
noncomputable def arpMayAsk (t : U64) (row : Neighbour) : Bool := decide (row.kept = .Empty ∨ Spaced row t)

theorem arpMayAsk_iff {t : U64} {row : Neighbour} : arpMayAsk t row = true ↔ row.kept = .Empty ∨ Spaced row t := by
  simp [arpMayAsk]

def testsLeft (t : U64) (s : lm.State) : Nat :=
  (s.nd.own.val.take s.nd.own_len.val).countP (dadMayAsk t s.nd.retrans_ms)

noncomputable def solicitsLeft (t : U64) (s : lm.State) : Nat :=
  asksLeft (spacedAt t s.nd.retrans_ms.val) s.nd.cache.val s.nd.ns_unheld

noncomputable def requestsLeft (t : U64) (s : lm.State) : Nat := (rows s).countP (arpMayAsk t)

/-- The frames the link can still send at `t`. -/
noncomputable def framesAt (t : U64) (s : lm.State) : Nat :=
  s.owed_len.val + testsLeft t s + solicitsLeft t s + rsBurst s + requestsLeft t s

theorem testsLeft_same (keeps : Keeps changed a b)
    (same : ∀ p ∈ [Part.ndOwn, .ndOwnLen, .ndRetransMs], p ∉ changed := by decide) : testsLeft t b = testsLeft t a := by
  unfold testsLeft
  rw [keeps.nd_own (same _ (by decide)), keeps.nd_own_len (same _ (by decide)), keeps.nd_retrans_ms (same _ (by decide))]

theorem solicitsLeft_same (keeps : Keeps changed a b)
    (same : ∀ p ∈ [Part.ndCache, .ndNsUnheld, .ndRetransMs], p ∉ changed := by decide) :
    solicitsLeft t b = solicitsLeft t a := by
  unfold solicitsLeft
  rw [keeps.nd_cache (same _ (by decide)), keeps.nd_ns_unheld (same _ (by decide)), keeps.nd_retrans_ms (same _ (by decide))]

theorem rsBurst_same (keeps : Keeps changed a b)
    (same : ∀ p ∈ [Part.ndSolicitAt, .ndSolicitations], p ∉ changed := by decide) : rsBurst b = rsBurst a := by
  unfold rsBurst
  rw [keeps.nd_solicit_at (same _ (by decide)), keeps.nd_solicitations (same _ (by decide))]

theorem requestsLeft_same (keeps : Keeps changed a b) (same : Part.neighbours ∉ changed := by decide) :
    requestsLeft t b = requestsLeft t a := by
  unfold requestsLeft rows _root_.Link.Calls.LinkMemory.rows
  rw [keeps.neighbours same]

/-- `b` can send no more frames at `t` than `a`, and its clock is that of `a`. -/
structure FramesLe (t : U64) (a b : lm.State) : Prop where
  left : framesAt t b ≤ framesAt t a
  now : b.now = a.now

theorem FramesLe.refl (t : U64) (s : lm.State) : FramesLe t s s := ⟨Nat.le_refl _, rfl⟩

theorem FramesLe.trans (first : FramesLe t a b) (second : FramesLe t b c) : FramesLe t a c :=
  ⟨second.left.trans first.left, second.now.trans first.now⟩

/-- A step that touches no more than what is owed and the Neighbor Cache, and adds to neither. -/
theorem frames_cache (keeps : Keeps changed a b) (owed : b.owed_len.val ≤ a.owed_len.val)
    (solicits : solicitsLeft t b ≤ solicitsLeft t a)
    (same : ∀ p ∈ [Part.now, .neighbours, .ndOwn, .ndOwnLen, .ndRetransMs, .ndSolicitAt, .ndSolicitations],
      p ∉ changed := by decide) : FramesLe t a b := by
  have others (ps : List Part) (among : ∀ p ∈ ps,
      p ∈ [Part.now, .neighbours, .ndOwn, .ndOwnLen, .ndRetransMs, .ndSolicitAt, .ndSolicitations]) :
      ∀ p ∈ ps, p ∉ changed := fun p member => same p (among p member)
  have tests := testsLeft_same (t := t) keeps (others _ (by decide))
  have routers := rsBurst_same keeps (others _ (by decide))
  have requests := requestsLeft_same (t := t) keeps (same _ (by decide))
  exact ⟨by unfold framesAt; omega, keeps.now (same _ (by decide))⟩

/-- A step that touches nothing the count reads, but may drop frames owed. -/
theorem frames_owed (keeps : Keeps changed a b) (owed : b.owed_len.val ≤ a.owed_len.val)
    (same : ∀ p ∈ [Part.now, .neighbours, .ndOwn, .ndOwnLen, .ndRetransMs, .ndSolicitAt, .ndSolicitations],
      p ∉ changed := by decide)
    (cache : ∀ p ∈ [Part.ndCache, .ndNsUnheld, .ndRetransMs], p ∉ changed := by decide) : FramesLe t a b :=
  frames_cache keeps owed (solicitsLeft_same keeps cache).le same

/-- A step that touches nothing the count reads. -/
theorem frames_kept (keeps : Keeps changed a b)
    (same : ∀ p ∈ [Part.now, .neighbours, .ndOwn, .ndOwnLen, .ndRetransMs, .ndSolicitAt, .ndSolicitations],
      p ∉ changed := by decide)
    (cache : ∀ p ∈ [Part.ndCache, .ndNsUnheld, .ndRetransMs], p ∉ changed := by decide)
    (owed : Part.owedLen ∉ changed := by decide) : FramesLe t a b :=
  frames_owed keeps (congrArg (·.val) (keeps.owed_len owed)).le same cache

/-- A step that writes the table of own addresses. -/
theorem frames_tests (keeps : Keeps [.ndOwn, .ndGeneration, .due] a b) (tests : testsLeft t b ≤ testsLeft t a) :
    FramesLe t a b := by
  have solicits := solicitsLeft_same (t := t) keeps
  have routers := rsBurst_same keeps
  have requests := requestsLeft_same (t := t) keeps
  exact ⟨by unfold framesAt; rw [keeps.owed_len]; omega, keeps.now⟩

/-- A step that writes the ARP table. -/
theorem frames_requests (keeps : Keeps [.neighbours, .neighboursUsed, .neighbourHint, .arpDue, .owedUp, .owedUpLen] a b)
    (requests : requestsLeft t b ≤ requestsLeft t a) : FramesLe t a b := by
  have tests := testsLeft_same (t := t) keeps
  have solicits := solicitsLeft_same (t := t) keeps
  have routers := rsBurst_same keeps
  exact ⟨by unfold framesAt; rw [keeps.owed_len]; omega, keeps.now⟩

/-! ## One row written -/

variable {α : Type} {p : α → Bool} {xs : List α} {i : Nat} {old new : α}

theorem countP_set_le (read : xs[i]? = some old) (le : p new = true → p old = true) :
    (xs.set i new).countP p ≤ xs.countP p := by
  have one := countP_set_slot p xs i old new read
  split_ifs at one <;> first | omega | exact absurd (le ‹_›) ‹_›

theorem countP_set_lt (read : xs[i]? = some old) (before : p old = true) (after : p new = false) :
    (xs.set i new).countP p < xs.countP p := by
  have one := countP_set_slot p xs i old new read
  simp only [before, after, Bool.false_eq_true, ↓reduceIte] at one
  omega

/-- One row of the first `n` or behind them written. -/
theorem countP_take_set_le {n : Nat} (read : xs[i]? = some old) (le : p new = true → p old = true) :
    ((xs.set i new).take n).countP p ≤ (xs.take n).countP p := by
  rw [List.take_set]
  by_cases inside : i < n
  · exact countP_set_le (by rw [List.getElem?_take_of_lt inside, read]) le
  · rw [List.set_eq_of_length_le ((List.length_take_le ..).trans (Nat.le_of_not_lt inside))]

end LinkLayerTop
