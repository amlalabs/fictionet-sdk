module

public import NetSorted
public import NetLookup
public import NetTimeFacts

@[expose] public section

/-! # The windows' timeline

Theorems about the Aeneas translation of `network/src/timeline.rs`.

A pair's segments answer for its windows `ws` (`SegInv`): the starts rise
from 0, every window start and stop is a segment start, every later start is
one of the allowed boundaries `B`, and a segment's effect is that of the first
window of `ws` live at its start. Between two starts no window starts or
stops, so the first live window at any time is the one at the segment's start
(`steady`). `phase_spec` then says a pair's phase is the spec's condition and
its next window boundary.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetTimeFacts NetSorted

namespace NetTimeline

abbrev Segment := fictionet_network.timeline.Segment

/-- The translation's condition as the spec's. -/
def specCondition : fictionet_network.setup.Condition → NetworkSpec.Condition
  | .Open d => .open d.val
  | .Drop => .drop
  | .Hold => .hold

/-- A world time's value. -/
def tval (t : Time) : Nat := @UScalar.val UScalarTy.U64 t

structure SegInv (ws : List NetworkSpec.Window) (B : List Nat) (segs : List Segment) : Prop where
  zero : ∃ h : 0 < segs.length, (segs[0]'h).start.val = 0
  inc : ∀ i j (hi : i < segs.length) (hj : j < segs.length), i < j →
    segs[i].start.val < segs[j].start.val
  cover : ∀ b ∈ bounds ws, ∃ i, ∃ hi : i < segs.length, segs[i].start.val = b
  src : ∀ i (hi : i < segs.length), 0 < i → segs[i].start.val ∈ B
  eff : ∀ i (hi : i < segs.length), segs[i].effect.map specCondition =
    (ws.find? (fun w => live w segs[i].start.val)).map NetworkSpec.Window.effect

theorem mono {ws B segs} (inv : SegInv ws B segs) (i j : Nat) (hi : i < segs.length)
    (hj : j < segs.length) (h : i ≤ j) : segs[i].start.val ≤ segs[j].start.val := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact Nat.le_of_lt (inv.inc i j hi hj h)
  · subst h; exact Nat.le_refl _

theorem start_mem (w : NetworkSpec.Window) (ws : List NetworkSpec.Window) (h : w ∈ ws) :
    w.start ∈ bounds ws := by
  simp only [bounds, List.mem_flatMap]
  exact ⟨w, h, by simp⟩

theorem stop_mem (w : NetworkSpec.Window) (ws : List NetworkSpec.Window) (h : w ∈ ws) (t : Nat)
    (ht : w.stop = some t) : t ∈ bounds ws := by
  simp only [bounds, List.mem_flatMap]
  exact ⟨w, h, by simp [ht]⟩

/-- No window starts or stops inside a segment. -/
theorem steady {ws B segs} (inv : SegInv ws B segs) (i : Nat) (hi : i < segs.length) (now : Nat)
    (h1 : segs[i].start.val ≤ now) (h2 : ∀ hj : i + 1 < segs.length, now < segs[i + 1].start.val) :
    ∀ w ∈ ws, live w now = live w segs[i].start.val := by
  intro w hw
  -- A start at index `j` is at or before `now` exactly when it is at or before segment `i`'s.
  have side : ∀ b ∈ bounds ws, (b ≤ now ↔ b ≤ segs[i].start.val) := by
    intro b hb
    obtain ⟨j, hj, hjb⟩ := inv.cover b hb
    subst hjb
    constructor
    · intro h
      rcases Nat.lt_or_ge i j with hij | hij
      · have := mono inv (i + 1) j (by omega) hj (by omega)
        have := h2 (by omega)
        omega
      · exact mono inv j i hj hi hij
    · intro h; omega
  have hs := side w.start (start_mem w ws hw)
  simp only [live]
  congr 1
  · exact decide_eq_decide.mpr hs
  · cases ht : w.stop with
    | none => rfl
    | some t =>
      have := side t (stop_mem w ws hw t ht)
      simp only [Option.map_some, Option.getD_some]
      exact decide_eq_decide.mpr (by omega)

theorem after_pure (now : U64) :
    Pure fictionet_network.timeline.After.Insts.Fictionet_networkSortedBelowSegment ⟨now⟩
      (fun s => decide (s.start.val ≤ now.val)) := by
  intro k
  simp only [fictionet_network.timeline.After.Insts.Fictionet_networkSortedBelowSegment.below]
  congr 1

theorem after_ordered {ws B segs} (inv : SegInv ws B segs) (now : U64) :
    Ordered (fun s : Segment => decide (s.start.val ≤ now.val)) segs := by
  intro i j hi hj hij h
  simp only [decide_eq_true_eq] at h ⊢
  have := mono inv i j hi hj hij
  omega

/-- A pair's phase at `now` is the spec's condition among its windows, and
its next boundary the one `wake` folds for. -/
theorem phase_spec (self : fictionet_network.timeline.Windows) (pair : Usize) (now : Time)
    (ws : List NetworkSpec.Window) (B : List Nat) (hp : pair.val < self.pairs.val.length)
    (inv : SegInv ws B (self.pairs.val[pair.val]).segments.val) (hB : ∀ b ∈ B, b ∈ bounds ws) :
    fictionet_network.timeline.Windows.phase self pair now ⦃ ph =>
      specCondition ph.effect =
        ((ws.find? (fun w => live w (tval now))).map NetworkSpec.Window.effect).getD (.open 0) ∧
      ph.until.map tval = nextBoundary ws (tval now) ⦄ := by
  unfold fictionet_network.timeline.Windows.phase
  step as ⟨p, hpv⟩
  rw [← hpv] at inv
  have hz := inv.zero
  obtain ⟨h0, hs0⟩ := hz
  step with place_of_spec _ (alloc.vec.Vec.deref p.segments) ({ now := now } : fictionet_network.timeline.After) _ (after_pure now)
    (by rw [NetLookup.deref_val]; exact after_ordered inv now) as ⟨next, hnext⟩
  rw [NetLookup.deref_val] at hnext
  obtain ⟨hle, hbelow, habove⟩ := hnext
  have hpos : 0 < next.val := by
    rcases Nat.eq_zero_or_pos next.val with h | h
    · have := habove 0 h0 (by omega)
      simp only [decide_eq_false_iff_not] at this
      exact absurd (by rw [hs0]; exact Nat.zero_le _) this
    · exact h
  step as ⟨i, hi⟩
  have hilt : i.val < p.segments.val.length := by omega
  step as ⟨s1, hs1⟩
  have hnow1 : s1.start.val ≤ tval now := by
    have := hbelow i.val hilt (by omega)
    simp only [decide_eq_true_eq] at this
    rw [hs1]; exact this
  have hnow2 : ∀ hj : i.val + 1 < p.segments.val.length,
      tval now < (p.segments.val[i.val + 1]).start.val := by
    intro hj
    have := habove (i.val + 1) hj (by omega)
    simp only [decide_eq_false_iff_not] at this
    unfold tval; omega
  have hfind : ws.find? (fun w => live w (tval now)) =
      ws.find? (fun w => live w s1.start.val) := by
    apply NetRouteFacts.find?_congr'
    intro w hw
    rw [hs1]
    exact steady inv i.val hilt (tval now) (by rw [← hs1]; exact hnow1) hnow2 w hw
  have heff := inv.eff i.val hilt
  rw [← hs1] at heff
  have hbounds_until : ∀ hn : next.val < p.segments.val.length,
      IsNext (bounds ws) (tval now) (some (p.segments.val[next.val]).start.val) := by
    intro hn
    refine ⟨hB _ (inv.src next.val hn hpos), ?_, fun b hb hlt => ?_⟩
    · have := habove next.val hn (Nat.le_refl _)
      simp only [decide_eq_false_iff_not] at this
      unfold tval; omega
    · obtain ⟨j, hj, hjb⟩ := inv.cover b hb
      subst hjb
      rcases Nat.lt_or_ge j next.val with hjn | hjn
      · have := hbelow j hj hjn
        simp only [decide_eq_true_eq] at this
        unfold tval at hlt; omega
      · exact mono inv next.val j hn hj hjn
  have hbounds_none : next.val = p.segments.val.length → IsNext (bounds ws) (tval now) none := by
    intro hn b hb
    obtain ⟨j, hj, hjb⟩ := inv.cover b hb
    subst hjb
    have := hbelow j hj (by omega)
    simp only [decide_eq_true_eq] at this
    unfold tval; exact this
  have heffect : ∀ effect : fictionet_network.setup.Condition,
      effect = (match s1.effect with | none => fictionet_network.setup.Condition.Open 0#u64 | some e => e) →
      specCondition effect =
        ((ws.find? (fun w => live w (tval now))).map NetworkSpec.Window.effect).getD (.open 0) := by
    intro effect he
    rw [hfind]
    cases hse : s1.effect with
    | none =>
      rw [hse] at he heff
      simp only [Option.map_none] at heff
      rw [← heff, he]
      rfl
    | some e =>
      rw [hse] at he heff
      simp only [Option.map_some] at heff
      rw [← heff, he]
      rfl
  cases hse : s1.effect with
  | none =>
    simp only [bind_ok]
    split
    · rename_i hn
      step as ⟨s2, hs2⟩
      refine ⟨heffect _ (by rw [hse]), ?_⟩
      rw [nextBoundary_iff ws (tval now) _ (hbounds_until (by scalar_tac))]
      simp [hs2, tval]
    · rename_i hn
      rw [spec_ok]
      refine ⟨heffect _ (by rw [hse]), ?_⟩
      rw [nextBoundary_iff ws (tval now) _ (hbounds_none (by scalar_tac))]
      rfl
  | some e =>
    simp only [bind_ok]
    split
    · rename_i hn
      step as ⟨s2, hs2⟩
      refine ⟨heffect _ (by rw [hse]), ?_⟩
      rw [nextBoundary_iff ws (tval now) _ (hbounds_until (by scalar_tac))]
      simp [hs2, tval]
    · rename_i hn
      rw [spec_ok]
      refine ⟨heffect _ (by rw [hse]), ?_⟩
      rw [nextBoundary_iff ws (tval now) _ (hbounds_none (by scalar_tac))]
      rfl

theorem config_phase_spec (self : fictionet_network.setup.Config) (pair : Usize) (now : Time)
    (ws : List NetworkSpec.Window) (B : List Nat) (hp : pair.val < self.windows.pairs.val.length)
    (inv : SegInv ws B (self.windows.pairs.val[pair.val]).segments.val) (hB : ∀ b ∈ B, b ∈ bounds ws) :
    fictionet_network.setup.Config.phase self pair now ⦃ ph =>
      specCondition ph.effect =
        ((ws.find? (fun w => live w (tval now))).map NetworkSpec.Window.effect).getD (.open 0) ∧
      ph.until.map tval = nextBoundary ws (tval now) ⦄ := by
  unfold fictionet_network.setup.Config.phase
  exact phase_spec self.windows pair now ws B hp inv hB

#print axioms steady
#print axioms phase_spec
#print axioms config_phase_spec

end NetTimeline
