import RfcFormTcpCalls

import RfcFormTcpCalls.Bridge
/-! # Queueing an urgent report (`TcpLayerTopDataGeneralUrgentReport`)

`upsertReport_urgent_spec`: queueing `(nm, .urgent n)` into a list of
pending reports that holds at most one urgent report of `nm` replaces that
one, or appends when there is none. The result has no duplicates when the
list had none, and holds exactly `(nm, .urgent n)` and the entries of the
list other than an urgent report of `nm`.
-/

open TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopDataGeneralUrgentReport

/-- `p` is an urgent report of record `nm`. -/
def IsUrgentOf (nm : Nat) (p : Nat × Report) : Prop := ∃ k, p = (nm, .urgent k)

private theorem hit_iff (n nm : Nat) (r' : Report) (k : Nat) :
    (n == nm && sameReportSlot r' (.urgent k)) = true ↔ IsUrgentOf nm (n, r') := by
  unfold IsUrgentOf
  constructor
  · intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hs⟩ := h
    cases r' <;> simp [sameReportSlot] at hs
    exact ⟨_, rfl⟩
  · rintro ⟨k', hk⟩
    cases hk
    simp [sameReportSlot]

/-- What `upsertReport.go` does with an urgent report: when it finds an urgent
report of `nm` it puts `(nm, .urgent n)` in its place, and otherwise it
leaves the list as it was. -/
private theorem go_urgent (nm n : Nat) :
    ∀ xs : List (Nat × Report),
      ((upsertReport.go nm (.urgent n) xs).1 = true →
        ∃ pre post k, xs = pre ++ (nm, .urgent k) :: post ∧
          (∀ p ∈ pre, ¬ IsUrgentOf nm p) ∧
          (upsertReport.go nm (.urgent n) xs).2 = pre ++ (nm, .urgent n) :: post) ∧
      ((upsertReport.go nm (.urgent n) xs).1 = false →
        (upsertReport.go nm (.urgent n) xs).2 = xs ∧ ∀ p ∈ xs, ¬ IsUrgentOf nm p)
  | [] => by simp [upsertReport.go]
  | (m, r') :: rest => by
    have ih := go_urgent nm n rest
    by_cases hhit : (m == nm && sameReportSlot r' (.urgent n)) = true
    · have hu := (hit_iff m nm r' n).mp hhit
      obtain ⟨k, hk⟩ := hu
      cases hk
      refine ⟨fun _ => ⟨[], rest, k, rfl, by simp, ?_⟩, fun h => ?_⟩
      · simp [upsertReport.go, sameReportSlot]
      · simp [upsertReport.go, sameReportSlot] at h
    · have hnu : ¬ IsUrgentOf nm (m, r') := fun h => hhit ((hit_iff m nm r' n).mpr h)
      have hgo : upsertReport.go nm (.urgent n) ((m, r') :: rest) =
          ((upsertReport.go nm (.urgent n) rest).1,
            (m, r') :: (upsertReport.go nm (.urgent n) rest).2) := by
        simp only [upsertReport.go, Bool.not_eq_true] at hhit ⊢
        simp only [hhit, Bool.false_eq_true, ↓reduceIte]
      rw [hgo]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨pre, post, k, hxs, hpre, hout⟩ := ih.1 h
        refine ⟨(m, r') :: pre, post, k, by rw [hxs]; rfl, ?_, by rw [hout]; rfl⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hnu
        · exact hpre p hp
      · obtain ⟨hout, hall⟩ := ih.2 h
        refine ⟨by rw [hout], ?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hnu
        · exact hall p hp

/-- Queueing an urgent report of `nm` into a list with at most one urgent
report of `nm`. -/
theorem upsertReport_urgent_spec (nm n : Nat) (prs : List (Nat × Report)) (hnd : prs.Nodup)
    (huniq : ∀ k k', (nm, .urgent k) ∈ prs → (nm, .urgent k') ∈ prs → k = k') :
    (upsertReport prs nm (.urgent n)).Nodup ∧
    ∀ p, p ∈ upsertReport prs nm (.urgent n) ↔
      (p = (nm, .urgent n) ∨ (p ∈ prs ∧ ¬ IsUrgentOf nm p)) := by
  obtain ⟨hfound, hnot⟩ := go_urgent nm n prs
  unfold upsertReport
  rcases hres : upsertReport.go nm (.urgent n) prs with ⟨found, out⟩
  rw [hres] at hfound hnot
  simp only
  cases found with
  | true =>
    obtain ⟨pre, post, k, hxs, hpre, hout⟩ := hfound rfl
    simp only at hout
    subst hout
    simp only [↓reduceIte]
    subst hxs
    have hnd' := hnd
    rw [List.nodup_append, List.nodup_cons] at hnd'
    obtain ⟨hnd_pre, ⟨hnin_post, hnd_post⟩, hdisj⟩ := hnd'
    -- No urgent report of `nm` in `post` (only one in the list).
    have hpost : ∀ p ∈ post, ¬ IsUrgentOf nm p := by
      rintro p hp ⟨k', rfl⟩
      have hk : k' = k := huniq k' k
        (List.mem_append_right _ (List.mem_cons_of_mem _ hp))
        (List.mem_append_right _ List.mem_cons_self)
      subst hk
      exact hnin_post hp
    refine ⟨?_, fun p => ?_⟩
    · rw [List.nodup_append, List.nodup_cons]
      refine ⟨hnd_pre, ⟨fun h => hpost _ h ⟨n, rfl⟩, hnd_post⟩, ?_⟩
      intro a ha b hb hab
      subst hab
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hpre _ ha ⟨n, rfl⟩
      · exact hdisj a ha a (List.mem_cons_of_mem _ hb) rfl
    · simp only [List.mem_append, List.mem_cons]
      constructor
      · rintro (hp | rfl | hp)
        · exact Or.inr ⟨Or.inl hp, hpre p hp⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨Or.inr (Or.inr hp), hpost p hp⟩
      · rintro (rfl | ⟨(hp | rfl | hp), hnu⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hp
        · exact absurd ⟨k, rfl⟩ hnu
        · exact Or.inr (Or.inr hp)
  | false =>
    obtain ⟨hout, hall⟩ := hnot rfl
    simp only at hout
    subst hout
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, fun p => ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnd, List.nodup_singleton _, ?_⟩
      intro a ha b hb hab
      rw [List.mem_singleton] at hb
      subst hb; subst hab
      exact hall _ ha ⟨n, rfl⟩
    · simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro (hp | rfl)
        · exact Or.inr ⟨hp, hall p hp⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hp, -⟩)
        · exact Or.inr rfl
        · exact Or.inl hp

end TcpLayerTopDataGeneralUrgentReport
