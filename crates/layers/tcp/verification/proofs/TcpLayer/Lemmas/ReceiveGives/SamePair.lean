import TcpLayer.Lemmas.ReceiveGives.Gist
import TcpLayer.Lemmas.ReceiveGives.InOneCall
import TcpTwoEnds.ByCalls

/-! # A pair stays one under another reading

The rules for two ends join two logs by the segments that went out and were processed, and by how much is new on the wire: all of it
gists. So when one end's log is read otherwise with the same gists call by call, and grows by events that process no segment, what
it has as received is still the start of what the other end has as sent (`received_next`). -/

open TcpProtoSpec TcpProtoSpec.TwoEnds
open Machines.Streams (Side)

set_option autoImplicit false

namespace TcpLayerReceiveGives

variable {M : Type}

/-- What a step puts on one log it puts, by its gist, on the other. -/
private theorem same_step {l l' p p' : List (Entry M)} (grows : p <+: l) (grows' : p' <+: l') (same : gists l' = gists l) (old : gists p' = gists p)
    {before after : List (Entry M)} {e : Entry M} {g : Gist} (long : p'.length ≤ before.length) (is : l' = before ++ e :: after)
    (shows : gist e = some g) : ∃ before e' after, p.length ≤ before.length ∧ l = before ++ e' :: after ∧ gist e' = some g := by
  obtain ⟨q, rfl⟩ := grows
  obtain ⟨q', rfl⟩ := grows'
  rw [gists_append, gists_append, old] at same
  have inside : e ∈ q' := by
    have := congrArg (List.drop p'.length) is
    rw [List.drop_left, List.drop_append_of_le_length long] at this
    rw [this]; simp
  obtain ⟨e', there, shows'⟩ := List.mem_filterMap.mp (List.append_cancel_left same ▸ List.mem_filterMap.mpr ⟨e, inside, shows⟩ : g ∈ gists q)
  obtain ⟨u, v, rfl⟩ := List.append_of_mem there
  exact ⟨p ++ u, e', v, by simp, by simp, shows'⟩

variable {log log' : Side → Nat → List (Entry M)} {net : Side → Network} {cfg : Side → LocalConfig} {a a' : Side → Agreed} {i : Nat}

private theorem received_of_same (start : ∀ d, log' d 0 = []) (grows : ∀ d, ∀ j < i, log d j <+: log d (j + 1))
    (grows' : ∀ d, ∀ j < i, log' d j <+: log' d (j + 1)) (last : ∀ d, ∃ new, log' d (i + 1) = log' d i ++ new ∧ Unbegun new)
    (shape : ∀ d, ∀ j ≤ i, ShapeOk (log d j)) (ends : ∀ d, EndOk (net d) (cfg d) (a' d) (log' d (i + 1)))
    (same : ∀ d, ∀ j ≤ i, gists (log' d j) = gists (log d j))
    (came : ∀ d, ∀ j < i, ∀ before x m, (log d j).length ≤ before.length ∧ (∃ after, log d (j + 1) = before ++ .received x m :: after) →
      x.d.action = .process → ∃ k < j, (∃ before y m, ((log d.other k).length ≤ before.length ∧
        ∃ after, log d.other (k + 1) = before ++ .sent y m :: after) ∧ y.seg = x.seg) ∧
          ∀ d, sentNew (a d) (log d (j + 1)) ≤ sentNew (a d) (log d k) + mostOnWire) (e : Side) :
    receivedStream (log' e (i + 1)) <+: sendStream (log' e.other (i + 1)) := by
  have grows' : ∀ d, ∀ j < i + 1, log' d j <+: log' d (j + 1) := fun d j within => by
    obtain old | rfl := Nat.lt_succ_iff_lt_or_eq.mp within
    · exact grows' d j old
    · obtain ⟨new, is, -⟩ := last d; exact ⟨new, is.symm⟩
  have whole : ∀ d, ∀ j ≤ i + 1, log' d j <+: log' d (i + 1) := fun d j le => by
    induction le using Nat.decreasingInduction with
    | self => exact List.prefix_rfl
    | of_succ j less ih => exact (grows' d j less).trans ih
  have shape' : ∀ d, ∀ j ≤ i, ShapeOk (log' d j) := fun d j le x here => (ends d).shape x ((whole d j (Nat.le_succ_of_le le)).subset here)
  refine received_by_calls start grows' ends (fun d j within before x m added process => ?_) (Nat.le_refl _) e
  obtain old | rfl := Nat.lt_succ_iff_lt_or_eq.mp within
  · obtain ⟨long, after, is⟩ := added
    obtain ⟨before₀, e₀, after₀, long₀, is₀, shows⟩ := same_step (grows d j old) (grows' d j within)
      (same d (j + 1) old) (same d j (Nat.le_of_lt old)) long is (e := .received x m) (g := .came x.seg) (by simp [gist, process])
    obtain ⟨x₀, m₀, rfl, process₀, seg⟩ : ∃ x₀ m₀, e₀ = .received x₀ m₀ ∧ x₀.d.action = .process ∧ x₀.seg = x.seg := by
      cases e₀ with
      | received x₀ m₀ => by_cases process₀ : x₀.d.action = .process <;> simp_all [gist]
      | user t call => cases call <;> simp [gist] at shows
      | _ => simp [gist] at shows
    obtain ⟨k, earlier, ⟨before₁, y, m₁, ⟨long₁, after₁, is₁⟩, same₁⟩, age⟩ := came d j old before₀ x₀ m₀ ⟨long₀, after₀, is₀⟩ process₀
    have upTo := earlier.trans old
    -- No reset is processed, so what went out has its gist.
    have kept : x.seg.header.flags.rst = false := by
      obtain ⟨rest, all⟩ := whole d (j + 1) within
      rw [is] at all
      exact SendStream.processed_not_rst ((ends d).events (proj before, .received x) (by
        rw [← all, show proj (before ++ .received x m :: after ++ rest) = proj before ++ .received x :: proj (after ++ rest) by
          simp [proj, Entry.event?]]
        exact HostCalls.Uniq.mem_withPrefix_split ..)).2.2.2.2.2.2 process
    obtain ⟨before₂, e₂, after₂, long₂, is₂, shows₂⟩ := same_step (grows' d.other k (Nat.lt_succ_of_lt upTo)) (grows d.other k upTo)
      (same d.other (k + 1) upTo).symm (same d.other k (Nat.le_of_lt upTo)).symm long₁ is₁ (e := .sent y m₁) (g := .sent y.seg)
      (by simp [gist, same₁, seg, kept])
    obtain ⟨z, m₂, rfl, seg₂⟩ : ∃ z m₂, e₂ = .sent z m₂ ∧ z.seg = y.seg := by
      cases e₂ with
      | sent z m₂ => by_cases reset : z.seg.header.flags.rst = true <;> simp_all [gist]
      | user t call => cases call <;> simp [gist] at shows₂
      | _ => simp [gist] at shows₂
    refine ⟨k, earlier, ⟨before₂, z, m₂, ⟨long₂, after₂, is₂⟩, seg₂.trans (same₁.trans seg)⟩, fun d => ?_⟩
    rw [sentNew_gists _ (a d) (shape' d _ old) (shape d _ old) (same d _ old),
      sentNew_gists _ (a d) (shape' d _ (Nat.le_of_lt upTo)) (shape d _ (Nat.le_of_lt upTo)) (same d _ (Nat.le_of_lt upTo))]
    exact age d
  · obtain ⟨new, is, quiet⟩ := last d
    obtain ⟨long, after, cut⟩ := added
    have := congrArg (List.drop (log' d j).length) (is.symm.trans cut)
    rw [List.drop_left, List.drop_append_of_le_length long] at this
    exact ((quiet _ (this ▸ List.mem_append_right _ List.mem_cons_self)).2 x m rfl process).elim

open Classical in
/-- **What one end's log has as received, when it is read otherwise and has gone on, is the start of what the other's has as sent.** -/
theorem received_next (start : ∀ d, log d 0 = []) (grows : ∀ d, ∀ j < i, log d j <+: log d (j + 1))
    (ends : ∀ d, EndOk (net d) (cfg d) (a d) (log d i))
    (came : ∀ d, ∀ j < i, ∀ before x m, (log d j).length ≤ before.length ∧ (∃ after, log d (j + 1) = before ++ .received x m :: after) →
      x.d.action = .process → ∃ k < j, (∃ before y m, ((log d.other k).length ≤ before.length ∧
        ∃ after, log d.other (k + 1) = before ++ .sent y m :: after) ∧ y.seg = x.seg) ∧
          ∀ d, sentNew (a d) (log d (j + 1)) ≤ sentNew (a d) (log d k) + mostOnWire)
    {e : Side} {alt : Nat → List (Entry M)} {new : List (Entry M)} {net' : Network} {cfg' : LocalConfig} {b : Agreed} (altStart : alt 0 = [])
    (altGrows : ∀ j < i, alt j <+: alt (j + 1)) (altEnds : EndOk net' cfg' b (alt i ++ new)) (quiet : Unbegun new)
    (same : ∀ j ≤ i, gists (alt j) = gists (log e j)) : receivedStream (alt i ++ new) <+: sendStream (log e.other i) := by
  have whole : ∀ d, ∀ j ≤ i, log d j <+: log d i := fun d j le => by
    induction le using Nat.decreasingInduction with
    | self => exact List.prefix_rfl
    | of_succ j less ih => exact (grows d j less).trans ih
  have other : e.other ≠ e := by cases e <;> nofun
  have := received_of_same (i := i) (log := log) (a := a)
    (log' := fun d j => if d = e then if j ≤ i then alt j else alt i ++ new else log d (min j i))
    (net := fun d => if d = e then net' else net d) (cfg := fun d => if d = e then cfg' else cfg d) (a' := fun d => if d = e then b else a d)
    (fun d => by by_cases mine : d = e <;> simp [mine, altStart, start]) grows
    (fun d j less => by
      by_cases mine : d = e
      · simp [mine, Nat.le_of_lt less, Nat.succ_le_of_lt less, altGrows j less]
      · simp [mine, Nat.min_eq_left (Nat.le_of_lt less), Nat.min_eq_left (Nat.succ_le_of_lt less), grows d j less])
    (fun d => by
      by_cases mine : d = e
      · exact ⟨new, by simp [mine], quiet⟩
      · exact ⟨[], by simp [mine], List.forall_mem_nil _⟩)
    (fun d j le x here => (ends d).shape x ((whole d j le).subset here))
    (fun d => by by_cases mine : d = e <;> simp [mine, altEnds, ends])
    (fun d j le => by
      by_cases mine : d = e
      · simp [mine, le, same j le]
      · simp [mine, Nat.min_eq_left le]) came e
  simpa [other] using this

end TcpLayerReceiveGives
