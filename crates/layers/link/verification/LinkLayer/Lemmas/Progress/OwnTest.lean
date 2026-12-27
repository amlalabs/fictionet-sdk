import RfcFormLinkCalls

/-! # The tentative addresses of the interface (`NdState.test`)

What `setTest` does to `test`, and, when `own` holds each address once
(`OwnNodup`), that `test` finds every tentative entry of `own`. -/

open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerNdRecv

theorem test_setTest_ne (n : _root_.Link.Calls.NdState) (target x : _root_.Link.Nd.Ip6)
    (d' : _root_.Link.Nd.Host.Dad) (hne : x ≠ target) :
    (n.setTest target d').test x = n.test x := by
  unfold _root_.Link.Calls.NdState.test _root_.Link.Calls.NdState.setTest
  dsimp only
  rw [List.findSome?_map]
  congr 1; funext o; simp only [Function.comp]
  by_cases hot : o.address = target
  · cases o.status <;> simp [hot, hne.symm]
  · simp [hot]

theorem test_setTest_eq (n : _root_.Link.Calls.NdState) (target : _root_.Link.Nd.Ip6)
    (d d' : _root_.Link.Nd.Host.Dad) (htest : n.test target = some d) :
    (n.setTest target d').test target = some d' := by
  unfold _root_.Link.Calls.NdState.test at htest ⊢
  unfold _root_.Link.Calls.NdState.setTest
  dsimp only
  have hgen : ∀ l : List _root_.Link.Nd.Host.OwnAddress,
      (l.findSome? fun o => if o.address = target then match o.status with | .tentative d => some d | .assigned _ => none else none) = some d →
      ((l.map fun o => if o.address = target then match o.status with | .tentative _ => { o with status := .tentative d' } | .assigned _ => o else o).findSome?
        fun o => if o.address = target then match o.status with | .tentative d => some d | .assigned _ => none else none) = some d' := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons y ys ih =>
      intro h
      simp only [List.map_cons, List.findSome?_cons] at h ⊢
      by_cases hy : y.address = target
      · cases hys : y.status with
        | assigned _ => simp only [hy, hys, ↓reduceIte] at h ⊢; exact ih h
        | tentative _ => simp [hy]
      · simp only [hy, ↓reduceIte] at h ⊢; exact ih h
  exact hgen n.own htest

end LinkLayerNdRecv

namespace LinkLayerProgress

/-- Each address is in `own` at most once. -/
def OwnNodup (n : _root_.Link.Calls.NdState) : Prop := (n.own.map (·.address)).Nodup

/-- `setTest a d` changes the test `test` finds for `a` to `d`. -/
theorem test_setTest_self (n : _root_.Link.Calls.NdState) (a : Ip6) (d : Dad) :
    (n.setTest a d).test a = (n.test a).map (fun _ => d) := by
  unfold _root_.Link.Calls.NdState.test _root_.Link.Calls.NdState.setTest
  dsimp only
  induction n.own with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, List.findSome?_cons]
    by_cases hy : y.address = a
    · cases hys : y.status with
      | assigned _ => simp only [hy, hys, ↓reduceIte]; exact ih
      | tentative _ => simp [hy]
    · simp only [hy, ↓reduceIte]; exact ih

theorem mem_of_test {n : _root_.Link.Calls.NdState} {a : Ip6} {d : Dad} (h : n.test a = some d) :
    ∃ o ∈ n.own, o.address = a ∧ o.status = .tentative d := by
  unfold _root_.Link.Calls.NdState.test at h
  obtain ⟨o, ho, hf⟩ := List.exists_of_findSome?_eq_some h
  refine ⟨o, ho, ?_⟩
  by_cases hoa : o.address = a
  · simp only [hoa, ↓reduceIte] at hf
    cases hos : o.status with
    | tentative d' => rw [hos] at hf; cases hf; exact ⟨hoa, rfl⟩
    | assigned _ => rw [hos] at hf; cases hf
  · simp [hoa] at hf

theorem test_of_mem {n : _root_.Link.Calls.NdState} (hnd : OwnNodup n) {o : OwnAddress}
    (ho : o ∈ n.own) {a : Ip6} {d : Dad} (ha : o.address = a) (hs : o.status = .tentative d) :
    n.test a = some d := by
  unfold _root_.Link.Calls.NdState.test
  unfold OwnNodup at hnd
  generalize n.own = l at ho hnd ⊢
  induction l with
  | nil => cases ho
  | cons y ys ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rw [List.findSome?_cons]
    rcases List.mem_cons.mp ho with rfl | ho'
    · simp [ha, hs]
    · have hya : y.address ≠ a := fun h => hnd.1 ⟨o, ho', ha.trans h.symm⟩
      simp only [hya, ↓reduceIte]
      exact ih ho' hnd.2

/-- `test` in a state whose tentative entries all come from `n`'s. -/
theorem test_of_sub {n n' : _root_.Link.Calls.NdState} (hnd : OwnNodup n)
    (hsub : ∀ o ∈ n'.own, ∀ d, o.status = .tentative d → o ∈ n.own)
    {a : Ip6} {d : Dad} (h : n'.test a = some d) : n.test a = some d := by
  obtain ⟨o, ho, ha, hs⟩ := mem_of_test h
  exact test_of_mem hnd (hsub o ho d hs) ha hs

end LinkLayerProgress
