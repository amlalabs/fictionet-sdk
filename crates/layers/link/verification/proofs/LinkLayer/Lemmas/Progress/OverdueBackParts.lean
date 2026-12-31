import LinkLayer.Lemmas.Progress.OverdueBack

/-! # The other state changes, for `Back`

A sent or unsendable solicitation stamps its neighbor's timer at `T`; a sent
Duplicate Address Detection solicitation is recorded at `T`; removing a
router keeps the other routers' deadlines; a change of the interface's
addresses that keeps each remaining test, or starts a test with no
solicitation sent, keeps every Duplicate Address Detection deadline. -/

open Machines Aeneas.Std
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

/-- A solicitation for `target` sent (`nsTimes` stamped) or dropped unsendable
at `T`: its entry's timer is stamped at `T`. -/
theorem back_solicit {c : _root_.Link.Calls.Config} {T : Nat} (n : _root_.Link.Calls.NdState)
    (target : Ip6) (act : Action) (nt : Ip6 → List Nat)
    (hnt_t : (nt target).getLast? = some T)
    (hnt : ∀ x, x ≠ target → nt x = n.nsTimes x)
    (sent : Ip6 → Nat) (hsent : ∀ x, x ≠ target → sent x = n.sent x) (m : Bool) :
    Back c T n { n with
      owedNs := n.owedNs.erase (target, act)
      nsTimes := nt
      sent := sent
      since := fun x => if x = target then T else n.since x
      missedDeadline := m } := by
  refine ⟨id, Or.inr ⟨rfl, rfl⟩, fun _ d' h => Or.inr (Or.inr ⟨d', h, rfl, rfl⟩),
    fun x en' h => ?_, nsFine_intro fun p hp => ?_, fun _ _ h => Or.inr h, fun p hp => ?_⟩
  · by_cases hx : x = target
    · left; simp [hx]
    · right
      refine ⟨en', h, rfl, by simp [hx], fun act' hp => ?_⟩
      exact (List.mem_erase_of_ne (fun he => hx (Prod.mk.inj he).1)).mpr hp
  · by_cases hpt : p.1 = target
    · left; simp [hpt]
    · right; right
      exact ⟨List.mem_of_mem_erase hp, by simp [hpt], hnt _ hpt, rfl, rfl⟩
  · by_cases hpt : p.1 = target
    · left; unfold nsUnsendableDue; rw [hpt]; dsimp only; rw [hnt_t]; simp
    · right; left
      refine ⟨List.mem_of_mem_erase hp, ?_⟩
      unfold nsUnsendableDue _root_.Link.Calls.NdState.unsendableBase
      dsimp only; simp only [hnt _ hpt, hsent _ hpt]; exact le_refl _

/-- A Duplicate Address Detection solicitation for `a` sent at `T`. -/
theorem back_dadSend {c : _root_.Link.Calls.Config} {T : Nat} (n : _root_.Link.Calls.NdState)
    (a : Ip6) (d : Dad) (r : Ip6 → Option Nat) (m : Bool) :
    Back c T n { n.setTest a d with
      dadTimes := fun x => if x = a then n.dadTimes x ++ [T] else n.dadTimes x
      dadRefused := r
      missedDeadline := m } := by
  refine ⟨id, Or.inr ⟨rfl, rfl⟩, fun x d' hx => ?_, fun _ en' h => Or.inr ⟨en', h, rfl, le_refl _,
    fun _ hp => hp⟩, nsFine_of_eq rfl rfl rfl rfl rfl, fun _ _ h => Or.inr h,
    nsUnsendableBack_of_eq rfl rfl rfl rfl rfl rfl⟩
  by_cases hxa : x = a
  · subst hxa
    right; left
    simp
  · have hx' : (n.setTest a d).test x = some d' := hx
    rw [LinkLayerNdRecv.test_setTest_ne n a x d hxa] at hx'
    exact Or.inr (Or.inr ⟨d', hx', rfl, by simp [hxa]⟩)

/-- Router `a` removed from the Default Router List. -/
theorem back_dropRouter {c : _root_.Link.Calls.Config} {T : Nat} (n : _root_.Link.Calls.NdState)
    (a : Ip6) (dc : DestinationCache) (m : Bool) :
    Back c T n { n with
      routers := fun x => if x = a then none else n.routers x
      dest := dc
      missedDeadline := m } := by
  refine ⟨id, Or.inr ⟨rfl, rfl⟩, fun _ d' h => Or.inr (Or.inr ⟨d', h, rfl, rfl⟩),
    fun _ en' h => Or.inr ⟨en', h, rfl, le_refl _, fun _ hp => hp⟩,
    nsFine_of_eq rfl rfl rfl rfl rfl, fun x dd h => ?_,
    nsUnsendableBack_of_eq rfl rfl rfl rfl rfl rfl⟩
  dsimp only at h
  split at h
  · cases h
  · exact Or.inr h

/-- A change of the interface's addresses (and of fields `Back` does not
read) in which every test either starts with no solicitation sent or was
already running with its solicitations. -/
theorem back_own {c : _root_.Link.Calls.Config} {T : Nat} {n n' : _root_.Link.Calls.NdState}
    (hi : n'.ipv6Disabled = n.ipv6Disabled) (hv : n'.vars.retransTimer = n.vars.retransTimer)
    (hr : n'.retransChangedAt = n.retransChangedAt) (hc : n'.cache = n.cache)
    (hs : n'.since = n.since) (hn : n'.owedNs = n.owedNs) (ht : n'.nsTimes = n.nsTimes)
    (hro : n'.routers = n.routers)
    (hdad : ∀ x d', n'.test x = some d' → d'.sent ≠ c.transmits ∨
      (n.test x = some d' ∧ n'.dadTimes x = n.dadTimes x))
    (he : n'.entered = n.entered := by rfl) (hse : n'.sent = n.sent := by rfl) :
    Back c T n n' := by
  refine ⟨fun h => hi ▸ h, Or.inr ⟨hv, hr⟩, fun x d' h => ?_, fun _ en' h => ?_,
    nsFine_of_eq hn hs ht hv hr, fun _ _ h => Or.inr (hro ▸ h),
    nsUnsendableBack_of_eq hn he hse ht hv hr⟩
  · rcases hdad x d' h with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨d', h1, rfl, h2⟩)
  · rw [hc] at h
    exact Or.inr ⟨en', h, rfl, by rw [hs], fun _ hp => hn ▸ hp⟩

theorem age_tentative {now : Nat} {o0 o : OwnAddress} {d : Dad} (h : (age now o0).1 = some o)
    (hs : o.status = .tentative d) : o = o0 := by
  unfold age at h
  split at h
  · cases h
  · cases h; cases hs
  · cases h; cases hs
  · cases h; rfl

/-- Aging the interface's addresses at `now`. -/
theorem back_age {c : _root_.Link.Calls.Config} {T : Nat} {n : _root_.Link.Calls.NdState}
    (hnd : OwnNodup n) (now : Nat) (na : List _root_.Link.Calls.Solicited)
    (up : List _root_.Link.Calls.Up) (m : Bool) :
    Back c T n { n with
      own := n.own.filterMap fun o => (age now o).1
      owedNa := na
      owedUp := up
      missedDeadline := m } := by
  refine back_own rfl rfl rfl rfl rfl rfl rfl rfl fun x d' hx => Or.inr ⟨?_, rfl⟩
  refine test_of_sub hnd (fun o ho d hs => ?_) hx
  obtain ⟨o0, ho0, hage⟩ := List.mem_filterMap.mp ho
  rw [age_tentative hage hs]
  exact ho0

end LinkLayerProgress
