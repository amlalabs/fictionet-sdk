import LinkLayer.Lemmas.Progress.NsDue
import LinkLayer.Lemmas.Progress.NsKind
import LinkLayer.Lemmas.Progress.OwnNodup

/-! # Deadlines a state change at `T` keeps or starts at `T`

`Back c T n n'`: every timer `Overdue` reads in `n'` either starts at `T` or
later (so with a slack of at least one it is not overdue at `T + 1`), or is a
timer of `n` with a deadline no earlier. `back_overdue` reads it: with a
deferral recorded at `T`, a state `n'` overdue at `T + 1` had `n` overdue
then, when what `n` left waiting for an address test is due at `T` or later
in `n'`. Each change a step makes to the Neighbor Discovery state has its
lemma here. -/

open Machines Aeneas.Std
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

/-- `n'`'s timers start at `T` or later, or are `n`'s with no earlier deadline. -/
def Back (c : _root_.Link.Calls.Config) (T : Nat) (n n' : _root_.Link.Calls.NdState) : Prop :=
  (n'.ipv6Disabled = false → n.ipv6Disabled = false) ∧
  (T ≤ n'.retransChangedAt ∨
    (n'.vars.retransTimer = n.vars.retransTimer ∧ n'.retransChangedAt = n.retransChangedAt)) ∧
  (∀ a d', n'.test a = some d' → d'.sent ≠ c.transmits ∨ T ≤ (n'.dadTimes a).getLast?.getD 0 ∨
    ∃ d, n.test a = some d ∧ d.sent = d'.sent ∧ n'.dadTimes a = n.dadTimes a) ∧
  (∀ a en', n'.cache a = some en' → T ≤ n'.since a ∨
    ∃ en, n.cache a = some en ∧ en.reach = en'.reach ∧ n.since a ≤ n'.since a ∧
      ∀ act, (a, act) ∈ n.owedNs → (a, act) ∈ n'.owedNs) ∧
  NsFine T n n' ∧
  (∀ a d, n'.routers a = some d → T ≤ d ∨ n.routers a = some d) ∧
  NsUnsendableBack T n n'

theorem back_of_eq {c : _root_.Link.Calls.Config} {T : Nat} {n n' : _root_.Link.Calls.NdState}
    (hi : n'.ipv6Disabled = n.ipv6Disabled) (hv : n'.vars.retransTimer = n.vars.retransTimer)
    (hr : n'.retransChangedAt = n.retransChangedAt) (ho : n'.own = n.own)
    (hd : n'.dadTimes = n.dadTimes) (hc : n'.cache = n.cache) (hs : n'.since = n.since)
    (hn : n'.owedNs = n.owedNs) (ht : n'.nsTimes = n.nsTimes) (hro : n'.routers = n.routers)
    (he : n'.entered = n.entered := by rfl) (hse : n'.sent = n.sent := by rfl) :
    Back c T n n' := by
  have htest : ∀ a, n'.test a = n.test a := by
    intro a; unfold _root_.Link.Calls.NdState.test; rw [ho]
  refine ⟨fun h => hi ▸ h, Or.inr ⟨hv, hr⟩, fun a d' h => ?_, fun a en' h => ?_,
    nsFine_of_eq hn hs ht hv hr, fun a d h => Or.inr (hro ▸ h),
    nsUnsendableBack_of_eq hn he hse ht hv hr⟩
  · rw [htest] at h
    exact Or.inr (Or.inr ⟨d', h, rfl, by rw [hd]⟩)
  · rw [hc] at h
    exact Or.inr ⟨en', h, rfl, by rw [hs], fun act hp => hn ▸ hp⟩

theorem back_refl (c : _root_.Link.Calls.Config) (T : Nat) (n : _root_.Link.Calls.NdState) :
    Back c T n n :=
  back_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem Back.trans {c : _root_.Link.Calls.Config} {T : Nat} {n n₁ n₂ : _root_.Link.Calls.NdState}
    (h₁ : Back c T n n₁) (h₂ : Back c T n₁ n₂) : Back c T n n₂ := by
  obtain ⟨i1, v1, d1, c1, s1, r1, u1⟩ := h₁
  obtain ⟨i2, v2, d2, c2, s2, r2, u2⟩ := h₂
  refine ⟨fun h => i1 (i2 h), ?_, fun a d' h => ?_, fun a en' h => ?_, s1.trans s2, fun a d h => ?_,
    fun p hp => ?_⟩
  · rcases v2 with h | ⟨hv, hr⟩
    · exact Or.inl h
    · rcases v1 with h | ⟨hv', hr'⟩
      · exact Or.inl (hr ▸ h)
      · exact Or.inr ⟨hv.trans hv', hr.trans hr'⟩
  · rcases d2 a d' h with h | h | ⟨d₁, ht₁, hs₁, hd₁⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases d1 a d₁ ht₁ with h | h | ⟨d₀, ht₀, hs₀, hd₀⟩
      · exact Or.inl (hs₁ ▸ h)
      · exact Or.inr (Or.inl (hd₁ ▸ h))
      · exact Or.inr (Or.inr ⟨d₀, ht₀, hs₀.trans hs₁, hd₁.trans hd₀⟩)
  · rcases c2 a en' h with h | ⟨en₁, hc₁, hr₁, hs₁, ho₁⟩
    · exact Or.inl h
    · rcases c1 a en₁ hc₁ with h | ⟨en₀, hc₀, hr₀, hs₀, ho₀⟩
      · exact Or.inl (Nat.le_trans h hs₁)
      · exact Or.inr ⟨en₀, hc₀, hr₀.trans hr₁, Nat.le_trans hs₀ hs₁, fun act hp => ho₁ act (ho₀ act hp)⟩
  · rcases r2 a d h with h | h
    · exact Or.inl h
    · exact r1 a d h
  · rcases u2 p hp with h | ⟨hp₁, hle⟩ | ⟨en₁, hc₁, hr₁, hnm₁, hnu₁, hle⟩
    · exact Or.inl h
    · rcases u1 p hp₁ with h | ⟨hp₀, hle₀⟩ | ⟨en₀, hc₀, hr₀, hnm₀, hnu₀, hle₀⟩
      · exact Or.inl (Nat.le_trans h hle)
      · exact Or.inr (Or.inl ⟨hp₀, Nat.le_trans hle₀ hle⟩)
      · exact Or.inr (Or.inr ⟨en₀, hc₀, hr₀, hnm₀, hnu₀, Nat.le_trans hle₀ hle⟩)
    · rcases c1 p.1 en₁ hc₁ with hs₁ | ⟨en₀, hc₀, hr₀, hs₀, ho₀⟩
      · exact Or.inl (by omega)
      · rcases v1 with hrc | ⟨hv, hrc⟩
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr ⟨en₀, hc₀, hr₀ ▸ hr₁, fun h => hnm₁ (ho₀ _ h), fun h => hnu₁ (ho₀ _ h),
            by rw [hv, hrc] at hle; omega⟩)

/-- Closes `Back c T n n'` when `n'` keeps every field `Back` reads. -/
macro "back_same" : tactic => `(tactic| exact back_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

/-! ## Reading `Back` -/

theorem back_overdue {c : _root_.Link.Calls.Config} {T : Nat} {n n' : _root_.Link.Calls.NdState}
    (hb : Back c T n n') (hdefs : n'.deferrals = n.deferrals) (hdef : (n.deferrals T).isSome)
    (hslack : 1 ≤ c.timerSlack) (hod : n'.Overdue c (T + 1))
    (woken : n.AwaitsTest → ∀ p ∈ n'.owedNs, T ≤ nsDue n' p.1) : n.Overdue c (T + 1) := by
  obtain ⟨hip, hvars, hdad, hcache, hns, hrout, huns⟩ := hb
  obtain ⟨s0, hs0⟩ := Option.isSome_iff_exists.mp hdef
  have hmv : ∀ due, due ≤ T → n'.Moved (T + 1) due (fun _ => True) := fun due h =>
    ⟨s0, by simp [hdefs, hs0], by simpa using h, trivial⟩
  obtain ⟨hen, h1 | h2 | h3 | h4 | h5⟩ := hod
  · refine ⟨hip hen, Or.inl ?_⟩
    obtain ⟨a, d', ht, ⟨-, hlt, hnm⟩ | ⟨hsent, hlt⟩⟩ := h1
    · exact absurd (hmv _ (by omega)) hnm
    · rcases hdad a d' ht with hne | hle | ⟨d, htd, hsd, hdt⟩
      · exact absurd hsent hne
      · omega
      · rcases hvars with hr | ⟨hv, hr⟩
        · omega
        · rw [hdt, hv, hr] at hlt
          exact ⟨a, d, htd, Or.inr ⟨hsd.trans hsent, hlt⟩⟩
  · refine ⟨hip hen, Or.inr (Or.inl ?_)⟩
    obtain ⟨a, en', hc, hor⟩ := h2
    rcases hcache a en' hc with hle | ⟨en, hce, hre, hsle, howed⟩
    · rcases hor with ⟨-, hlt⟩ | ⟨-, -, -, hlt⟩ <;> omega
    · refine ⟨a, en, hce, ?_⟩
      rcases hor with ⟨hd, hlt⟩ | ⟨hr, hm, hu, hlt⟩
      · exact Or.inl ⟨hre.trans hd, by omega⟩
      · rcases hvars with hrc | ⟨hv, hrc⟩
        · omega
        · rw [hv, hrc] at hlt
          exact Or.inr ⟨hre ▸ hr, fun h => hm (howed _ h), fun h => hu (howed _ h), by omega⟩
  · obtain ⟨a, act, hp, ⟨-, hlt, hnm⟩ | ⟨hlt, hnm⟩⟩ := h3
    · refine ⟨hip hen, Or.inr (Or.inr (Or.inl ?_))⟩
      have hlt' : nsDue n' a + c.timerSlack < T + 1 := hlt
      rcases hns (a, act) hp with hle | ⟨hp0, hle⟩
      · exact absurd hle (by dsimp only at hle ⊢; omega)
      · refine ⟨a, act, hp0, Or.inl ⟨fun waits => ?_, (by dsimp only at hle; omega : nsDue n a + c.timerSlack < T + 1), ?_⟩⟩
        · have := woken waits _ hp
          dsimp only at this
          omega
        rintro ⟨s, hs, hle2, hsrc⟩
        exact hnm ⟨s, by rw [hdefs]; exact hs, by omega, hsrc⟩
    · have hlt' : nsUnsendableDue n' a + c.timerSlack < T + 1 := hlt
      rcases huns (a, act) hp with hle | ⟨hp0, hle⟩ | ⟨en, hce, hre, hnm0, hnu0, hle⟩
      · exact absurd hle (by dsimp only at hle ⊢; omega)
      · refine ⟨hip hen, Or.inr (Or.inr (Or.inl ⟨a, act, hp0, Or.inr ⟨Nat.lt_of_le_of_lt (Nat.add_le_add_right (by simpa only [nsUnsendableDue] using hle) c.timerSlack) hlt', ?_⟩⟩))⟩
        rintro ⟨s, hs, -, hsrc⟩
        exact hnm ⟨s, by rw [hdefs]; exact hs, Nat.lt_succ_iff.mp hlt, hsrc⟩
      · exact ⟨hip hen, Or.inr (Or.inl ⟨a, en, hce, Or.inr ⟨hre, hnm0, hnu0,
          Nat.lt_of_le_of_lt (Nat.add_le_add_right (by simpa only using hle) c.timerSlack) hlt'⟩⟩)⟩
  · obtain ⟨s, -, -, -, hlt, hnm⟩ := h4
    exact absurd (hmv _ (by omega)) hnm
  · refine ⟨hip hen, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
    obtain ⟨a, d, hr, hlt⟩ := h5
    rcases hrout a d hr with hle | hr0
    · omega
    · exact ⟨a, d, hr0, hlt⟩

/-! ## The changes to the Neighbor Discovery state -/

theorem back_setEntry {c : _root_.Link.Calls.Config} {T : Nat} {n : _root_.Link.Calls.NdState}
    (hk : NsKind n) (a : Ip6) (e : Option Entry) (cf : Bool) : Back c T n (n.setEntry T a e cf) := by
  refine ⟨id, Or.inr ⟨rfl, rfl⟩, fun x d' h => Or.inr (Or.inr ⟨d', h, rfl, rfl⟩),
    fun x en' hx => ?_, nsFine_setEntry n T a e cf, fun x d h => Or.inr h, fun p hp => ?_⟩
  · dsimp only [_root_.Link.Calls.NdState.setEntry] at hx ⊢
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte] at hx
      subst hx
      cases hcx : n.cache x with
      | none => left; simp
      | some en =>
        by_cases hmv : en.reach ≠ en'.reach ∨ cf = true
        · left; rcases hmv with hmv | hmv <;> simp [hmv]
        · simp only [not_or, Bool.not_eq_true, ne_eq, Classical.not_not] at hmv
          obtain ⟨hre, hcf⟩ := hmv
          right
          refine ⟨en, rfl, hre, by simp [hre, hcf], fun act hp => ?_⟩
          rw [List.mem_filter]
          refine ⟨hp, ?_⟩
          rcases hk.kind x act hp with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ <;>
            · rw [hcx] at hi
              simp only [Option.any_some] at hi
              simp [← hre, hi]
    · simp only [hxa, ↓reduceIte, false_and] at hx ⊢
      exact Or.inr ⟨en', hx, rfl, le_refl _, fun act hp => List.mem_filter.mpr ⟨hp, by simp [hxa]⟩⟩
  · dsimp only [_root_.Link.Calls.NdState.setEntry] at hp
    rw [List.mem_filter] at hp
    by_cases hpa : p.1 = a
    · by_cases hmv : (n.cache a).map (·.reach) ≠ e.map (·.reach)
      · left
        have hmd : decide ((n.cache a).map (·.reach) ≠ e.map (·.reach)) = true := decide_eq_true hmv
        unfold nsUnsendableDue _root_.Link.Calls.NdState.unsendableBase _root_.Link.Calls.NdState.setEntry
        simp [hpa, hmd]
      · right; left
        have hmd : decide ((n.cache a).map (·.reach) ≠ e.map (·.reach)) = false := decide_eq_false hmv
        refine ⟨hp.1, ?_⟩
        unfold nsUnsendableDue _root_.Link.Calls.NdState.unsendableBase _root_.Link.Calls.NdState.setEntry
        simp [hpa, hmd]
    · right; left
      refine ⟨hp.1, ?_⟩
      unfold nsUnsendableDue _root_.Link.Calls.NdState.unsendableBase _root_.Link.Calls.NdState.setEntry
      simp [hpa]

theorem act_routers {n : _root_.Link.Calls.NdState} {a : Ip6} {acts : List Action} {cap : Option Nat}
    {x : Ip6} {d : Nat} (h : (n.act a acts cap).routers x = some d) : n.routers x = some d := by
  dsimp only [_root_.Link.Calls.NdState.act] at h
  split at h
  · simp only at h
    split at h
    · cases h
    · exact h
  · exact h

theorem back_act {c : _root_.Link.Calls.Config} {T : Nat} {n : _root_.Link.Calls.NdState}
    {a : Ip6} {acts : List Action} {cap : Option Nat}
    (hk : (∃ x ∈ acts, (x == .multicastNs || x == .unicastNs) = true) → T ≤ n.since a)
    (hu : (∃ x ∈ acts, (x == .multicastNs || x == .unicastNs) = true) → T ≤ n.unsendableBase a) :
    Back c T n (n.act a acts cap) :=
  ⟨id, Or.inr ⟨rfl, rfl⟩, fun _ d' h => Or.inr (Or.inr ⟨d', h, rfl, rfl⟩),
    fun _ en' h => Or.inr ⟨en', h, rfl, le_refl _, fun _ hp => List.mem_append_left _ hp⟩,
    nsFine_act hk, fun _ _ h => Or.inr (act_routers h),
    fun p hp => by
      dsimp only [_root_.Link.Calls.NdState.act] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact Or.inr (Or.inl ⟨hp, le_refl _⟩)
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        rw [List.mem_filter] at hx
        have hle := hu ⟨x, hx.1, hx.2⟩
        left; unfold _root_.Link.Calls.NdState.unsendableBase at hle
        unfold nsUnsendableDue _root_.Link.Calls.NdState.unsendableBase _root_.Link.Calls.NdState.act
        dsimp only; omega⟩

/-- `act` stamping `a`'s timer at `T` (`applyNud` on a retransmit timeout). -/
theorem back_act_stamp {c : _root_.Link.Calls.Config} {T : Nat} (n : _root_.Link.Calls.NdState)
    (a : Ip6) (acts : List Action) (cap : Option Nat)
    (hu : ∀ x ∈ acts, (x == .multicastNs || x == .unicastNs) = true →
      (a, x) ∈ n.owedNs ∨
      ∃ en, n.cache a = some en ∧ (en.reach = .incomplete ∨ en.reach = .probe) ∧
        (a, .multicastNs) ∉ n.owedNs ∧ (a, .unicastNs) ∉ n.owedNs ∧
        n.since a ≤ n.unsendableBase a) :
    Back c T n { n.act a acts cap with
      since := fun x => if x = a then T else (n.act a acts cap).since x } := by
  refine ⟨id, Or.inr ⟨rfl, rfl⟩, fun x d' h => Or.inr (Or.inr ⟨d', h, rfl, rfl⟩),
    fun x en' h => ?_, nsFine_act_stamp n T a acts cap, fun _ _ h => Or.inr (act_routers (cap := cap) h),
    fun p hp => ?_⟩
  · by_cases hxa : x = a
    · left; simp [hxa]
    · right
      exact ⟨en', h, rfl, by simp [hxa, _root_.Link.Calls.NdState.act],
        fun act hp => List.mem_append_left _ hp⟩
  · dsimp only [_root_.Link.Calls.NdState.act] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact Or.inr (Or.inl ⟨hp, le_refl _⟩)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      rw [List.mem_filter] at hx
      rcases hu x hx.1 hx.2 with hmem | ⟨en, hca, hr, hnm, hnu, hle⟩
      · exact Or.inr (Or.inl ⟨hmem, le_refl _⟩)
      · right; right
        refine ⟨en, hca, hr, hnm, hnu, ?_⟩
        unfold _root_.Link.Calls.NdState.unsendableBase at hle
        unfold nsUnsendableDue _root_.Link.Calls.NdState.unsendableBase _root_.Link.Calls.NdState.act
        have h3 : maxMulticastSolicit = 3 := rfl
        dsimp only; rw [h3]; omega

/-- A timer started again at `T`. -/
theorem back_since {c : _root_.Link.Calls.Config} {T : Nat} (n : _root_.Link.Calls.NdState) (a : Ip6) (m : Bool) :
    Back c T n { n with since := fun x => if x = a then T else n.since x, missedDeadline := m } := by
  refine ⟨id, Or.inr ⟨rfl, rfl⟩, fun x d' h => Or.inr (Or.inr ⟨d', h, rfl, rfl⟩), fun x en' h => ?_,
    nsFine_intro fun p hp => ?_, fun _ _ h => Or.inr h, nsUnsendableBack_of_eq rfl rfl rfl rfl rfl rfl⟩
  · by_cases same : x = a
    · exact Or.inl (by simp [same])
    · exact Or.inr ⟨en', h, rfl, by simp [same], fun _ => id⟩
  · by_cases same : p.1 = a
    · exact Or.inl (by simp [same])
    · exact Or.inr (Or.inr ⟨hp, by simp [same], rfl, rfl, rfl⟩)

theorem back_setTest {c : _root_.Link.Calls.Config} {T : Nat} {n : _root_.Link.Calls.NdState}
    {a : Ip6} {d' : Dad} (h : ∀ d, n.test a = some d → d.sent = d'.sent) :
    Back c T n (n.setTest a d') := by
  refine ⟨id, Or.inr ⟨rfl, rfl⟩, fun x d'' hx => ?_, fun x en' h => Or.inr ⟨en', h, rfl, le_refl _,
    fun _ hp => hp⟩, nsFine_setTest n T a d', fun x d h => Or.inr h,
    nsUnsendableBack_of_eq rfl rfl rfl rfl rfl rfl⟩
  by_cases hxa : x = a
  · subst hxa
    rw [test_setTest_self] at hx
    obtain ⟨d0, h0, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact Or.inr (Or.inr ⟨d0, h0, h d0 h0, rfl⟩)
  · rw [LinkLayerNdRecv.test_setTest_ne n a x d' hxa] at hx
    exact Or.inr (Or.inr ⟨d'', hx, rfl, rfl⟩)

theorem back_ends {c : _root_.Link.Calls.Config} {T : Nat} {n n' : _root_.Link.Calls.NdState}
    {a : Ip6} {v : DadVerdict} (hnd : OwnNodup n) (h : n.Ends c a v n') : Back c T n n' := by
  have hns := nsFine_ends T h
  obtain ⟨own', reports, ⟨disabled, -, -, hv⟩, rfl⟩ := h
  have hsub : ∀ o ∈ own', ∀ d, o.status = .tentative d → o ∈ n.own := by
    intro o ho d hs
    cases v with
    | pending => rw [hv] at ho; exact ho
    | unique =>
      rw [hv, List.mem_map] at ho
      obtain ⟨o0, ho0, rfl⟩ := ho
      by_cases hoa : o0.address = a
      · simp [hoa] at hs
      · simp only [hoa, ↓reduceIte]; exact ho0
    | duplicate =>
      rw [hv] at ho
      exact List.mem_of_mem_filter ho
  refine ⟨fun h => ?_, Or.inr ⟨rfl, rfl⟩, fun x d' hx => ?_, fun x en' hx => ?_, hns,
    fun x d h => Or.inr h, fun p hp => ?_⟩
  · simp only [Bool.or_eq_false_iff] at h; exact h.1
  · refine Or.inr (Or.inr ⟨d', test_of_sub hnd (fun o ho d hs => ?_) hx, rfl, rfl⟩)
    dsimp only at ho
    split at ho
    · rw [List.mem_filter] at ho
      rw [hs] at ho
      simp at ho
    · exact hsub o ho d hs
  · split at hx
    · cases hx
    · rename_i hdis
      exact Or.inr ⟨en', hx, rfl, le_refl _, fun _ hp => by simp only [hdis, Bool.false_eq_true, ↓reduceIte]; exact hp⟩
  · dsimp only at hp
    split at hp
    · simp at hp
    · exact Or.inr (Or.inl ⟨hp, le_refl _⟩)

theorem back_observe {c : _root_.Link.Calls.Config} {T : Nat} {n : _root_.Link.Calls.NdState}
    (hk : NsKind n) (a : Ip6) (e : Option Entry) (d : Bool) : Back c T n (n.observe T a e d) := by
  unfold _root_.Link.Calls.NdState.observe
  split
  · exact back_refl c T n
  · exact (back_setEntry hk a e false).trans (by back_same)

theorem setEntry_unsendableBase_self {n : _root_.Link.Calls.NdState} {T : Nat} {a : Ip6}
    {e : Option Entry} {cf : Bool} (h : (n.cache a).map (·.reach) ≠ e.map (·.reach)) :
    (n.setEntry T a e cf).unsendableBase a = T := by
  have hmd : decide ((n.cache a).map (·.reach) ≠ e.map (·.reach)) = true := decide_eq_true h
  unfold _root_.Link.Calls.NdState.unsendableBase _root_.Link.Calls.NdState.setEntry
  simp [hmd]

theorem back_applyNud {c : _root_.Link.Calls.Config} {T : Nat} {n : _root_.Link.Calls.NdState}
    (hk : NsKind n) (cap : Option Nat) (a : Ip6) (ev : Event) :
    Back c T n (n.applyNud cap T a ev) := by
  have hs := back_setEntry (c := c) (T := T) hk a (nudStep (n.cache a) ev).1 false
  have hu : (∀ k, ev ≠ .retransTimeout k) →
      Back c T n ((n.setEntry T a (nudStep (n.cache a) ev).1 false).act a
        (nudStep (n.cache a) ev).2 cap) := fun hk' =>
    hs.trans (back_act
      (fun hns => by
        rcases nudStep_ns hns with hm | ⟨k, hk''⟩
        · exact Nat.le_of_eq (setEntry_since_self (Or.inl hm)).symm
        · exact absurd hk'' (hk' k))
      (fun hns => by
        rcases nudStep_ns hns with hm | ⟨k, hk''⟩
        · exact Nat.le_of_eq (setEntry_unsendableBase_self hm).symm
        · exact absurd hk'' (hk' k)))
  cases ev with
  | retransTimeout k =>
    have hk1 := nsKind_setEntry hk T a (nudStep (n.cache a) (.retransTimeout k)).1 false
    have h := hs.trans (back_act_stamp _ a (nudStep (n.cache a) (.retransTimeout k)).2 cap
      fun x hx hns => by
        obtain ⟨en, hca, hr, hres⟩ := nudStep_retrans_ns_entry ⟨x, hx, hns⟩
        have hca1 : (n.setEntry T a (nudStep (n.cache a) (.retransTimeout k)).1 false).cache a = some en := by
          simp [_root_.Link.Calls.NdState.setEntry, hres]
        by_cases hmem : (a, .multicastNs) ∈ (n.setEntry T a (nudStep (n.cache a) (.retransTimeout k)).1 false).owedNs ∨
            (a, .unicastNs) ∈ (n.setEntry T a (nudStep (n.cache a) (.retransTimeout k)).1 false).owedNs
        · left
          rcases nudStep_kind (n.cache a) (.retransTimeout k) x hx hns with ⟨rfl, hinc⟩ | ⟨rfl, hpr⟩
          · rw [hres] at hinc; simp only [Option.any_some, beq_iff_eq] at hinc
            rcases hmem with hm | hu'
            · exact hm
            · rcases hk1.kind a .unicastNs hu' with ⟨hc, -⟩ | ⟨-, hp⟩
              · cases hc
              · rw [hca1] at hp; simp [hinc] at hp
          · rw [hres] at hpr; simp only [Option.any_some, beq_iff_eq] at hpr
            rcases hmem with hm | hu'
            · rcases hk1.kind a .multicastNs hm with ⟨-, hi⟩ | ⟨hc, -⟩
              · rw [hca1] at hi; simp [hpr] at hi
              · cases hc
            · exact hu'
        · right
          rw [not_or] at hmem
          exact ⟨en, hca1, hr, hmem.1, hmem.2, hk1.unsendable a en hca1 hr hmem.1 hmem.2⟩)
    unfold _root_.Link.Calls.NdState.applyNud
    dsimp only
    split
    · exact back_refl c T n
    · split
      · exact h.trans (by back_same)
      · exact h
  | send _ | upperConfirm | reachableTimeout | delayTimeout | linkFailure =>
    have h := hu (fun k hk => by cases hk)
    unfold _root_.Link.Calls.NdState.applyNud
    dsimp only
    split
    · exact back_refl c T n
    · split
      · exact h.trans (by back_same)
      · exact h

theorem dadOnNs_sent (lb : Bool) (src : Ip6) (d : Dad) : (dadOnNs lb src d).1.sent = d.sent := by
  unfold dadOnNs
  split
  · rfl
  · dsimp only; split <;> split <;> rfl

theorem observe_routers (n : _root_.Link.Calls.NdState) (t : Nat) (a : Ip6) (e : Option Entry)
    (d : Bool) : (n.observe t a e d).routers = n.routers := by
  cases d <;> rfl

theorem observe_dadTimes (n : _root_.Link.Calls.NdState) (t : Nat) (a : Ip6) (e : Option Entry)
    (d : Bool) : (n.observe t a e d).dadTimes = n.dadTimes := by
  cases d <;> rfl

end LinkLayerProgress
