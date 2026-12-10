import LinkLayer.Inv.State.Invariant

/-! # `StateInv.deferred_now_fresh` across a step

After the layer below answered "later" at the link's time, every anycast
advertisement owed is inside its window or was moved by a "later" at the time
before. A step that keeps the link's time and its two "later" times keeps the
clause when every anycast advertisement it leaves owed was owed before, or is
inside its window (`deferredNowFresh_of_sub`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerState

/-- The clause, stated of the native record alone. -/
def DeferredNowFresh (s : ArrayLink) : Prop :=
  s.last_deferral = .At s.now →
    ∀ out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8),
      ∀ t0 : U64, out.anycast_at = .At t0 →
        s.now.val < t0.val + 1001 ∨ LinkEffect.deferredBefore s s.now = true

theorem StateInv.deferredNowFresh {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) : DeferredNowFresh s :=
  inv.deferred_now_fresh

/-- `deferredBefore` reads only the link's time and its two "later" times. -/
theorem deferredBefore_congr {s s' : ArrayLink} (hnow : s'.now = s.now)
    (hl : s'.last_deferral = s.last_deferral) (hp : s'.prior_deferral = s.prior_deferral) :
    LinkEffect.deferredBefore s' s'.now = LinkEffect.deferredBefore s s.now := by
  simp only [LinkEffect.deferredBefore, hnow, hl, hp]

/-- A step that keeps the link's time and its two "later" times, and leaves
owed only anycast advertisements owed before or inside their window, keeps
the clause. -/
theorem deferredNowFresh_of_sub {s s' : ArrayLink} (h : DeferredNowFresh s)
    (hnow : s'.now = s.now) (hl : s'.last_deferral = s.last_deferral)
    (hp : s'.prior_deferral = s.prior_deferral)
    (hsub : ∀ out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8),
      ∀ t0 : U64, out.anycast_at = .At t0 →
        (∃ out0 ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8),
          out0.anycast_at = .At t0) ∨ s.now.val < t0.val + 1001) :
    DeferredNowFresh s' := by
  intro hlast out hout t0 hat
  rw [deferredBefore_congr hnow hl hp, hnow]
  rcases hsub out hout t0 hat with ⟨out0, hmem, hat0⟩ | hfresh
  · rw [hl, hnow] at hlast
    exact h hlast out0 hmem t0 hat0
  · exact Or.inl hfresh

/-- The same when the owed advertisements after are a sublist of those
before. -/
theorem deferredNowFresh_of_sublist {s s' : ArrayLink} (h : DeferredNowFresh s)
    (hnow : s'.now = s.now) (hl : s'.last_deferral = s.last_deferral)
    (hp : s'.prior_deferral = s.prior_deferral)
    (hsub : ∀ out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8),
      out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) :
    DeferredNowFresh s' :=
  deferredNowFresh_of_sub h hnow hl hp fun out hout _ hat => Or.inl ⟨out, hsub out hout, hat⟩

/-- Pushing an item keeps the clause: an ARP item, or an advertisement
inside its window. -/
theorem deferredNowFresh_push {s s' : ArrayLink} (h : DeferredNowFresh s)
    (hnow : s'.now = s.now) (hl : s'.last_deferral = s.last_deferral)
    (hp : s'.prior_deferral = s.prior_deferral) (it : Owed)
    (hring : ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
      ringElems s.owed.val s.owed_start.val s.owed_len.val 8 ++ [it])
    (hit : ∀ out, it = .Nd out → ∀ t0 : U64, out.anycast_at = .At t0 →
      s.now.val < t0.val + 1001) :
    DeferredNowFresh s' := by
  refine deferredNowFresh_of_sub h hnow hl hp fun out hout t0 hat => ?_
  rw [hring] at hout
  simp only [owedNds, List.filterMap_append, List.mem_append] at hout
  rcases hout with h1 | h2
  · exact Or.inl ⟨out, h1, hat⟩
  · cases it with
    | Arp _ => simp at h2
    | Nd o =>
      simp only [List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at h2
      subst h2
      exact Or.inr (hit _ rfl t0 hat)

/-- Removing an item keeps the clause. -/
theorem deferredNowFresh_remove {s s' : ArrayLink} (h : DeferredNowFresh s)
    (hnow : s'.now = s.now) (hl : s'.last_deferral = s.last_deferral)
    (hp : s'.prior_deferral = s.prior_deferral) (pre post : List Owed) (it : Owed)
    (hs : ringElems s.owed.val s.owed_start.val s.owed_len.val 8 = pre ++ it :: post)
    (hs' : ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 = pre ++ post) :
    DeferredNowFresh s' := by
  refine deferredNowFresh_of_sublist h hnow hl hp fun out hout => ?_
  rw [hs] at ⊢
  rw [hs'] at hout
  simp only [owedNds, List.filterMap_append, List.mem_append, List.filterMap_cons] at hout ⊢
  rcases hout with h1 | h2
  · exact Or.inl h1
  · right
    cases it with
    | Arp _ => exact h2
    | Nd _ => exact List.mem_cons_of_mem _ h2

/-- Replacing an advertisement by one with the same window keeps the
clause. -/
theorem deferredNowFresh_replace {s s' : ArrayLink} (h : DeferredNowFresh s)
    (hnow : s'.now = s.now) (hl : s'.last_deferral = s.last_deferral)
    (hp : s'.prior_deferral = s.prior_deferral) (pre post : List Owed) (o o' : ndwire.NdOut)
    (hs : ringElems s.owed.val s.owed_start.val s.owed_len.val 8 = pre ++ .Nd o :: post)
    (hs' : ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 = pre ++ .Nd o' :: post)
    (ha : o'.anycast_at = o.anycast_at) :
    DeferredNowFresh s' := by
  refine deferredNowFresh_of_sub h hnow hl hp fun out hout t0 hat => Or.inl ?_
  rw [hs'] at hout
  rw [hs]
  simp only [owedNds, List.filterMap_append, List.mem_append, List.filterMap_cons,
    List.mem_cons] at hout ⊢
  rcases hout with h1 | h2 | h3
  · exact ⟨out, Or.inl h1, hat⟩
  · subst h2; exact ⟨o, Or.inr (Or.inl rfl), ha ▸ hat⟩
  · exact ⟨out, Or.inr (Or.inr h3), hat⟩

/-- With no "later" at the time before (`deferredBefore` false) and none at
the link's time, the RFC state records no deferral from the time before on:
its deferrals from then on are the link's two "later" times
(`StateInv.deferrals_rel`), never past the link's time. -/
theorem no_deferral_from {q : _root_.Link.Calls.State} {s : ArrayLink}
    (hdrel : ∀ t : Nat, s.now.val ≤ t + 1 →
      ((q.nd.deferrals t).isSome =
        (LinkEffect.whenAt s.last_deferral t || LinkEffect.whenAt s.prior_deferral t)))
    (hlast : ∀ u : U64, s.last_deferral = .At u → u.val ≤ s.now.val)
    (hprior : ∀ u : U64, s.prior_deferral = .At u →
      ∃ v : U64, s.last_deferral = .At v ∧ u.val < v.val)
    (hdb : LinkEffect.deferredBefore s s.now = false)
    (hnow : s.last_deferral ≠ .At s.now) :
    ∀ t, s.now.val ≤ t + 1 → q.nd.deferrals t = none := by
  intro t ht
  have h := hdrel t ht
  have hl : LinkEffect.whenAt s.last_deferral t = false := by
    cases hld : s.last_deferral with
    | Never => rfl
    | At u =>
      have hu := hlast u hld
      simp only [LinkEffect.whenAt, decide_eq_false_iff_not]
      intro hut
      by_cases hun : u.val = s.now.val
      · exact hnow (by rw [hld, UScalar.eq_of_val_eq hun])
      · have h1 : u.val = s.now.val - 1 := by omega
        have h0 : s.now.val ≠ 0 := by omega
        simp [LinkEffect.deferredBefore, hld, LinkEffect.whenAt, h0, h1] at hdb
  have hp : LinkEffect.whenAt s.prior_deferral t = false := by
    cases hpd : s.prior_deferral with
    | Never => rfl
    | At u =>
      obtain ⟨v, hv, huv⟩ := hprior u hpd
      have hv' := hlast v hv
      simp only [LinkEffect.whenAt, decide_eq_false_iff_not]
      intro hut
      have h1 : u.val = s.now.val - 1 := by omega
      have h0 : s.now.val ≠ 0 := by omega
      simp [LinkEffect.deferredBefore, hpd, LinkEffect.whenAt, h0, h1] at hdb
  rw [hl, hp] at h
  simpa using h

/-- An owed advertisement past its window that no "later" at the time before
moved shows there was no "later" at the link's time. -/
theorem not_deferred_now {s : ArrayLink} (h : DeferredNowFresh s)
    {out : ndwire.NdOut} (hmem : out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8))
    {t0 : U64} (hat : out.anycast_at = .At t0) (hpast : t0.val + 1001 ≤ s.now.val)
    (hdb : LinkEffect.deferredBefore s s.now = false) :
    s.last_deferral ≠ .At s.now := by
  intro hl
  rcases h hl out hmem t0 hat with h1 | h1
  · omega
  · rw [hdb] at h1; cases h1

/-- With the link's later times and the owed ring as before, and the link's
time no earlier, the clause holds: a later time is never past the link's,
so a step that moves the time on leaves no "later" at it. -/
theorem deferredNowFresh_of_tick {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (now' : U64) (hle : s.now.val ≤ now'.val) :
    DeferredNowFresh { s with now := now' } := by
  intro hlast out hout t0 hat
  by_cases heq : now'.val = s.now.val
  · have hn : now' = s.now := UScalar.eq_of_val_eq heq
    subst hn
    exact inv.deferred_now_fresh hlast out hout t0 hat
  · exfalso
    have := inv.last_deferral_le now' hlast
    omega

end LinkLayerState
