import LinkLayer.Inv.State.Invariant

/-! # `StateInv.deferred_now_fresh` across a step

After the layer below answered "later" at the link's time, every anycast
advertisement owed is inside its window or was moved by a "later" at the time
before. A step that keeps the link's time and its two "later" times keeps the
clause when every anycast advertisement it leaves owed was owed before, or is
starts its window then (`deferredNowFresh_of_sub`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerState

variable {lm : _root_.Link.Calls.LinkMemory}

variable {d : Nat → Option Bool}

/-- `deferredBefore` reads only the link's time and its two "later" times. -/
theorem deferredBefore_congr {s s' : lm.State} (hnow : s'.now = s.now)
    (hl : s'.last_deferral = s.last_deferral) (hp : s'.prior_deferral = s.prior_deferral) :
    LinkEffect.deferredBefore s' s'.now = LinkEffect.deferredBefore s s.now := by
  simp only [LinkEffect.deferredBefore, hnow, hl, hp]

/-- A step that keeps the link's time and its two "later" times, and leaves
owed only anycast advertisements owed before or whose window starts now, keeps
the clause. -/
theorem deferredNowFresh_of_sub {s s' : lm.State} (h : DeferredNowFresh d s)
    (hnow : s'.now = s.now) (hl : s'.last_deferral = s.last_deferral)
    (hp : s'.prior_deferral = s.prior_deferral)
    (hsub : ∀ out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8),
      ∀ t0 : U64, out.anycast_at = .At t0 →
        (∃ out0 ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8),
          out0.anycast_at = .At t0) ∨ s.now.val ≤ t0.val) :
    DeferredNowFresh d s' := by
  refine ⟨fun hlast out hout t0 hat => ?_, fun t ht some_ untold => ?_⟩
  · rw [deferredBefore_congr hnow hl hp, hnow]
    rcases hsub out hout t0 hat with ⟨out0, hmem, hat0⟩ | hfresh
    · rw [hl, hnow] at hlast
      exact h.1 hlast out0 hmem t0 hat0
    · exact Or.inl (by omega)
  · rw [hnow] at ht ⊢
    rw [hl, hp] at untold
    obtain ⟨le, fresh⟩ := h.2 t ht some_ untold
    refine ⟨le, fun out hout t0 hat => ?_⟩
    rcases hsub out hout t0 hat with ⟨out0, hmem, hat0⟩ | hfresh
    · exact fresh out0 hmem t0 hat0
    · omega

/-- The same when the owed advertisements after are a sublist of those
before. -/
theorem deferredNowFresh_of_sublist {s s' : lm.State} (h : DeferredNowFresh d s)
    (hnow : s'.now = s.now) (hl : s'.last_deferral = s.last_deferral)
    (hp : s'.prior_deferral = s.prior_deferral)
    (hsub : ∀ out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8),
      out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) :
    DeferredNowFresh d s' :=
  deferredNowFresh_of_sub h hnow hl hp fun out hout _ hat => Or.inl ⟨out, hsub out hout, hat⟩

/-- Pushing an item keeps the clause: an ARP item, or an advertisement
whose window starts at the link's time. -/
theorem deferredNowFresh_push {s s' : lm.State} (h : DeferredNowFresh d s)
    (hnow : s'.now = s.now) (hl : s'.last_deferral = s.last_deferral)
    (hp : s'.prior_deferral = s.prior_deferral) (it : Owed)
    (hring : ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
      ringElems s.owed.val s.owed_start.val s.owed_len.val 8 ++ [it])
    (hit : ∀ out, it = .Nd out → ∀ t0 : U64, out.anycast_at = .At t0 → s.now.val ≤ t0.val) :
    DeferredNowFresh d s' := by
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
theorem deferredNowFresh_remove {s s' : lm.State} (h : DeferredNowFresh d s)
    (hnow : s'.now = s.now) (hl : s'.last_deferral = s.last_deferral)
    (hp : s'.prior_deferral = s.prior_deferral) (pre post : List Owed) (it : Owed)
    (hs : ringElems s.owed.val s.owed_start.val s.owed_len.val 8 = pre ++ it :: post)
    (hs' : ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 = pre ++ post) :
    DeferredNowFresh d s' := by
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
theorem deferredNowFresh_replace {s s' : lm.State} (h : DeferredNowFresh d s)
    (hnow : s'.now = s.now) (hl : s'.last_deferral = s.last_deferral)
    (hp : s'.prior_deferral = s.prior_deferral) (pre post : List Owed) (o o' : ndwire.NdOut)
    (hs : ringElems s.owed.val s.owed_start.val s.owed_len.val 8 = pre ++ .Nd o :: post)
    (hs' : ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 = pre ++ .Nd o' :: post)
    (ha : o'.anycast_at = o.anycast_at) :
    DeferredNowFresh d s' := by
  refine deferredNowFresh_of_sub h hnow hl hp fun out hout t0 hat => Or.inl ?_
  rw [hs'] at hout
  rw [hs]
  simp only [owedNds, List.filterMap_append, List.mem_append, List.filterMap_cons,
    List.mem_cons] at hout ⊢
  rcases hout with h1 | h2 | h3
  · exact ⟨out, Or.inl h1, hat⟩
  · subst h2; exact ⟨o, Or.inr (Or.inl rfl), ha ▸ hat⟩
  · exact ⟨out, Or.inr (Or.inr h3), hat⟩

/-- An owed advertisement past its window that no "later" the link knows of at the time before moved shows there is no
"later" on record from the time before on. -/
theorem DeferredNowFresh.no_deferral {s : lm.State} (h : DeferredNowFresh d s)
    (hlast : ∀ u : U64, s.last_deferral = .At u → u.val ≤ s.now.val)
    (hprior : ∀ u : U64, s.prior_deferral = .At u → ∃ v : U64, s.last_deferral = .At v ∧ u.val < v.val)
    {out : ndwire.NdOut} (hmem : out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8))
    {t0 : U64} (hat : out.anycast_at = .At t0) (hpast : t0.val + 1001 ≤ s.now.val)
    (hdb : LinkEffect.deferredBefore s s.now = false) : ∀ t, s.now.val ≤ t + 1 → d t = none := by
  intro t ht
  have h0 : s.now.val ≠ 0 := by omega
  simp only [LinkEffect.deferredBefore, ne_eq, h0, not_false_eq_true, decide_true, Bool.true_and,
    Bool.or_eq_false_iff] at hdb
  refine Option.not_isSome_iff_eq_none.mp fun some_ => ?_
  cases known : LinkEffect.whenAt s.last_deferral t || LinkEffect.whenAt s.prior_deferral t with
  | false => have := (h.2 t ht some_ known).2 out hmem t0 hat; omega
  | true =>
    have here : t ≠ s.now.val - 1 := by rintro rfl; simp [hdb] at known
    rcases Bool.or_eq_true _ _ ▸ known with last | prior
    · cases at_ : s.last_deferral with
      | Never => simp [at_, LinkEffect.whenAt] at last
      | At u =>
        simp only [at_, LinkEffect.whenAt, decide_eq_true_eq] at last
        have le := hlast u at_
        obtain rfl : u = s.now := UScalar.eq_of_val_eq (by omega)
        rcases h.1 at_ out hmem t0 hat with fresh | before
        · omega
        · simp [LinkEffect.deferredBefore, hdb] at before
    · cases at_ : s.prior_deferral with
      | Never => simp [at_, LinkEffect.whenAt] at prior
      | At u =>
        simp only [at_, LinkEffect.whenAt, decide_eq_true_eq] at prior
        obtain ⟨v, last, lt⟩ := hprior u at_
        have := hlast v last
        omega

/-- With the link's later times and the owed ring as before, and the link's
time no earlier, the clause holds: a later time is never past the link's,
so a step that moves the time on leaves no "later" at it. -/
theorem deferredNowFresh_of_tick {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (now' : U64) (hle : s.now.val ≤ now'.val) :
    DeferredNowFresh q.nd.deferrals { s with now := now' } := by
  refine ⟨fun hlast out hout t0 hat => ?_, fun t ht some_ untold => ?_⟩
  · obtain rfl : now' = s.now := UScalar.eq_of_val_eq (Nat.le_antisymm (inv.last_deferral_le now' hlast) hle)
    exact inv.deferred_now_fresh.1 hlast out hout t0 hat
  · exact (inv.deferred_now_fresh.2 t (hle.trans ht) some_ untold).imp_left (·.trans hle)

end LinkLayerState
