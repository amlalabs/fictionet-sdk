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
  deferredNowFresh_of_sub h hnow hl hp fun out hout t0 hat => Or.inl ⟨out, hsub out hout, hat⟩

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
