import LinkLayer.Lemmas.NoHangs.Unrefused

/-! # The frames the Ethernet link can still offer at one time

`tightAt t s` counts what the link can still offer with no input at the
clock `t`: the frames owed, the ARP requests left, the Router Solicitations
left, the Neighbor Solicitations left (`tightCore`), and the tentative
addresses whose solicitation was not refused at `t`. With the arrays of
`Link<Arrays>` it is at most `8 + 24 + 3 + 24 + 4 = 63` (`tightAt_le`).
Every `unsent` at one time lowers it
(`LinkLayerTop.prepare_some_unsent_tight_lt`): checked natively on every
move, part by part (`crates/layers/link/src/tests/no_hangs.rs`,
`the_tight_silent_measure_falls`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress

set_option autoImplicit false

namespace LinkNoHangs

/-- What the link can still offer with no input at the clock `t`. -/
def tightAt (t : U64) (s : ArrayLink) : Nat :=
  tightCore s + ownSum (unrefusedAt t) s

/-- `tightAt` at the clock a call at `now` moves the link to. -/
def tightMeasure (now : U64) (s : ArrayLink) : Nat :=
  tightAt (LinkEffect.advancedNow s.now now) s

theorem sum_map_le_mul {α : Type} (f : α → Nat) (k : Nat) (l : List α)
    (h : ∀ x, f x ≤ k) : (l.map f).sum ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := h x
    omega

theorem arpSlotBurst_le (n : Neighbour) : arpSlotBurst n ≤ 3 := by
  unfold arpSlotBurst
  split <;> omega

/-- The bound of `tightAt` the fixed arrays give. -/
def tightBound : Nat := 63

theorem nsSum_le (s : ArrayLink) : nsSum s ≤ 24 := by
  have ca8 : s.nd.cache.val.length = 8 := s.nd.cache.property
  have := sum_map_le_mul (fun n => nsOfWeight (LinkLayerProgress.cacheSlotWeight n)) 3
    s.nd.cache.val (fun n => nsOfWeight_le _)
  rw [ca8] at this
  unfold nsSum
  omega

theorem arpBurst_le (s : ArrayLink) : arpBurst s ≤ 24 := by
  have nb8 : s.neighbours.val.length = 8 := s.neighbours.property
  have := sum_map_le_mul arpSlotBurst 3 s.neighbours.val arpSlotBurst_le
  rw [nb8] at this
  unfold arpBurst
  omega

theorem rsBurst_le (s : ArrayLink) : rsBurst s ≤ 3 := by
  unfold rsBurst
  split <;> omega

/-- **What the link can still offer at one time is at most 63.** -/
theorem tightAt_le {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (t : U64) : tightAt t s ≤ tightBound := by
  have := inv.owed_len_le
  have := nsSum_le s
  have := arpBurst_le s
  have := rsBurst_le s
  have := ownSum_unrefused_le t s
  unfold tightAt tightCore tightBound
  omega

/-- A refusal of the ready DAD solicitation keeps `tightCore`: it touches
only the own addresses and the timer. -/
theorem dad_refused_core_eq {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (idx : Usize)
    (hidx : idx.val < s.nd.own_len.val) (o : nd.Own)
    (ho : s.nd.own.val[idx.val]? = some o) (hst : o.state = .Tentative)
    (hsent : o.dad.sent.val < s.nd.dad_transmits.val)
    (hpass : LinkLayerNdWire.dadRefusedPassed s.nd.retrans_ms s.now o) {s' : ArrayLink}
    (hrun : discovery.Link.dad_refused Mem s s.now idx = ok s') :
    tightCore s' = tightCore s := by
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  obtain ⟨s1, post⟩ := LinkLayerNdWire.dad_refused_spec inv idx hidx o ho hst hsent hpass m hm
  rw [post.run, ok.injEq] at hrun
  subst hrun
  have frame := post.frame
  unfold tightCore nsSum arpBurst rsBurst
  rw [frame]

#print axioms tightAt_le
#print axioms dad_refused_core_eq

end LinkNoHangs
