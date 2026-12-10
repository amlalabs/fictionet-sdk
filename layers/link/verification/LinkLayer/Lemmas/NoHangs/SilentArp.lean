import LinkLayer.Lemmas.Nd.Core.NeighbourTimerSpec
import LinkLayer.Lemmas.Nd.Core.PruneOwed
import LinkLayer.Lemmas.WakeProgress.Rank

/-! # The timers and the prune keep the ARP replies owed

`arpOwedCount s` counts the ARP replies in the ring of frames owed. The
invariant ties them to the RFC state's replies owed (`owed_arp_rel`), and
no silent event of the RFC state changes those: an ARP packet comes from
below and a reply goes down (`silent_step_arp_owed`). The timers and the
prune run silent events only, so they keep the count (`timers_arp_count`,
`prune_arp_count`). With the ND messages owed (`knownNdCount`) it makes up
the ring (`knownNd_add_arps`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress

set_option autoImplicit false

namespace LinkNoHangs

/-- The ARP replies in the ring of frames owed. -/
def arpOwedCount (s : ArrayLink) : Nat :=
  (owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)).length

theorem arpOwedCount_eq {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) : arpOwedCount s = q.arp.owed.length :=
  inv.owed_arp_rel.length_eq

theorem arpOwedCount_congr {s s' : ArrayLink} (owed : s'.owed = s.owed)
    (start : s'.owed_start = s.owed_start) (len : s'.owed_len = s.owed_len) :
    arpOwedCount s' = arpOwedCount s := by
  unfold arpOwedCount; rw [owed, start, len]

theorem knownNdCount_congr {s s' : ArrayLink} (owed : s'.owed = s.owed)
    (start : s'.owed_start = s.owed_start) (len : s'.owed_len = s.owed_len) :
    knownNdCount s' = knownNdCount s := by
  unfold knownNdCount; rw [owed, start, len]

theorem countP_add_arps (p : Owed → Bool) (ha : ∀ a, p (.Arp a) = false)
    (hn : ∀ m, p (.Nd m) = true) :
    ∀ l : List Owed, l.countP p + (owedArps l).length = l.length
  | [] => rfl
  | x :: xs => by
    have ih := countP_add_arps p ha hn xs
    cases x with
    | Arp a =>
      simp [List.countP_cons, ha, owedArps] at ih ⊢
      omega
    | Nd m =>
      simp [List.countP_cons, hn, owedArps] at ih ⊢
      omega

/-- **The ND messages and the ARP replies owed make up the ring.** -/
theorem knownNd_add_arps (s : ArrayLink) : knownNdCount s + arpOwedCount s = s.owed_len.val := by
  have h := countP_add_arps (fun | .Arp _ => false | .Nd _ => true) (fun _ => rfl) (fun _ => rfl)
    (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)
  have len : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by
    simp [ringElems]
  unfold knownNdCount arpOwedCount
  rw [← len]
  exact h

/-- **No silent event changes the ARP replies owed.** -/
theorem silent_step_arp_owed {c : _root_.Link.Calls.Config} {at' : Nat}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (sil : LinkSilentAt c at' e) (st : _root_.Link.Calls.Step c q e q') :
    q'.arp.owed = q.arp.owed := by
  have hb := sil.below_nil
  have ha := sil.above_nil
  have hu := sil.up_nil
  have hd := sil.down_nil
  simp only [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hb ha hu hd
  cases e
  case station e =>
    simp only [_root_.Link.Calls.Step] at st
    obtain ⟨arp', m, hst, -, rfl, -⟩ := st
    cases e
    case flush =>
      simp only [_root_.Link.Station.Step] at hst
      obtain ⟨-, -, -, rfl⟩ := hst
      rfl
    case forget =>
      simp only [_root_.Link.Station.Step] at hst
      obtain ⟨-, rfl⟩ := hst
      rfl
    case taken =>
      simp only [_root_.Link.Station.Step] at hst
      subst hst
      rfl
    all_goals simp at hb ha hu hd
  case evict at'' claim a =>
    simp only [_root_.Link.Calls.Step] at st
    obtain ⟨-, -, -, -, m, -, hr⟩ := st
    cases claim <;> simp only [_root_.Link.Calls.EvictClaim.Removes] at hr <;>
      simp only [_root_.Link.Calls.State.at] at hr <;> aesop
  all_goals first
    | (simp at hb ha hu hd; done)
    | (simp only [_root_.Link.Calls.Step, _root_.Link.Calls.State.at] at st; aesop)

/-- **Silent runs keep the ARP replies owed.** -/
theorem runs_arp_owed {c : _root_.Link.Calls.Config} {at' : Nat} {q : _root_.Link.Calls.State}
    {es : List _root_.Link.Calls.Ev} {q' : _root_.Link.Calls.State}
    (runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (sil : ∀ e ∈ es, LinkSilentAt c at' e) : q'.arp.owed = q.arp.owed := by
  induction runs with
  | nil h => cases h; rfl
  | snoc rest step ih =>
    rw [silent_step_arp_owed (sil _ (List.mem_append_right _ (List.mem_singleton_self _))) step]
    exact ih (fun e he => sil e (List.mem_append_left _ he))

/-- **The timers keep the ARP replies owed.** -/
theorem timers_arp_count {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (hdue : s.due.val ≤ s.now.val)
    (htm : discovery.Link.timers Mem s s.now = ok s') : arpOwedCount s' = arpOwedCount s := by
  obtain ⟨s2, es, q2, post⟩ := LinkLayerNdCore.timers_spec inv hdue
  rw [post.run, ok.injEq] at htm
  subst htm
  rw [arpOwedCount_eq post.inv, arpOwedCount_eq inv, runs_arp_owed post.runs post.silent]

/-- **The prune keeps the ARP replies owed.** -/
theorem prune_arp_count {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hpr : discovery.Link.prune_owed Mem s s.now = ok s') : arpOwedCount s' = arpOwedCount s := by
  obtain ⟨s2, es, q2, post⟩ := LinkLayerNdCore.prune_owed_spec inv
  rw [post.run, ok.injEq] at hpr
  subst hpr
  rw [arpOwedCount_eq post.inv, arpOwedCount_eq inv, runs_arp_owed post.runs post.silent]

end LinkNoHangs
