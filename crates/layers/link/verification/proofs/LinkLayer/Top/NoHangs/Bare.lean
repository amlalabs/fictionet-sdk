import LinkLayer.Step.BareIp
import LinkLayer.Top.Driven.PullsEnd
import CoreProofs.Lemmas.NoHangs

/-! # The bare IP link does not hang

On the IP medium (`Medium::Ip`) the link has no timer, no ARP and no frame
of its own: `prepare` answers nothing (`bare_prepare_none`), so no move is
silent, and a pull that finds nothing leaves no notice owed up, so the wake
is never (`bare_wake_eq`). The moves at one time are the pulls that hand a
notice up, each popping the owed-up ring (`bare_pulls_end`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerBareIp Machines Machines.Calls

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

theorem bare_prepare_some_false {c : _root_.Link.Calls.Config} {s s₁ : lm.State}
    {l : List _root_.Link.Calls.Ev} {h} {now : U64}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (rel : BareIpRel c s l h) (e : lm.takes.LayerInst.prepare s now = ok (some hd, s₁)) : False := by
  obtain ⟨q, -, -, inv⟩ := rel
  have hnone := bare_prepare_none inv now
  have e' : lm.layer.prepare s now = ok (some hd, s₁) := e
  rw [hnone] at e'
  cases (Library.ok_pair_inj e').1

/-- No move of the bare link at one time is silent. -/
theorem bare_no_silent_step {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {l : List _root_.Link.Calls.Ev} {h} {now : U64}
    (rel : BareIpRel c s l h) (st : Step lm.takes now s false s') : False := by
  cases st with
  | taken e =>
    obtain ⟨q, -, -, inv⟩ := rel
    exact bare_pull_idle inv now e
  | unsent e _ => exact bare_prepare_some_false rel e
  | deferred e _ => exact bare_prepare_some_false rel e

/-- A poll of the bare link that finds nothing leaves no wake. -/
theorem bare_rest_never {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {l : List _root_.Link.Calls.Ev} {h} {now w : U64}
    (rel : BareIpRel c s l h) (rest : Rest lm.takes now s s')
    (ew : lm.takes.LayerInst.wake s' = ok w) : w.val = U64.max := by
  obtain ⟨l', h', rel'⟩ := keepsRest_of_meetsRfc (bare_ip_meets_rfc_but_arrive c) ⟨l, h, rel⟩ rest
  obtain ⟨q', -, -, inv'⟩ := rel'
  obtain ⟨s₁, e, pl⟩ := rest
  obtain ⟨q, -, -, inv⟩ := rel
  have hnone := bare_prepare_none inv now
  have e' : lm.layer.prepare s now = ok (none, s₁) := e
  rw [hnone] at e'
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj e'
  obtain ⟨-, -, -, inv1⟩ := bare_tick inv now
  obtain ⟨z, up⟩ := bare_pull_idle inv1 now pl
  have z' : s'.owed_up_len = 0#usize := up.trans z
  have wk := bare_wake_eq inv'
  rw [z'] at wk
  have ew' : lm.layer.wake s' = ok w := ew
  rw [wk, ok.injEq] at ew'
  simp only [show ¬ (0#usize > 0#usize) by decide, ↓reduceIte] at ew'
  rw [← ew']
  simp [core.num.U64.MAX, U64.max_eq, U64.rMax]

/-- **The bare IP link does not hang**: no move at one time is silent, the
pulls that hand up pop the owed-up ring, and a poll that finds nothing
leaves no wake. -/
theorem bare_no_hangs (c : _root_.Link.Calls.Config) :
    NoHangs lm.takes (fun s => ∃ l h, BareIpRel c s l h) 0 := by
  have hm := bare_ip_meets_rfc_but_arrive (lm := lm) c
  refine { keepsStep := fun p st => keepsStep_of_meetsRfc hm p st,
           keepsRest := fun p re => keepsRest_of_meetsRfc hm p re,
           silent := ?_, ends := ?_, wakes := ?_ }
  · intro now s s' _ ⟨l, h, rel⟩ run
    cases run with
    | step st _ => exact bare_no_silent_step rel st
    | rest re ew _ ne _ => exact ne (bare_rest_never rel re ew)
  · refine ⟨fun _ s => s.owed_up_len.val, ?_, ?_⟩
    · intro now s s' sent _ ⟨l, h, rel⟩ st
      cases st with
      | taken e => exact (bare_no_silent_step rel (.taken e)).elim
      | up e => exact LinkDriven.bare_pulls_end rel e
      | emit e _ _ => exact (bare_prepare_some_false rel e).elim
      | unsent e _ => exact (bare_prepare_some_false rel e).elim
      | deferred e _ => exact (bare_prepare_some_false rel e).elim
    · intro now s s' w _ ⟨l, h, rel⟩ re ew _ ne
      exact (ne (bare_rest_never rel re ew)).elim
  · refine ⟨fun _ => 0, ?_, ?_, ?_⟩
    · intro now s s' w _ _ _ _ _
      exact le_refl _
    · intro now s s' w _ _ _ _ _
      exact le_refl _
    · intro now s s₁ s' n w w' _ p _ _ run re ew' _
      have keep : ∀ {a b : lm.State} {k : Nat}, Quiet lm.takes now a k b →
          (∃ l h, BareIpRel c a l h) → ∃ l h, BareIpRel c b l h := by
        intro a b k r
        induction r with
        | nil => exact id
        | taken e _ ih => exact fun q => ih (keepsStep_of_meetsRfc hm q (.taken e))
        | rest re' _ _ _ _ ih => exact fun q => ih (keepsRest_of_meetsRfc hm q re')
      obtain ⟨l₁, h₁, rel₁⟩ := keep run p
      exact Or.inl (bare_rest_never rel₁ re ew')

#print axioms bare_no_hangs

end LinkNoHangs
