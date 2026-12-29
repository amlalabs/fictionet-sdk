import LinkWork.AddressSixInstall
import LinkLayer.Effect.OweUp

/-! # Address installation retains the configured owed ring bounds -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

variable {lm : _root_.Link.Calls.LinkMemory}

private def ringFields (self : lm.State) : Usize × Usize :=
  (self.owed_start, self.owed_len)

private theorem scheduleRing (self : lm.State) (deadline : U64) (next : lm.State)
    (run : fictionet_layer_link.Link.schedule lm.mem self deadline = ok next) :
    ringFields next = ringFields self := by
  unfold fictionet_layer_link.Link.schedule at run
  split at run <;> have e := Library.ok_inj run <;> subst next <;> rfl

private theorem oweRing (self : lm.State) (item : OwedUp) (accepted : Bool) (next : lm.State)
    (run : fictionet_layer_link.Link.owe_up lm.mem self item = ok (accepted, next)) :
    ringFields next = ringFields self := by
  have keep := LinkEffect.queue_up_keeps_parts lm.mem ((LinkEffect.owe_up_run lm.mem).mp run)
  simp only [ringFields, keep.owed_start, keep.owed_len]

private theorem withdrawOwnRing (self : lm.State) (address : U128) (next : lm.State)
    (run : fictionet_layer_link.discovery.Link.withdraw_own lm.mem self address = ok next) :
    ringFields next = ringFields self := by
  unfold fictionet_layer_link.discovery.Link.withdraw_own at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · have e := Library.ok_inj run
    subst next
    rfl
  · iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    iterate 3 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    have e := Library.ok_inj run
    subst next
    rfl

private theorem newOwnRing (self : lm.State) (now : U64) (address : U128) (anycast : Bool)
    (own : nd.Own) (next : lm.State)
    (run : fictionet_layer_link.discovery.Link.new_own lm.mem self now address anycast = ok (own, next)) :
    ringFields next = ringFields self := by
  unfold fictionet_layer_link.discovery.Link.new_own at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨after, scheduled, run⟩ := Library.bind_ok_inv run
    have same := scheduleRing _ _ after scheduled
    have e := (Library.ok_pair_inj run).2
    subst next
    exact same
  · have e := (Library.ok_pair_inj run).2
    subst next
    rfl

theorem discovery.Link.request_install_ring_keeps (self : lm.State) (now : U64)
    (address : U128) (anycast : Bool) (next : lm.State) (cost : Nat)
    (start : self.owed_start.val < 8) (len : self.owed_len.val ≤ 8)
    (run : (discovery.Link.request lm.mem self now (.Install address anycast none none)).run =
      ok (next, cost)) : next.owed_start.val < 8 ∧ next.owed_len.val ≤ self.owed_len.val := by
  have native := (discovery.Link.request.erase lm.mem self now (.Install address anycast none none) next).mpr
    ⟨cost, run⟩
  change fictionet_layer_link.discovery.Link.install lm.mem self now address anycast = ok next at native
  unfold fictionet_layer_link.discovery.Link.install at native
  iterate 2 obtain ⟨_, _, native⟩ := Library.bind_ok_inv native
  split at native
  · have e := Library.ok_inj native
    subst next
    exact ⟨start, Nat.le_refl _⟩
  · iterate 2 obtain ⟨_, _, native⟩ := Library.bind_ok_inv native
    obtain ⟨mid, drop, native⟩ := Library.bind_ok_inv native
    have midBound : mid.owed_start.val < 8 ∧ mid.owed_len.val ≤ self.owed_len.val := by
      split at drop
      · have e := Library.ok_inj drop
        subst mid
        exact ⟨start, Nat.le_refl _⟩
      · obtain ⟨out, outRun, _, outStart, outLen, _⟩ :=
          LinkLayerNdCore.drop_owed_na_spec self address start len
        rw [outRun] at drop
        have e := Library.ok_inj drop
        subst mid
        exact ⟨outStart, outLen⟩
    obtain ⟨updated, withdrawn, native⟩ := Library.bind_ok_inv native
    have updatedRing := withdrawOwnRing mid address updated withdrawn
    obtain ⟨_, _, native⟩ := Library.bind_ok_inv native
    have finalRing : ringFields next = ringFields mid := by
      split at native
      · have e := Library.ok_inj native
        subst next
        exact updatedRing
      · iterate 2 obtain ⟨⟨_, _⟩, _, native⟩ := Library.bind_ok_inv native
        obtain ⟨enabled, enabledRun, native⟩ := Library.bind_ok_inv native
        have enabledRing : ringFields enabled = ringFields updated := by
          split at enabledRun
          · obtain ⟨_, _, enabledRun⟩ := Library.bind_ok_inv enabledRun
            obtain ⟨⟨_, _⟩, _, enabledRun⟩ := Library.bind_ok_inv enabledRun
            iterate 3 obtain ⟨_, _, enabledRun⟩ := Library.bind_ok_inv enabledRun
            have same := scheduleRing _ _ enabled enabledRun
            exact same
          · have e := Library.ok_inj enabledRun
            subst enabled
            rfl
        obtain ⟨⟨own, ready⟩, newRun, native⟩ := Library.bind_ok_inv native
        have readyRing := newOwnRing enabled now address anycast own ready newRun
        obtain ⟨⟨_, _⟩, _, native⟩ := Library.bind_ok_inv native
        iterate 2 obtain ⟨⟨_, _⟩, _, native⟩ := Library.bind_ok_inv native
        iterate 2 obtain ⟨_, _, native⟩ := Library.bind_ok_inv native
        have installed : ringFields next = ringFields ready := by
          split at native
          · obtain ⟨_, _, native⟩ := Library.bind_ok_inv native
            obtain ⟨⟨accepted, out⟩, queued, native⟩ := Library.bind_ok_inv native
            have same := oweRing _ _ accepted out queued
            have e := Library.ok_inj native
            subst next
            exact same
          · have e := Library.ok_inj native
            subst next
            rfl
        exact installed.trans (readyRing.trans (enabledRing.trans updatedRing))
    have eq := Prod.mk.inj finalRing
    exact ⟨by rw [eq.1]; exact midBound.1, by rw [eq.2]; exact midBound.2⟩

end fictionet_layer_link.Counted
