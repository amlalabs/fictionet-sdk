import LinkLayer.Lemmas.NoHangs.PullBurst
import LinkLayer.Lemmas.NoHangs.Held
import LinkLayer.Step.Driven.Plan.PullsEnd
import LinkLayer.Top.Nd.Bridge

/-! # Every move of the link at one time lowers its work

`work most now s`, in order of weight:
1. `burst s = linkBurst s * 2^67 + dadRetryRank s`, the measure
   `MeetsRfc.progress` proves `emit` and `unsent` lower
   (`LinkLayerTop.prepare_some_burst_lt`); `prepare`'s timers, prune and
   ARP pass do not raise it, nor does a pull (`pull_up_burst`);
2. `most + 1` while the layer below has not answered "later" at the call's clock
   (`heldAt`): a `prepare` that offers a frame finds no mark, and
   `deferred` leaves one;
3. `pullsLeft now s`, at most `most`, which a pull that hands up lowers
   (`LinkDriven.pullsLeft_lowers`).

So an `emit` or `unsent` lowers the first, a `deferred` keeps the first from
rising and lowers the second, and a pull that hands up keeps both and
lowers the third (`emit_lowers`, `unsent_lowers`, `deferred_lowers`,
`up_lowers`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The burst `MeetsRfc.progress` proves `emit` and `unsent` lower. -/
def burst (s : lm.State) : Nat :=
  linkBurst s * 2 ^ 67 + dadRetryRank s

/-- **The work left at one time**: the burst, then whether the layer below
answered "later" at the call's clock, then the notices left to pull, `most` at most. -/
noncomputable def work (most : Nat) (now : U64) (s : lm.State) : Nat :=
  burst s * (2 * (most + 1)) + (if heldAt now s then 0 else most + 1) + LinkDriven.pullsLeft now s

variable {most : Nat}

theorem burst_lt {s s' : lm.State}
    (h : linkBurst s' < linkBurst s ∨
      (linkBurst s' ≤ linkBurst s ∧ dadRetryRank s' < dadRetryRank s)) :
    burst s' < burst s := by
  have r := dadRetryRank_lt s'
  unfold burst
  rcases h with h | ⟨h1, h2⟩
  · have : (linkBurst s' + 1) * 2 ^ 67 ≤ linkBurst s * 2 ^ 67 := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul] at this
    omega
  · have : linkBurst s' * 2 ^ 67 ≤ linkBurst s * 2 ^ 67 := Nat.mul_le_mul_right _ h1
    omega

theorem burst_le {s s' : lm.State}
    (h1 : linkBurst s' ≤ linkBurst s) (h2 : dadRetryRank s' ≤ dadRetryRank s) :
    burst s' ≤ burst s := by
  unfold burst
  generalize 2 ^ 67 = K
  have := Nat.mul_le_mul_right K h1
  omega

theorem work_lt_of_burst {now : U64} {s s' : lm.State} (few : LinkDriven.pullsLeft now s' ≤ most)
    (h : burst s' < burst s) : work most now s' < work most now s := by
  have : (burst s' + 1) * (2 * (most + 1)) ≤ burst s * (2 * (most + 1)) := Nat.mul_le_mul_right _ h
  rw [Nat.add_mul] at this
  unfold work
  split <;> split <;> omega

/-- **`emit` lowers the work.** -/
theorem emit_lowers {c : _root_.Link.Calls.Config} {s s₁ s' : lm.State}
    {q : _root_.Link.Calls.State} {now : U64}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device} {out out' : Slice U8}
    (inv : StateInv c s q) (hsol : SolicitAtInv s) (few : LinkDriven.pullsLeft now s' ≤ most)
    (hp : lm.layer.prepare s now = ok (some hd, s₁)) (len : out.length = hd.len.val)
    (he : lm.layer.emit s₁ now out = ok (s', out')) :
    work most now s' < work most now s :=
  work_lt_of_burst few (burst_lt (Or.inl
    ((LinkLayerTop.prepare_some_burst_lt (LinkLayerNdBridge.topDeps c) now hd inv hsol hp).1
      out s' out' len he)))

/-- **`unsent` lowers the work.** -/
theorem unsent_lowers {c : _root_.Link.Calls.Config} {s s₁ s' : lm.State}
    {q : _root_.Link.Calls.State} {now : U64}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    {f : fictionet_interface_datagrams.SendRefusal}
    (inv : StateInv c s q) (hsol : SolicitAtInv s) (few : LinkDriven.pullsLeft now s' ≤ most)
    (hp : lm.layer.prepare s now = ok (some hd, s₁))
    (hu : lm.layer.unsent s₁ now f = ok s') :
    work most now s' < work most now s :=
  work_lt_of_burst few (burst_lt
    (((LinkLayerTop.prepare_some_burst_lt (LinkLayerNdBridge.topDeps c) now hd inv hsol hp).2.1
      f s' hu).imp id fun h => ⟨h.1, h.2.1⟩))

/-- **`deferred` lowers the work**: the burst does not rise, and the mark is
left at the call's clock where there was none. -/
theorem deferred_lowers {c : _root_.Link.Calls.Config} {s s₁ s' : lm.State}
    {q : _root_.Link.Calls.State} {now : U64}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (inv : StateInv c s q) (hsol : SolicitAtInv s) (few : LinkDriven.pullsLeft now s' ≤ most)
    (hp : lm.layer.prepare s now = ok (some hd, s₁))
    (hd' : lm.layer.deferred s₁ now = ok s') :
    work most now s' < work most now s := by
  obtain ⟨b1, r1⟩ := (LinkLayerTop.prepare_some_burst_lt (LinkLayerNdBridge.topDeps c) now hd
    inv hsol hp).2.2
  have before := prepare_some_unheld inv hp
  have after := deferred_held hd'
  have same : burst s' = burst s₁ := by
    have e := LinkEffect.deferred_eq lm.mem s₁ now
    have h' : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred lm.mem s₁ now =
        ok s' := hd'
    rw [h', ok.injEq] at e
    subst e
    rfl
  have b : burst s' ≤ burst s := by rw [same]; exact burst_le b1 r1
  have : burst s' * (2 * (most + 1)) ≤ burst s * (2 * (most + 1)) := Nat.mul_le_mul_right _ b
  unfold work
  rw [before, after]
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

/-- **A pull that hands a record up lowers the work**: the burst does not
rise, the mark stays, and `pullsLeft` falls. -/
theorem up_lowers {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q : _root_.Link.Calls.State} {now : U64} {x : fictionet_interface_packets.ToIp (Slice U8)}
    (inv : StateInv c s q)
    (run : lm.takes.pull s now = ok (.Up x, s')) :
    work most now s' < work most now s := by
  obtain ⟨b1, r1, d, n⟩ := pull_up_burst inv run
  have pl := LinkDriven.pullsLeft_lowers inv run
  have held : heldAt now s' = heldAt now s := by
    unfold heldAt
    rw [d, n]
    change LinkEffect.deferredAt s.deferred
        (LinkEffect.advancedNow (LinkEffect.advancedNow s.now now) now) = _
    rw [advancedNow_twice]
  have : burst s' * (2 * (most + 1)) ≤ burst s * (2 * (most + 1)) := Nat.mul_le_mul_right _ (burst_le b1 r1)
  unfold work
  rw [held]
  omega

#print axioms emit_lowers
#print axioms unsent_lowers
#print axioms deferred_lowers
#print axioms up_lowers

end LinkNoHangs
