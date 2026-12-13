import LinkLayer.Lemmas.NoHangs.PullBurst
import LinkLayer.Lemmas.NoHangs.Held
import LinkLayer.Step.Driven.Plan.PullsEnd
import LinkLayer.Top.Nd.Bridge

/-! # Every move of the link at one time lowers its work

`work now s`, in order of weight:
1. `burst s = linkBurst s * 2^67 + dadRetryRank s`, the measure
   `MeetsRfc.progress` proves `emit` and `unsent` lower
   (`LinkLayerTop.prepare_some_burst_lt`); `prepare`'s timers, prune and
   ARP pass do not raise it, nor does a pull (`pull_up_burst`);
2. 100 while the layer below has not answered "later" at the call's clock
   (`heldAt`): a `prepare` that offers a frame finds no mark, and
   `deferred` leaves one;
3. `pullsLeft now s`, at most 99, which a pull that hands up lowers
   (`LinkDriven.pullsLeft_lowers`).

So an `emit` or `unsent` lowers the first, a `deferred` keeps the first from
rising and lowers the second, and a pull that hands up keeps both and
lowers the third (`emit_lowers`, `unsent_lowers`, `deferred_lowers`,
`up_lowers`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress

set_option autoImplicit false

namespace LinkNoHangs

/-- The burst `MeetsRfc.progress` proves `emit` and `unsent` lower. -/
def burst (s : ArrayLink) : Nat :=
  linkBurst s * 2 ^ 67 + dadRetryRank s

/-- **The work left at one time**: the burst, then whether the layer below
answered "later" at the call's clock, then the notices left to pull. -/
noncomputable def work (now : U64) (s : ArrayLink) : Nat :=
  burst s * 200 + (if heldAt now s then 0 else 100) + LinkDriven.pullsLeft now s

theorem pullsLeft_le {s : ArrayLink} {now : U64} (up : s.owed_up_len.val ≤ 32) :
    LinkDriven.pullsLeft now s ≤ 99 := by
  unfold LinkDriven.pullsLeft LinkLayerNdCore.noticesLeft
  have advanced : (LinkEffect.advancedLink s now).owed_up_len = s.owed_up_len := rfl
  rw [advanced]
  split <;> omega

theorem burst_lt {s s' : ArrayLink}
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

theorem burst_le {s s' : ArrayLink}
    (h1 : linkBurst s' ≤ linkBurst s) (h2 : dadRetryRank s' ≤ dadRetryRank s) :
    burst s' ≤ burst s := by
  unfold burst
  generalize 2 ^ 67 = K
  have := Nat.mul_le_mul_right K h1
  omega

theorem work_lt_of_burst {now : U64} {s s' : ArrayLink} (up' : s'.owed_up_len.val ≤ 32)
    (h : burst s' < burst s) : work now s' < work now s := by
  have p := pullsLeft_le (now := now) up'
  have : (burst s' + 1) * 200 ≤ burst s * 200 := Nat.mul_le_mul_right _ h
  rw [Nat.add_mul] at this
  unfold work
  split <;> split <;> omega

/-- **`emit` lowers the work.** -/
theorem emit_lowers {c : _root_.Link.Calls.Config} {s s₁ s' : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device} {out out' : Slice U8}
    (inv : StateInv c s q) (hsol : SolicitAtInv s) (up' : s'.owed_up_len.val ≤ 32)
    (hp : linkLayer.prepare s now = ok (some hd, s₁)) (len : out.length = hd.len.val)
    (he : linkLayer.emit s₁ now out = ok (s', out')) :
    work now s' < work now s :=
  work_lt_of_burst up' (burst_lt (Or.inl
    ((LinkLayerTop.prepare_some_burst_lt (LinkLayerNdBridge.topDeps c) now hd inv hsol hp).1
      out s' out' len he)))

/-- **`unsent` lowers the work.** -/
theorem unsent_lowers {c : _root_.Link.Calls.Config} {s s₁ s' : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    {f : fictionet_interface_datagrams.SendRefusal}
    (inv : StateInv c s q) (hsol : SolicitAtInv s) (up' : s'.owed_up_len.val ≤ 32)
    (hp : linkLayer.prepare s now = ok (some hd, s₁))
    (hu : linkLayer.unsent s₁ now f = ok s') :
    work now s' < work now s :=
  work_lt_of_burst up' (burst_lt
    (((LinkLayerTop.prepare_some_burst_lt (LinkLayerNdBridge.topDeps c) now hd inv hsol hp).2.1
      f s' hu).imp id fun h => ⟨h.1, h.2.1⟩))

/-- **`deferred` lowers the work**: the burst does not rise, and the mark is
left at the call's clock where there was none. -/
theorem deferred_lowers {c : _root_.Link.Calls.Config} {s s₁ s' : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (inv : StateInv c s q) (hsol : SolicitAtInv s) (up' : s'.owed_up_len.val ≤ 32)
    (hp : linkLayer.prepare s now = ok (some hd, s₁))
    (hd' : linkLayer.deferred s₁ now = ok s') :
    work now s' < work now s := by
  obtain ⟨b1, r1⟩ := (LinkLayerTop.prepare_some_burst_lt (LinkLayerNdBridge.topDeps c) now hd
    inv hsol hp).2.2
  have before := prepare_some_unheld inv hp
  have after := deferred_held hd'
  have same : burst s' = burst s₁ := by
    have e := LinkEffect.deferred_eq Mem s₁ now
    have h' : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred Mem s₁ now =
        ok s' := hd'
    rw [h', ok.injEq] at e
    subst e
    rfl
  have b : burst s' ≤ burst s := by rw [same]; exact burst_le b1 r1
  have p := pullsLeft_le (now := now) up'
  have : burst s' * 200 ≤ burst s * 200 := Nat.mul_le_mul_right 200 b
  unfold work
  rw [before, after]
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

/-- **A pull that hands a record up lowers the work**: the burst does not
rise, the mark stays, and `pullsLeft` falls. -/
theorem up_lowers {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64} {x : fictionet_interface_packets.ToIp (Slice U8)}
    (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (run : linkTakes.pull s now = ok (.Up x, s')) :
    work now s' < work now s := by
  obtain ⟨b1, r1, d, n⟩ := pull_up_burst inv run
  have pl := LinkDriven.pullsLeft_lowers inv cap run
  have held : heldAt now s' = heldAt now s := by
    unfold heldAt
    rw [d, n]
    change LinkEffect.deferredAt s.deferred
        (LinkEffect.advancedNow (LinkEffect.advancedNow s.now now) now) = _
    rw [advancedNow_twice]
  have : burst s' * 200 ≤ burst s * 200 := Nat.mul_le_mul_right 200 (burst_le b1 r1)
  unfold work
  rw [held]
  omega

#print axioms emit_lowers
#print axioms unsent_lowers
#print axioms deferred_lowers
#print axioms up_lowers

end LinkNoHangs
