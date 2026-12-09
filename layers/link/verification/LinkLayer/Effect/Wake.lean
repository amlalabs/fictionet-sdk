import LinkLayer.Effect.DeferredNow
import LinkLayer.Effect.WakeDeferred

/-! # `Link::wake` (the `Layer` impl), the one place proofs read it

While the layer below deferred a frame at the link's time, `wake` answers
`Link::wake_deferred`; otherwise 0 while a frame or a record is owed, else
the earlier of the ARP and ND timers. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- `wake` when nothing is deferred at the link's time. -/
def plainWake {M A N O N6 R6 D6 Ow OU : Type _} (s : Link M A N O N6 R6 D6 Ow OU) : U64 :=
  if (s.owed_len > 0#usize) || (s.owed_up_len > 0#usize) then 0#u64
  else if s.arp_due < s.due then s.arp_due else s.due

/-- The answer of `wake`. -/
inductive WakeRun {M A N O N6 R6 D6 Ow OU : Type _} (s : Link M A N O N6 R6 D6 Ow OU) : U64 → Prop
  | held {w : U64} : deferredAt s.deferred s.now = true → WakeDeferredRun s w → WakeRun s w
  | plain : deferredAt s.deferred s.now = false → WakeRun s (plainWake s)

/-- The effect lemma of `Link::wake`. -/
theorem wake_effect
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) :
    ∃ w, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake mem s = ok w ∧
      WakeRun s w := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
  rw [deferred_now_eq, Std.bind_ok]
  cases hdef : deferredAt s.deferred s.now
  · refine ⟨plainWake s, ?_, .plain hdef⟩
    simp only [Bool.false_eq_true, ↓reduceIte, plainWake]
    split <;> [rfl; (split <;> rfl)]
  · obtain ⟨w, hw, run⟩ := wake_deferred_effect mem s
    exact ⟨w, by simpa using hw, .held hdef run⟩

/-- `wake` when nothing is deferred at the link's time. -/
theorem wake_plain
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (hdef : deferredAt s.deferred s.now = false) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake mem s = ok (plainWake s) := by
  obtain ⟨w, hw, run⟩ := wake_effect mem s
  cases run with
  | held h _ => rw [hdef] at h; cases h
  | plain _ => exact hw

end LinkEffect
