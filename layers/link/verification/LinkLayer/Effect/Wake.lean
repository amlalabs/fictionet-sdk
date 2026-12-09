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
  simp only [deferred_now_eq, Std.bind_ok]
  obtain ⟨w, hw, run⟩ := wake_deferred_effect mem s
  cases hdef : deferredAt s.deferred s.now
  · refine ⟨plainWake s, ?_, .plain hdef⟩
    simp only [Bool.false_eq_true, ↓reduceIte, plainWake]
    by_cases ho : (s.owed_len > 0#usize) || (s.owed_up_len > 0#usize)
    · simp only [ho, ↓reduceIte]; split <;> rfl
    · simp only [ho, Bool.false_eq_true, ↓reduceIte]
      split <;> (simp only [Std.bind_ok]; split <;> rfl)
  · refine ⟨w, ?_, .held hdef run⟩
    simp only [↓reduceIte]
    by_cases ho : (s.owed_len > 0#usize) || (s.owed_up_len > 0#usize)
    · simp only [ho, ↓reduceIte]
      by_cases hup : s.owed_up_len = 0#usize
      · simp only [hup, ↓reduceIte, hw]
      · simp only [hup, ↓reduceIte]
        cases run with
        | up _ => rfl
        | next h _ _ => exact absurd (by scalar_tac) h
        | timer h _ => exact absurd (by scalar_tac) h
    · simp only [ho, Bool.false_eq_true, ↓reduceIte]
      have hb : ¬ (s.owed_len > 0#usize) ∧ ¬ (s.owed_up_len > 0#usize) := by
        simpa [Bool.or_eq_true, not_or] using ho
      have hup : ¬ s.owed_up_len > 0#usize := hb.2
      split
      · simp only [Std.bind_ok]
        split
        · simp only [↓reduceIte, hw]
        · rename_i hlt hle
          cases run with
          | up h => exact absurd h hup
          | next _ hnow _ =>
            exfalso; apply hle
            rcases hnow with h | h | h
            · exact absurd h hb.1
            · exact h
            · have : s.arp_due ≤ s.now := by scalar_tac
              exact this
          | timer _ _ => simp [hlt]
      · simp only [Std.bind_ok]
        split
        · simp only [↓reduceIte, hw]
        · rename_i hlt hle
          cases run with
          | up h => exact absurd h hup
          | next _ hnow _ =>
            exfalso; apply hle
            rcases hnow with h | h | h
            · exact absurd h hb.1
            · have : s.due ≤ s.now := by scalar_tac
              exact this
            · exact h
          | timer _ _ => simp [hlt]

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

/-- A `wake` of never (`u64::MAX`) is the one `wake` answers with nothing
deferred: no deferral answers never with something owed. -/
theorem wake_max_plain
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s : Link M A N O N6 R6 D6 Ow OU} {w : U64}
    (hw : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake mem s = ok w)
    (hmax : w.val = U64.max) : w = plainWake s := by
  obtain ⟨w', hw', run⟩ := wake_effect mem s
  rw [hw, ok.injEq] at hw'
  subst hw'
  have big : 1 ≤ U64.max := by simp [U64.max, U64.numBits]
  cases run with
  | plain _ => rfl
  | held _ d =>
    cases d with
    | up _ => simp at hmax; omega
    | next _ _ hv => omega
    | timer hup hnow =>
      simp only [owedNow, not_or] at hnow
      have h1 : ¬ s.owed_len > 0#usize := hnow.1
      simp [plainWake, h1, hup]

/-- A `wake` the plain answer keeps finite stays finite: the answers while a
frame is deferred are 0, the next time, or the plain one. -/
theorem wake_ne_max_of_plain
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (hplain : (plainWake s).val ≠ U64.max) :
    ∃ w, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake mem s = ok w ∧
      w.val ≠ U64.max := by
  obtain ⟨w, hw, run⟩ := wake_effect mem s
  refine ⟨w, hw, ?_⟩
  have big : 1 ≤ U64.max := by simp [U64.max, U64.numBits]
  cases run with
  | plain _ => exact hplain
  | held _ d =>
    cases d with
    | up _ => simp; omega
    | next _ _ hv => omega
    | timer hup hnow =>
      simp only [owedNow, not_or] at hnow
      have h1 : ¬ s.owed_len > 0#usize := hnow.1
      have e : (if s.arp_due < s.due then s.arp_due else s.due) = plainWake s := by
        simp [plainWake, h1, hup]
      rw [e]; exact hplain

end LinkEffect
