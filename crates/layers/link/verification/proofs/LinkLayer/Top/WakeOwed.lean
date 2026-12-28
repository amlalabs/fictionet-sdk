import Link.Spec.NdHost
import LinkLayer.Effect.Wake
import LinkLayer.Lemmas.U64

/-! # The link asks to be woken while its queue of owed frames is not empty -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkNdHostRfc

variable {M A N O N6 R6 D6 Ow OU : Type}

/-- With no timer and no up-notice pending, and no frame put off at the link's
    time by the layer below, `Link.wake` answers 0 iff the queue of owed frames
    is not empty (`Link.Nd.Host.QueueCapacity owed_len`). -/
theorem wake_iff_owed_rfc (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU)
    (hup : s.owed_up_len = 0#usize)
    (hdue : s.due = core.num.U64.MAX)
    (harp : s.arp_due = core.num.U64.MAX)
    (hlive : ∀ t : U64, s.deferred = .At t → t ≠ s.now) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake mem s = ok 0#u64 ↔
      _root_.Link.Nd.Host.QueueCapacity s.owed_len.val := by
  have live : LinkEffect.deferredAt s.deferred s.now = false := by
    cases at_ : s.deferred with
    | Never => rfl
    | At t => simpa [LinkEffect.deferredAt] using hlive t at_
  have never : core.num.U64.MAX ≠ 0#u64 := by decide
  have owed : s.owed_len > 0#usize ↔ 1 ≤ s.owed_len.val := by scalar_tac
  rw [LinkEffect.wake_plain mem s live, _root_.Link.Nd.Host.QueueCapacity, ← owed]
  simp [LinkEffect.plainWake, hup, hdue, harp, never]

/-- `wake_iff_owed_rfc` while the layer below put a frame off at the link's
    time: `Link.wake` answers the next time (`now + 1`, at most `u64::MAX - 1`)
    while a frame is owed, and never (`u64::MAX`) while none is and the
    link's clock is below `u64::MAX`. -/
theorem wake_iff_owed_rfc_deferred (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU)
    (hup : s.owed_up_len = 0#usize)
    (hdue : s.due = core.num.U64.MAX)
    (harp : s.arp_due = core.num.U64.MAX)
    (hdeferred : s.deferred = .At s.now) :
    ∃ w, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake mem s = ok w ∧
      (_root_.Link.Nd.Host.QueueCapacity s.owed_len.val → w.val = min (s.now.val + 1) (U64.max - 1)) ∧
      (¬ _root_.Link.Nd.Host.QueueCapacity s.owed_len.val → s.now.val < U64.max → w = core.num.U64.MAX) := by
  have owed : s.owed_len > 0#usize ↔ 1 ≤ s.owed_len.val := by scalar_tac
  have max := LinkLayerState.u64_max_val
  obtain ⟨w, runs, run⟩ := LinkEffect.wake_effect mem s
  refine ⟨w, runs, ?_⟩
  rw [_root_.Link.Nd.Host.QueueCapacity, ← owed]
  cases run with
  | plain live => simp [hdeferred, LinkEffect.deferredAt] at live
  | held _ run =>
    cases run with
    | up more => simp [hup] at more
    | next _ due at_ =>
      refine ⟨fun _ => at_, fun none_ early => ?_⟩
      simp only [LinkEffect.owedNow, none_, hdue, harp, false_or] at due
      scalar_tac
    | timer _ rests => exact ⟨fun more => (rests (.inl more)).elim, fun _ _ => by simp [hdue, harp]⟩

end LinkNdHostRfc
