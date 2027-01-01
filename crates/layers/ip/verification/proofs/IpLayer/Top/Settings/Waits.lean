import IpLayer.Effect.Ip.Deferred
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Top.Rfc.AcquisitionCompletionSteps
import IpLayer.Top.Routed.Frame
import IpLayer.Top.Settings.CallsAt

/-! # The layer below puts off what IP offers, or may take it

None of these calls is an event of the rules: only what IP waits with changes. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_interface_packets fictionet_layer_ip IpLayerHost IpLayerAcceptance.Runs
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {limits : memory.Limits} {h : Hosted} {k : Carried} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {st : IpEvolvedState}

/-- IP waits with something else. -/
private theorem CallsAt.waits (here : CallsAt mem c₀ limits h k s st) (at_ : U64)
    (retry : Option (addresses.Address × layer.Retry)) :
    CallsAt mem c₀ limits h { k with wait := waitOf { s with deferred_at := at_, retry } }
      { s with deferred_at := at_, retry } st :=
  { here with
    at_ := { here.at_ with
      inv := routedInv_frame here.at_.inv [.deferredAt] [] (by ip_frame_same) (by ip_frame_same) (by routed_frame_rest) }
    wait := rfl }

/-- **The layer below tells IP to wait**, and names no hop. -/
theorem CallsAt.deferred (here : CallsAt mem c₀ limits h k s st) (now : U64) :
    ∃ s', (ipCompletionNativeLayer mem).LayerInst.deferred s now = ok s' ∧
      CallsAt mem c₀ limits h { k with wait := some none } s' st := by
  obtain ⟨at_, run, value⟩ := IpEffect.ip_deferred_effect mem s now
  have waits := here.waits at_ none
  have early : at_ ≠ core.num.U64.MAX := fun is => by
    have below := here.at_.inv.nowBelowMax
    rw [is, IpLayerReassemble.u64_max_val] at value
    omega
  rw [show waitOf { s with deferred_at := at_, retry := none } = some none by simp [waitOf, early]] at waits
  exact ⟨_, run, waits⟩

/-- **The layer below may take what it put off.** -/
theorem CallsAt.unblocked (here : CallsAt mem c₀ limits h k s st) :
    ∃ s', (ipCompletionNativeLayer mem).LayerInst.unblocked s = ok s' ∧
      CallsAt mem c₀ limits h { k with wait := none } s' st :=
  ⟨_, IpEffect.ip_unblocked_effect mem s, here.waits core.num.U64.MAX none⟩

/-- **The layer below made progress**: what waited for that waits no longer. -/
theorem CallsAt.lower_progress (here : CallsAt mem c₀ limits h k s st) :
    ∃ s', (ipCompletionNativeLayer mem).LayerInst.lower_progress s = ok s' ∧
      CallsAt mem c₀ limits h
        { k with wait := match k.wait with | some (some (_, .OnLowerProgress)) => none | wait => wait } s' st := by
  refine ⟨_, IpEffect.ip_lower_progress_eq mem s, ?_⟩
  rw [here.wait, waitOf]
  have still : CallsAt mem c₀ limits h { k with wait := waitOf s } s st := here.wait ▸ here
  rcases retry : s.retry with _ | ⟨hop, _ | _⟩
  · simpa [waitOf, retry, apply_ite] using still
  · simpa [waitOf, retry] using still
  · simpa [waitOf, retry] using here.waits core.num.U64.MAX none

end IpLayerTop
