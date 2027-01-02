import IpLayer.Top.Join.Retries
import IpLayer.Top.Rfc.NoticeDone
import StackProofs.Top.Glue.PollEntryIpNativeArrivalHighMtu
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedApply6
import IpLayer.Top.LaterClock

/-! The log of a configuration joins what was kept, and a host without IPv6 addresses has room for them. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerSix IpLayerDropTo IpLayerReconfig
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeApply6

variable {im : IpMemory}

theorem kept_native_evolved_append
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {l es : List IpEvolvedEv} {h xs : List IpEv} {st' : IpEvolvedState}
    (hRun' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st')
    (hKept : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (hB : es.flatMap (ipEvolvedBelow c₀) = tookBelow RfcFormIpReading.ipReading h xs)
    (hA : es.flatMap (ipEvolvedAbove c₀) = tookAbove RfcFormIpReading.ipReading h xs)
    (hU : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) (es.flatMap (ipEvolvedUp c₀)))
    (hD : List.Forall₂ RfcFormIpReading.ipReading.down (downs xs) (es.flatMap (ipEvolvedDown c₀))) :
    Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ es) (h ++ xs) := by
  have forall2_append : ∀ {α β : Type} {P : α → β → Prop} {a₁ a₂ : List α} {b₁ b₂ : List β},
      List.Forall₂ P a₁ b₁ → List.Forall₂ P a₂ b₂ → List.Forall₂ P (a₁ ++ a₂) (b₁ ++ b₂) := by
    intro α β P a₁ a₂ b₁ b₂ h1 h2
    induction h1 with
    | nil => exact h2
    | cons hp _ ih => exact .cons hp ih
  refine ⟨⟨st', hRun'⟩, ?_, ?_, ?_, ?_⟩
  · change (l ++ es).flatMap (ipEvolvedBelow c₀) = _
    have hkb : l.flatMap (ipEvolvedBelow c₀) = tookBelow RfcFormIpReading.ipReading [] h := hKept.below
    rw [List.flatMap_append, tookBelow_append, List.nil_append, hkb, hB]
  · change (l ++ es).flatMap (ipEvolvedAbove c₀) = _
    have hka : l.flatMap (ipEvolvedAbove c₀) = tookAbove RfcFormIpReading.ipReading [] h := hKept.above
    rw [List.flatMap_append, tookAbove_append, List.nil_append, hka, hA]
  · change List.Forall₂ _ (ups (h ++ xs)) ((l ++ es).flatMap (ipEvolvedUp c₀))
    rw [List.flatMap_append, ups_append]; exact forall2_append hKept.up hU
  · change List.Forall₂ _ (downs (h ++ xs)) ((l ++ es).flatMap (ipEvolvedDown c₀))
    rw [List.flatMap_append, downs_append]; exact forall2_append hKept.down hD

/-- When no IPv6 addresses are configured (`s.host.six.len = 0#usize`),
`SixFitBounds s` holds automatically at any native MTU `68..65535`. -/
theorem sixFitBounds_of_six_len_zero {s : StackDriven.IpState im}
    (hZero : s.host.six.len = 0#usize) :
    SixFitBounds s where
  limit := by rw [hZero]; exact Nat.zero_le _
  arena := by rw [hZero]; decide
  mtu := fun hne => absurd (by rw [hZero]; rfl) hne

end NativeApply6

#print axioms kept_native_evolved_append
#print axioms sixFitBounds_of_six_len_zero
end StackGlue.Poll
