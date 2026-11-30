import Qpack.Facts.Delivery
import Qpack.Witnesses.Fixtures

section

set_option autoImplicit false
namespace Qpack.Properties.Exchange
open Qpack
end Qpack.Properties.Exchange
namespace Qpack.Properties.DoNothing
open Qpack
theorem DecoderRun.single {lim : Limits} {pol : DecoderPolicy} {st fin : DecoderState}
    {e : DecoderEvent} (h : DecoderRun lim pol st [e] fin) : DecoderStep lim pol st e fin := by
  cases h with
  | cons step rest => cases rest; exact step

end Qpack.Properties.DoNothing

end

section

set_option autoImplicit false
namespace Qpack.Properties.Progress
open Qpack
/-- `encoder_never_stuck_default`: the Appendix B encoder history is one
without 0-RTT, and after it the encoder can send any section. -/
example : ∃ bytes, EncoderStep floorLimits Exchange.e13 (.section 12 [Exchange.custom] bytes) Exchange.e13 :=
  encoder_never_stuck_default ⟨by decide, Exchange.encoder_run⟩ 12 [Exchange.custom]

end Qpack.Properties.Progress

end

section

set_option autoImplicit false
namespace Qpack.Properties.Delivery
open Qpack
/-- Appendix B.1's section (a literal of 11 octets) is delivered by every
decoder whose limits cover 11-octet literals, with any policy. -/
example (lim : Limits) (pol : DecoderPolicy) (cov : lim.CoversField 11) :
    ∃ got, decodeSection lim pol (DecoderState.initial 220 1) 0 Exchange.s0 = .decoded 0 got ∧
      got.length = 1 := by
  have h := section_delivered_covers lim pol cov (by decide) (st := Exchange.e1)
    (dst := DecoderState.initial 220 1) (sid := 0) (lines := [Exchange.pathIndex]) (base := 0)
    (reps := Exchange.reps0) ⟨by unfold Fits; decide, by decide⟩ rfl ?_ ?_ (by decide) (by decide) rfl rfl
    (by decide)
  · obtain ⟨got, hd, hl, -⟩ := h
    have r : requiredInsertCount (List.filterMap (repRef Exchange.e1.table 0) Exchange.reps0) = 0 := by
      decide +kernel
    have b : Exchange.sectionBytes Exchange.e1.maxTableCapacity 0 0 Exchange.reps0 = Exchange.s0 := rfl
    rw [r, b] at hd
    exact ⟨got, hd, hl⟩
  · intro p hp
    simp only [Exchange.reps0, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp
    exact ⟨fun h => absurd h (by decide), rfl, ⟨ascii ":path", ascii "/"⟩, none, by decide +kernel, rfl⟩
  · intro r hr
    simp only [Exchange.reps0, List.mem_singleton] at hr
    subst hr
    exact ⟨by decide, by decide +kernel⟩

/-- The assumption is needed: a decoder whose string limit is 10 octets
rejects that section, as Section 7.4 requires ("If an implementation
encounters a value larger than it is able to decode, this MUST be treated as a
stream error of type QPACK_DECOMPRESSION_FAILED if on a request stream"). -/
example : decodeSection { floorLimits with maxStringLength := 10 } strictPolicy (DecoderState.initial 220 1) 0
    Exchange.s0 = .error ⟨.decompressionFailed, .stream⟩ := by decide +kernel

end Qpack.Properties.Delivery

end
