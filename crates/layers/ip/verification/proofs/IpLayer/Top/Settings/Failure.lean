import IpLayer.Top.Rfc.AcquisitionCompletionSteps
import IpLayer.Top.Settings.CallsAt

/-! # A frame that the link could not send -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerTop
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

/-- **The link did not send a frame**: IP takes the report, which the rule form reads as `failure`, and changes nothing, as the
rules allow. -/
theorem arrive_failure (c₀ : Config) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (st : IpEvolvedState) (now : U64)
    (told : fictionet_interface_packets.LinkFailure) :
    ∃ failure, (∀ before, RfcFormIpReading.ipReading.below before (.record (.Packet (.Failure told))) = .input (.failure failure)) ∧
      (ipCompletionNativeLayer mem).arrive s now (.Packet (.Failure told)) = ok (.Done, s) ∧
      IpNativeRoutedStep c₀ st (.evolved (.normal (.linkFailure failure))) st := by
  refine ⟨_, fun _ => rfl, ?_, IpEvolvedStep.normal id st.q (by simp [Whole.Ev.Reconfig]) ⟨st.q.paths, .inl rfl, rfl⟩,
    IpEvolvedEv.noEnd4 rfl⟩
  dsimp only [ipCompletionNativeLayer]
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive
  rw [call_time_eq, bind_ok]

end IpLayerTop
