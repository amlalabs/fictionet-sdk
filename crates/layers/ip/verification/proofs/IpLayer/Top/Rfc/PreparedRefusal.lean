import DatagramsInterface.Effect.Length
import IpLayer.Lemmas.RefusedCall
import IpLayer.Lemmas.Wire
import Ip.Spec.HostPaths
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal_forward_prepared_refusal

/-! # A link size refusal expressed as the IP payload capacity -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_interface_datagrams

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The maximum transport payload is the link's packet limit less the
selected IP header (RFC 1122 §3.3.2, RFC 8201 §5). -/
theorem prepared_size_refusal_rfc (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (limit : U32) (headerLen : Usize) :
    ∃ payloadLimit : U32,
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.forward_prepared_refusal
        mem s (.TooLarge limit) headerLen = ok (.TooLarge payloadLimit) ∧
      FictionetSpec.Ip.Host.RefusedPayloadLimit limit.val headerLen.val payloadLimit.val := by
  obtain ⟨len32, converted, lenValue⟩ := DatagramsEffect.length_val headerLen
  let payloadLimit := core.num.U32.saturating_sub limit len32
  refine ⟨payloadLimit, ?_, ?_⟩
  · unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.forward_prepared_refusal
    simp only [converted, bind_ok, lift, payloadLimit]
  · unfold FictionetSpec.Ip.Host.RefusedPayloadLimit
    simp only [payloadLimit, core.num.U32.saturating_sub, UScalar.saturating_sub,
      UScalar.val, BitVec.toNat_ofNat, Nat.zero_max]
    change (limit.val - len32.val) % 4294967296 = limit.val - headerLen.val
    have limitBound := limit.bv.isLt
    change limit.val < 4294967296 at limitBound
    rw [Nat.mod_eq_of_lt (by omega : limit.val - len32.val < 4294967296), lenValue]
    omega

/-- IP passes a refusal of the layer below on as it is, but for the length that it names. `selected` is whether the link had been
chosen by then. -/
theorem headerRefusal_same (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (len : Usize) (selected : Bool) (why : SendRefusal) :
    ∃ answer, Machines.Calls.headerRefusal (ipCompletionNativeLayer mem).LayerInst s len selected why = ok answer ∧
      IpLayerWire.sendRefusalOf answer = IpLayerWire.sendRefusalOf why := by
  cases selected with
  | false => exact ⟨why, rfl, rfl⟩
  | true =>
    cases why with
    | TooLarge most =>
      obtain ⟨_, made, -⟩ := prepared_size_refusal_rfc mem s most len
      exact ⟨_, made, rfl⟩
    | Arguments | NoRoute | LocalNetwork | AddressUnreachable6 => exact ⟨_, rfl, rfl⟩

#print axioms prepared_size_refusal_rfc

end IpLayerTop
