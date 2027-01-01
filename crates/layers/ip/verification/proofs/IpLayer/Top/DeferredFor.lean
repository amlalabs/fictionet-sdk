import IpLayer.Effect.Host.Front
import IpLayer.Lemmas.Queue.Front
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal_deferred_for

/-! # `deferred_for` leaves what `deferred` leaves, but for the retry -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip after : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- **`deferred_for`** leaves the state `deferred` leaves, with the retry of the packet that goes next when there is one. -/
theorem deferred_for_returns {put : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {owed : List StackBoundary.Frame}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.deferred mem ip now = ok put)
    (owes : IpLayerQueue.Owes mem put.host.icmp owed) (retry : fictionet_core.layer.Retry) :
    ∃ held, Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.deferred_for mem ip now retry =
        ok { put with retry := held } ∧ (held = put.retry ∨ ∃ hop, held = some (hop, retry)) := by
  obtain ⟨front, read⟩ := owes.readable
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.deferred_for
  rw [ran, bind_ok, read, bind_ok]
  cases front with
  | none => exact ⟨_, rfl, .inl rfl⟩
  | some unit => exact ⟨_, rfl, .inr ⟨_, rfl⟩⟩

end IpLayerTop
