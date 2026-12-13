import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_unblocked

/-! # `Ip::unblocked`, the one place proofs read it

`unblocked` clears the deferral (`deferred_at := u64::MAX`) and its retry;
`lower_progress` does so only for a retry that waits on the layer below. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem ip_unblocked_effect (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked mem s =
      ok { s with deferred_at := core.num.U64.MAX, retry := none } := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked
  rfl

/-- `lower_progress` keeps IP, or clears the deferral and its retry. -/
theorem ip_lower_progress_effect (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s = ok s ∨
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s =
        ok { s with deferred_at := core.num.U64.MAX, retry := none } := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
  rcases s with ⟨host, reasm, deferred, retry⟩
  rcases retry with _ | ⟨hop, _ | _⟩
  · exact Or.inl (by simp [bind_ok])
  · exact Or.inl (by simp [bind_ok])
  · exact Or.inr (by simp [bind_ok,
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked])

end IpEffect
