import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal_unblocked
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal_lower_progress
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal_take_failed_v6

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
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unblocked mem s =
      ok { s with deferred_at := core.num.U64.MAX, retry := none } := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unblocked
  rfl

/-- `lower_progress` clears the deferral when its retry waits on the layer below. -/
theorem ip_lower_progress_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress mem s =
      ok (match s.retry with
        | some (_, .OnLowerProgress) => { s with deferred_at := core.num.U64.MAX, retry := none }
        | _ => s) := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress
  rcases s with ⟨host, reasm, deferred, _ | ⟨hop, _ | _⟩, failed⟩ <;> simp [bind_ok, ip_unblocked_effect]

/-- `lower_progress` keeps IP, or clears the deferral and its retry. -/
theorem ip_lower_progress_effect (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress mem s = ok s ∨
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress mem s =
        ok { s with deferred_at := core.num.U64.MAX, retry := none } := by
  rw [ip_lower_progress_eq]
  split
  · exact .inr rfl
  · exact .inl rfl

/-- After `lower_progress` no retry waits on the layer below. -/
theorem ip_lower_progress_timed {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress mem s = ok s')
    (hop : fictionet_core.addresses.Address) : s'.retry ≠ some (hop, .OnLowerProgress) := by
  rw [ip_lower_progress_eq, ok.injEq] at run
  rw [← run]
  split <;> simp_all

/-- Pulling the local failure delivers the recorded IPv6 hop and clears it. -/
theorem ip_take_failed_v6_effect (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.take_failed_v6 mem s =
      ok (if s.failed_v6 = 0#u128 then none else some s.failed_v6,
        { s with failed_v6 := 0#u128 }) := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.take_failed_v6
  split <;> simp_all

end IpEffect
