import FictionetEngineDns

/-! # `responder::write::EDE_BLOCKED`, the one place proofs read it

The Extended DNS Error option a blocked answer carries: option code 15, length
2, INFO-CODE 15 "Blocked" (RFC 8914 2 and 4.16). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Write

/-- The six octets of the option. -/
theorem EDE_BLOCKED_eq :
    responder.write.EDE_BLOCKED = Array.make 6#usize [0#u8, 15#u8, 0#u8, 2#u8, 0#u8, 15#u8] := by
  unfold responder.write.EDE_BLOCKED; rfl

theorem EDE_BLOCKED_val :
    responder.write.EDE_BLOCKED.val = [0#u8, 15#u8, 0#u8, 2#u8, 0#u8, 15#u8] := by
  rw [EDE_BLOCKED_eq]; rfl

/-- The option is six octets long. -/
theorem EDE_BLOCKED_len : (Array.to_slice responder.write.EDE_BLOCKED).length = 6 := by
  rw [EDE_BLOCKED_eq]; rfl

end DnsEffect.Responder.Write
