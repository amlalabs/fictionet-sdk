import FictionetLayerIp

/-! # How long the host takes one of its datagrams to live in the network -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerSend

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The clock window used by the native allocator is the RFC host MDL. -/
theorem identification_lifetime_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    ∃ lifetime, Host.identification_lifetime mem host = ok lifetime ∧
      lifetime.val = max 120000 (max 1 host.config.reassembly_timeout_ms.val) := by
  unfold Host.identification_lifetime
  by_cases greater : host.config.reassembly_timeout_ms.val > 120000
  · have native : host.config.reassembly_timeout_ms > 120000#u64 := greater
    exact ⟨host.config.reassembly_timeout_ms, by simp [native], by omega⟩
  · have native : ¬ host.config.reassembly_timeout_ms > 120000#u64 := greater
    refine ⟨120000#u64, by simp [native], ?_⟩
    change 120000 = max 120000 (max 1 host.config.reassembly_timeout_ms.val)
    omega

end IpLayerSend
