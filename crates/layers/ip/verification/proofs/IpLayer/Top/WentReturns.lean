import FictionetLayerIp.Groups.Host_went4
import FictionetLayerIp.Groups.Host_went6

/-! # `went4` and `went6` return on every host -/

open Aeneas Aeneas.Std Result fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
  (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

theorem went4_returns (destination : U32) : ∃ went, Host.went4 mem host destination = ok went := by
  unfold Host.went4
  rcases host.last4 with ⟨_, _⟩
  exact ⟨_, rfl⟩

theorem went6_returns (destination : U128) (now : U64) : ∃ went, Host.went6 mem host destination now = ok went := by
  unfold Host.went6
  rcases host.last6 with ⟨_, _, _⟩
  exact ⟨_, rfl⟩

end IpLayerTop
