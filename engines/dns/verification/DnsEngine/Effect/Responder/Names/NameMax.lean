import FictionetEngineDns

/-! # `responder::names::NAME_MAX`

The longest name, root octet included: 255 (RFC 1035 section 2.3.4). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Names

theorem NAME_MAX_eq : responder.names.NAME_MAX = 255#usize := by
  unfold responder.names.NAME_MAX; rfl

theorem NAME_MAX_val : responder.names.NAME_MAX.val = 255 := by
  rw [NAME_MAX_eq]; rfl

end DnsEffect.Responder.Names
