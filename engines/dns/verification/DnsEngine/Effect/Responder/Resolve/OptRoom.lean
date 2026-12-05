import FictionetEngineDns

/-! # `responder::resolve::OPT_ROOM`

The octets of the stage `finish` needs for a query's OPT record: 7. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem OPT_ROOM_eq : responder.resolve.OPT_ROOM = 7#usize := by
  unfold responder.resolve.OPT_ROOM; rfl

theorem OPT_ROOM_val : responder.resolve.OPT_ROOM.val = 7 := by rw [OPT_ROOM_eq]; rfl

end DnsEffect.Responder.Resolve
