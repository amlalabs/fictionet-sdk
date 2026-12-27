import FictionetEngineDhcp.Groups.moment
import DhcpEngine.Effect.Result

/-! # `moment`, the one place proofs read it

Form: one equation lemma (`moment_eq`), since the call always answers.

`moment t` answers `t` (`moment_eq`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpClientTimers

theorem moment_eq (t : Option U64) : moment t = ok t := by
  cases t <;> rfl

end DhcpClientTimers
