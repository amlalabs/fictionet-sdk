import Qpack.Facts.Progress
import Qpack.Witnesses.Fixtures

section

set_option autoImplicit false
namespace Qpack.Properties.Progress
open Qpack
/-- The premise of `decoder_settles` holds with obligations outstanding: in
the Appendix B exchange, after stream 8 is reset the decoder owes both an
acknowledgment and a cancellation and holds no section. -/
example : Exchange.d12.blocked = [] ∧ Exchange.d12.toAck ≠ [] ∧ Exchange.d12.abandoned ≠ [] := by
  decide +kernel

/-! ## The premises can hold -/

/-- `resume_when_inserts_arrive`: in the Appendix B exchange the section on
stream 4 is held, and both its inserts have arrived. -/
example : Exchange.held4 ∈ Exchange.d5.blocked ∧
    ∀ b' ∈ Exchange.d5.blocked, b'.streamId = Exchange.held4.streamId →
      b'.ric ≤ Exchange.d5.table.insertCount := by
  refine ⟨by decide, ?_⟩
  intro b' hb' _
  simp only [Exchange.d5, Exchange.d3, Exchange.d2, Exchange.d0, List.mem_singleton] at hb'
  subst hb'
  decide +kernel

end Qpack.Properties.Progress

end
