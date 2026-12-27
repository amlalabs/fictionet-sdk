import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Effect.Server.Select.ConfigParam

/-! # `select::stored_pick`, the one place proofs read it

`stored_pick params code`: the binding's parameter of `code` (`param_of`),
as a start and a length in its octets, or nothing; nothing for T1 and T2
(`timer_code`).

Form: straight-line (one outcome). `stored_pick_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerSelect

/-- The effect lemma of `select::stored_pick`, through `param_of`'s answer. -/
theorem stored_pick_eq (prm : server.Params) (code : U8) (o : Option (Usize × Usize))
    (h : server.table.param_of prm code = ok o) :
    server.select.stored_pick prm code =
      ok (if code = 58#u8 ∨ code = 59#u8 then .Nothing
        else o.elim .Nothing (fun p => .Stored p.1 p.2)) := by
  unfold server.select.stored_pick
  rw [DhcpServerRecorded.timer_code_eq, bind_ok]
  by_cases ht : code = 58#u8 ∨ code = 59#u8
  · rw [ite_eq_left (by simpa using ht), ite_eq_left ht]
  rw [ite_eq_right (by simpa using ht), ite_eq_right ht, h, bind_ok]
  rcases o with _ | ⟨s, l⟩ <;> rfl

end DhcpServerSelect
