import DhcpEngine.Effect.Server.Select.Pick

/-! # `select::is_default`, the one place proofs read it

`is_default ctx pick default`: for a Host Requirements default, whether the
pick holds its octets (`pick_is`); `false` for any other pick. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerSelect

/-- `is_default` against a pick that is no default: `false`. -/
theorem is_default_other (ctx : server.select.Context) (pk d : server.select.Pick)
    (hd : ∀ ln b, d ≠ .Default ln b) :
    server.select.is_default ctx pk d = ok false := by
  unfold server.select.is_default
  cases d with
  | Default ln b => exact absurd rfl (hd ln b)
  | _ => rfl

/-- `is_default` against a default of at most four octets: `pick_is` of its
octets. -/
theorem is_default_default (ctx : server.select.Context) (pk : server.select.Pick) (ln : Usize)
    (b : Array U8 4#usize) (hln : ln.val ≤ 4) :
    ∃ s : Slice U8, s.val = b.val.take ln.val ∧
      server.select.is_default ctx pk (.Default ln b) = server.select.pick_is ctx pk s := by
  obtain ⟨s, hs, hsv⟩ := default_slice b ln hln
  refine ⟨s, hsv, ?_⟩
  unfold server.select.is_default
  simp only [hs, bind_ok]

end DhcpServerSelect
