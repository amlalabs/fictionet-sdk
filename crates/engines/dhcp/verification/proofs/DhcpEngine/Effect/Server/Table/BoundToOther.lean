import DhcpEngine.Effect.Server.Table.Active
import DhcpEngine.Effect.Server.Table.BindingFor

/-! # `table::bound_to_other`, the one place proofs read it

`bound_to_other b pool key address now`: row `b` holds a live lease
(`active`) of `address` for a client other than `key` on pool row `pool`
(`is_client`), so the address is not free to give (RFC 2131 section 4.3.1).

Form: straight-line (one outcome). `bound_to_other_eq` is its equation
lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerEffect

/-- Whether row `b` holds a live lease of `address` at `now` seconds for a
client other than `key` on pool row `pool`. -/
def boundToOtherOf (pool : Usize) (key : server.Key) (address : U32) (now : Nat)
    (b : server.Binding) : Bool :=
  activeAt b now && decide (num b.address = address) && !isClientOf pool key b

/-- The effect lemma of `table::bound_to_other`, on keys of at most 255
octets. -/
theorem bound_to_other_eq (b : server.Binding) (pool : Usize) (key : server.Key) (address : U32)
    (now : U64) (hb : b.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    server.table.bound_to_other b pool key address now =
      ok (boundToOtherOf pool key address now.val b) := by
  unfold server.table.bound_to_other boundToOtherOf
  simp only [DhcpAddress.to_bits_eq, bind_ok]
  rw [active_eq, bind_ok]
  cases activeAt b now.val with
  | false => simp
  | true =>
    by_cases ha : num b.address = address
    · simp [ha, is_client_eq b pool key hb hk, isClientOf]
    · have hne : (num b.address != address) = true := by simpa using ha
      simp [hne, ha]

end DhcpServerEffect
