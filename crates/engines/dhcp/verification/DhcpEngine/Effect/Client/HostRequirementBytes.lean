import FictionetEngineDhcp.Groups.host_requirement_bytes
import DhcpEngine.Effect.Result

/-! # `host_requirement_bytes`, the one place proofs read it

Form: one equation per outcome, over the whole result (the call branches on
the code with no call to another translated function in its tests):
a one-octet flag for options 19, 20, 30, 36 and 39
(`host_requirement_bytes_flag`), the keepalive interval's four octets for
option 38 (`host_requirement_bytes_keepalive`), and nothing for any other
code (`host_requirement_bytes_none`). These three are the only proofs that
unfold `host_requirement_bytes`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- The Host Requirements flags of RFC 1122 the client defaults to one
octet. -/
def hostFlag (code : U8) : Prop :=
  code.val = 19 ∨ code.val = 20 ∨ code.val = 30 ∨ code.val = 36 ∨ code.val = 39

/-- `host_requirement_bytes` on a flag answers one zero octet. -/
theorem host_requirement_bytes_flag (host : HostContext) (code : U8) (hf : hostFlag code) :
    host_requirement_bytes host code = ok (1#usize, Array.repeat 4#usize 0#u8) := by
  rcases hf with h | h | h | h | h
  · obtain rfl : code = 19#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    rfl
  · obtain rfl : code = 20#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    rfl
  · obtain rfl : code = 30#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    rfl
  · obtain rfl : code = 36#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    rfl
  · obtain rfl : code = 39#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    rfl

/-- `host_requirement_bytes` on option 38 answers the keepalive interval's
four octets, most significant first. -/
theorem host_requirement_bytes_keepalive (host : HostContext) (code : U8)
    (h38 : code.val = 38) :
    host_requirement_bytes host code = (do
      let i ← host.keepalive_interval_seconds >>> 24#i32
      let i1 ← lift (UScalar.cast .U8 i)
      let i2 ← host.keepalive_interval_seconds >>> 16#i32
      let i3 ← lift (UScalar.cast .U8 i2)
      let i4 ← host.keepalive_interval_seconds >>> 8#i32
      let i5 ← lift (UScalar.cast .U8 i4)
      let i6 ← lift (UScalar.cast .U8 host.keepalive_interval_seconds)
      ok (4#usize, Array.make 4#usize [ i1, i3, i5, i6 ])) := by
  obtain rfl : code = 38#u8 := UScalar.eq_of_val_eq (by rw [h38]; rfl)
  rfl

/-- `host_requirement_bytes` on any other code answers nothing. -/
theorem host_requirement_bytes_none (host : HostContext) (code : U8) (hf : ¬ hostFlag code)
    (h38 : ¬ code.val = 38) :
    host_requirement_bytes host code = ok (0#usize, Array.repeat 4#usize 0#u8) := by
  unfold hostFlag at hf
  unfold host_requirement_bytes
  split
  all_goals first
    | rfl
    | (exfalso
       first
        | exact hf (by decide)
        | exact h38 (by decide))

end DhcpEffect
