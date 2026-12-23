import TcpLayer.Effect.Conn.Unsent

/-! # A TCP row with an empty send buffer has nothing unsent -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

/-- With nothing in the send buffer nothing is unsent. -/
theorem tcp_unsent_empty {B E : Type _} (iR : core.convert.AsRef B (Slice Std.U8))
    (iM : core.convert.AsMut B (Slice Std.U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) {row : conn.Conn B E}
    (empty : row.send_buffer.len = 0#usize) :
    conn.Conn.unsent iR iM eR eM row = ok 0#u64 := by
  rw [conn.Conn.unsent_eq, empty]
  exact congrArg ok (UScalar.eq_of_val_eq (by
    rw [Library.u64_saturating_sub_val, UScalar.cast_val_eq]; exact Nat.zero_sub _))

end StackGlue.Poll
