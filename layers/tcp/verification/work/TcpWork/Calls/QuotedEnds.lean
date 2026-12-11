import TcpWork.Loops.QuotedEndsLoop

/-! # The work of `quoted_ends`

At most 16 rounds copying an IPv6 header's two addresses. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem quoted_ends.work (original : Slice Std.U8) : Bounded (quoted_ends original) 40 := by
  unfold quoted_ends
  bound_done

end fictionet_layer_tcp.Counted
