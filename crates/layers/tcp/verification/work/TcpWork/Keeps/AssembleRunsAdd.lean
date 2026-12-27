import TcpWork.Runs.AddLen
import TcpWork.Explore.Basic

/-! # `assemble.Runs.add` grows the table by at most one run -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.Runs.add.keeps {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice
        assemble.Run))
    (self : assemble.Runs E) (start «end» : Std.U64) (out : Bool × assemble.Runs E) (c : Nat)
    (h : (assemble.Runs.add i1 i2 self start «end»).run = ok (out, c)) :
    RunsGrows self out.2 1 :=
  assemble.Runs.add_len i1 i2 self start «end» out c h

end fictionet_layer_tcp.Counted
