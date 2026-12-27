import DhcpEngine.Effect.Server.Request.OctetsAbsent
import DhcpEngine.Effect.Server.Request.RegionBytes

/-! # `request::gather`, the one place proofs read it

`gather payload overload code arena start`: the joined value of `code`
(`dhcp::option`) written into the region of the arena from `start`, and its
span there (`gathered`).

Form: straight-line (one outcome). `gather_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerReq

/-- The span `gather` records for what `dhcp::option` answered. -/
def gathered (start : Usize) : dhcp.Value → Option server.request.Octets
  | .Absent => some server.request.Octets.ABSENT
  | .Held n => some { present := true, start := start, length := n }
  | .NoRoom => none

/-- The effect lemma of `request::gather`: the region from `start`
(`REGION_BYTES` long), the option written into it, and the span. -/
theorem gather_eq (payload : Slice U8) (ov : dhcp.Overload) (code : U8) (arena : Slice U8)
    (start e : Usize) {reg : Slice U8} {back} {v : dhcp.Value} {reg1 : Slice U8}
    (he : start + server.request.REGION_BYTES = ok e)
    (hreg : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) arena
      { start := start, «end» := e } = ok (reg, back))
    (hv : dhcp.option payload ov code reg = ok (v, reg1)) :
    server.request.gather payload ov code arena start = ok (gathered start v, back reg1) := by
  unfold server.request.gather
  simp only [he, bind_ok, hreg, uncurry, hv]
  cases v <;> rfl

end DhcpServerReq
