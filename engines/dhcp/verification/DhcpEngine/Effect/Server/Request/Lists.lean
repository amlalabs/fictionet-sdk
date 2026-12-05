import FictionetEngineDhcp

/-! # `request::lists`, the one place proofs read it

`lists payload overload arena`: options 55, 60 and 61, gathered (`gather`)
into the arena's regions from 0, `REGION_BYTES` and `CLIENT_ID_START`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerReq

/-- The effect lemma of `request::lists` when each option is gathered. -/
theorem lists_some (payload : Slice U8) (ov : dhcp.Overload) (arena : Slice U8)
    {o1 o3 o5 : server.request.Octets} {a1 a2 a3 : Slice U8}
    (h1 : server.request.gather payload ov 55#u8 arena 0#usize = ok (some o1, a1))
    (h2 : server.request.gather payload ov 60#u8 a1 server.request.REGION_BYTES = ok (some o3, a2))
    (h3 : server.request.gather payload ov 61#u8 a2 server.request.CLIENT_ID_START =
      ok (some o5, a3)) :
    server.request.lists payload ov arena =
      ok (some { prl := o1, «class» := o3, client_id := o5 }, a3) := by
  unfold server.request.lists
  simp only [h1, bind_ok, uncurry, h2, h3]

end DhcpServerReq
