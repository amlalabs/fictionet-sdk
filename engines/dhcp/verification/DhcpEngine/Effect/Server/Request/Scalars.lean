import FictionetEngineDhcp

/-! # `request::scalars`, the one place proofs read it

`scalars payload overload arena`: options 54, 50 and 51, each gathered
(`gather`) and read (`address`, `duration`) in turn. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerReq

/-- The effect lemma of `request::scalars` when each option is gathered. -/
theorem scalars_some (payload : Slice U8) (ov : dhcp.Overload) (arena : Slice U8)
    {o1 o3 o5 : server.request.Octets} {a1 a2 a3 : Slice U8} {s1 s2 : server.request.Address}
    {d : Option Duration}
    (h1 : server.request.gather payload ov 54#u8 arena 0#usize = ok (some o1, a1))
    (hs1 : server.request.address o1 a1 = ok s1)
    (h2 : server.request.gather payload ov 50#u8 a1 0#usize = ok (some o3, a2))
    (hs2 : server.request.address o3 a2 = ok s2)
    (h3 : server.request.gather payload ov 51#u8 a2 0#usize = ok (some o5, a3))
    (hd : server.request.duration o5 a3 = ok d) :
    server.request.scalars payload ov arena =
      ok (some { server_id := s1, requested := s2, lease := d }, a3) := by
  unfold server.request.scalars
  simp only [h1, bind_ok, uncurry, hs1, h2, hs2, h3, hd]

end DhcpServerReq
