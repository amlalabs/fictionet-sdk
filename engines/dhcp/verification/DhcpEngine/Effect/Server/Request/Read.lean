import FictionetEngineDhcp

/-! # `request::Request::read`, the one place proofs read it

`Request::read payload arena`: no request for a payload the codec refuses
(`dhcp::decode`) or reads with 'op' against the type
(`Message::direction_ok`); else the request of the decoded message, its
scalars (`scalars`), lists (`lists`) and 'chaddr' (`chaddr`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerReq

/-- `Request::read` of a payload the codec refuses. -/
theorem read_refused (payload arena : Slice U8) {e}
    (hd : dhcp.decode payload = ok (.Err e)) :
    server.request.Request.read payload arena = ok (none, arena) := by
  unfold server.request.Request.read
  simp only [hd, bind_ok]

/-- `Request::read` of a message with 'op' against its type. -/
theorem read_wrong_way (payload arena : Slice U8) {m : dhcp.Message}
    (hd : dhcp.decode payload = ok (.Ok m)) (hb : dhcp.Message.direction_ok m = ok false) :
    server.request.Request.read payload arena = ok (none, arena) := by
  unfold server.request.Request.read
  simp only [hd, bind_ok, hb, Bool.false_eq_true, ↓reduceIte]

/-- `Request::read` of a message the server reads. -/
theorem read_some (payload arena : Slice U8) {m : dhcp.Message} {s : server.request.Scalars}
    {l : server.request.Lists} {a1 a2 : Slice U8} {a : Array U8 16#usize}
    (hd : dhcp.decode payload = ok (.Ok m)) (hb : dhcp.Message.direction_ok m = ok true)
    (hs : server.request.scalars payload m.overload arena = ok (some s, a1))
    (hl : server.request.lists payload m.overload a1 = ok (some l, a2))
    (ha : server.request.chaddr payload = ok a) :
    server.request.Request.read payload arena =
      ok (some {
        kind := m.kind, header := m.header, chaddr := a, server_id := s.server_id,
        requested := s.requested, lease := s.lease, prl := l.prl, «class» := l.«class»,
        client_id := l.client_id }, a2) := by
  unfold server.request.Request.read
  simp only [hd, bind_ok, hb, ↓reduceIte, hs, uncurry, hl, ha]

end DhcpServerReq
