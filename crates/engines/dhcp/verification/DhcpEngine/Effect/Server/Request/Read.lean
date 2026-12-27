import DhcpEngine.Lemmas.Server.Lib

/-! # `request::Request::read`, the one place proofs read it

`Request::read payload arena`: no request for a payload the codec refuses
(`dhcp::decode`) or reads with 'op' against the type
(`Message::direction_ok`), or whose scalars (`scalars`) or lists (`lists`)
do not read; else the request of the decoded message, its scalars, lists
and 'chaddr' (`chaddr`).

Form: branching (five outcomes). `ReadRun` has one constructor per outcome
and `read_effect` is the iff; `read_refused`, `read_wrong_way` and
`read_some` build a run. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerReq

/-- A run of `Request::read`, one constructor per outcome. -/
inductive ReadRun (payload arena : Slice U8) :
    Option server.request.Request × Slice U8 → Prop
  /-- The codec refuses the payload. -/
  | refused {e} (decode : dhcp.decode payload = ok (.Err e)) :
      ReadRun payload arena (none, arena)
  /-- 'op' goes against the message's type. -/
  | wrong_way {m : dhcp.Message} (decode : dhcp.decode payload = ok (.Ok m))
      (way : dhcp.Message.direction_ok m = ok false) :
      ReadRun payload arena (none, arena)
  /-- The scalars do not read. -/
  | no_scalars {m : dhcp.Message} {a1 : Slice U8} (decode : dhcp.decode payload = ok (.Ok m))
      (way : dhcp.Message.direction_ok m = ok true)
      (scalars : server.request.scalars payload m.overload arena = ok (none, a1)) :
      ReadRun payload arena (none, a1)
  /-- The lists do not read. -/
  | no_lists {m : dhcp.Message} {s : server.request.Scalars} {a1 a2 : Slice U8}
      (decode : dhcp.decode payload = ok (.Ok m))
      (way : dhcp.Message.direction_ok m = ok true)
      (scalars : server.request.scalars payload m.overload arena = ok (some s, a1))
      (lists : server.request.lists payload m.overload a1 = ok (none, a2)) :
      ReadRun payload arena (none, a2)
  /-- The request of the decoded message. -/
  | read {m : dhcp.Message} {s : server.request.Scalars} {l : server.request.Lists}
      {a1 a2 : Slice U8} {a : Array U8 16#usize}
      (decode : dhcp.decode payload = ok (.Ok m))
      (way : dhcp.Message.direction_ok m = ok true)
      (scalars : server.request.scalars payload m.overload arena = ok (some s, a1))
      (lists : server.request.lists payload m.overload a1 = ok (some l, a2))
      (hw : server.request.chaddr payload = ok a) :
      ReadRun payload arena (some {
        kind := m.kind, header := m.header, chaddr := a, server_id := s.server_id,
        requested := s.requested, lease := s.lease, prl := l.prl, «class» := l.«class»,
        client_id := l.client_id }, a2)

/-- The effect lemma of `request::Request::read`. -/
theorem read_effect (payload arena : Slice U8) (res : Option server.request.Request × Slice U8) :
    server.request.Request.read payload arena = ok res ↔ ReadRun payload arena res := by
  unfold server.request.Request.read
  constructor
  · intro h
    obtain ⟨d, hd, h⟩ := bind_ok_iff.1 h
    cases d with
    | Err e => cases ok_inj h; exact .refused hd
    | Ok m =>
      simp only at h
      obtain ⟨b, hb, h⟩ := bind_ok_iff.1 h
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases ok_inj h; exact .wrong_way hd hb
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨⟨o, a1⟩, hs, h⟩ := bind_ok_iff.1 h
        cases o with
        | none => cases ok_inj h; exact .no_scalars hd hb hs
        | some s =>
          obtain ⟨⟨o1, a2⟩, hl, h⟩ := bind_ok_iff.1 h
          cases o1 with
          | none => cases ok_inj h; exact .no_lists hd hb hs hl
          | some l =>
            obtain ⟨a, ha, h⟩ := bind_ok_iff.1 h
            cases ok_inj h; exact .read hd hb hs hl ha
  · intro hr
    cases hr with
    | refused hd => simp only [hd, bind_ok]
    | wrong_way hd hb => simp only [hd, bind_ok, hb, Bool.false_eq_true, ↓reduceIte]
    | no_scalars hd hb hs => simp only [hd, bind_ok, hb, ↓reduceIte, hs, uncurry]
    | no_lists hd hb hs hl => simp only [hd, bind_ok, hb, ↓reduceIte, hs, uncurry, hl]
    | read hd hb hs hl ha => simp only [hd, bind_ok, hb, ↓reduceIte, hs, uncurry, hl, ha]

/-- `Request::read` of a payload the codec refuses. -/
theorem read_refused (payload arena : Slice U8) {e}
    (hd : dhcp.decode payload = ok (.Err e)) :
    server.request.Request.read payload arena = ok (none, arena) :=
  (read_effect payload arena _).mpr (.refused hd)

/-- `Request::read` of a message with 'op' against its type. -/
theorem read_wrong_way (payload arena : Slice U8) {m : dhcp.Message}
    (hd : dhcp.decode payload = ok (.Ok m)) (hb : dhcp.Message.direction_ok m = ok false) :
    server.request.Request.read payload arena = ok (none, arena) :=
  (read_effect payload arena _).mpr (.wrong_way hd hb)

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
        client_id := l.client_id }, a2) :=
  (read_effect payload arena _).mpr (.read hd hb hs hl ha)

end DhcpServerReq
