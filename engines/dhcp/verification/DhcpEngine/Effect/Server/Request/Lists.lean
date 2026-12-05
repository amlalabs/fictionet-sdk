import DhcpEngine.Lemmas.Server.Lib

/-! # `request::lists`, the one place proofs read it

`lists payload overload arena`: options 55, 60 and 61, gathered (`gather`)
into the arena's regions from 0, `REGION_BYTES` and `CLIENT_ID_START`; no
lists when one of them does not gather.

Form: branching (four outcomes). `ListsRun` has one constructor per outcome
and `lists_effect` is the iff; `lists_some` builds a run. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerReq

/-- A run of `lists`, one constructor per outcome. -/
inductive ListsRun (payload : Slice U8) (ov : dhcp.Overload) (arena : Slice U8) :
    Option server.request.Lists × Slice U8 → Prop
  /-- Option 55 does not gather. -/
  | no_prl {a1 : Slice U8}
      (prl : server.request.gather payload ov 55#u8 arena 0#usize = ok (none, a1)) :
      ListsRun payload ov arena (none, a1)
  /-- Option 60 does not gather. -/
  | no_class {o1 : server.request.Octets} {a1 a2 : Slice U8}
      (prl : server.request.gather payload ov 55#u8 arena 0#usize = ok (some o1, a1))
      (cls : server.request.gather payload ov 60#u8 a1 server.request.REGION_BYTES =
        ok (none, a2)) :
      ListsRun payload ov arena (none, a2)
  /-- Option 61 does not gather. -/
  | no_client_id {o1 o3 : server.request.Octets} {a1 a2 a3 : Slice U8}
      (prl : server.request.gather payload ov 55#u8 arena 0#usize = ok (some o1, a1))
      (cls : server.request.gather payload ov 60#u8 a1 server.request.REGION_BYTES =
        ok (some o3, a2))
      (id : server.request.gather payload ov 61#u8 a2 server.request.CLIENT_ID_START =
        ok (none, a3)) :
      ListsRun payload ov arena (none, a3)
  /-- All three gather. -/
  | lists {o1 o3 o5 : server.request.Octets} {a1 a2 a3 : Slice U8}
      (prl : server.request.gather payload ov 55#u8 arena 0#usize = ok (some o1, a1))
      (cls : server.request.gather payload ov 60#u8 a1 server.request.REGION_BYTES =
        ok (some o3, a2))
      (id : server.request.gather payload ov 61#u8 a2 server.request.CLIENT_ID_START =
        ok (some o5, a3)) :
      ListsRun payload ov arena (some { prl := o1, «class» := o3, client_id := o5 }, a3)

/-- The effect lemma of `request::lists`. -/
theorem lists_effect (payload : Slice U8) (ov : dhcp.Overload) (arena : Slice U8)
    (res : Option server.request.Lists × Slice U8) :
    server.request.lists payload ov arena = ok res ↔ ListsRun payload ov arena res := by
  unfold server.request.lists
  constructor
  · intro h
    obtain ⟨⟨o, a1⟩, h1, h⟩ := bind_ok_iff.1 h
    cases o with
    | none => cases ok_inj h; exact .no_prl h1
    | some o1 =>
      obtain ⟨⟨o2, a2⟩, h2, h⟩ := bind_ok_iff.1 h
      cases o2 with
      | none => cases ok_inj h; exact .no_class h1 h2
      | some o3 =>
        obtain ⟨⟨o4, a3⟩, h3, h⟩ := bind_ok_iff.1 h
        cases o4 with
        | none => cases ok_inj h; exact .no_client_id h1 h2 h3
        | some o5 => cases ok_inj h; exact .lists h1 h2 h3
  · intro hr
    cases hr with
    | no_prl h1 => simp only [h1, bind_ok, uncurry]
    | no_class h1 h2 => simp only [h1, bind_ok, uncurry, h2]
    | no_client_id h1 h2 h3 => simp only [h1, bind_ok, uncurry, h2, h3]
    | lists h1 h2 h3 => simp only [h1, bind_ok, uncurry, h2, h3]

/-- `request::lists` when each option is gathered. -/
theorem lists_some (payload : Slice U8) (ov : dhcp.Overload) (arena : Slice U8)
    {o1 o3 o5 : server.request.Octets} {a1 a2 a3 : Slice U8}
    (h1 : server.request.gather payload ov 55#u8 arena 0#usize = ok (some o1, a1))
    (h2 : server.request.gather payload ov 60#u8 a1 server.request.REGION_BYTES = ok (some o3, a2))
    (h3 : server.request.gather payload ov 61#u8 a2 server.request.CLIENT_ID_START =
      ok (some o5, a3)) :
    server.request.lists payload ov arena =
      ok (some { prl := o1, «class» := o3, client_id := o5 }, a3) :=
  (lists_effect payload ov arena _).mpr (.lists h1 h2 h3)

end DhcpServerReq
