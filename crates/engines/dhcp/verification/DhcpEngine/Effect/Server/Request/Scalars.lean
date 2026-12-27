import DhcpEngine.Lemmas.Server.Lib

/-! # `request::scalars`, the one place proofs read it

`scalars payload overload arena`: options 54, 50 and 51, each gathered
(`gather`) and read (`address`, `duration`) in turn; no scalars when one
of them does not gather.

Form: branching (four outcomes). `ScalarsRun` has one constructor per
outcome and `scalars_effect` is the iff; `scalars_some` builds a run. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerReq

/-- A run of `scalars`, one constructor per outcome. -/
inductive ScalarsRun (payload : Slice U8) (ov : dhcp.Overload) (arena : Slice U8) :
    Option server.request.Scalars × Slice U8 → Prop
  /-- Option 54 does not gather. -/
  | no_server_id {a1 : Slice U8}
      (g54 : server.request.gather payload ov 54#u8 arena 0#usize = ok (none, a1)) :
      ScalarsRun payload ov arena (none, a1)
  /-- Option 50 does not gather. -/
  | no_requested {o1 : server.request.Octets} {a1 a2 : Slice U8} {s1 : server.request.Address}
      (g54 : server.request.gather payload ov 54#u8 arena 0#usize = ok (some o1, a1))
      (serverId : server.request.address o1 a1 = ok s1)
      (g50 : server.request.gather payload ov 50#u8 a1 0#usize = ok (none, a2)) :
      ScalarsRun payload ov arena (none, a2)
  /-- Option 51 does not gather. -/
  | no_lease {o1 o3 : server.request.Octets} {a1 a2 a3 : Slice U8}
      {s1 s2 : server.request.Address}
      (g54 : server.request.gather payload ov 54#u8 arena 0#usize = ok (some o1, a1))
      (serverId : server.request.address o1 a1 = ok s1)
      (g50 : server.request.gather payload ov 50#u8 a1 0#usize = ok (some o3, a2))
      (requested : server.request.address o3 a2 = ok s2)
      (g51 : server.request.gather payload ov 51#u8 a2 0#usize = ok (none, a3)) :
      ScalarsRun payload ov arena (none, a3)
  /-- All three gather. -/
  | scalars {o1 o3 o5 : server.request.Octets} {a1 a2 a3 : Slice U8}
      {s1 s2 : server.request.Address} {d : Option Duration}
      (g54 : server.request.gather payload ov 54#u8 arena 0#usize = ok (some o1, a1))
      (serverId : server.request.address o1 a1 = ok s1)
      (g50 : server.request.gather payload ov 50#u8 a1 0#usize = ok (some o3, a2))
      (requested : server.request.address o3 a2 = ok s2)
      (g51 : server.request.gather payload ov 51#u8 a2 0#usize = ok (some o5, a3))
      (lease : server.request.duration o5 a3 = ok d) :
      ScalarsRun payload ov arena (some { server_id := s1, requested := s2, lease := d }, a3)

/-- The effect lemma of `request::scalars`. -/
theorem scalars_effect (payload : Slice U8) (ov : dhcp.Overload) (arena : Slice U8)
    (res : Option server.request.Scalars × Slice U8) :
    server.request.scalars payload ov arena = ok res ↔ ScalarsRun payload ov arena res := by
  unfold server.request.scalars
  constructor
  · intro h
    obtain ⟨⟨o, a1⟩, h1, h⟩ := bind_ok_iff.1 h
    cases o with
    | none => cases ok_inj h; exact .no_server_id h1
    | some o1 =>
      obtain ⟨s1, hs1, h⟩ := bind_ok_iff.1 h
      obtain ⟨⟨o2, a2⟩, h2, h⟩ := bind_ok_iff.1 h
      cases o2 with
      | none => cases ok_inj h; exact .no_requested h1 hs1 h2
      | some o3 =>
        obtain ⟨s2, hs2, h⟩ := bind_ok_iff.1 h
        obtain ⟨⟨o4, a3⟩, h3, h⟩ := bind_ok_iff.1 h
        cases o4 with
        | none => cases ok_inj h; exact .no_lease h1 hs1 h2 hs2 h3
        | some o5 =>
          obtain ⟨d, hd, h⟩ := bind_ok_iff.1 h
          cases ok_inj h; exact .scalars h1 hs1 h2 hs2 h3 hd
  · intro hr
    cases hr with
    | no_server_id h1 => simp only [h1, bind_ok, uncurry]
    | no_requested h1 hs1 h2 => simp only [h1, bind_ok, uncurry, hs1, h2]
    | no_lease h1 hs1 h2 hs2 h3 => simp only [h1, bind_ok, uncurry, hs1, h2, hs2, h3]
    | scalars h1 hs1 h2 hs2 h3 hd => simp only [h1, bind_ok, uncurry, hs1, h2, hs2, h3, hd]

/-- `request::scalars` when each option is gathered. -/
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
      ok (some { server_id := s1, requested := s2, lease := d }, a3) :=
  (scalars_effect payload ov arena _).mpr (.scalars h1 hs1 h2 hs2 h3 hd)

end DhcpServerReq
