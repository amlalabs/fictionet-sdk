import DhcpEngine.Lemmas.Server.Lib

/-! # `request::Request::key`, the one place proofs read it

`Request::key request joined`: the client identifier when the request
carries one (`Octets::value` copied into the key), else 'htype' and the
first 'hlen' octets of 'chaddr'.

Form: branching (two outcomes). `KeyRun` has one constructor per outcome
and `key_effect` is the iff; `key_client_id` and `key_hardware` build a
run. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerReq

/-- A run of `Request::key`, one constructor per outcome. -/
inductive KeyRun (r : server.request.Request) (j : Slice U8) : server.Key → Prop
  /-- The client identifier, copied into the key. -/
  | client_id {s s1 s2 : Slice U8} {back}
      (hasId : r.client_id.present = true)
      (room : core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) server.Key.EMPTY.octets
        { «end» := r.client_id.length } = ok (s, back))
      (value : server.request.Octets.value r.client_id j = ok s1)
      (copy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1 = ok s2) :
      KeyRun r j { server.Key.EMPTY with
        kind := .ClientId, length := r.client_id.length, octets := back s2 }
  /-- 'htype' and the first 'hlen' octets of 'chaddr'. -/
  | hardware {s s1 s2 : Slice U8} {back}
      (noId : r.client_id.present = false)
      (room : core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) server.Key.EMPTY.octets
        { «end» := UScalar.cast .Usize r.header.hlen } = ok (s, back))
      (octets : core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) r.chaddr
        { «end» := UScalar.cast .Usize r.header.hlen } = ok s1)
      (copy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1 = ok s2) :
      KeyRun r j {
        kind := .Hardware, htype := r.header.htype, length := UScalar.cast .Usize r.header.hlen,
        octets := back s2 }

/-- The effect lemma of `request::Request::key`. -/
theorem key_effect (r : server.request.Request) (j : Slice U8) (k : server.Key) :
    server.request.Request.key r j = ok k ↔ KeyRun r j k := by
  unfold server.request.Request.key
  constructor
  · intro h
    cases hp : r.client_id.present with
    | true =>
      simp only [hp, ↓reduceIte] at h
      obtain ⟨⟨s, back⟩, hs, h⟩ := bind_ok_iff.1 h
      obtain ⟨s1, hs1, h⟩ := bind_ok_iff.1 h
      obtain ⟨s2, hc, h⟩ := bind_ok_iff.1 h
      cases ok_inj h; exact .client_id hp hs hs1 hc
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
      obtain ⟨⟨s, back⟩, hs, h⟩ := bind_ok_iff.1 h
      obtain ⟨s1, hs1, h⟩ := bind_ok_iff.1 h
      obtain ⟨s2, hc, h⟩ := bind_ok_iff.1 h
      cases ok_inj h; exact .hardware hp hs hs1 hc
  · intro hr
    cases hr with
    | client_id hp hs hs1 hc => simp only [hp, ↓reduceIte, hs, bind_ok, uncurry, hs1, hc]
    | hardware hp hs hs1 hc =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, hs, uncurry, hs1, hc]

/-- `Request::key` of a request with a client identifier. -/
theorem key_client_id (r : server.request.Request) (j : Slice U8) {s s1 : Slice U8} {back}
    (hp : r.client_id.present = true)
    (hs : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) server.Key.EMPTY.octets
      { «end» := r.client_id.length } = ok (s, back))
    (hs1 : server.request.Octets.value r.client_id j = ok s1)
    (hc : core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1 = ok s1) :
    server.request.Request.key r j =
      ok { server.Key.EMPTY with
        kind := .ClientId, length := r.client_id.length, octets := back s1 } :=
  (key_effect r j _).mpr (.client_id hp hs hs1 hc)

/-- `Request::key` of a request with no client identifier. -/
theorem key_hardware (r : server.request.Request) (j : Slice U8) {s s1 : Slice U8} {back}
    (hp : r.client_id.present = false)
    (hs : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) server.Key.EMPTY.octets
      { «end» := UScalar.cast .Usize r.header.hlen } = ok (s, back))
    (hs1 : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) r.chaddr
      { «end» := UScalar.cast .Usize r.header.hlen } = ok s1)
    (hc : core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1 = ok s1) :
    server.request.Request.key r j =
      ok {
        kind := .Hardware, htype := r.header.htype, length := UScalar.cast .Usize r.header.hlen,
        octets := back s1 } :=
  (key_effect r j _).mpr (.hardware hp hs hs1 hc)

end DhcpServerReq
