import FictionetEngineDhcp

/-! # `request::Request::key`, the one place proofs read it

`Request::key request joined`: the client identifier when the request
carries one (`Octets::value` copied into the key), else 'htype' and the
first 'hlen' octets of 'chaddr'. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerReq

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
        kind := .ClientId, length := r.client_id.length, octets := back s1 } := by
  unfold server.request.Request.key
  simp only [hp, ↓reduceIte, hs, bind_ok, uncurry, hs1, hc]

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
        octets := back s1 } := by
  unfold server.request.Request.key
  simp only [hp, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, hs, uncurry, hs1, hc]

end DhcpServerReq
