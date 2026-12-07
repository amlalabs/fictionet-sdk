import FictionetEngineDns
import DnsEngine.Effect.Lib.Scalar

/-! # `responder::udp::group`, the one place proofs read it

`group endpoint` reports whether `endpoint`'s address is a group address:
IPv6 multicast (`ff00::/8`, RFC 4291 section 2.7), IPv4 multicast
(`224.0.0.0/4`, RFC 5771), or IPv4 limited broadcast (`255.255.255.255`,
RFC 919). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Udp

/-- Whether `endpoint`'s address octets mark a group address. -/
def isGroup (endpoint : Endpoint) : Bool :=
  have hlen : endpoint.addr.val.length = 16 := endpoint.addr.property
  let a0 := endpoint.addr.val[0]'(by omega)
  let a1 := endpoint.addr.val[1]'(by omega)
  let a2 := endpoint.addr.val[2]'(by omega)
  let a3 := endpoint.addr.val[3]'(by omega)
  if endpoint.wide then
    decide (a0 = 255#u8)
  else
    decide ((a0 &&& 240#u8) = 224#u8) || decide ((((a0 &&& a1) &&& a2) &&& a3) = 255#u8)

/-- The effect lemma of `udp::group`: exact value for every endpoint. -/
theorem group_eq (endpoint : Endpoint) :
    responder.udp.group endpoint = ok (isGroup endpoint) := by
  have hlen : endpoint.addr.val.length = 16 := endpoint.addr.property
  have h0 : Array.index_usize endpoint.addr 0#usize = ok (endpoint.addr.val[0]'(by omega)) :=
    DnsEffect.Lib.array_index_ok endpoint.addr 0#usize (by simp [hlen])
  have h1 : Array.index_usize endpoint.addr 1#usize = ok (endpoint.addr.val[1]'(by omega)) :=
    DnsEffect.Lib.array_index_ok endpoint.addr 1#usize (by simp [hlen])
  have h2 : Array.index_usize endpoint.addr 2#usize = ok (endpoint.addr.val[2]'(by omega)) :=
    DnsEffect.Lib.array_index_ok endpoint.addr 2#usize (by simp [hlen])
  have h3 : Array.index_usize endpoint.addr 3#usize = ok (endpoint.addr.val[3]'(by omega)) :=
    DnsEffect.Lib.array_index_ok endpoint.addr 3#usize (by simp [hlen])
  unfold responder.udp.group isGroup
  cases endpoint.wide with
  | true =>
    simp only [↓reduceIte, h0, bind_ok]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, h0, h1, h2, h3, lift, bind_ok]

end DnsEffect.Responder.Udp
