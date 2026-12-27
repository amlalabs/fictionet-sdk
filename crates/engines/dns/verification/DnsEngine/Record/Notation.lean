import FictionetEngineDns
import Dns.Spec.ProtoSpec

/-! # Native values read as `rfc/dns` values

Two notations the resolver's statements share, so each is written once:

* `wire(l)`: a list of native octets as the spec's bytes.
* `epOf(e)`: a native endpoint as the spec's `Dns.Endpoint`: the first 16
  address octets of a wide (IPv6) endpoint or the first 4 of a narrow (IPv4)
  one, and the port.

Both are scoped: a file uses them with `open DnsEngineNotation`. -/

open Aeneas Aeneas.Std

namespace DnsEngineNotation

/-- Native octets as the spec's bytes. -/
scoped macro "wire(" l:term ")" : term =>
  `(List.map (fun b : Std.U8 => UInt8.ofBitVec b.bv) $l)

/-- A native endpoint as the spec's endpoint. -/
scoped macro "epOf(" e:term ")" : term =>
  `(Dns.Endpoint.mk
    ((($e).addr.val.take (if ($e).wide then 16 else 4)).map (fun b : Std.U8 => UInt8.ofBitVec b.bv))
    (Fin.mk ($e).port.bv.toNat ($e).port.bv.isLt))

end DnsEngineNotation
