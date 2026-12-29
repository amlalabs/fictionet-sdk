import FictionetEngineDns
import Dns.Spec.ProtoSpec

/-! # Native values read as `rfc/dns` values

Three notations the statements share, so each is written once:

* `wire(l)`: a list of native octets as the spec's bytes.
* `addrOf(a)`: a native address as the spec's: its four or sixteen octets.
* `epOf(e)`: a native endpoint as the spec's `Dns.Endpoint`: the octets of
  its address, and the port.

They are scoped: a file uses them with `open DnsEngineNotation`. -/

open Aeneas Aeneas.Std

namespace DnsEngineNotation

/-- Native octets as the spec's bytes. -/
scoped macro "wire(" l:term ")" : term =>
  `(List.map (fun b : Std.U8 => UInt8.ofBitVec b.bv) $l)

/-- A native address as the spec's: its octets. -/
scoped macro "addrOf(" a:term ")" : term =>
  `((fictionet_core.addresses.Address.casesOn (motive := fun _ => Dns.Bytes) $a
    (fun octets => wire(octets.val)) (fun octets => wire(octets.val))))

/-- A native endpoint as the spec's endpoint. -/
scoped macro "epOf(" e:term ")" : term =>
  `(Dns.Endpoint.mk addrOf(($e).address) (Fin.mk ($e).port.bv.toNat ($e).port.bv.isLt))

end DnsEngineNotation
