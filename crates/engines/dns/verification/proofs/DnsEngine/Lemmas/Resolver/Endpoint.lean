import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Effect.Endpoint.Valid
import DnsEngine.Effect.Endpoint.SameAddr
import DnsEngine.Record.Notation

/-! # Endpoints against `rfc/dns`

`Endpoint::valid` and `Endpoint::same_addr` read as `Dns.Endpoint`, the
endpoint `rfc/dns` reads: the address octets the family uses (4, or 16 for
IPv6) and the port (RFC 791 3.1, RFC 8200 3, RFC 1035 4.2.1/4.2.2).

* `endpoint_valid_rfc`: `Endpoint::valid` is `Dns.Endpoint.Valid`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

namespace DnsEngineConfig

private theorem u8_ofBitVec_inj {a b : Std.U8}
    (h : UInt8.ofBitVec a.bv = UInt8.ofBitVec b.bv) : a = b := by
  have hbv : a.bv = b.bv := congrArg UInt8.toBitVec h
  exact UScalar.eq_of_val_eq (congrArg BitVec.toNat hbv)

/-- RFC 791 3.1, RFC 8200 3, RFC 1035 4.2.1/4.2.2: `lookup::server_valid` holds iff
the translated endpoint meets `Dns.Endpoint.Valid` (4 or 16 address octets and
a nonzero port). -/
theorem endpoint_valid_rfc (e : Endpoint) :
    ∃ r, lookup.server_valid e = ok r ∧ (r = true ↔ Dns.Endpoint.Valid epOf(e)) := by
  refine ⟨DnsEffect.Lib.endpointValid e, DnsEffect.Lib.endpoint_valid_eq e, ?_⟩
  rw [DnsEffect.Lib.endpointValid_iff]
  constructor
  · intro hp
    refine ⟨?_, hp⟩
    cases e.wide with
    | false =>
      left
      simp [List.length_map, List.length_take, e.addr.property]
    | true =>
      right
      simp [List.length_map, List.length_take, e.addr.property]
  · intro h
    exact h.2

end DnsEngineConfig
