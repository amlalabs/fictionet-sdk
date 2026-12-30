import Dns.Spec.Wire
import DnsEngine.Inv.Responder.Run

/-! # The RR of a record

A program gives a record as an owner, a TYPE, a TTL and the octets of its data. `RecordRR` says which RR that is. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore

/-- `x` is the RR of the CLASS `cls` with the owner `n`, the TYPE `kind`, the TTL `ttl` and the RDATA octets `data`. -/
structure RecordRR (cls : Fin (2 ^ 16)) (n : Dns.Name) (kind : U16) (ttl : U32) (data : Dns.Bytes) (x : Dns.RR) : Prop where
  owner : x.name = n
  type : x.type = fin16 kind
  rclass : x.rclass = cls
  ttlRaw : x.ttlRaw = fin32 ttl
  fits : Dns.Wire.RData.Fits (Dns.rdataFormat kind.val cls.val) x.rdata
  flat : data = Dns.flatRData x.rdata

end DnsResponderStore
