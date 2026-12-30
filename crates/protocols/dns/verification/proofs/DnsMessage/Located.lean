import FictionetProtoDns
import DnsMessage.Spells

/-! # Where a record that was read lies -/

open Aeneas Aeneas.Std fictionet_proto_dns

set_option autoImplicit false

namespace DnsMessage

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

/-- The octets `msg` spell the owner of `r` where `rec` says, and its data was decoded from
the octets that `rec` names. -/
structure Located (msg : Slice U8) (rec : dns_message.Record) (r : Dns.RR) : Prop where
  owner : ∃ k, Spells wire(msg.val) k rec.name.wire.start.val r.name
  data : ∃ tbl tbl', Placed wire(msg.val) tbl rec.data.start.val ∧
    Dns.decodeRData wire(msg.val) true tbl (Dns.rdataFormat r.type.val r.rclass.val)
      rec.data.start.val rec.data.end.val = .ok (r.rdata, tbl')
  ordered : rec.data.start.val ≤ rec.data.end.val
  within : rec.data.end.val ≤ msg.val.length

end DnsMessage
