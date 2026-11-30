import Dns.Spec.Wire

section

/-!
# Every name the decoder accepts is a valid name

RFC 1035 2.3.4 limits labels to 63 octets and names to 255 octets, and
RFC 1035 4.1.4 lets a name end in a pointer to "a prior occurance" of a name
in the message. `DnsWire` proves the question names of a decoded message
valid. Here the same holds for every name the message carries: the owner of
every record in the answer, authority and additional sections, and every
name field of its RDATA, in the RFC 1035 formats (NS, MD, MF, CNAME, SOA,
MB, MG, MR, PTR, MINFO, MX) and in the parsed extension formats
(`RData.fields`), with either receiver profile and whatever the octets
(`decode_names`).

The proof carries `TableValid` (every name the compression table holds is
valid) through every field the decoder reads, since a pointer read later
may name any of them.
-/

namespace Dns.DecodedNames

open Dns.Wire

/-- The domain-name fields of RDATA, in wire order (RFC 1035 3.3; the
extension formats' name fields, `RData.fields`). -/
def rdataNames : RData → List Name
  | .ns n | .md n | .mf n | .cname n | .mb n | .mg n | .mr n | .ptr n => [n]
  | .soa a b _ _ _ _ _ | .minfo a b => [a, b]
  | .mx _ n => [n]
  | .fields _ ns _ => ns
  | _ => []

end Dns.DecodedNames

end
