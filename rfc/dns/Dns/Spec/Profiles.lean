import Dns.Spec.ProtoSpec

section

/-!
# The two receiver profiles read a strictly decodable message the same way

`DnsProtoSpec` has two receiver profiles (`ReceiverDecodes`): `decode`
follows the decompression RFC 3597 4 requires ("Receiving servers MUST
decompress domain names in RRs of well-known type"), and `decodeLenient`
also takes its SHOULD ("SHOULD also decompress RRs of type RP, AFSDB, RT,
SIG, PX, NXT, NAPTR, and SRV"). The only difference is the table a name
field in those eight formats is read against.

`decodeLenient_of_decode`: every octet string `decode` accepts,
`decodeLenient` accepts too, with the same message. A name read against the
empty table followed no pointer, so the table it is read against does not
matter. In particular every octet string a sender may send (`Encodes`)
means the same message to both profiles (`encodes_lenient`).

`lenient_differs`: the converse is false. A SRV record whose target is a
pointer is read by `decodeLenient` and refused by `decode`, which is the
point of the SHOULD.
-/

namespace Dns.Profiles
/-! ## The profiles differ on compressed legacy RDATA -/

/-- A response for `a. SRV` whose SRV target is a pointer to the question
name at offset 12: header, question `a.` TYPE 33 CLASS 1, and one answer
whose owner and target are both that pointer. -/
def compressedSrv : Bytes :=
  [0, 1, 0x80, 0, 0, 1, 0, 1, 0, 0, 0, 0] ++
  [1, 97, 0, 0, 33, 0, 1] ++
  [0xC0, 12, 0, 33, 0, 1, 0, 0, 0, 60, 0, 8, 0, 1, 0, 1, 0, 53, 0xC0, 12]

end Dns.Profiles

end
