import HpackProtoSpec

/-!
# The HPACK table size before it used the core admission spec

`Hpack.tableSize` is now `Admission.charge entrySize`, core's charge of a
list of retained items (`core/verification/admission-spec`), the same sum
QPACK's dynamic table uses. The definition it had before is kept here,
unchanged, under `Hpack.Before`, with a proof that it equals its
replacement. Nothing else imports this file.

The entry size itself, name plus value plus 32 octets (RFC 7541 section
4.1), stays in the HPACK spec: it is the protocol's accounting rule, not a
collection fact. HPACK's eviction (`Hpack.evictTo`, in the HTTP/2 engine
spec) is shown equal to the shared `Admission.keepNewest` there.
-/

namespace Hpack.Before

/-- `Hpack.tableSize` as it was. -/
def tableSize (t : List Field) : Nat := (t.map entrySize).sum

end Hpack.Before

namespace Hpack.TableEquivalence

theorem tableSize_eq (t : List Field) : Before.tableSize t = tableSize t := rfl

#print axioms tableSize_eq

end Hpack.TableEquivalence
