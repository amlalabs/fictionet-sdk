import QpackProofs.Effect.ProtoPrefix

/-! # The field section prefix, on both sides

The translated `required_insert_count` and `base_of` of
`crates/protocols/qpack/src/qpack.rs` against the spec's
`Qpack.decodeRequiredInsertCount` and `Qpack.decodeBase` (RFC 9204 sections
4.5.1.1 and 4.5.1.2). -/

open Aeneas Aeneas.Std Result

namespace QpackProtoRefines

/-- RFC 9204 section 4.5.1.1, decoder: the Required Insert Count an encoded
one stands for, or none when no conformant encoder could have sent it. -/
theorem required_insert_count_spec (encoded max_entries inserted : U64) (cap : Nat)
    (hme : max_entries.val = Qpack.maxEntries cap)
    (hbound : inserted.val + 3 * max_entries.val ≤ U64.max) :
    ∃ r, fictionet_proto_qpack.qpack.required_insert_count encoded max_entries inserted = ok r ∧
      match r with
      | .Ok v => Qpack.decodeRequiredInsertCount cap inserted.val encoded.val = some v.val
      | .Err _ => Qpack.decodeRequiredInsertCount cap inserted.val encoded.val = none :=
  required_insert_count_effect encoded max_entries inserted cap hme hbound

/-- RFC 9204 section 4.5.1.2, decoder: the Base a sign and Delta Base give
from the Required Insert Count, or none when it would be negative. The
Rust refuses a sum past 64 bits, which the spec, over the naturals, never
does; below that the two agree. -/
theorem base_of_spec (required delta : U64) (sign : Bool)
    (hbound : required.val + delta.val ≤ U64.max) :
    ∃ r, fictionet_proto_qpack.qpack.base_of required sign delta = ok r ∧
      match r with
      | .Ok v => Qpack.decodeBase required.val sign delta.val = some v.val
      | .Err _ => Qpack.decodeBase required.val sign delta.val = none :=
  base_of_effect required delta sign hbound

end QpackProtoRefines
