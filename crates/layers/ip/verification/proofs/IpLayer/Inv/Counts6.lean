import Ip.Witnesses.Identification6
import IpLayer.Effect.Identification6

/-! # The Identifications of the IPv6 packets sent in fragments

`Counts6` says that the counter gave them, one after the other, each from the offset of its pair of addresses. -/

open Aeneas.Std Aeneas.Std.Result
open fictionet_layer_ip
open FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerId6

/-- The offset of the pair of addresses. -/
noncomputable def offsetOf (key : U64 × U64) (source destination : BitVec 128) : BitVec 32 :=
  (EndpointsProofs.ipv6IdOffset key ⟨source⟩ ⟨destination⟩).bv

/-- The counter `i` gave the packets `sent` their Identifications, in this order. -/
structure Counts6 (i : id6.Identifications)
    (sent : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × Bytes)) : Prop where
  taken : i.taken.bv = BitVec.ofNat 32 sent.length
  each : ∀ (place t : Nat) source destination identification p,
    sent[place]? = some (t, source, destination, identification, p) →
      identification = offsetOf i.key source destination + BitVec.ofNat 32 place

/-- A new counter gave none. -/
theorem Counts6.none (key : U64 × U64) : Counts6 ⟨key, 0#u32⟩ [] where
  taken := rfl
  each := by simp

variable {i i' : id6.Identifications} {sent : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × Bytes)}

/-- The next packet gets the next Identification. -/
theorem Counts6.next (counts : Counts6 i sent) {source destination : U128} {identification : U32}
    (took : Took i source destination identification i') (t : Nat) (p : Bytes) :
    Counts6 i' (sent ++ [(t, source.bv, destination.bv, identification.bv, p)]) where
  taken := by rw [took.taken, counts.taken, List.length_append, List.length_singleton, BitVec.ofNat_add]
  each := by
    intro place t' source' destination' identification' p' at_
    rw [took.key]
    by_cases old : place < sent.length
    · rw [List.getElem?_append_left old] at at_
      exact counts.each _ _ _ _ _ _ at_
    · obtain rfl : place = sent.length := by
        have := (List.getElem?_eq_some_iff.mp at_).1
        simp at this
        omega
      simp only [List.getElem?_concat_length, Option.some.injEq, Prod.mk.injEq] at at_
      obtain ⟨-, rfl, rfl, rfl, -⟩ := at_
      rw [took.value, counts.taken]
      rfl

/-- RFC 8200 section 4.5: none comes again for its pair before 2^32 packets went in fragments. -/
theorem Counts6.counted (counts : Counts6 i sent) {lifetime : Nat} (alive : 0 < lifetime) :
    Ipv6IdentificationCounted lifetime sent :=
  .counter alive (offsetOf i.key) counts.each

end IpLayerId6
