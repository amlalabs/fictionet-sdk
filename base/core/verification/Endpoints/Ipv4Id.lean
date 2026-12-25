module

public import Endpoints
import all FictionetCore.Groups.endpoints_ipv4_id_bucket
import all FictionetCore.Groups.endpoints_ipv4_id_start

/-! # The keyed hashes of the IPv4 Identification counters

The one file that reads `siphash.fold_key`, `endpoints.ipv4_id_bucket` and
`endpoints.ipv4_id_start`: each is total, and the first two are named by
their results. -/

public section

open Aeneas Aeneas.Std Result
open fictionet_core

namespace EndpointsProofs

/-- The folded key `siphash.fold_key` returns. -/
noncomputable def foldKey (key : Array U8 32#usize) : U64 × U64 :=
  Classical.choose (siphash_fold_key_total key)

theorem fold_key_eq (key : Array U8 32#usize) : siphash.fold_key key = ok (foldKey key) :=
  Classical.choose_spec (siphash_fold_key_total key)

private theorem ipv4_id_bucket_total (key : U64 × U64) (source destination : U32) (protocol : U8) :
    ∃ b, endpoints.ipv4_id_bucket key source destination protocol = ok b := by
  have h2 : ∀ k0 k1 m0 m1 : U64,
      siphash.siphash24_2blocks k0 k1 m0 m1 ⦃ fun (_ : U64) => True ⦄ := by
    intro k0 k1 m0 m1
    obtain ⟨t, ht⟩ := siphash24_2blocks_total k0 k1 m0 m1
    simp [ht]
  have hspec : endpoints.ipv4_id_bucket key source destination protocol ⦃ _ => True ⦄ := by
    obtain ⟨k0, k1⟩ := key
    unfold endpoints.ipv4_id_bucket
    step*
  obtain ⟨b, hb, -⟩ := TableProofs.ok_of_spec hspec
  exact ⟨b, hb⟩

/-- The counter hash `endpoints.ipv4_id_bucket` returns. -/
noncomputable def ipv4IdBucket (key : U64 × U64) (source destination : U32) (protocol : U8) : U32 :=
  Classical.choose (ipv4_id_bucket_total key source destination protocol)

theorem ipv4_id_bucket_eq (key : U64 × U64) (source destination : U32) (protocol : U8) :
    endpoints.ipv4_id_bucket key source destination protocol =
      ok (ipv4IdBucket key source destination protocol) :=
  Classical.choose_spec (ipv4_id_bucket_total key source destination protocol)

theorem ipv4_id_start_total (key : U64 × U64) (bucket : U32) (now : U64) :
    ∃ id, endpoints.ipv4_id_start key bucket now = ok id := by
  have h2 : ∀ k0 k1 m0 m1 : U64,
      siphash.siphash24_2blocks k0 k1 m0 m1 ⦃ fun (_ : U64) => True ⦄ := by
    intro k0 k1 m0 m1
    obtain ⟨t, ht⟩ := siphash24_2blocks_total k0 k1 m0 m1
    simp [ht]
  have hspec : endpoints.ipv4_id_start key bucket now ⦃ _ => True ⦄ := by
    obtain ⟨k0, k1⟩ := key
    unfold endpoints.ipv4_id_start
    step*
  obtain ⟨b, hb, -⟩ := TableProofs.ok_of_spec hspec
  exact ⟨b, hb⟩

/-- The counter of `(source, destination, protocol)` among `buckets`: the
Rust hash of those bits, modulo `buckets`. -/
@[expose] noncomputable def ipv4IdCounter (key : U64 × U64) (buckets : Nat)
    (source destination : BitVec 32) (protocol : Nat) : Nat :=
  (ipv4IdBucket key ⟨source⟩ ⟨destination⟩ ⟨BitVec.ofNat 8 protocol⟩).val % buckets

end EndpointsProofs
