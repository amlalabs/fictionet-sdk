module

public import Endpoints
import all FictionetCore.Groups.endpoints_ipv6_id_offset

/-! # The keyed offsets of the IPv6 Identifications

The one file that reads `endpoints.ipv6_id_offset`: it is total, and named by its result. -/

public section

open Aeneas Aeneas.Std Result
open fictionet_core

namespace EndpointsProofs

private theorem ipv6_id_offset_total (key : U64 × U64) (source destination : U128) :
    ∃ offset, endpoints.ipv6_id_offset key source destination = ok offset := by
  have h5 : ∀ k0 k1 m0 m1 m2 m3 m4 : U64,
      siphash.siphash24_5blocks k0 k1 m0 m1 m2 m3 m4 ⦃ fun (_ : U64) => True ⦄ := by
    intro k0 k1 m0 m1 m2 m3 m4
    obtain ⟨t, ht⟩ := siphash24_5blocks_total k0 k1 m0 m1 m2 m3 m4
    simp [ht]
  have hspec : endpoints.ipv6_id_offset key source destination ⦃ _ => True ⦄ := by
    obtain ⟨k0, k1⟩ := key
    unfold endpoints.ipv6_id_offset
    step*
  obtain ⟨offset, run, -⟩ := TableProofs.ok_of_spec hspec
  exact ⟨offset, run⟩

/-- The offset `endpoints.ipv6_id_offset` returns for a pair of addresses. -/
noncomputable def ipv6IdOffset (key : U64 × U64) (source destination : U128) : U32 :=
  Classical.choose (ipv6_id_offset_total key source destination)

theorem ipv6_id_offset_eq (key : U64 × U64) (source destination : U128) :
    endpoints.ipv6_id_offset key source destination = ok (ipv6IdOffset key source destination) :=
  Classical.choose_spec (ipv6_id_offset_total key source destination)

end EndpointsProofs
