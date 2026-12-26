import LayerLinkAcceptance.InUse
import LinkLayer.Effect.Discovery.Resolving
import LinkLayer.Inv.State.Invariant

/-! # The link names a resolution exactly while the rules have one open -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerNdCore LinkLayerForm LinkCalls

set_option autoImplicit false

namespace LinkInUse

variable {s : ArrayLink} {request : Request} {token : Option U128}

/-- With every row of the IPv6 table empty and no neighbour in the rules' cache, neither has one. -/
theorem resolving_none {cs : LinkConfigState} (empty : ∀ row ∈ s.nd.cache.val, row.address = 0#u128)
    (none_ : ∀ address, cs.state.nd.cache address = none)
    (ran : linkTakes.LayerInst.resolving_v6 s request = ok (token, s)) :
    token.isSome ↔ Resolving cs request := by
  obtain ⟨answer, read, names⟩ := LinkEffect.resolving_v6_read s request
  obtain rfl := (Library.ok_pair_inj (read.symm.trans ran)).1
  constructor
  · intro named
    obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.mp named
    obtain ⟨address, index, row, -, place, inside, held, is, -⟩ := names t rfl
    obtain ⟨other, spec⟩ := place_spec s.nd (core.num.U128.from_be_bytes address)
    obtain rfl := Result.ok_injective (place.symm.trans spec.run)
    exact absurd (is.symm.trans (empty row (List.mem_of_getElem? held))) (spec.found inside).1
  · rintro ⟨hop, entry, -, -, held, -⟩
    rw [none_ hop] at held
    cases held

/-- On a link in the invariant of Ethernet with IPv6. -/
theorem resolving_iff {c : _root_.Link.Calls.Config} {cs : LinkConfigState} (inv : StateInv c s cs.state)
    (ran : linkTakes.LayerInst.resolving_v6 s request = ok (token, s)) :
    token.isSome ↔ Resolving cs request := by
  obtain ⟨answer, read, names⟩ := LinkEffect.resolving_v6_read s request
  obtain rfl := (Library.ok_pair_inj (read.symm.trans ran)).1
  have found {address : U128} {i : Nat} {row : nd.Neighbour6} (used : address ≠ 0#u128)
      (at_ : s.nd.cache.val[i]? = some row) (is : row.address = address) :
      s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of address)) = some row := by
    have some_ : (s.nd.cache.val.find? fun n => n.address != 0#u128 &&
        decide (ip6Of n.address = ip6Of address)).isSome := by
      rw [List.find?_isSome]
      exact ⟨row, List.mem_of_getElem? at_, by simp [is, used]⟩
    obtain ⟨other, eq⟩ := Option.isSome_iff_exists.mp some_
    obtain ⟨j, inside, at_j⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some eq)
    have is_other := List.find?_some eq
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at is_other
    have named := ip6Of_inj is_other.2
    have lt_i : i < 8 := by
      have := (List.getElem?_eq_some_iff.mp at_).1
      simpa [cache_len_8] using this
    have lt_j : j < 8 := by simpa [cache_len_8] using inside
    have at_j : s.nd.cache.val[j]? = some other := by rw [List.getElem?_eq_getElem inside, at_j]
    by_cases same : i = j
    · subst same
      rw [eq, ← at_j, at_]
    · exact absurd (is.trans named.symm)
        (inv.cache_nodup i j lt_i lt_j same row other at_ at_j (is ▸ used) is_other.1)
  constructor
  · intro named
    obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.mp named
    obtain ⟨octets, index, row, next, place, inside, held, is, live, open_, -, -⟩ := names t rfl
    obtain ⟨other, spec⟩ := place_spec s.nd (core.num.U128.from_be_bytes octets)
    obtain rfl := Result.ok_injective (place.symm.trans spec.run)
    refine ⟨ip6Of (core.num.U128.from_be_bytes octets), readEntry row.entry, ⟨octets, next⟩, ?_, ?_, ?_⟩
    · rw [ip6Of_from_be_bytes, next]; rfl
    · rw [inv.cache_eq, found (spec.found inside).1 held is]
      simp [live]
    · simp [readEntry, readReach, open_]
  · rintro ⟨hop, entry, ⟨octets, next⟩, is_hop, held, reach⟩
    let address := core.num.U128.from_be_bytes octets
    have same : hop = ip6Of address := by
      apply Vector.toList_inj.mp
      rw [is_hop, next, ip6Of_from_be_bytes]; rfl
    rw [same, inv.cache_eq] at held
    obtain ⟨row, eq, reads⟩ := Option.bind_eq_some_iff.mp held
    have is_row := List.find?_some eq
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at is_row
    have named := ip6Of_inj is_row.2
    have live : row.failed = false := by
      cases failed : row.failed with
      | false => rfl
      | true => simp [failed] at reads
    have open_ : row.entry.reach = .Incomplete := by
      simp only [live, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at reads
      subst reads
      cases own : row.entry.reach <;> simp [readEntry, readReach, own] at reach ⊢
    have member := List.mem_of_find?_eq_some eq
    obtain ⟨i, inside, at_⟩ := List.getElem_of_mem member
    have at_ : s.nd.cache.val[i]? = some row := by rw [List.getElem?_eq_getElem inside, at_]
    have lt_i : i < 8 := by simpa [cache_len_8] using inside
    obtain ⟨index, spec⟩ := place_spec s.nd address
    have used : address ≠ 0#u128 := named ▸ is_row.1
    have hit : index.val < 8 := by
      by_contra missing
      have := spec.idx_le
      exact spec.no_dup used i (by omega) row at_ named
    obtain ⟨-, row', at_index, is'⟩ := spec.found hit
    have same_row : row' = row := by
      have := (found used at_index is').symm.trans (found used at_ named)
      exact Option.some.inj this
    subst same_row
    have token_ := inv.cache_tokens row' member is_row.1 live open_
    have resolves := LinkEffect.resolving6_at s address index row' spec.run at_index live open_ token_
    have answers := LinkEffect.resolving_v6_of_next s request next resolves
    rw [← (Library.ok_pair_inj (answers.symm.trans ran)).1]
    rfl

end LinkInUse
