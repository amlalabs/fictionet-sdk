import LinkLayer.Effect.Discovery.DropOwedNa
import LinkLayer.Effect.Discovery.Install

/-! # The link's IPv6 addresses

What a user of the link reads about `Link::request`: the addresses an install of one not held leaves
(`install_missing_held`) and a withdrawal leaves (`withdraw_held`), and what `Nd::own_place` answers for one not held (`own_place_missing_iff`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkAddress6

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The rows of the link's IPv6 addresses, in the order they were installed. -/
abbrev held6 (s : lm.State) : List nd.Own := s.nd.own.val.take s.nd.own_len.val

/-- An address is known by its octets. -/
theorem octets_inj {a b : U128} (same : bytes16 a = bytes16 b) : a = b :=
  bytes16_inj same

/-- `Nd::own_place` answers the count of rows exactly for an address the link does not hold. -/
theorem own_place_missing_iff {s : lm.State} {address : U128} (small : s.nd.own_len.val ≤ 4) :
    nd.Nd.own_place lm.mem s.nd address = ok s.nd.own_len ↔ ∀ row ∈ held6 s, row.address ≠ address := by
  obtain ⟨place, post⟩ := LinkLayerNdCore.own_place_spec s.nd address small
  constructor
  · intro missing row held same
    have last : place = s.nd.own_len := (Library.ok_inj (missing.symm.trans post.run)).symm
    obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem held
    have less : i < s.nd.own_len.val := by
      rw [List.length_take] at inside
      omega
    refine post.before i (by rw [last]; exact less) ?_
    rw [← List.getElem?_take_of_lt less, List.getElem?_eq_getElem inside, Option.map_some]
    exact congrArg some same
  · intro missing
    have last : place = s.nd.own_len := by
      by_contra other
      have less : place.val < s.nd.own_len.val :=
        Nat.lt_of_le_of_ne post.le fun same => other (UScalar.eq_of_val_eq same)
      obtain ⟨row, here, same⟩ := post.found less
      exact missing row (List.mem_of_getElem? (by rw [List.getElem?_take_of_lt less]; exact here)) same
    rw [post.run, last]

/-- What an install of `address` leaves on a link that did not hold it. -/
structure InstalledMissing (s : lm.State) (address : U128) (s' : lm.State) : Prop where
  /-- The address comes last if the device MTU carries IPv6 (RFC 8200 section 5), the address is neither `::`,
  `::1` nor multicast (RFC 4291 sections 2.5.2, 2.5.3 and 2.7) and one of the four rows is free; otherwise it is
  not taken. -/
  addresses : (held6 s').map nd.Own.address =
    if (1280 ≤ s.device_mtu.val ∧ 1 < address.val ∧ address.val / 2 ^ 120 ≠ 0xff) ∧ s.nd.own_len.val < 4
    then (held6 s).map nd.Own.address ++ [address] else (held6 s).map nd.Own.address
  /-- The rows held before stay whole and in place. -/
  before : held6 s <+: held6 s'
  own_len : s'.nd.own_len.val ≤ 4
  distinct : ((held6 s').map nd.Own.address).Nodup
  device_mtu : s'.device_mtu = s.device_mtu

/-- An install of an address the link does not hold, on either medium. -/
theorem install_missing_held {s s' : lm.State} {now : U64} {address : U128} {anycast : Bool}
    (small : s.nd.own_len.val ≤ 4) (distinct : ((held6 s).map nd.Own.address).Nodup)
    (missing : ∀ row ∈ held6 s, row.address ≠ address)
    (run : discovery.Link.request lm.mem s now (.Install address anycast none none) = ok s') :
    InstalledMissing s address s' := by
  obtain ⟨mtu, ⟨usable, room, len, row, named, rows⟩ | ⟨refused, len, rows⟩⟩ :=
    LinkEffect.install_missing_rows small distinct missing run
  · have addresses : (held6 s').map nd.Own.address = (held6 s).map nd.Own.address ++ [address] := by
      rw [held6, rows, List.map_append, List.map_singleton, named]
    refine ⟨addresses.trans (ite_eq_left ⟨usable, room⟩).symm, ⟨[row], rows.symm⟩, by omega, ?_, mtu⟩
    rw [addresses, List.nodup_append]
    refine ⟨distinct, List.nodup_singleton _, fun held inside new added same => ?_⟩
    obtain ⟨other, member, rfl⟩ := List.mem_map.mp inside
    exact missing other member (same.trans (List.mem_singleton.mp added))
  · have same : held6 s' = held6 s := rows
    exact ⟨by rw [same, ite_eq_right refused], by rw [same], by omega, by rw [same]; exact distinct, mtu⟩

/-- A withdrawal removes the rows of that address and keeps the others, in their order. -/
theorem withdraw_held {s s' : lm.State} {now : U64} {address : U128}
    (small : s.nd.own_len.val ≤ 4) (distinct : ((held6 s).map nd.Own.address).Nodup)
    (run : discovery.Link.request lm.mem s now (.Withdraw address) = ok s') :
    held6 s' = (held6 s).filter (·.address != address) ∧ s'.nd.own_len.val ≤ 4 := by
  unfold discovery.Link.request at run
  dsimp only at run
  unfold discovery.Link.withdraw at run
  obtain ⟨dropped, drop, run⟩ := Library.bind_ok_inv run
  have same := (LinkEffect.drop_owed_na_keeps_parts lm.mem drop).nd
  rw [← same] at small
  rw [held6, ← same] at distinct
  obtain ⟨_, post⟩ := LinkLayerNdCore.withdraw_own_pure dropped address small distinct
  cases Library.ok_inj (run.symm.trans post.run)
  rw [held6, held6, ← same]
  exact ⟨post.take_eq, by rw [post.own_len]; split <;> omega⟩

#print axioms octets_inj
#print axioms own_place_missing_iff
#print axioms install_missing_held
#print axioms withdraw_held

end LinkAddress6
