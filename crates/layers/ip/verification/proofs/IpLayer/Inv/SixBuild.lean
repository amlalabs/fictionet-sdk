import IpLayer.Inv.Six
import RfcFormIpReading

/-! # The IPv6 table `Ip::build` starts with, as `rfc/ip` reads it

`sixRel_held6`: the table `held6` makes from at most eight addresses (`Ip::build` refuses more,
`CONFIGURED6`), each assigned and none deprecated, with the configured router and none named by
the link, stands for `RfcFormIpReading.ipSixOf`: every address it was built with configured and
held. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerSend IpLayerHost
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerSix

/-- Places all assigned, none deprecated, and none duplicate read as matching entries. -/
theorem places_held : ∀ (L : List Cidr6),
    ((L.zip ((List.replicate L.length true).zip
        ((List.replicate L.length false).zip (List.replicate L.length false)))).map
        fun e => (⟨cidr6Of e.1, e.2.1, e.2.2.1, e.2.2.2⟩ : Whole.SixEntry)) =
      L.map fun e => (⟨cidr6Of e, true, false, false⟩ : Whole.SixEntry)
  | [] => rfl
  | a :: L => by
    simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.map_cons]
    rw [places_held L]

private theorem zip_replicate_false_filterMap : ∀ (L : List Cidr6),
    (L.zip (List.replicate L.length false)).filterMap (fun p => if p.2 then some p.1.address else none) = []
  | [] => rfl
  | _ :: L => by simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.filterMap_cons,
      Bool.false_eq_true, ↓reduceIte, zip_replicate_false_filterMap L]

/-- The table `held6` makes from at most eight addresses stands for the addresses and router
`rfc/ip`'s host starts with (`ipSixOf`). -/
theorem sixRel_held6 {addrs6 : Slice Cidr6} {gw : U128} {six : Configured6}
    (few : addrs6.length ≤ 8)
    (hlen : six.len.val = min addrs6.length 8)
    (haddr : six.addresses.val.take six.len.val = addrs6.val.take six.len.val)
    (hasg : six.assigned.val.take six.len.val = List.replicate six.len.val true)
    (hdep : six.deprecated.val.take six.len.val = List.replicate six.len.val false)
    (hdup : six.duplicate.val.take six.len.val = List.replicate six.len.val false)
    (hgw : six.gateway = gw) (hrt : six.router = 0#u128) :
    SixRel six ⟨addrs6.val, addrs6.val, []⟩ gw
      (RfcFormIpReading.ipSixOf gw (addrs6.val.map fun e => (e.address, e.«prefix»))) where
  configured := by
    have hall : six.len.val = addrs6.val.length := by
      simp only [Slice.length] at hlen few; omega
    unfold configuredOf placesOf RfcFormIpReading.ipSixOf
    dsimp only
    rw [haddr, hasg, hdep, hdup, hall, List.take_length, places_held, List.map_map]
    rfl
  networks := by
    have hall : six.len.val = addrs6.val.length := by
      simp only [Slice.length] at hlen few; omega
    show addrs6.val = _
    rw [configuredCidrs, haddr, hall, List.take_length]
  duplicates := by
    have hall : six.len.val = addrs6.val.length := by
      simp only [Slice.length] at hlen few; omega
    have takeZip : ∀ (n : Nat) (l1 : List Cidr6) (l2 : List Bool),
        (l1.zip l2).take n = (l1.take n).zip (l2.take n) := by
      intro n; induction n with
      | zero => intro _ _; rfl
      | succ n ih =>
        intro l1 l2
        cases l1 <;> cases l2 <;> simp [ih]
    show [] = duplicateCidrs six
    unfold duplicateCidrs
    rw [takeZip, haddr, hdup, hall, List.take_length, zip_replicate_false_filterMap]
  held := by
    unfold RfcFormIpReading.ipSixOf
    simp only [List.map_map]
    rfl
  held_assigned := by
    unfold RfcFormIpReading.ipSixOf Whole.Six.assigned
    simp only [List.map_map]
    generalize addrs6.val = L
    induction L with
    | nil => rfl
    | cons a L ih =>
      simp only [List.map_cons, List.filter_cons] at ih ⊢
      simp_all
  gateway := by
    unfold RfcFormIpReading.ipSixOf routerOf
    rw [hgw]
  router := by
    unfold RfcFormIpReading.ipSixOf routerOf
    rw [hrt]; simp
  default := by
    rw [hgw, hrt]
    split <;> simp_all

end IpLayerSix
