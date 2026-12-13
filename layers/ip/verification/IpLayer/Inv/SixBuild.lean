import IpLayer.Inv.Six
import RfcFormIpReading

/-! # The IPv6 table `Ip::build` starts with, as `rfc/ip` reads it

`sixRel_held6`: the table `held6` makes (the first eight addresses, each
assigned, the configured router, none named by the link) stands for
`RfcFormIpReading.ipSixOf`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerSend

set_option autoImplicit false

namespace IpLayerSix

/-- Pairing a list with as many `true`s. -/
theorem zip_replicate_true {α β : Type} (f : α → β) : ∀ (L : List α),
    (L.zip (List.replicate L.length true)).map (fun e => (f e.1, e.2)) = L.map (fun a => (f a, true))
  | [] => rfl
  | a :: L => by
    simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.map_cons]
    rw [zip_replicate_true f L]

/-- The table `held6` makes stands for the addresses and router `rfc/ip`'s host
starts with (`ipSixOf`). -/
theorem sixRel_held6 {addrs6 : Slice Cidr6} {gw : U128} {six : Configured6}
    (hlen : six.len.val = min addrs6.length 8)
    (haddr : six.addresses.val.take six.len.val = addrs6.val.take six.len.val)
    (hasg : six.assigned.val.take six.len.val = List.replicate six.len.val true)
    (hgw : six.gateway = gw) (hrt : six.router = 0#u128) :
    SixRel six addrs6.val gw
      (RfcFormIpReading.ipSixOf gw (addrs6.val.map fun e => (e.address, e.«prefix»))) where
  configured := by
    unfold configuredOf RfcFormIpReading.ipSixOf
    dsimp only
    have hl : (addrs6.val.take six.len.val).length = six.len.val := by
      rw [List.length_take]; simp only [Slice.length] at hlen; omega
    have h8 : (addrs6.val.take six.len.val) = addrs6.val.take 8 := by
      rw [hlen]; simp only [Slice.length]
      rw [List.take_eq_take_iff]; simp [Nat.min_comm]
    rw [haddr, hasg]
    have hz : (addrs6.val.take six.len.val).zip (List.replicate six.len.val true) =
        (addrs6.val.take six.len.val).zip (List.replicate (addrs6.val.take six.len.val).length true) := by
      rw [hl]
    rw [hz, zip_replicate_true cidr6Of, h8, ← List.map_take, List.map_map]
    rfl
  held := by
    unfold RfcFormIpReading.ipSixOf
    simp only [List.map_map]
    rfl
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
