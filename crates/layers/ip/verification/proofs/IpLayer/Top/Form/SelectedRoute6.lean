import IpLayer.Lemmas.Host.StaticRouteSelection
import IpLayer.Top.Form.SelectRoute

/-! # The next hop IP gives for the static IPv6 route it selects

`next_hop6_at_static_exact`: the next hop with any routes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The next hop of `Host.next_hop6_at` with any static IPv6 routes: the router of the route selected, else
the default router. -/
theorem next_hop6_at_static_exact
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addresses : Slice Cidr6) (table : Slice routes.Route6)
    (readAddresses : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok addresses)
    (addressBound : host.v6_len.val ≤ addresses.length)
    (readTable : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6 = ok table)
    (dst : U128) (now : U64) :
    Host.next_hop6_at mem host dst now =
      ok ((hop6Of
        ((selectRoute6 (triedOrder (·.prefix_len) host.default6.val (table.val.take host.routes6_len.val)) dst now).getD host.config.gateway6)
        ⟨addresses.val.take host.v6_len.val, configuredCidrs host.six, duplicateCidrs host.six⟩ dst).map
          (fun gateway => .V6 (core.num.U128.to_be_bytes gateway))) := by
  let gw := (selectRoute6 (triedOrder (·.prefix_len) host.default6.val (table.val.take host.routes6_len.val)) dst now).getD host.config.gateway6
  let model := { host with config := { host.config with gateway6 := gw }, routes6_len := 0#usize }
  have same : Host.next_hop6_at mem host dst now = Host.next_hop6_at mem model dst now := by
    simp only [Host.next_hop6_at, model, readAddresses, bind_ok]
    congr 1; funext multicast; split
    · rfl
    · congr 1; funext linkLocal; split
      · rfl
      · congr 1; funext near; split
        · rfl
        · exact next_hop6_loop_static_eq mem host.config host.v6_len host.routes6_len host.default6 host.routes6
            addresses table addressBound readTable dst now _ (lookup6_eq_selectRoute6 table host.routes6_len host.default6 dst now)
            (fun none => by rw [none, List.take_zero, triedOrder_nil, selectRoute6_nil])
            (fun _ chosen => selectRoute6_nonzero _ _ _ chosen) 0#usize
  rw [same]
  obtain ⟨res, hrun, heq⟩ :=
    ok_of_spec (next_hop6_at_spec mem model addresses readAddresses addressBound rfl dst now)
  rw [hrun, heq]

/-- Before the time `deadline`, by which no route in force at `filled` has expired, the choice is the one of `filled`. -/
theorem selectRoute6_before_deadline (rows : List routes.Route6) (dst : U128) {filled now deadline : U64}
    (later : filled.val ≤ now.val) (fresh : now.val < deadline.val)
    (lasts : ∀ row ∈ rows, filled.val < row.expires_at.val → deadline.val ≤ row.expires_at.val) :
    selectRoute6 rows dst now = selectRoute6 rows dst filled := by
  refine congrArg (Option.map Prod.snd) (List.foldl_ext _ _ _ fun acc row member => ?_)
  have live : now.val < row.expires_at.val ↔ filled.val < row.expires_at.val :=
    ⟨later.trans_lt, fun live => fresh.trans_le (lasts row member live)⟩
  have same_ : route6MatchesAt now dst row = route6MatchesAt filled dst row := by unfold route6MatchesAt; simp only [live]
  simp only [selectRoute6Step, same_]

end IpLayerTop
