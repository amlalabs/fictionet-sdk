import IpLayer.Lemmas.Host.IsDirect4
import IpLayer.Top.Routes.Lookup4Loop

/-! Next-hop selection with configured static routes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerHost

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

private def staticOrDefault4 (c : Config) (addresses : List Cidr4)
    (staticGateway : Option U32) : Option U32 :=
  match staticGateway with
  | none => if c.gateway4 = 0#u32 then none else gatewayHop4 addresses c.gateway4
  | some gateway => gatewayHop4 addresses gateway

/-- IPv4 prefers direct delivery, then a matching Redirect, then static
longest-prefix routing, then the configured default. A chosen gateway
must pass the same broadcast check regardless of where it came from. -/
def hop4WithStatic (c : Config) (addresses : List Cidr4)
    (redirect : Option (U32 × U32 × U8 × U32)) (staticGateway : Option U32)
    (src dst : U32) (tos : U8) : Option U32 :=
  if direct4 (hostOf c addresses [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) then
    some dst
  else
    let fallback := staticOrDefault4 c addresses staticGateway
    match redirect with
    | some (rs, rd, rt, rg) =>
      if rs = src ∧ rd = dst ∧ rt = tos then gatewayHop4 addresses rg else fallback
    | none => fallback

/-- An address the host holds is its own, with `any_ip` on or off. -/
theorem OwnSource4.of_held
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addresses : Slice Cidr4) (table : Slice routes.Route4)
    (readAddresses : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok addresses)
    (addressBound : h.v4_len.val ≤ addresses.length)
    (readTable : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref h.routes4 = ok table)
    (src : U32) (held : (addresses.val.take h.v4_len.val).any (fun c => decide (c.address = src)) = true) :
    OwnSource4 mem h src := by
  obtain ⟨taken, ours, _⟩ :=
    IpLayerRoutes.any_ip_ours4_rfc mem h addresses table readAddresses readTable addressBound src
  obtain ⟨answer, run, meaning⟩ := ok_of_spec (holds4_spec mem h addresses readAddresses addressBound src)
  exact ⟨taken, ours, fun _ => by rw [run, meaning, held]⟩

/-- The next hop from any source, with the table scan's gateway: an address the
host only takes in reaches itself and the host's networks directly, and is
routed like any other otherwise. -/
theorem next_hop4_for_at_static_taken_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addresses : Slice Cidr4) (table : Slice routes.Route4)
    (readAddresses : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok addresses)
    (addressBound : h.v4_len.val ≤ addresses.length)
    (readTable : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref h.routes4 = ok table)
    (src dst : U32) (tos : U8) (now : U64) {taken : Bool}
    (ours : v4.Host.any_ip_ours4 mem h src = ok taken) :
    ∃ staticGateway : Option U32,
      routes.lookup4 table h.routes4_len dst now = ok staticGateway ∧
      LongestPrefixRoute4
        ((table.val.take h.routes4_len.val).map fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv now.val (staticGateway.map UScalar.bv) ∧
      Host.next_hop4_for_at mem h src dst tos now ⦃ r =>
        r = if taken && takenDirect4 (addresses.val.take h.v4_len.val) src dst then some dst
          else hop4WithStatic h.config (addresses.val.take h.v4_len.val)
            (redirOf h) staticGateway src dst tos ⦄ := by
  obtain ⟨staticGateway, lookup, longest⟩ := IpLayerRoutes.lookup4_rfc table h.routes4_len dst now
  refine ⟨staticGateway, lookup, longest, ?_⟩
  have gatewaySpec := gateway4_hop_spec mem h addresses readAddresses addressBound
  have defaultSpec :
      (if h.config.gateway4 = 0#u32 then ok none else Host.gateway4_hop mem h h.config.gateway4) ⦃ r =>
        r = (if h.config.gateway4 = 0#u32 then none
          else gatewayHop4 (addresses.val.take h.v4_len.val) h.config.gateway4) ⦄ := by
    by_cases empty : h.config.gateway4 = 0#u32
    · simp [empty, WP.spec_ok]
    · simpa only [empty, ↓reduceIte] using gatewaySpec h.config.gateway4
  unfold Host.next_hop4_for_at hop4WithStatic
  step with is_direct4_taken_spec mem h [] [] [] addresses readAddresses addressBound src dst ours
    as ⟨b, direct⟩
  cases b with
  | true =>
    rcases (Bool.or_eq_true _ _).mp direct.symm with onLink | onLink <;> simp [onLink, WP.spec_ok]
  | false =>
    obtain ⟨remote, other⟩ := Bool.or_eq_false_iff.mp direct.symm
    simp only [remote, other, Bool.false_eq_true, ↓reduceIte]
    by_cases hit : (((h.redirect4_set && decide (h.redirect4_src = src)) &&
        decide (h.redirect4_dst = dst)) && decide (h.redirect4_tos = tos)) = true
    · have matched := hit
      simp only [Bool.and_eq_true, decide_eq_true_eq] at matched
      obtain ⟨⟨⟨set, sameSrc⟩, sameDst⟩, sameTos⟩ := matched
      simp only [↓reduceIte, redirOf, set, sameSrc, sameDst, sameTos,
        and_self]
      exact gatewaySpec _
    · simp only [hit, Bool.false_eq_true, ↓reduceIte]
      have fallback (result : Option U32) :
          (match redirOf h with
          | some (rs, rd, rt, rg) =>
            if rs = src ∧ rd = dst ∧ rt = tos then
              gatewayHop4 (addresses.val.take h.v4_len.val) rg else result
          | none => result) = result := by
        unfold redirOf
        cases set : h.redirect4_set with
        | false => rfl
        | true =>
          have miss : ¬ (h.redirect4_src = src ∧ h.redirect4_dst = dst ∧ h.redirect4_tos = tos) := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, set, true_and] at hit
            tauto
          simp only [↓reduceIte, miss]
      simp only [fallback]
      by_cases count : h.routes4_len > 0#usize
      · simp only [count, ↓reduceIte, readTable, lookup, bind_ok]
        cases staticGateway with
        | none => exact defaultSpec
        | some gw => exact gatewaySpec gw
      · have empty : h.routes4_len.val = 0 := by scalar_tac
        have noStatic : staticGateway = none := by
          cases staticGateway with
          | none => rfl
          | some gw => simp [LongestPrefixRoute4, empty] at longest
        simpa only [count, ↓reduceIte, noStatic, staticOrDefault4] using defaultSpec

/-- The next hop always has an answer. -/
theorem next_hop4_for_at_total
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addresses : Slice Cidr4) (table : Slice routes.Route4)
    (readAddresses : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok addresses)
    (addressBound : h.v4_len.val ≤ addresses.length)
    (readTable : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref h.routes4 = ok table)
    (src dst : U32) (tos : U8) (now : U64) :
    ∃ hop, Host.next_hop4_for_at mem h src dst tos now = ok hop := by
  obtain ⟨_, ours, _⟩ :=
    IpLayerRoutes.any_ip_ours4_rfc mem h addresses table readAddresses readTable addressBound src
  obtain ⟨_, _, _, spec⟩ := next_hop4_for_at_static_taken_spec mem h addresses table
    readAddresses addressBound readTable src dst tos now ours
  exact (ok_of_spec spec).imp fun _ found => found.1

/-- The native table scan supplies the exact gateway used by the next-hop
selection, including its order among equal-length prefixes. -/
theorem next_hop4_for_at_static_lookup_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addresses : Slice Cidr4) (table : Slice routes.Route4)
    (readAddresses : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok addresses)
    (addressBound : h.v4_len.val ≤ addresses.length)
    (readTable : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref h.routes4 = ok table)
    (src dst : U32) (tos : U8) (now : U64) (own : OwnSource4 mem h src) :
    ∃ staticGateway : Option U32,
      routes.lookup4 table h.routes4_len dst now = ok staticGateway ∧
      LongestPrefixRoute4
        ((table.val.take h.routes4_len.val).map fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv now.val (staticGateway.map UScalar.bv) ∧
      Host.next_hop4_for_at mem h src dst tos now ⦃ r =>
        r = hop4WithStatic h.config (addresses.val.take h.v4_len.val)
          (redirOf h) staticGateway src dst tos ⦄ := by
  obtain ⟨taken, ours, held⟩ := own
  obtain ⟨gateway, lookup, longest, spec⟩ := next_hop4_for_at_static_taken_spec mem h addresses table
    readAddresses addressBound readTable src dst tos now ours
  refine ⟨gateway, lookup, longest, WP.spec_mono spec fun r value => ?_⟩
  cases taken with
  | false => simpa using value
  | true =>
    obtain ⟨b, run, meaning⟩ := ok_of_spec (holds4_spec mem h addresses readAddresses addressBound src)
    rw [held rfl] at run
    rw [← Library.ok_inj run] at meaning
    simpa [takenDirect4, ← meaning] using value

/-- Selection uses the RFC longest-prefix result at the native clock,
including its expiration check. A matching Redirect outranks a static route. -/
theorem next_hop4_for_at_static_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addresses : Slice Cidr4) (table : Slice routes.Route4)
    (readAddresses : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok addresses)
    (addressBound : h.v4_len.val ≤ addresses.length)
    (readTable : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref h.routes4 = ok table)
    (src dst : U32) (tos : U8) (now : U64) (own : OwnSource4 mem h src) :
    ∃ staticGateway : Option U32,
      LongestPrefixRoute4
        ((table.val.take h.routes4_len.val).map fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv now.val (staticGateway.map UScalar.bv) ∧
      Host.next_hop4_for_at mem h src dst tos now ⦃ r =>
        r = hop4WithStatic h.config (addresses.val.take h.v4_len.val)
          (redirOf h) staticGateway src dst tos ⦄ := by
  obtain ⟨gateway, _, longest, spec⟩ := next_hop4_for_at_static_lookup_spec mem h addresses table
    readAddresses addressBound readTable src dst tos now own
  exact ⟨gateway, longest, spec⟩

theorem hop4WithStatic_of_remote_of_redirect_miss
    {c : Config} {addresses : List Cidr4} {redir : Option (U32 × U32 × U8 × U32)}
    {src dst gateway : U32} {tos : U8}
    (remote : direct4 (hostOf c addresses [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false)
    (miss : ∀ rs rd rt rg, redir = some (rs, rd, rt, rg) → ¬ (rs = src ∧ rd = dst ∧ rt = tos)) :
    hop4WithStatic c addresses redir (some gateway) src dst tos = gatewayHop4 addresses gateway := by
  cases redir with
  | none => simp [hop4WithStatic, remote, staticOrDefault4]
  | some fields =>
      obtain ⟨rs, rd, rt, rg⟩ := fields
      simp [hop4WithStatic, remote, staticOrDefault4, miss rs rd rt rg rfl]

#print axioms next_hop4_for_at_static_taken_spec
#print axioms next_hop4_for_at_static_lookup_spec
#print axioms hop4WithStatic_of_remote_of_redirect_miss
#print axioms next_hop4_for_at_static_spec

/-- Replacing the static lookup with its selected gateway leaves the
IPv6 connected-prefix scan unchanged. -/
private theorem next_hop6_loop_static_eq
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (addressLen routeLen : Usize) (routes : R6)
    (addresses : Slice Cidr6) (table : Slice fictionet_layer_ip.routes.Route6)
    (addressBound : addressLen.val ≤ addresses.length)
    (readTable : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref routes = ok table)
    (dst : U128) (now : U64) (selected : Option U128)
    (lookup : fictionet_layer_ip.routes.lookup6 table routeLen dst now = ok selected)
    (whenEmpty : routeLen.val = 0 → selected = none)
    (nonzero : ∀ gateway, selected = some gateway → gateway ≠ 0#u128)
    (cursor : Usize) :
    Host.next_hop6_at_loop mem c addressLen routeLen routes dst now addresses cursor =
      Host.next_hop6_at_loop mem { c with gateway6 := selected.getD c.gateway6 }
        addressLen 0#usize routes dst now addresses cursor := by
  conv_lhs => rw [Host.next_hop6_at_loop]
  conv_rhs => rw [Host.next_hop6_at_loop]
  by_cases inside : cursor < addressLen
  · have indexBound : cursor.val < addresses.length := by scalar_tac
    obtain ⟨cidr, read, _⟩ := ok_of_spec (Slice.index_usize_spec addresses cursor indexBound)
    obtain ⟨mask, maskOk, _⟩ := ok_of_spec (mask6_spec cidr.«prefix»)
    simp only [inside, ↓reduceIte, read, maskOk, bind_ok, lift]
    split
    · rfl
    · obtain ⟨next, increment, increased⟩ := ok_of_spec
        (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
      simp only [increment, bind_ok]
      exact next_hop6_loop_static_eq mem c addressLen routeLen routes addresses table addressBound readTable
        dst now selected lookup whenEmpty nonzero next
  · have noRoutes : ¬ (0#usize > 0#usize) := by scalar_tac
    simp only [inside, noRoutes, ↓reduceIte]
    by_cases hasRoutes : routeLen > 0#usize
    · simp only [hasRoutes, ↓reduceIte, readTable, lookup, bind_ok]
      cases chosen : selected with
      | none => rfl
      | some gateway =>
        simp only [Option.getD_some, nonzero gateway chosen, ↓reduceIte]
    · have empty : routeLen.val = 0 := by scalar_tac
      simp only [hasRoutes, ↓reduceIte, whenEmpty empty, Option.getD_none]
termination_by addressLen.val - cursor.val
decreasing_by scalar_tac

/-- IPv6 multicast, link-local and connected prefixes outrank the static
longest-prefix result, which in turn outranks the configured default. -/
theorem next_hop6_at_static_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addresses : Slice Cidr6) (table : Slice routes.Route6)
    (readAddresses : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok addresses)
    (addressBound : h.v6_len.val ≤ addresses.length)
    (readTable : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref h.routes6 = ok table)
    (dst : U128) (now : U64) :
    ∃ staticGateway : Option U128,
      LongestPrefixRoute6
        ((table.val.take h.routes6_len.val).map fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv now.val (staticGateway.map UScalar.bv) ∧
      Host.next_hop6_at mem h dst now ⦃ r =>
        r = (hop6Of (staticGateway.getD h.config.gateway6)
          (addresses.val.take h.v6_len.val) dst).map
            (fun gateway => .V6 (core.num.U128.to_be_bytes gateway)) ⦄ := by
  obtain ⟨selected, lookup, longest⟩ := IpLayerRoutes.lookup6_rfc table h.routes6_len dst now
  refine ⟨selected, longest, ?_⟩
  have whenEmpty : h.routes6_len.val = 0 → selected = none := by
    intro zero
    cases selected with
    | none => rfl
    | some gateway => simp [LongestPrefixRoute6, zero] at longest
  have nonzero : ∀ gateway, selected = some gateway → gateway ≠ 0#u128 := by
    intro gateway chosen zero
    rw [chosen, zero] at longest
    obtain ⟨route, _, matched, gw, _⟩ := longest
    exact matched.2.2.1 (by rw [gw]; rfl)
  let model := { h with config := { h.config with gateway6 := selected.getD h.config.gateway6 },
                        routes6_len := 0#usize }
  have same : Host.next_hop6_at mem h dst now = Host.next_hop6_at mem model dst now := by
    simp only [Host.next_hop6_at, model, readAddresses, bind_ok]
    congr 1
    funext multicast
    split
    · rfl
    · congr 1
      funext linkLocal
      split
      · rfl
      · exact next_hop6_loop_static_eq mem h.config h.v6_len h.routes6_len h.routes6 addresses table
          addressBound readTable dst now selected lookup whenEmpty nonzero 0#usize
  rw [same]
  exact next_hop6_at_spec mem model addresses readAddresses addressBound rfl dst now

/-- The IPv6 native cache fill checks that the packet's source is
configured before applying static next-hop selection. -/
theorem next_hop6_v6_static_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addresses : Slice Cidr6) (table : Slice routes.Route6)
    (readAddresses : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok addresses)
    (addressBound : h.v6_len.val ≤ addresses.length)
    (readTable : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref h.routes6 = ok table)
    (src dst : U128) :
    ∃ staticGateway : Option U128,
      LongestPrefixRoute6
        ((table.val.take h.routes6_len.val).map fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv h.now.val (staticGateway.map UScalar.bv) ∧
      Host.next_hop6_v6 mem h src dst ⦃ r =>
        r = if (addresses.val.take h.v6_len.val).any (fun c => decide (c.address = src))
          then hop6Of (staticGateway.getD h.config.gateway6) (addresses.val.take h.v6_len.val) dst
          else none ⦄ := by
  obtain ⟨staticGateway, longest, hopSpec⟩ :=
    next_hop6_at_static_spec mem h addresses table readAddresses addressBound readTable dst h.now
  refine ⟨staticGateway, longest, ?_⟩
  unfold Host.next_hop6_v6 Host.next_hop6
  step with holds6_spec mem h addresses readAddresses addressBound src as ⟨held, heldEq⟩
  rw [← heldEq]
  cases held with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
  | true =>
    simp only [↓reduceIte]
    step with hopSpec as ⟨result, resultEq⟩
    cases hop : hop6Of (staticGateway.getD h.config.gateway6) (addresses.val.take h.v6_len.val) dst with
    | none =>
      rw [hop, Option.map_none] at resultEq
      subst result
      simp only [WP.spec_ok]
    | some gateway =>
      rw [hop, Option.map_some] at resultEq
      subst result
      simp only [lift, bind_ok, WP.spec_ok, Option.some.injEq]
      apply UScalar.eq_of_val_eq
      rw [u128_from_be_bytes_val, u128_to_be_bytes_wire, beNat_natBytes]
      have fits : gateway.val < 256 ^ 16 := by have := u128_lt gateway; norm_num at *; omega
      exact Nat.mod_eq_of_lt fits

#print axioms next_hop6_at_static_spec
#print axioms next_hop6_v6_static_spec

end IpLayerHost
