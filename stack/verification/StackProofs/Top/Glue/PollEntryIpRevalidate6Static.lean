import IpLayer.Lemmas.Revalidate
import IpLayer.Lemmas.Host.StaticRouteSelection

/-! Exact deterministic native characterization of `routes.lookup6`,
`Host.next_hop6_at`, `Host.revalidated_owed_hop`, and `Host.revalidate_owed6`
when both the installed IPv6 static-route table and the pending ICMP FIFO are
nonempty. Accounts for installed IPv6 route order (earlier matching
longest-prefix route wins ties), expiration at `max(now, host.now)`,
retain/rewrite/drop, quote bytes, unaffected IPv4 frames, and exact host
cache/state preservation (`updated = { host with icmp := updated.icmp }`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReroute IpLayerDropTo
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

section RouteSelection

/-- Native match predicate for an IPv6 static route entry at time `now`
(`expires_at > now`, `prefix_len ≤ 128`, nonzero gateway, masked prefix match). -/
def route6MatchesAt (now : U64) (dst : U128) (r : routes.Route6) : Bool :=
  decide (now.val < r.expires_at.val) && decide (r.prefix_len.val ≤ 128) &&
  decide (r.gateway ≠ 0#u128) &&
  decide ((r.«prefix».bv &&& mask6Of r.prefix_len.val) = (dst.bv &&& mask6Of r.prefix_len.val))

/-- Single left-to-right scan step of `routes.lookup6_loop`: replaces the best
match only on a strictly longer prefix, so earlier routes win ties. -/
def selectRoute6Step (now : U64) (dst : U128)
    (acc : Option (U8 × U128)) (r : routes.Route6) : Option (U8 × U128) :=
  if route6MatchesAt now dst r then
    match acc with
    | none => some (r.prefix_len, r.gateway)
    | some (bestLen, bestGw) =>
      if bestLen.val < r.prefix_len.val then some (r.prefix_len, r.gateway)
      else some (bestLen, bestGw)
  else acc

/-- Deterministic IPv6 static-route gateway selected by native `routes.lookup6`
over the ordered route list `rs` at time `now`. -/
def selectRoute6 (rs : List routes.Route6) (dst : U128) (now : U64) : Option U128 :=
  (rs.foldl (selectRoute6Step now dst) none).map Prod.snd

theorem selectRoute6_nil (dst : U128) (now : U64) : selectRoute6 [] dst now = none := rfl

private theorem selectRoute6Step_nonzero (now : U64) (dst : U128) :
    ∀ (rs : List routes.Route6) (acc : Option (U8 × U128)),
      (∀ p, acc = some p → p.2 ≠ 0#u128) →
      ∀ p, rs.foldl (selectRoute6Step now dst) acc = some p → p.2 ≠ 0#u128 := by
  intro rs
  induction rs with
  | nil => intro acc hacc p hp; exact hacc p hp
  | cons r rs ih =>
    intro acc hacc p hp
    apply ih (selectRoute6Step now dst acc r) _ p hp
    intro q hq; unfold selectRoute6Step at hq
    cases hm : route6MatchesAt now dst r with
    | false => simp only [hm, Bool.false_eq_true, ↓reduceIte] at hq; exact hacc q hq
    | true =>
      simp only [hm, ↓reduceIte] at hq
      have hgw : r.gateway ≠ 0#u128 := by
        unfold route6MatchesAt at hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.1.2
      cases acc with
      | none => cases hq; exact hgw
      | some ab => dsimp only at hq; split at hq <;> (cases hq; first | exact hgw | exact hacc ab rfl)

theorem selectRoute6_nonzero (rs : List routes.Route6) (dst : U128) (now : U64) {gw : U128}
    (h : selectRoute6 rs dst now = some gw) : gw ≠ 0#u128 := by
  unfold selectRoute6 at h
  cases hfold : rs.foldl (selectRoute6Step now dst) none with
  | none => rw [hfold] at h; cases h
  | some p =>
    rw [hfold, Option.map_some, Option.some.injEq] at h; subst h
    exact selectRoute6Step_nonzero now dst rs none (fun _ hc => by cases hc) p hfold

theorem selectRoute6_expired_cons (r : routes.Route6) (rs : List routes.Route6)
    (dst : U128) (now : U64) (hexp : r.expires_at.val ≤ now.val) :
    selectRoute6 (r :: rs) dst now = selectRoute6 rs dst now := by
  have hfalse : route6MatchesAt now dst r = false := by
    unfold route6MatchesAt
    have hnot : ¬ (now.val < r.expires_at.val) := by omega
    simp [hnot]
  simp only [selectRoute6, List.foldl_cons, selectRoute6Step, hfalse, Bool.false_eq_true, ↓reduceIte]

theorem selectRoute6_tie_first_wins (r₁ r₂ : routes.Route6) (dst : U128) (now : U64)
    (hm₁ : route6MatchesAt now dst r₁ = true) (hm₂ : route6MatchesAt now dst r₂ = true)
    (hTie : r₂.prefix_len.val ≤ r₁.prefix_len.val) :
    selectRoute6 [r₁, r₂] dst now = some r₁.gateway := by
  have hnot : ¬ (r₁.prefix_len.val < r₂.prefix_len.val) := by omega
  simp [selectRoute6, selectRoute6Step, hm₁, hm₂, hnot]

private theorem foldl_selectRoute6Step_some (now : U64) (dst : U128) :
    ∀ (rs : List routes.Route6) (p : U8 × U128),
      ∃ q, rs.foldl (selectRoute6Step now dst) (some p) = some q := by
  intro rs; induction rs with
  | nil => intro p; exact ⟨p, rfl⟩
  | cons r rs ih =>
    intro p; simp only [List.foldl_cons, selectRoute6Step]
    split
    · split <;> exact ih _
    · exact ih p

private theorem lookup6_loop_eq_fold (table : Slice routes.Route6) (dst : U128) (now : U64)
    (limit : Usize) (hlim : limit.val ≤ table.length) :
    ∀ (n : Nat) (k : Usize) (found : Bool) (bestLen : U8) (bestGw : U128),
      limit.val - k.val ≤ n → k.val ≤ limit.val →
      let acc : Option (U8 × U128) := if found then some (bestLen, bestGw) else none
      let final := ((table.val.take limit.val).drop k.val).foldl (selectRoute6Step now dst) acc
      routes.lookup6_loop table dst now limit found bestLen bestGw k =
        match final with | none => ok (false, bestGw) | some (_, gw) => ok (true, gw) := by
  intro n; induction n with
  | zero =>
    intro k found bestLen bestGw hn hle
    have hlt : ¬ (k < limit) := fun h => by have : k.val < limit.val := h; omega
    have hdrop : (table.val.take limit.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; omega
    rw [routes.lookup6_loop]; simp only [hlt, ↓reduceIte, hdrop, List.foldl_nil]; cases found <;> rfl
  | succ n ih =>
    intro k found bestLen bestGw hn hle
    by_cases hlt : k < limit
    · have hklt : k.val < limit.val := hlt
      have hktab : k.val < table.length := lt_of_lt_of_le hklt hlim
      obtain ⟨r, hr, hrv⟩ := ok_of_spec (Slice.index_usize_spec table k hktab)
      obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec
        (UScalar.add_spec (x := k) (y := 1#usize) (by have := table.property; scalar_tac))
      have hk1val : k1.val = k.val + 1 := by simpa using hk1v
      have hdrop : (table.val.take limit.val).drop k.val =
          r :: (table.val.take limit.val).drop k1.val := by
        rw [hk1val]
        have hlenT : k.val < (table.val.take limit.val).length := by
          rw [List.length_take]; exact Nat.lt_min.mpr ⟨hklt, by simpa [Slice.length] using hktab⟩
        rw [List.drop_eq_getElem_cons hlenT, List.getElem_take, hrv]
      let acc : Option (U8 × U128) := if found then some (bestLen, bestGw) else none
      have hcond : (((r.expires_at > now) && (r.prefix_len <= 128#u8)) && (r.gateway != 0#u128)) = true ↔
          (now.val < r.expires_at.val ∧ r.prefix_len.val ≤ 128 ∧ r.gateway ≠ 0#u128) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨by scalar_tac, by scalar_tac, h3⟩,
               fun ⟨h1, h2, h3⟩ => ⟨⟨by scalar_tac, by scalar_tac⟩, h3⟩⟩
      by_cases hc : (((r.expires_at > now) && (r.prefix_len <= 128#u8)) && (r.gateway != 0#u128)) = true
      · obtain ⟨hexp, hplen, hgwne⟩ := hcond.mp hc
        obtain ⟨mask, hmaskRun, hmaskBv⟩ := ok_of_spec (mask6_spec r.prefix_len)
        have heq_iff : (r.«prefix» &&& mask) = (dst &&& mask) ↔
            (r.«prefix».bv &&& mask6Of r.prefix_len.val) = (dst.bv &&& mask6Of r.prefix_len.val) := by
          have h1 : (r.«prefix» &&& mask).bv = r.«prefix».bv &&& mask6Of r.prefix_len.val := by
            rw [← hmaskBv]; rfl
          have h2 : (dst &&& mask).bv = dst.bv &&& mask6Of r.prefix_len.val := by
            rw [← hmaskBv]; rfl
          rw [← h1, ← h2]
          exact ⟨fun h => congrArg UScalar.bv h, fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
        by_cases hmeq : (r.«prefix» &&& mask) = (dst &&& mask)
        · have hmatch : route6MatchesAt now dst r = true := by
            unfold route6MatchesAt; simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨⟨hexp, hplen⟩, hgwne⟩, heq_iff.mp hmeq⟩
          by_cases hbetter : ((¬ found) || (r.prefix_len > bestLen)) = true
          · have hstep : selectRoute6Step now dst acc r = some (r.prefix_len, r.gateway) := by
              unfold selectRoute6Step; simp only [hmatch, ↓reduceIte]
              cases found with
              | false => rfl
              | true =>
                simp only [acc, ↓reduceIte]
                have hgt : bestLen.val < r.prefix_len.val := by
                  simp only [Bool.or_eq_true, decide_eq_true_eq] at hbetter
                  rcases hbetter with hnf | hgt'
                  · exact absurd trivial hnf
                  · exact hgt'
                simp only [hgt, ↓reduceIte]
            have hrec := ih k1 true r.prefix_len r.gateway (by omega) (by omega)
            dsimp only at hrec; simp only [↓reduceIte] at hrec
            rw [routes.lookup6_loop]
            simp only [hlt, ↓reduceIte, hr, hc, hmaskRun, hmeq, hbetter, hk1, lift, bind_ok,
              uncurry_apply_pair]
            rw [hdrop, List.foldl_cons, hstep]
            obtain ⟨⟨_, gw⟩, hsome⟩ := foldl_selectRoute6Step_some now dst
              ((table.val.take limit.val).drop k1.val) (r.prefix_len, r.gateway)
            rw [hsome] at hrec ⊢; exact hrec
          · have hft : found = true := by cases found with | false => simp at hbetter | true => rfl
            have hnotlt : ¬ (bestLen.val < r.prefix_len.val) := by
              subst hft; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbetter
              intro h; exact hbetter.2 (by scalar_tac)
            have hstep : selectRoute6Step now dst acc r = acc := by
              unfold selectRoute6Step; simp only [hmatch, ↓reduceIte, acc, hft, ↓reduceIte, hnotlt]
            have hrec := ih k1 found bestLen bestGw (by omega) (by omega)
            rw [routes.lookup6_loop]
            simp only [hlt, ↓reduceIte, hr, hc, hmaskRun, hmeq, hbetter, Bool.false_eq_true, hk1,
              lift, bind_ok, uncurry_apply_pair]
            dsimp only at hrec ⊢; rw [hdrop, List.foldl_cons, hstep]; exact hrec
        · have hnomatch : route6MatchesAt now dst r = false := by
            unfold route6MatchesAt
            have hneq : ¬ ((r.«prefix».bv &&& mask6Of r.prefix_len.val) =
                (dst.bv &&& mask6Of r.prefix_len.val)) := fun h => hmeq (heq_iff.mpr h)
            simp [hneq]
          have hstep : selectRoute6Step now dst acc r = acc := by
            unfold selectRoute6Step; simp only [hnomatch, Bool.false_eq_true, ↓reduceIte]
          have hrec := ih k1 found bestLen bestGw (by omega) (by omega)
          rw [routes.lookup6_loop]
          simp only [hlt, ↓reduceIte, hr, hc, hmaskRun, hmeq, hk1, lift, bind_ok, uncurry_apply_pair]
          dsimp only at hrec ⊢; rw [hdrop, List.foldl_cons, hstep]; exact hrec
      · have hnomatch : route6MatchesAt now dst r = false := by
          cases hrm : route6MatchesAt now dst r with
          | false => rfl
          | true =>
            exfalso; unfold route6MatchesAt at hrm
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hrm
            exact hc (hcond.mpr ⟨hrm.1.1.1, hrm.1.1.2, hrm.1.2⟩)
        have hstep : selectRoute6Step now dst acc r = acc := by
          unfold selectRoute6Step; simp only [hnomatch, Bool.false_eq_true, ↓reduceIte]
        have hrec := ih k1 found bestLen bestGw (by omega) (by omega)
        rw [routes.lookup6_loop]
        simp only [hlt, ↓reduceIte, hr, hc, Bool.false_eq_true, hk1, bind_ok, uncurry_apply_pair]
        dsimp only at hrec ⊢; rw [hdrop, List.foldl_cons, hstep]; exact hrec
    · have hdrop : (table.val.take limit.val).drop k.val = [] := by
        have : ¬ k.val < limit.val := hlt; rw [List.drop_eq_nil_iff, List.length_take]; omega
      rw [routes.lookup6_loop]; simp only [hlt, ↓reduceIte, hdrop, List.foldl_nil]; cases found <;> rfl

theorem lookup6_eq_selectRoute6 (table : Slice routes.Route6) (len : Usize) (dst : U128) (now : U64) :
    routes.lookup6 table len dst now = ok (selectRoute6 (table.val.take len.val) dst now) := by
  unfold routes.lookup6 selectRoute6; dsimp only
  let lim : Usize := if len < Slice.len table then len else Slice.len table
  have hlim_le : lim.val ≤ table.length := by dsimp only [lim]; split_ifs with h <;> [scalar_tac; exact le_refl _]
  have htake_eq : table.val.take lim.val = table.val.take len.val := by
    dsimp only [lim]; split_ifs with h
    · rfl
    · have hge : table.val.length ≤ len.val := by
        have : table.length ≤ len.val := by scalar_tac
        simpa [Slice.length] using this
      show table.val.take table.val.length = table.val.take len.val
      rw [List.take_length, List.take_of_length_le hge]
  have hlim_eq : (if len < Slice.len table then ok len else ok (Slice.len table)) = ok lim := by dsimp only [lim]; split_ifs <;> rfl
  rw [hlim_eq, bind_ok]
  have hloop := lookup6_loop_eq_fold table dst now lim hlim_le lim.val 0#usize false 0#u8 0#u128 (by simp) (Nat.zero_le _)
  dsimp only at hloop
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero, Bool.false_eq_true, ↓reduceIte, htake_eq] at hloop
  rw [hloop]
  cases (table.val.take len.val).foldl (selectRoute6Step now dst) none with
  | none => simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  | some p => simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, Option.map_some]

/-- `selectRoute6` satisfies the RFC longest-prefix specification `LongestPrefixRoute6`. -/
theorem selectRoute6_longest_prefix (table : Slice routes.Route6) (len : Usize)
    (dst : U128) (now : U64) :
    LongestPrefixRoute6
      ((table.val.take len.val).map fun r =>
        ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
      dst.bv now.val ((selectRoute6 (table.val.take len.val) dst now).map UScalar.bv) := by
  obtain ⟨res, hrun, hlong⟩ := IpLayerRoutes.lookup6_rfc table len dst now
  have hEq : res = selectRoute6 (table.val.take len.val) dst now :=
    Result.ok_injective (hrun.symm.trans (lookup6_eq_selectRoute6 table len dst now))
  rwa [hEq] at hlong

end RouteSelection

section StaticRevalidation

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

private theorem next_hop6_loop_select_eq
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (addressLen routeLen : Usize) (r6 : R6)
    (addresses : Slice Cidr6) (table : Slice routes.Route6)
    (addressBound : addressLen.val ≤ addresses.length)
    (readTable : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref r6 = ok table)
    (dst : U128) (now : U64) (cursor : Usize) :
    Host.next_hop6_at_loop mem c addressLen routeLen r6 dst now addresses cursor =
      Host.next_hop6_at_loop mem
        { c with gateway6 := (selectRoute6 (table.val.take routeLen.val) dst now).getD c.gateway6 }
        addressLen 0#usize r6 dst now addresses cursor := by
  conv_lhs => rw [Host.next_hop6_at_loop]
  conv_rhs => rw [Host.next_hop6_at_loop]
  by_cases inside : cursor < addressLen
  · have indexBound : cursor.val < addresses.length := by scalar_tac
    obtain ⟨cidr, read, _⟩ := ok_of_spec (Slice.index_usize_spec addresses cursor indexBound)
    obtain ⟨mask, maskOk, _⟩ := ok_of_spec (mask6_spec cidr.«prefix»)
    simp only [inside, ↓reduceIte, read, maskOk, bind_ok, lift]
    split
    · rfl
    · obtain ⟨next, increment, _⟩ := ok_of_spec
        (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
      simp only [increment, bind_ok]
      exact next_hop6_loop_select_eq mem c addressLen routeLen r6 addresses table addressBound
        readTable dst now next
  · have noRoutes : ¬ (0#usize > 0#usize) := by scalar_tac
    simp only [inside, noRoutes, ↓reduceIte]
    by_cases hasRoutes : routeLen > 0#usize
    · simp only [hasRoutes, ↓reduceIte, readTable, lookup6_eq_selectRoute6, bind_ok]
      cases hsel : selectRoute6 (table.val.take routeLen.val) dst now with
      | none => rfl
      | some gw => simp only [Option.getD_some, selectRoute6_nonzero _ _ _ hsel, ↓reduceIte]
    · have empty : routeLen.val = 0 := by scalar_tac
      simp only [hasRoutes, ↓reduceIte, empty, List.take_zero, selectRoute6_nil, Option.getD_none]
termination_by addressLen.val - cursor.val
decreasing_by scalar_tac

/-- Exact deterministic native `Host.next_hop6_at` with an arbitrary installed
IPv6 static-route table. -/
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
        ((selectRoute6 (table.val.take host.routes6_len.val) dst now).getD host.config.gateway6)
        (addresses.val.take host.v6_len.val) dst).map
          (fun gateway => .V6 (core.num.U128.to_be_bytes gateway))) := by
  let gw := (selectRoute6 (table.val.take host.routes6_len.val) dst now).getD host.config.gateway6
  let model := { host with config := { host.config with gateway6 := gw }, routes6_len := 0#usize }
  have same : Host.next_hop6_at mem host dst now = Host.next_hop6_at mem model dst now := by
    simp only [Host.next_hop6_at, model, readAddresses, bind_ok]
    congr 1; funext multicast; split
    · rfl
    · congr 1; funext linkLocal; split
      · rfl
      · exact next_hop6_loop_select_eq mem host.config host.v6_len host.routes6_len host.routes6
          addresses table addressBound readTable dst now 0#usize
  rw [same]
  obtain ⟨res, hrun, heq⟩ :=
    ok_of_spec (next_hop6_at_spec mem model addresses readAddresses addressBound rfl dst now)
  rw [hrun, heq]

/-- Generalized per-frame revalidation against installed IPv6 addresses,
ordered static IPv6 routes, `effectiveNow`, and fallback `gateway`. -/
def revalidate_frame6_static (gateway : U128) (addresses : List Cidr6)
    (rs : List routes.Route6) (effectiveNow : U64)
    (packet : StackBoundary.Frame) : Option StackBoundary.Frame :=
  if packet.nextHop.length = 4 then some packet
  else if 40 ≤ packet.bytes.length ∧ v6Version packet.bytes = 6 then
    let source : U128 := ⟨BitVec.ofNat 128 (v6Src packet.bytes)⟩
    let destination : U128 := ⟨BitVec.ofNat 128 (v6Dst packet.bytes)⟩
    if (source = 0#u128 ∧ destination = mld.ALL_MLDV2_ROUTERS) ∨
        addresses.any (fun address => decide (address.address = source)) = true then
      let effectiveGateway := (selectRoute6 rs destination effectiveNow).getD gateway
      (hop6Of effectiveGateway addresses destination).map fun hop =>
        { packet with nextHop := natBytes 16 hop.val }
    else none
  else none

theorem revalidate_frame6_static_ipv4 (gateway : U128) (addresses : List Cidr6)
    (rs : List routes.Route6) (now : U64) (packet : StackBoundary.Frame)
    (hv4 : packet.nextHop.length = 4) :
    revalidate_frame6_static gateway addresses rs now packet = some packet := by
  simp only [revalidate_frame6_static, hv4, ↓reduceIte]

theorem revalidate_frame6_static_bytes (gateway : U128) (addresses : List Cidr6)
    (rs : List routes.Route6) (now : U64) (packet out : StackBoundary.Frame)
    (h : revalidate_frame6_static gateway addresses rs now packet = some out) :
    out.bytes = packet.bytes := by
  unfold revalidate_frame6_static at h; dsimp only at h
  split at h
  · cases h; rfl
  · split at h
    · split at h
      · cases hhop : hop6Of ((selectRoute6 rs ⟨BitVec.ofNat 128 (v6Dst packet.bytes)⟩ now).getD gateway)
            addresses ⟨BitVec.ofNat 128 (v6Dst packet.bytes)⟩ with
        | none => simp only [hhop, Option.map_none, reduceCtorEq] at h
        | some hop => simp only [hhop, Option.map_some, Option.some.injEq] at h; rw [← h]
      · cases h
    · cases h

theorem revalidate_frame6_static_eq_when_no_routes (gateway : U128) (addresses : List Cidr6)
    (now : U64) (packet : StackBoundary.Frame) :
    revalidate_frame6_static gateway addresses [] now packet =
      revalidate_frame6 gateway addresses packet := by
  simp only [revalidate_frame6_static, revalidate_frame6, selectRoute6_nil, Option.getD_none]

private theorem all_mldv2_routers_multicast : mld.ALL_MLDV2_ROUTERS.val / 2 ^ 120 = 255 := by
  unfold mld.ALL_MLDV2_ROUTERS; change 338963523518870617245727861364146307094 / 2 ^ 120 = 255; norm_num

/-- When `addresses = []` (as in `Ip.configure6`), the only surviving IPv6
frame is unspecified-source MLDv2 multicast `ALL_MLDV2_ROUTERS`, whose
multicast delivery outranks both static IPv6 routes and `gateway6`. -/
theorem revalidate_frame6_static_eq_when_no_addrs (gateway : U128)
    (rs : List routes.Route6) (now : U64) (packet : StackBoundary.Frame) :
    revalidate_frame6_static gateway [] rs now packet = revalidate_frame6 gateway [] packet := by
  unfold revalidate_frame6_static revalidate_frame6; split
  · rfl
  · split
    · simp only [List.any_nil, Bool.false_eq_true, or_false]; split
      · rename_i hMld
        have hMult : (⟨BitVec.ofNat 128 (v6Dst packet.bytes)⟩ : U128).val / 2 ^ 120 = 255 := by
          rw [hMld.2]; exact all_mldv2_routers_multicast
        simp only [hop6Of, hMult, true_or, ↓reduceIte]
      · rfl
    · rfl

private theorem revalidated_owed_hop_static_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addresses : Slice Cidr6) (table : Slice routes.Route6)
    (addressRead : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok addresses)
    (addressFits : host.v6_len.val ≤ addresses.length)
    (tableRead : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6 = ok table)
    (place : Usize) (old : fictionet_core.addresses.Address) (now : U64)
    (packet : Slice U8) (decoded : Option fictionet_proto_ip.ipv6.Fixed)
    (read : icmp.Icmp.message_bytes mem host.icmp place = ok packet)
    (parse : fictionet_proto_ip.ipv6.fixed packet = ok decoded) :
    Host.revalidated_owed_hop mem host place old now =
      ok (match old with
      | .V4 octets => some (.V4 octets)
      | .V6 _ => decoded.bind fun header =>
        if (header.source = 0#u128 ∧ header.destination = mld.ALL_MLDV2_ROUTERS) ∨
            ((addresses.val.take host.v6_len.val).any (fun c => decide (c.address = header.source))) = true
        then (hop6Of
            ((selectRoute6 (table.val.take host.routes6_len.val) header.destination now).getD
              host.config.gateway6)
            (addresses.val.take host.v6_len.val) header.destination).map
          (fun hop => .V6 (core.num.U128.to_be_bytes hop))
        else none) := by
  unfold Host.revalidated_owed_hop
  cases old with
  | V4 octets => simp only [bind_ok, ↓reduceIte]
  | V6 octets =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, read, parse]
    cases decoded with
    | none => simp only [Option.bind_none]
    | some header =>
      simp only [Option.bind_some]
      by_cases unspecified : header.source = 0#u128 ∧ header.destination = mld.ALL_MLDV2_ROUTERS
      · rw [ite_eq_left (Or.inl unspecified)]
        have special : (if header.source = 0#u128
            then ok (header.destination = mld.ALL_MLDV2_ROUTERS) else ok false : Result Bool) = ok true := by
          simp [unspecified.1, unspecified.2]
        rw [special, bind_ok]; simp only [↓reduceIte]
        exact next_hop6_at_static_exact mem host addresses table addressRead addressFits tableRead
          header.destination now
      · have ordinary : (if header.source = 0#u128
          then ok (header.destination = mld.ALL_MLDV2_ROUTERS) else ok false : Result Bool) = ok false := by
          by_cases zero : header.source = 0#u128
          · have notMld : header.destination ≠ mld.ALL_MLDV2_ROUTERS := fun d => unspecified ⟨zero, d⟩
            simp [zero, notMld]
          · simp [zero]
        rw [ordinary, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte, unspecified, false_or]
        obtain ⟨held, heldRun, heldExact⟩ :=
          ok_of_spec (holds6_spec mem host addresses addressRead addressFits header.source)
        rw [heldRun, bind_ok, ← heldExact]
        cases held with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]
        | true =>
          simp only [↓reduceIte]
          exact next_hop6_at_static_exact mem host addresses table addressRead addressFits tableRead
            header.destination now

/-- Exact per-frame native `Host.revalidated_owed_hop` specification without
requiring `host.routes6_len = 0`. -/
theorem revalidated_frame6_static_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addresses : Slice Cidr6) (table : Slice routes.Route6)
    (addressRead : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok addresses)
    (addressFits : host.v6_len.val ≤ addresses.length)
    (tableRead : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6 = ok table)
    (ms : Slice icmp.Message) (bs : Slice U8)
    (hms : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref host.icmp.queue = ok ms)
    (hbs : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref host.icmp.bytes = ok bs)
    (messageRoom : host.icmp.count.val ≤ ms.length)
    (byteRoom : host.icmp.count.val * host.icmp.size.val ≤ bs.length)
    (arenaBound : host.icmp.count.val * host.icmp.size.val ≤ Usize.max)
    (slot : Usize) (active : slot.val < host.icmp.count.val) (message : icmp.Message)
    (metadata : ms.val[slot.val]? = some message) (size : message.len.val ≤ host.icmp.size.val)
    (now : U64) : ∃ chosen,
      Host.revalidated_owed_hop mem host slot message.hop now = ok chosen ∧
      let packet := frameAt message bs host.icmp.size.val slot.val
      chosen.map (fun hop => { packet with nextHop := addrOf hop }) =
        revalidate_frame6_static host.config.gateway6 (addresses.val.take host.v6_len.val)
          (table.val.take host.routes6_len.val) now packet := by
  let packet := frameAt message bs host.icmp.size.val slot.val
  have nextHop : packet.nextHop = addrOf message.hop := rfl
  cases family : message.hop with
  | V4 octets =>
    have length : packet.nextHop.length = 4 := by
      rw [nextHop, family]; simp only [addrOf, wire_length, octets.property]; rfl
    refine ⟨some (.V4 octets), ?_, ?_⟩
    · simp only [Host.revalidated_owed_hop, bind_ok, ↓reduceIte]
    · change (some { packet with nextHop := addrOf (.V4 octets) }) =
        revalidate_frame6_static _ _ _ _ packet
      simp only [revalidate_frame6_static, length, ↓reduceIte]
      have same : addrOf (.V4 octets) = packet.nextHop := by rw [nextHop, family]
      rw [same]
  | V6 octets =>
    have length : packet.nextHop.length ≠ 4 := by
      rw [nextHop, family]; simp only [addrOf, wire_length, octets.property]; decide
    obtain ⟨saved, read, payload⟩ := message_bytes_spec mem host.icmp ms bs hms hbs
      messageRoom byteRoom arenaBound slot active message metadata size
    let cfg : Ipv6Config := ⟨fun _ => false, fun _ => true, fun _ => 0⟩
    obtain ⟨decoded, parse, parsed⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read cfg saved)
    have run := revalidated_owed_hop_static_spec mem host addresses table addressRead addressFits
      tableRead slot (.V6 octets) now saved decoded read parse
    refine ⟨_, run, ?_⟩
    change Option.map (fun hop => { packet with nextHop := addrOf hop }) _ = revalidate_frame6_static _ _ _ _ packet
    simp only [revalidate_frame6_static, length, ↓reduceIte]
    have parsedPayload : (saved.val.map fun x => ⟨x.bv⟩) = packet.bytes := payload
    rw [parsedPayload] at parsed
    cases decoded with
    | none =>
      have invalid : ¬ (40 ≤ packet.bytes.length ∧ v6Version packet.bytes = 6) := by
        rintro ⟨enough, version⟩; rcases parsed with ⟨short, _⟩ | ⟨_, wrong⟩
        · exact (Nat.not_lt_of_ge enough) short
        · exact wrong.2 version
      simp only [invalid, ↓reduceIte, Option.bind_none, Option.map_none]
    | some header =>
      obtain ⟨enough, version, _, _, _, source, destination⟩ := parsed
      have sourceEq : (⟨BitVec.ofNat 128 (v6Src packet.bytes)⟩ : U128) = header.source := by rw [← source, U128.BitVec_ofNat_val]
      have destinationEq : (⟨BitVec.ofNat 128 (v6Dst packet.bytes)⟩ : U128) = header.destination := by rw [← destination, U128.BitVec_ofNat_val]
      simp only [Option.bind_some, enough, version, true_and, ↓reduceIte, sourceEq, destinationEq]
      split
      · cases route : hop6Of ((selectRoute6 (table.val.take host.routes6_len.val) header.destination now).getD host.config.gateway6)
            (addresses.val.take host.v6_len.val) header.destination with
        | none => simp only [Option.map_none]
        | some hop => simp only [Option.map_some, (addrOf_v6 hop).2]
      · simp only [Option.map_none]

/-- Postcondition for `Host.revalidate_owed6_loop` with arbitrary installed IPv6 static routes. -/
structure RevalidateLoopStaticPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addresses : Slice Cidr6) (table : Slice routes.Route6) (now : U64)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (pre unread : List StackBoundary.Frame)
    (kept index : Usize) (metadata : Ms) (bytes : Mb) (len : Usize) : Prop where
  run : revalidateLoop mem host now kept index =
          ok (metadata, bytes, host.icmp.count, host.icmp.size, host.icmp.start, len)
  owes : Owes mem { host.icmp with queue := metadata, bytes := bytes, len := len }
          (pre ++ unread.filterMap (revalidate_frame6_static host.config.gateway6
            (addresses.val.take host.v6_len.val) (table.val.take host.routes6_len.val) now))

/-- Strong-induction specification of `Host.revalidate_owed6_loop` without `routes6_len = 0`. -/
theorem revalidate_loop_static_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (addresses : Slice Cidr6) (table : Slice routes.Route6) (now : U64) :
    ∀ (remaining : Nat) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
      (pre unread : List StackBoundary.Frame) (kept index : Usize),
      host.icmp.len.val - index.val ≤ remaining →
      kept.val = pre.length → Part mem host.icmp index.val pre unread →
      host.icmp.count.val + host.icmp.count.val ≤ Usize.max →
      mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok addresses →
      host.v6_len.val ≤ addresses.length →
      mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6 = ok table →
      ∃ (metadata : Ms) (bytes : Mb) (len : Usize),
        RevalidateLoopStaticPost mem addresses table now host pre unread kept index metadata bytes len := by
  intro remaining; induction remaining using Nat.strong_induction_on with
  | h remaining ih =>
    intro host pre unread kept index fuel keptLength part countBound addressRead addressFits tableRead
    obtain ⟨ms, bs, hms, hbs, messageRoom, byteRoom, slotsPre, slotsUnread⟩ := part.arenas
    have positive := part.count_pos; have start := part.start_lt; have lenLe := part.len_le
    have arenaBound := part.arena_bound; have size := part.size_le_u32; have keptLe := part.pre_le
    have cursorEnd := part.cursor_end
    by_cases active : index < host.icmp.len
    · have activeNat : index.val < host.icmp.len.val := active
      cases unread with
      | nil => simp at cursorEnd; omega
      | cons packet post =>
        simp only [List.length_cons] at cursorEnd
        obtain ⟨sourceSlot, sourceRun, source⟩ := place_spec mem host.icmp index start (by omega) countBound
        obtain ⟨message, metadata, fits, packetEq⟩ := slotsUnread 0 (by simp)
        simp only [List.getElem_cons_zero, Nat.add_zero] at metadata packetEq; rw [← source] at metadata packetEq
        have sourceFits : sourceSlot.val < host.icmp.count.val := by rw [source]; exact Nat.mod_lt _ positive
        have indexFits : sourceSlot.val < ms.val.length := by simp only [Slice.length] at messageRoom; omega
        obtain ⟨m, read, stored⟩ := ok_of_spec (Slice.index_usize_spec ms sourceSlot (by omega))
        have readMessage : Slice.index_usize ms sourceSlot = ok message := by
          rw [List.getElem?_eq_getElem indexFits, Option.some.injEq] at metadata
          exact read.trans (congrArg ok (stored.trans metadata))
        obtain ⟨hop, choose, mapped⟩ := revalidated_frame6_static_spec mem host addresses table
          addressRead addressFits tableRead ms bs hms hbs messageRoom byteRoom arenaBound
          sourceSlot sourceFits message metadata fits now
        rw [← packetEq] at mapped
        obtain ⟨next, nextRun, nextValue⟩ := ok_of_spec (UScalar.add_spec (x := index) (y := 1#usize)
          (by have one : (1#usize).val = 1 := rfl; rw [UScalar.max_USize_eq]; omega))
        have nextCursor : next.val = index.val + 1 := nextValue
        have nextFuel : host.icmp.len.val - next.val < remaining := by omega
        cases hop with
        | none =>
          have after : Part mem host.icmp next.val pre post := by
            refine ⟨positive, start, lenLe, arenaBound, size, by omega, by omega,
              ⟨ms, bs, ⟨hms, hbs, messageRoom, byteRoom, slotsPre, ?_⟩⟩⟩
            intro j inside; obtain ⟨m, read, fits, frame⟩ := slotsUnread (j + 1) (by simp; omega)
            rw [nextCursor, show index.val + 1 + j = index.val + (j + 1) by omega]
            exact ⟨m, read, fits, by simpa using frame⟩
          obtain ⟨updated, payload, count, hloopPost⟩ := ih _ nextFuel host pre post kept next
            (Nat.le_refl _) keptLength after countBound addressRead addressFits tableRead
          refine ⟨updated, payload, count, { run := ?_, owes := ?_ }⟩
          · unfold revalidateLoop; rw [Host.revalidate_owed6_loop]
            simp only [active, ↓reduceIte, sourceRun, bind_ok, hms, readMessage, choose, nextRun]; exact hloopPost.run
          · simpa only [List.filterMap_cons, ← mapped, Option.map_none] using hloopPost.owes
        | some nextHop =>
          let retained := { packet with nextHop := addrOf nextHop }
          obtain ⟨targetSlot, targetRun, target⟩ := place_spec mem host.icmp kept start (by omega) countBound
          have before : Part mem host.icmp index.val pre (packet :: post) :=
            ⟨positive, start, lenLe, arenaBound, size, keptLe, by simpa using cursorEnd,
              ⟨ms, bs, ⟨hms, hbs, messageRoom, byteRoom, slotsPre, slotsUnread⟩⟩⟩
          obtain ⟨moved, payload, moveRun, movedPart⟩ := compact_front_spec mem laws host.icmp
            pre packet post kept index sourceSlot targetSlot keptLength before source target
          let afterMove : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { host.icmp with queue := moved, bytes := payload }
          have targetPrefix : targetSlot.val = (afterMove.start.val + pre.length) % afterMove.count.val := by
            simpa only [afterMove, keptLength] using target
          obtain ⟨updated, writeRun, partAfter⟩ := part_write_last_hop_spec mem laws afterMove
            (index.val + 1) pre packet post movedPart targetSlot targetPrefix nextHop
          let after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { host with icmp := { afterMove with queue := updated } }
          obtain ⟨keptNext, keptRun, keptValue⟩ := ok_of_spec (UScalar.add_spec (x := kept) (y := 1#usize)
            (by have one : (1#usize).val = 1 := rfl; rw [UScalar.max_USize_eq]; omega))
          have keptNextLength : keptNext.val = (pre ++ [retained]).length := by simp; omega
          have nextPart : Part mem after.icmp next.val (pre ++ [retained]) post := by
            change Part mem { afterMove with queue := updated } next.val (pre ++ [retained]) post; rw [nextCursor]; exact partAfter
          obtain ⟨updatedMeta, octets, len, hloopPost⟩ := ih _ nextFuel after (pre ++ [retained]) post
            keptNext next (Nat.le_refl _) keptNextLength nextPart countBound addressRead addressFits tableRead
          refine ⟨updatedMeta, octets, len, { run := ?_, owes := ?_ }⟩
          · unfold revalidateLoop; rw [Host.revalidate_owed6_loop]
            simp only [active, ↓reduceIte, sourceRun, bind_ok, hms, readMessage, choose, targetRun, moveRun, keptRun, nextRun]
            obtain ⟨arena, _, harenas⟩ := movedPart.arenas
            have targetFits : targetSlot.val < arena.length := by
              rw [target]; exact lt_of_lt_of_le (Nat.mod_lt _ positive) harenas.message_room
            obtain ⟨writeArena, writable, _⟩ := laws.mutM moved arena harenas.messages_ref
            obtain ⟨⟨stored, writePlace⟩, positioned, _, _⟩ := ok_of_spec (Slice.index_mut_usize_spec arena targetSlot targetFits)
            simp only [afterMove, writable, positioned, bind_ok, uncurry_apply_pair, Result.ok.injEq] at writeRun
            simp only [writable, positioned, bind_ok, uncurry_apply_pair, writeRun]; exact hloopPost.run
          · simpa only [List.filterMap_cons, ← mapped, Option.map_some, List.append_assoc, List.singleton_append, retained] using hloopPost.owes
    · have empty : unread = [] := by
        apply List.eq_nil_of_length_eq_zero; have beyond : host.icmp.len.val ≤ index.val := Nat.le_of_not_gt active; omega
      subst unread
      refine ⟨host.icmp.queue, host.icmp.bytes, kept, { run := ?_, owes := ?_ }⟩
      · unfold revalidateLoop; rw [Host.revalidate_owed6_loop]; simp only [active, ↓reduceIte]
      · simp only [List.filterMap_nil, List.append_nil]
        exact ⟨positive, start, by show kept.val ≤ host.icmp.count.val; omega, arenaBound, size,
          keptLength.symm, ms, bs, hms, hbs, messageRoom, byteRoom, slotsPre⟩

/-- Exact postcondition of `Host.revalidate_owed6` with arbitrary installed
IPv6 static routes: only `host.icmp` changes (`icmp_only`), ring geometry is
preserved, and `updated.icmp` owes the exact ordered FIFO at `max(now, host.now)`. -/
structure RevalidatedOwed6Static
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (addresses : Slice Cidr6) (table : Slice routes.Route6)
    (fs : List StackBoundary.Frame) (updated : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  revalidate_eq : Host.revalidate_owed6 mem host now = ok updated
  icmp_only : updated = { host with icmp := updated.icmp }
  count_eq : updated.icmp.count = host.icmp.count
  size_eq : updated.icmp.size = host.icmp.size
  start_eq : updated.icmp.start = host.icmp.start
  owes : Owes mem updated.icmp
    (fs.filterMap (revalidate_frame6_static host.config.gateway6
      (addresses.val.take host.v6_len.val) (table.val.take host.routes6_len.val)
      (core.cmp.impls.OrdU64.max now host.now)))

/-- Exact native `Host.revalidate_owed6` theorem under the existing storage and
bounds assumptions, without requiring `host.routes6_len = 0`. -/
theorem revalidate_owed6_static_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (addresses : Slice Cidr6) (table : Slice routes.Route6)
    (addressRead : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok addresses)
    (addressFits : host.v6_len.val ≤ addresses.length)
    (tableRead : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6 = ok table)
    (fs : List StackBoundary.Frame) (owed : Owes mem host.icmp fs)
    (countBound : host.icmp.count.val + host.icmp.count.val ≤ Usize.max) :
    ∃ (updated : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6),
      RevalidatedOwed6Static mem host now addresses table fs updated := by
  obtain ⟨ms, bs, arenas⟩ := owed.slices
  have initial : Part mem host.icmp (0#usize).val [] fs :=
    ⟨owed.count_pos, owed.start_lt, owed.len_le, owed.arena_bound, owed.size_le, by simp,
      by simpa using owed.frames_len,
      ⟨ms, bs, ⟨arenas.queue_ref, arenas.bytes_ref, arenas.message_room, arenas.byte_room,
        fun _ inside => by simp at inside, fun j inside => by simpa using arenas.slots j inside⟩⟩⟩
  let effectiveNow := core.cmp.impls.OrdU64.max now host.now
  obtain ⟨metadata, bytes, kept, hloopPost⟩ := revalidate_loop_static_spec mem laws
    addresses table effectiveNow host.icmp.len.val host [] fs 0#usize 0#usize
    (by simp) (by simp) initial countBound addressRead addressFits tableRead
  refine ⟨{ host with icmp := { host.icmp with queue := metadata, bytes := bytes, len := kept } },
    { revalidate_eq := ?_, icmp_only := rfl, count_eq := rfl, size_eq := rfl, start_eq := rfl,
      owes := ?_ }⟩
  · unfold Host.revalidate_owed6; simp only [lift, bind_ok]
    have hrun := hloopPost.run; unfold revalidateLoop at hrun; rw [hrun]
    simp only [bind_ok, uncurry_apply_pair]
  · simpa only [List.nil_append] using hloopPost.owes

end StaticRevalidation

#print axioms selectRoute6_nil
#print axioms selectRoute6_nonzero
#print axioms selectRoute6_expired_cons
#print axioms selectRoute6_tie_first_wins
#print axioms lookup6_eq_selectRoute6
#print axioms selectRoute6_longest_prefix
#print axioms next_hop6_at_static_exact
#print axioms revalidate_frame6_static_ipv4
#print axioms revalidate_frame6_static_bytes
#print axioms revalidate_frame6_static_eq_when_no_routes
#print axioms revalidate_frame6_static_eq_when_no_addrs
#print axioms revalidated_frame6_static_spec
#print axioms revalidate_loop_static_spec
#print axioms revalidate_owed6_static_spec

end StackGlue.Poll
