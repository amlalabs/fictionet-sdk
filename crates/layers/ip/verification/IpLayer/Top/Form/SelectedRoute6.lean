import IpLayer.Lemmas.Host.StaticRouteSelection
import IpLayer.Top.Form.SelectRoute

/-! # The static IPv6 route IP selects, and the next hop it gives

`lookup6_eq_selectRoute6`: `routes.lookup6` gives `selectRoute6`, which is the longest matching prefix of RFC 1122
and RFC 4861 (`selectRoute6_longest_prefix`). `next_hop6_at_static_exact`: the next hop with any routes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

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
        ((selectRoute6 (table.val.take host.routes6_len.val) dst now).getD host.config.gateway6)
        ⟨addresses.val.take host.v6_len.val, configuredCidrs host.six⟩ dst).map
          (fun gateway => .V6 (core.num.U128.to_be_bytes gateway))) := by
  let gw := (selectRoute6 (table.val.take host.routes6_len.val) dst now).getD host.config.gateway6
  let model := { host with config := { host.config with gateway6 := gw }, routes6_len := 0#usize }
  have same : Host.next_hop6_at mem host dst now = Host.next_hop6_at mem model dst now := by
    simp only [Host.next_hop6_at, model, readAddresses, bind_ok]
    congr 1; funext multicast; split
    · rfl
    · congr 1; funext linkLocal; split
      · rfl
      · congr 1; funext near; split
        · rfl
        · exact next_hop6_loop_static_eq mem host.config host.v6_len host.routes6_len host.routes6
            addresses table addressBound readTable dst now _ (lookup6_eq_selectRoute6 table host.routes6_len dst now)
            (fun none => by rw [none, List.take_zero, selectRoute6_nil])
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
