import RouterProofs.Contained.Ways.RouteForV4

/-! # IPv6 longest-prefix lookup and top-level `Table::route_for` specification

Proves the exact IPv6 lookup specification and combines IPv4 and IPv6 into
`table_route_for_spec` against `RouterAccept.View.Longest` (including
first-of-equals tie-breaking in the caller's original order `v.routes`). -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Contained.Ways

section RouteForV6Specs

variable {Ports RouteStore D R : Type}
  {portRoom : room.Room Ports (interface.Port D)}
  {portsIn : Ports → List (interface.Port D)}
  {routeRoom : room.Room RouteStore RouteBy}
  {routesIn : RouteStore → List RouteBy}
  {v : View R}

private theorem v6_key_lt_spec (e : RouteBy) (len : U8) (mask target : U128)
    (hv6 : Routes.isV4Addr e.2.cidr.address = false)
    (hmask : mask.bv = IpLayerHost.mask6Of len.val) :
    table.v6_key_lt e.2.cidr len mask target =
      ok (decide (routeKeyLtNat (Routes.entryKey e) (1, len.val, target.val))) := by
  unfold table.v6_key_lt
  simp only [CidrFacts.length_eq, bind_ok]
  cases ha : e.2.cidr.address with
  | V4 _ => rw [ha] at hv6; cases hv6
  | V6 b =>
    by_cases hlen : e.2.cidr.length = len
    · simp only [hlen, ↓reduceIte, CidrFacts.address_eq, ha, lift, bind_ok, ok.injEq]
      have hbv : ((core.num.U128.from_be_bytes b) &&& mask).val =
          ((core.num.U128.from_be_bytes b).bv &&& IpLayerHost.mask6Of len.val).toNat := by
        change ((core.num.U128.from_be_bytes b).bv &&& mask.bv).toNat = _; rw [hmask]
      change decide (((core.num.U128.from_be_bytes b) &&& mask).val < target.val) = _
      rw [hbv]
      unfold routeKeyLtNat Routes.entryKey Routes.routeKey
      simp only [ha, hlen, Nat.lt_irrefl, false_or, true_and]
    · simp only [hlen, ↓reduceIte, ok.injEq]
      have hne : e.2.cidr.length.val ≠ len.val := fun h => hlen (UScalar.eq_of_val_eq h)
      unfold routeKeyLtNat Routes.entryKey Routes.routeKey
      simp only [ha, Nat.lt_irrefl, false_or, true_and, hne, false_and, or_false]
      rfl

private theorem lower_bound_v6_loop_spec
    (routes : Slice RouteBy) (start : Usize) (len : U8) (mask target : U128)
    (hSorted : routes.val.Pairwise Routes.entryKeyLe)
    (hAllV6 : ∀ (i : Nat) (hi_ : start.val ≤ i ∧ i < routes.length),
      Routes.isV4Addr (routes.val[i]'hi_.2).2.cidr.address = false)
    (hmask : mask.bv = IpLayerHost.mask6Of len.val)
    (lo hi : Usize) (hstart : start.val ≤ lo.val) (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ routes.length)
    (hLeft : ∀ (i : Nat) (hi_ : start.val ≤ i ∧ i < lo.val),
      routeKeyLtNat (Routes.entryKey (routes.val[i]'(by show i < routes.length; omega))) (1, len.val, target.val))
    (hRight : ∀ (i : Nat) (hi_ : hi.val ≤ i ∧ i < routes.length),
      routeKeyLeNat (1, len.val, target.val) (Routes.entryKey (routes.val[i]'(by show i < routes.length; omega)))) :
    ∃ at_ : Usize, table.Table.lower_bound_v6_loop routes len mask target lo hi = ok at_ ∧
      ∃ _ : start.val ≤ at_.val, ∃ _ : at_.val ≤ routes.length,
      (∀ (i : Nat) (hi_ : start.val ≤ i ∧ i < at_.val),
        routeKeyLtNat (Routes.entryKey (routes.val[i]'(by show i < routes.length; omega))) (1, len.val, target.val)) ∧
      (∀ (i : Nat) (hi_ : at_.val ≤ i ∧ i < routes.length),
        routeKeyLeNat (1, len.val, target.val) (Routes.entryKey (routes.val[i]'(by show i < routes.length; omega)))) := by
  have hrl : routes.val.length = routes.length := rfl
  generalize hk : hi.val - lo.val = k
  induction k using Nat.strong_induction_on generalizing lo hi with
  | _ k ih =>
    by_cases hlt : lo.val < hi.val
    · have hlt_u : lo < hi := by scalar_tac
      obtain ⟨diff, hdiff, hdiffv⟩ := Library.ok_of_spec (Usize.sub_spec (x := hi) (y := lo) (by scalar_tac))
      obtain ⟨half, hhalf, hhalfv⟩ := Library.ok_of_spec (Usize.div_spec (x := diff) (y := 2#usize) (by decide))
      have hd_eq : diff.val = hi.val - lo.val := by scalar_tac
      have hh_eq : half.val = diff.val / 2 := by scalar_tac
      have hhi_max : hi.val ≤ Usize.max := by
        rcases System.Platform.numBits_eq with h | h <;> have := hi.hBounds <;>
          simp [Usize.max, Usize.numBits, h] at this ⊢ <;> omega
      have hmid_le : lo.val + half.val ≤ Usize.max := by omega
      obtain ⟨mid, hmid, hmidv⟩ := Library.ok_of_spec (Usize.add_spec (x := lo) (y := half) hmid_le)
      have hmid_eq : mid.val = lo.val + (hi.val - lo.val) / 2 := by
        have hm : mid.val = lo.val + half.val := by scalar_tac
        omega
      obtain ⟨⟨port, r⟩, hidx, hr_eq⟩ := Library.ok_of_spec (Slice.index_usize_spec routes mid (by omega))
      have hv6m : Routes.isV4Addr (port, r).2.cidr.address = false := by
        rw [hr_eq]; exact hAllV6 mid.val (by omega)
      have hklt := v6_key_lt_spec (port, r) len mask target hv6m hmask
      by_cases hlt_m : routeKeyLtNat (Routes.entryKey (port, r)) (1, len.val, target.val)
      · have hlo1_le : mid.val + 1 ≤ Usize.max := by omega
        obtain ⟨lo1, hlo1, hlo1v⟩ := Library.ok_of_spec (Usize.add_spec (x := mid) (y := 1#usize) hlo1_le)
        have hlo1_eq : lo1.val = mid.val + 1 := by
          have h1 : (1#usize : Usize).val = 1 := rfl; omega
        have hLeft' : ∀ (i : Nat) (hi_ : start.val ≤ i ∧ i < lo1.val),
            routeKeyLtNat (Routes.entryKey (routes.val[i]'(by show i < routes.length; omega))) (1, len.val, target.val) := by
          intro i hi_
          by_cases him : i < mid.val
          · have hpw := List.pairwise_iff_getElem.mp hSorted i mid.val (by omega) (by omega) him
            rw [← hr_eq] at hpw
            exact routeKeyLtNat_of_le_of_lt hpw hlt_m
          · have hieq : i = mid.val := by omega
            subst hieq; simpa [← hr_eq] using hlt_m
        obtain ⟨at_, hrec, h0, h1, h2, h3⟩ := ih (hi.val - lo1.val) (by omega) lo1 hi (by omega) (by omega) hhi hLeft' hRight rfl
        refine ⟨at_, ?_, h0, h1, h2, h3⟩
        rw [table.Table.lower_bound_v6_loop]
        simp only [hlt_u, ↓reduceIte, hdiff, hhalf, hmid, hidx, bind_ok, uncurry_apply_pair,
          hklt, decide_eq_true hlt_m, hlo1]
        exact hrec
      · have hge_m : routeKeyLeNat (1, len.val, target.val) (Routes.entryKey (port, r)) := hlt_m
        have hRight' : ∀ (i : Nat) (hi_ : mid.val ≤ i ∧ i < routes.length),
            routeKeyLeNat (1, len.val, target.val) (Routes.entryKey (routes.val[i]'(by show i < routes.length; omega))) := by
          intro i hi_
          by_cases him : mid.val < i
          · have hpw := List.pairwise_iff_getElem.mp hSorted mid.val i (by omega) (by omega) him
            rw [← hr_eq] at hpw
            exact routeKeyLeNat_trans hge_m hpw
          · have hieq : i = mid.val := by omega
            subst hieq; simpa [← hr_eq] using hge_m
        obtain ⟨at_, hrec, h0, h1, h2, h3⟩ := ih (mid.val - lo.val) (by omega) lo mid hstart (by omega) (by omega) hLeft hRight' rfl
        refine ⟨at_, ?_, h0, h1, h2, h3⟩
        rw [table.Table.lower_bound_v6_loop]
        simp only [hlt_u, ↓reduceIte, hdiff, hhalf, hmid, hidx, bind_ok, uncurry_apply_pair,
          hklt, decide_eq_false hlt_m, Bool.false_eq_true]
        exact hrec
    · have hlt_u : ¬ (lo < hi) := by scalar_tac
      have heq : lo.val = hi.val := by omega
      refine ⟨lo, ?_, hstart, by omega, hLeft, fun i hi_ => hRight i (by omega)⟩
      rw [table.Table.lower_bound_v6_loop]; simp only [hlt_u, ↓reduceIte]

private theorem find_v6_at_spec (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports RouteStore) (hrel : PortsAddrsRel (portsIn t.ports) v)
    (htime : t.now = v.now)
    (routes : Slice RouteBy) (hidx : Routes.RoutesIndexed v.routes routes.val t.index)
    (bytes : Array U8 16#usize) (len : U8) (hlen128 : len.val ≤ 128) :
    let addr := core.num.U128.from_be_bytes bytes
    let ktarget := (1, len.val, (addr.bv &&& IpLayerHost.mask6Of len.val).toNat)
    ∃ o, table.Table.find_v6_at portRoom routeRoom t routes t.index.v4_end (.V6 bytes) addr len = ok o ∧
      (o = none → ∀ r, Routes.entryKey r = ktarget → ¬ v.Leads r (addrOctets (.V6 bytes))) ∧
      (∀ r, o = some r →
        v.Leads r (addrOctets (.V6 bytes)) ∧
        r.2.cidr.length.val = len.val ∧
        ∃ before after, v.routes = before ++ r :: after ∧
          ∀ r' ∈ before, Routes.entryKey r' = ktarget → ¬ v.Leads r' (addrOctets (.V6 bytes))) := by
  intro addr ktarget
  have hrl : routes.val.length = routes.length := rfl
  have hstart : t.index.v4_end.val ≤ routes.length := by
    have := hidx.indexMatches.v4_end_le; omega
  have hAllV6 : ∀ (i : Nat) (hi : t.index.v4_end.val ≤ i ∧ i < routes.length),
      Routes.isV4Addr (routes.val[i]'(by show i < routes.length; omega)).2.cidr.address = false := by
    intro i hi
    cases hb : Routes.isV4Addr (routes.val[i]'(by omega)).2.cidr.address with
    | false => rfl
    | true =>
      have := (hidx.indexMatches.v4_end_iff i (by omega)).mpr hb
      omega
  obtain ⟨mask, hmask, hmbv⟩ := Library.ok_of_spec (IpLayerHost.mask6_spec len)
  set target : U128 := addr &&& mask
  have htv : target.val = (addr.bv &&& IpLayerHost.mask6Of len.val).toNat := by
    change (addr.bv &&& mask.bv).toNat = _; rw [hmbv]
  have hk_eq : (1, len.val, target.val) = ktarget := by rw [htv]
  obtain ⟨at0, hat0, hat0_ge, hat0_le, hLt, hGe⟩ := lower_bound_v6_loop_spec routes t.index.v4_end
    len mask target hidx.stableSorted.isSorted hAllV6 hmbv
    t.index.v4_end (Slice.len routes) (Nat.le_refl _)
    (by rw [Slice.len_val]; exact hstart) (by rw [Slice.len_val])
    (fun _ h => by omega) (fun _ h => by rw [Slice.len_val] at h; omega)
  have hscan : ∀ (at_ : Usize) (_ : at0.val ≤ at_.val) (_ : at_.val ≤ routes.length),
      (∀ (i : Nat) (hi : at0.val ≤ i ∧ i < at_.val),
        Routes.entryKey (routes.val[i]'(by omega)) = ktarget ∧
        ¬ v.Leads (routes.val[i]'(by omega)) (addrOctets (.V6 bytes))) →
      ∃ o, table.Table.find_v6_at_loop portRoom routeRoom t routes
          (.V6 bytes) len mask target at_ = ok o ∧
        (o = none → ∀ r, Routes.entryKey r = ktarget → ¬ v.Leads r (addrOctets (.V6 bytes))) ∧
        (∀ r, o = some r →
          v.Leads r (addrOctets (.V6 bytes)) ∧
          r.2.cidr.length.val = len.val ∧
          ∃ before after, v.routes = before ++ r :: after ∧
            ∀ r' ∈ before, Routes.entryKey r' = ktarget → ¬ v.Leads r' (addrOctets (.V6 bytes))) := by
    intro at_ hge0 hle_end hprev
    generalize hrem : routes.length - at_.val = rem
    induction rem generalizing at_ with
    | zero =>
      have heq_end : at_.val = routes.length := by omega
      have hge_u : ¬ (at_ < Slice.len routes) := by
        show ¬ (at_.val < (Slice.len routes).val); rw [Slice.len_val]; omega
      refine ⟨none, by rw [table.Table.find_v6_at_loop]; simp only [hge_u, ↓reduceIte],
        ?_, fun _ h => by cases h⟩
      intro _ r hrk hleads
      have hmem : r ∈ routes.val := (hidx.mem_iff r).mpr hleads.1
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨idx, hidx_lt, rfl⟩ := hmem
      by_cases hge_st : t.index.v4_end.val ≤ idx
      · by_cases hlt0 : idx < at0.val
        · have h := hLt idx (by omega)
          rw [hk_eq, hrk] at h; exact routeKeyLtNat_irrefl _ h
        · exact (hprev idx (by omega)).2 hleads
      · have hv4 : Routes.isV4Addr (routes.val[idx]'hidx_lt).2.cidr.address = true :=
          (hidx.indexMatches.v4_end_iff idx hidx_lt).mp (by omega)
        cases ha : (routes.val[idx]'hidx_lt).2.cidr.address with
        | V6 _ => rw [ha] at hv4; cases hv4
        | V4 _ => simp [Routes.entryKey, Routes.routeKey, ha, ktarget] at hrk
    | succ rem ih =>
      have hlt_end : at_.val < routes.length := by omega
      have hlt_u : at_ < Slice.len routes := by
        show at_.val < (Slice.len routes).val; rw [Slice.len_val]; exact hlt_end
      obtain ⟨⟨port, route⟩, hget, hr_eq⟩ := Library.ok_of_spec (Slice.index_usize_spec routes at_ hlt_end)
      have hv6_cur : Routes.isV4Addr route.cidr.address = false := by
        have := hAllV6 at_.val (by omega); rwa [← hr_eq] at this
      have hkey_eq_iff : (route.cidr.length = len ∧
          match route.cidr.address with
          | .V6 b => ((core.num.U128.from_be_bytes b) &&& mask) = target
          | .V4 _ => False) ↔ Routes.entryKey (port, route) = ktarget := by
        cases ha : route.cidr.address with
        | V4 _ => rw [ha] at hv6_cur; cases hv6_cur
        | V6 b =>
          simp only [Routes.entryKey, Routes.routeKey, ha, ktarget, Prod.mk.injEq, true_and]
          constructor
          · rintro ⟨rfl, hm⟩
            refine ⟨rfl, ?_⟩
            have h1 := congrArg UScalar.val hm
            change ((core.num.U128.from_be_bytes b).bv &&& mask.bv).toNat = target.val at h1
            rw [hmbv, htv] at h1; exact h1
          · rintro ⟨hlen_v, hm⟩
            have hlene : route.cidr.length = len := UScalar.eq_of_val_eq hlen_v
            subst hlene
            refine ⟨rfl, UScalar.eq_of_val_eq ?_⟩
            change ((core.num.U128.from_be_bytes b).bv &&& mask.bv).toNat = target.val
            rw [hmbv, htv]; exact hm
      have hstop_none : Routes.entryKey (port, route) ≠ ktarget →
          ∀ r, Routes.entryKey r = ktarget → ¬ v.Leads r (addrOctets (.V6 bytes)) := by
        intro hne r hrk hleads
        have hmem : r ∈ routes.val := (hidx.mem_iff r).mpr hleads.1
        rw [List.mem_iff_getElem] at hmem
        obtain ⟨j, hj_lt, rfl⟩ := hmem
        by_cases hj_st : t.index.v4_end.val ≤ j
        · by_cases hj0 : j < at0.val
          · have h := hLt j (by omega); rw [hk_eq, hrk] at h; exact routeKeyLtNat_irrefl _ h
          · by_cases hjat : j < at_.val
            · exact (hprev j (by omega)).2 hleads
            · have hge_at := hGe at_.val (by omega)
              rw [hk_eq, ← hr_eq] at hge_at
              have hlt_cur : routeKeyLtNat ktarget (Routes.entryKey (port, route)) :=
                routeKeyLtNat_of_le_ne hge_at hne.symm
              by_cases hjeq : j = at_.val
              · subst hjeq; rw [← hr_eq] at hrk; exact hne hrk
              · have hpw := List.pairwise_iff_getElem.mp hidx.stableSorted.isSorted at_.val j
                  (by omega) hj_lt (by omega)
                rw [← hr_eq] at hpw
                have hgt : routeKeyLtNat ktarget (Routes.entryKey (routes.val[j]'hj_lt)) := by
                  unfold Routes.entryKeyLe Routes.entryKey Routes.routeKeyLe Routes.routeKeyLt routeKeyLtNat at *
                  omega
                rw [hrk] at hgt; exact routeKeyLtNat_irrefl _ hgt
        · have hv4 : Routes.isV4Addr (routes.val[j]'hj_lt).2.cidr.address = true :=
            (hidx.indexMatches.v4_end_iff j hj_lt).mp (by omega)
          cases ha : (routes.val[j]'hj_lt).2.cidr.address with
          | V6 _ => rw [ha] at hv4; cases hv4
          | V4 _ => simp [Routes.entryKey, Routes.routeKey, ha, ktarget] at hrk
      by_cases hne_len : route.cidr.length ≠ len
      · have hne_k : Routes.entryKey (port, route) ≠ ktarget := fun hk => hne_len (hkey_eq_iff.mpr hk).1
        have hbne : (route.cidr.length != len) = true := bne_iff_ne.mpr hne_len
        refine ⟨none, ?_, fun _ => hstop_none hne_k, fun _ h => by cases h⟩
        rw [table.Table.find_v6_at_loop]
        simp only [hlt_u, ↓reduceIte, hget, bind_ok, uncurry_apply_pair, CidrFacts.length_eq, hbne]
      · have heq_len : route.cidr.length = len := Classical.byContradiction hne_len
        have hbne_f : (route.cidr.length != len) = false := by simp [heq_len]
        have hsp_eq : table.v6_same_prefix route.cidr mask target =
            ok (decide (Routes.entryKey (port, route) = ktarget)) := by
          unfold table.v6_same_prefix
          simp only [CidrFacts.address_eq, bind_ok]
          cases ha : route.cidr.address with
          | V4 _ => rw [ha] at hv6_cur; cases hv6_cur
          | V6 b =>
            simp only [lift, bind_ok, ok.injEq]
            have hiff : ((core.num.U128.from_be_bytes b) &&& mask) = target ↔
                Routes.entryKey (port, route) = ktarget := by
              rw [← hkey_eq_iff, ha]; simp [heq_len]
            exact decide_eq_decide.mpr hiff
        by_cases hk_cur : Routes.entryKey (port, route) = ktarget
        · obtain ⟨b1, hb1, hb1_iff⟩ := table_leads_match_spec (routeRoom := routeRoom)
            hPorts t hrel htime port route (.V6 bytes)
          have hmem_v : (port, route) ∈ v.routes := by
            rw [← hidx.mem_iff, hr_eq]; exact List.getElem_mem (by omega)
          have hcov_cur : Covers (octetsOf route.cidr.address) route.cidr.length.val (addrOctets (.V6 bytes)) :=
            (covers_v6_iff_key (port, route) bytes).mpr ⟨by rw [heq_len]; exact hlen128, by rw [heq_len]; exact hk_cur⟩
          have hleads_iff : b1 = true ↔ v.Leads (port, route) (addrOctets (.V6 bytes)) :=
            hb1_iff.trans ⟨fun ⟨h1, h2, h3⟩ => ⟨hmem_v, h1, h2, hcov_cur, h3⟩,
              fun ⟨_, h1, h2, _, h3⟩ => ⟨h1, h2, h3⟩⟩
          cases b1 with
          | true =>
            have hleads_cur := hleads_iff.mp rfl
            have hsplit_v : ∃ before after, v.routes = before ++ (port, route) :: after ∧
                ∀ r' ∈ before, Routes.entryKey r' = ktarget → ¬ v.Leads r' (addrOctets (.V6 bytes)) := by
              have hfilt_eq : v.routes.filter (fun e => decide (Routes.entryKey e = ktarget)) =
                  (routes.val.take at_.val).filter (fun e => decide (Routes.entryKey e = ktarget)) ++
                  (port, route) :: (routes.val.drop (at_.val + 1)).filter (fun e => decide (Routes.entryKey e = ktarget)) := by
                rw [← hidx.stableSorted.stable ktarget]
                have hsp : routes.val = routes.val.take at_.val ++ (port, route) :: routes.val.drop (at_.val + 1) := by
                  rw [hr_eq, ← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
                conv_lhs => rw [hsp]
                rw [List.filter_append, List.filter_cons, ite_eq_left (decide_eq_true hk_cur)]
              obtain ⟨before, after, hsp_v, hbef_v⟩ :=
                Routes.exists_split_of_filter_eq (p := fun e => decide (Routes.entryKey e = ktarget))
                  (P := fun e => v.Leads e (addrOctets (.V6 bytes))) hfilt_eq (by
                    intro x hx
                    rw [List.mem_filter] at hx
                    obtain ⟨hx_take, hx_k⟩ := hx
                    rw [List.mem_iff_getElem] at hx_take
                    obtain ⟨i, hi, rfl⟩ := hx_take
                    have hi_at : i < at_.val := by simp at hi; omega
                    rw [List.getElem_take]
                    by_cases hi_st : t.index.v4_end.val ≤ i
                    · by_cases hi0 : i < at0.val
                      · have h := hLt i (by omega)
                        have hk_i : Routes.entryKey (routes.val[i]'(by omega)) = ktarget := by
                          simpa [List.getElem_take] using hx_k
                        rw [hk_eq, hk_i] at h; exact (routeKeyLtNat_irrefl _ h).elim
                      · exact (hprev i (by omega)).2
                    · have hv4 : Routes.isV4Addr (routes.val[i]'(by omega)).2.cidr.address = true :=
                        (hidx.indexMatches.v4_end_iff i (by omega)).mp (by omega)
                      have hk_i : Routes.entryKey (routes.val[i]'(by omega)) = ktarget := by
                        simpa [List.getElem_take] using hx_k
                      cases ha : (routes.val[i]'(by omega)).2.cidr.address with
                      | V6 _ => rw [ha] at hv4; cases hv4
                      | V4 _ => simp [Routes.entryKey, Routes.routeKey, ha, ktarget] at hk_i)
              exact ⟨before, after, hsp_v, fun r' hr' hk' => hbef_v r' hr' (decide_eq_true hk')⟩
            refine ⟨some (port, route), ?_, (fun h => by cases h), fun r hr => ?_⟩
            · rw [table.Table.find_v6_at_loop]
              simp only [hlt_u, ↓reduceIte, hget, bind_ok, uncurry_apply_pair, CidrFacts.length_eq, hbne_f,
                Bool.false_eq_true, hsp_eq, decide_eq_true hk_cur, hb1]
            · obtain rfl := Option.some.inj hr
              exact ⟨hleads_cur, by rw [heq_len], hsplit_v⟩
          | false =>
            have hnleads_cur : ¬ v.Leads (port, route) (addrOctets (.V6 bytes)) :=
              fun h => by have := hleads_iff.mpr h; cases this
            obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next at_ (Slice.len routes) (by rw [Slice.len_val]; exact hlt_end)
            have hprev1 : ∀ (i : Nat) (hi : at0.val ≤ i ∧ i < at1.val),
                Routes.entryKey (routes.val[i]'(by omega)) = ktarget ∧
                ¬ v.Leads (routes.val[i]'(by omega)) (addrOctets (.V6 bytes)) := by
              intro i hi
              by_cases hilt : i < at_.val
              · exact hprev i (by omega)
              · have hieq : i = at_.val := by omega
                subst hieq; rw [← hr_eq]; exact ⟨hk_cur, hnleads_cur⟩
            obtain ⟨o, hrec, hnone, hsome⟩ := ih at1 (by omega) (by omega) hprev1 (by omega)
            refine ⟨o, ?_, hnone, hsome⟩
            rw [table.Table.find_v6_at_loop]
            simp only [hlt_u, ↓reduceIte, hget, bind_ok, uncurry_apply_pair, CidrFacts.length_eq, hbne_f,
              Bool.false_eq_true, hsp_eq, decide_eq_true hk_cur, hb1, hat1]
            exact hrec
        · exact ⟨none, (by rw [table.Table.find_v6_at_loop]; simp only [hlt_u, ↓reduceIte, hget, bind_ok,
            uncurry_apply_pair, CidrFacts.length_eq, hbne_f, Bool.false_eq_true, hsp_eq, decide_eq_false hk_cur]),
            (fun _ => hstop_none hk_cur), (fun _ h => by cases h)⟩
  obtain ⟨o, hloop, hnone, hsome⟩ := hscan at0 (Nat.le_refl _) hat0_le (fun _ h => by omega)
  refine ⟨o, ?_, hnone, hsome⟩
  unfold table.Table.find_v6_at
  simp only [hmask, bind_ok, lift, table.Table.lower_bound_v6]
  change (table.Table.lower_bound_v6_loop routes len mask target t.index.v4_end (Slice.len routes) >>=
    fun at_ => table.Table.find_v6_at_loop portRoom routeRoom t routes (.V6 bytes) len mask target at_) = ok o
  rw [hat0, bind_tc_ok, hloop]

private theorem route_for_v6_band_loop_spec (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports RouteStore) (hrel : PortsAddrsRel (portsIn t.ports) v)
    (htime : t.now = v.now)
    (routes : Slice RouteBy) (hidx : Routes.RoutesIndexed v.routes routes.val t.index)
    (bytes : Array U8 16#usize) (lens : U64) (base : U8) (hbase : base.val ≤ 64)
    (habove : ∀ r, v.Leads r (addrOctets (.V6 bytes)) → r.2.cidr.length.val < base.val + 64)
    (hband : ∀ r, v.Leads r (addrOctets (.V6 bytes)) →
      base.val ≤ r.2.cidr.length.val → lens.bv.getLsbD (r.2.cidr.length.val - base.val) = true) :
    ∃ o, table.Table.route_for_v6_band_loop portRoom routeRoom t routes t.index.v4_end
        (.V6 bytes) (core.num.U128.from_be_bytes bytes) lens base = ok o ∧
      (o = none → ∀ r, v.Leads r (addrOctets (.V6 bytes)) → r.2.cidr.length.val < base.val) ∧
      (∀ r, o = some r → v.Longest r (addrOctets (.V6 bytes))) := by
  generalize hk : lens.val = k
  induction k using Nat.strong_induction_on generalizing lens with
  | _ k ih =>
    by_cases h0 : lens = 0#u64
    · refine ⟨none, ?_, ?_, fun _ h => by cases h⟩
      · rw [table.Table.route_for_v6_band_loop]
        simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      · intro _ r hlr
        by_contra hge
        have hbit := hband r hlr (by omega)
        rw [h0] at hbit; simp at hbit
    · have hne : (lens != 0#u64) = true := bne_iff_ne.mpr h0
      obtain ⟨i, bit, m, hi, hbit, hm, _, hbit64, hlt, hclr, hhigh, hset⟩ :=
        Table.clear_top_bit_spec lens h0
      obtain ⟨len, hlen, hlenv⟩ := Library.ok_of_spec
        (U8.add_spec (x := base) (y := bit) (by simp [U8.max, U8.numBits]; omega))
      have hlen_val : len.val = base.val + bit.val := by scalar_tac
      obtain ⟨o, ho, hnone, hsome⟩ := find_v6_at_spec (routeRoom := routeRoom)
        hPorts t hrel htime routes hidx bytes len (by omega)
      cases o with
      | some r =>
        obtain ⟨hlr, hlen_r, before, after, hsplit, hbef⟩ := hsome r rfl
        have hmax : ∀ r', v.Leads r' (addrOctets (.V6 bytes)) → r'.2.cidr.length.val ≤ len.val := by
          intro r' hlr'
          by_cases hge_b : base.val ≤ r'.2.cidr.length.val
          · have hlt_top := habove r' hlr'
            have hbit' := hband r' hlr' hge_b
            by_contra hgt
            have hf := hhigh (r'.2.cidr.length.val - base.val) (by omega) (by omega)
            rw [hf] at hbit'; cases hbit'
          · omega
        refine ⟨some r, ?_, (fun h => by cases h), fun r1 hr1 => ?_⟩
        · rw [table.Table.route_for_v6_band_loop]
          simp only [hne, ↓reduceIte, lift, hi, ← hbit, hm, hlen, ho, bind_ok]
        · obtain rfl := Option.some.inj hr1
          refine ⟨hlr, fun r' hlr' => by rw [hlen_r]; exact hmax r' hlr', before, after, hsplit, ?_⟩
          intro r' hr' hlr'
          have hle' : r'.2.cidr.length.val ≤ len.val := hmax r' hlr'
          have hne' : r'.2.cidr.length.val ≠ len.val := by
            intro heq
            have hk' := (covers_v6_iff_key r' bytes).mp hlr'.2.2.2.1
            rw [heq] at hk'
            exact hbef r' hr' hk'.2 hlr'
          omega
      | none =>
        have hnone' := hnone rfl
        have hband1 : ∀ r, v.Leads r (addrOctets (.V6 bytes)) →
            base.val ≤ r.2.cidr.length.val →
            (lens &&& ~~~m).bv.getLsbD (r.2.cidr.length.val - base.val) = true := by
          intro r hlr hge_b
          have hlt_top := habove r hlr
          rw [hclr (r.2.cidr.length.val - base.val) (by omega), Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨hband r hlr hge_b, ?_⟩
          intro heq
          have hlen_eq : r.2.cidr.length.val = len.val := by omega
          have hk_r := (covers_v6_iff_key r bytes).mp hlr.2.2.2.1
          rw [hlen_eq] at hk_r
          exact hnone' r hk_r.2 hlr
        obtain ⟨res, hrec, hres_none, hres_some⟩ :=
          ih (lens &&& ~~~m).val (by omega) (lens &&& ~~~m) hband1 rfl
        refine ⟨res, ?_, hres_none, hres_some⟩
        rw [table.Table.route_for_v6_band_loop]
        simp only [hne, ↓reduceIte, lift, hi, ← hbit, hm, hlen, ho, bind_ok]
        exact hrec

/-- `Table::route_for` matches `RouterAccept.View.Longest` (including
first-of-equals tie-breaking in the caller's original order `v.routes`) whenever
the table's routes and index satisfy `RoutesIndexed`. -/
theorem table_route_for_spec (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports RouteStore) (hrel : PortsAddrsRel (portsIn t.ports) v)
    (hroutes : Routes.RoutesIndexed v.routes (routesIn t.routes) t.index) (htime : t.now = v.now)
    (to_ : fictionet_core.addresses.Address) :
    ∃ o, table.Table.route_for portRoom routeRoom t to_ = ok o ∧
      (o = none → ∀ r, ¬ v.Leads r (addrOctets to_)) ∧
      (∀ r, o = some r → v.Longest r (addrOctets to_)) := by
  obtain ⟨routes, hall, hs, _, _⟩ := Room.all_spec hRoutes t.routes
  have hidx : Routes.RoutesIndexed v.routes routes.val t.index := hs.symm ▸ hroutes
  have hv4_le : t.index.v4_end ≤ Slice.len routes := by
    show t.index.v4_end.val ≤ (Slice.len routes).val
    rw [Slice.len_val]
    exact hidx.indexMatches.v4_end_le
  unfold table.Table.route_for
  rw [hall, bind_ok]
  cases to_ with
  | V4 bytes =>
    simp only [lift, bind_ok]
    unfold table.Table.route_for_v4
    have hmask_bit : ∀ n < 64,
        (t.index.v4_lens &&& 8589934591#u64).bv.getLsbD n = true ↔
          n ≤ 32 ∧ t.index.v4_lens.bv.getLsbD n = true := by
      intro n hn
      change ((t.index.v4_lens.val &&& 8589934591).testBit n = true) ↔
        n ≤ 32 ∧ t.index.v4_lens.val.testBit n = true
      rw [Nat.testBit_and, Bool.and_eq_true]
      have hconst : (8589934591 : Nat).testBit n = decide (n ≤ 32) := by
        have : (8589934591 : Nat) = 2 ^ 33 - 1 := by decide
        rw [this, Nat.testBit_two_pow_sub_one]
        by_cases h : n < 33 <;> simp [h, show (n ≤ 32) ↔ (n < 33) by omega]
      rw [hconst, decide_eq_true_eq, and_comm]
    have hsub : ∀ n < 64, (t.index.v4_lens &&& 8589934591#u64).bv.getLsbD n = true → n ≤ 32 :=
      fun n hn h => ((hmask_bit n hn).mp h).1
    have hcov : ∀ r, v.Leads r (addrOctets (.V4 bytes)) →
        (t.index.v4_lens &&& 8589934591#u64).bv.getLsbD r.2.cidr.length.val = true := by
      intro r hlr
      have hk := (covers_v4_iff_key r bytes).mp hlr.2.2.2.1
      rw [hmask_bit r.2.cidr.length.val (by omega)]
      refine ⟨hk.1, (hidx.indexMatches.v4_lens_iff r.2.cidr.length.val (by omega)).mpr ⟨hk.1, r,
        (hidx.mem_iff r).mpr hlr.1, ?_, rfl⟩⟩
      cases ha : r.2.cidr.address with
      | V4 _ => rfl
      | V6 _ => simp [Routes.entryKey, Routes.routeKey, ha] at hk
    obtain ⟨o, hloop, hnone, hsome⟩ :=
      route_for_v4_loop_spec (routeRoom := routeRoom) hPorts t hrel htime routes hidx bytes
        (t.index.v4_lens &&& 8589934591#u64) hsub hcov
    refine ⟨o, ?_, hnone, hsome⟩
    dsimp only
    simp only [hv4_le, ↓reduceIte, lift, bind_ok]
    exact hloop
  | V6 bytes =>
    simp only [lift, bind_ok]
    unfold table.Table.route_for_v6
    have hv6_not128 : (∀ r, v.Leads r (addrOctets (.V6 bytes)) → r.2.cidr.length.val < 128) →
        ∃ o, (table.Table.route_for_v6_band portRoom routeRoom t routes t.index.v4_end (.V6 bytes)
            (core.num.U128.from_be_bytes bytes) t.index.v6_lens_hi 64#u8 >>= fun o1 =>
          match o1 with
          | none => table.Table.route_for_v6_band portRoom routeRoom t routes t.index.v4_end (.V6 bytes)
              (core.num.U128.from_be_bytes bytes) t.index.v6_lens_lo 0#u8
          | some _ => ok o1) = ok o ∧
        (o = none → ∀ r, ¬ v.Leads r (addrOctets (.V6 bytes))) ∧
        (∀ r, o = some r → v.Longest r (addrOctets (.V6 bytes))) := by
      intro hlt128
      have hhi_band : ∀ r, v.Leads r (addrOctets (.V6 bytes)) →
          (64#u8 : U8).val ≤ r.2.cidr.length.val →
          t.index.v6_lens_hi.bv.getLsbD (r.2.cidr.length.val - (64#u8 : U8).val) = true := by
        intro r hlr hge
        have hlt := hlt128 r hlr
        have hk := (covers_v6_iff_key r bytes).mp hlr.2.2.2.1
        have h64 : (64#u8 : U8).val = 64 := by decide
        rw [h64] at hge ⊢
        refine (hidx.indexMatches.v6_lens_hi_iff (r.2.cidr.length.val - 64) (by omega)).mpr
          ⟨r, (hidx.mem_iff r).mpr hlr.1, ?_, by omega⟩
        cases ha : r.2.cidr.address with
        | V6 _ => rfl
        | V4 _ => simp [Routes.entryKey, Routes.routeKey, ha] at hk
      obtain ⟨ohi, hhi, hhi_none, hhi_some⟩ := route_for_v6_band_loop_spec (routeRoom := routeRoom)
        hPorts t hrel htime routes hidx bytes t.index.v6_lens_hi 64#u8 (by decide)
        (fun r hlr => by
          have := hlt128 r hlr
          have h64 : (64#u8 : U8).val = 64 := by decide
          omega)
        hhi_band
      cases ohi with
      | some r =>
        exact ⟨some r, (by simp only [table.Table.route_for_v6_band, hhi, bind_tc_ok]),
          (fun h => by cases h), hhi_some⟩
      | none =>
        have hlt64 : ∀ r, v.Leads r (addrOctets (.V6 bytes)) → r.2.cidr.length.val < 64 :=
          fun r hlr => hhi_none rfl r hlr
        have hlo_band : ∀ r, v.Leads r (addrOctets (.V6 bytes)) →
            (0#u8 : U8).val ≤ r.2.cidr.length.val →
            t.index.v6_lens_lo.bv.getLsbD (r.2.cidr.length.val - (0#u8 : U8).val) = true := by
          intro r hlr _
          have hlt := hlt64 r hlr
          have hk := (covers_v6_iff_key r bytes).mp hlr.2.2.2.1
          have h0 : (0#u8 : U8).val = 0 := by decide
          rw [h0, Nat.sub_zero]
          refine (hidx.indexMatches.v6_lens_lo_iff r.2.cidr.length.val (by omega)).mpr
            ⟨r, (hidx.mem_iff r).mpr hlr.1, ?_, rfl⟩
          cases ha : r.2.cidr.address with
          | V6 _ => rfl
          | V4 _ => simp [Routes.entryKey, Routes.routeKey, ha] at hk
        obtain ⟨olo, hlo, hlo_none, hlo_some⟩ := route_for_v6_band_loop_spec (routeRoom := routeRoom)
          hPorts t hrel htime routes hidx bytes t.index.v6_lens_lo 0#u8 (by decide)
          (fun r hlr => by
            have := hlt64 r hlr
            have h0v : (0#u8 : U8).val = 0 := by decide
            omega)
          hlo_band
        refine ⟨olo, (by simp only [table.Table.route_for_v6_band, hhi, hlo, bind_tc_ok]),
          (fun h0 r hlr => by have := hlo_none h0 r hlr; have h0v : (0#u8 : U8).val = 0 := (by decide); omega),
          hlo_some⟩
    cases h128 : t.index.v6_len_128 with
    | false =>
      have hlt128 : ∀ r, v.Leads r (addrOctets (.V6 bytes)) → r.2.cidr.length.val < 128 := by
        intro r hlr
        have hk := (covers_v6_iff_key r bytes).mp hlr.2.2.2.1
        by_contra hge
        have heq128 : r.2.cidr.length.val = 128 := by omega
        have hv6 : Routes.isV4Addr r.2.cidr.address = false := by
          cases ha : r.2.cidr.address with
          | V6 _ => rfl
          | V4 _ => simp [Routes.entryKey, Routes.routeKey, ha] at hk
        have ht := hidx.indexMatches.v6_len_128_iff.mpr ⟨r, (hidx.mem_iff r).mpr hlr.1, hv6, heq128⟩
        rw [h128] at ht; cases ht
      obtain ⟨o, hrest, hnone, hsome⟩ := hv6_not128 hlt128
      refine ⟨o, ?_, hnone, hsome⟩
      dsimp only
      simp only [hv4_le, ↓reduceIte, Bool.false_eq_true, bind_ok]
      exact hrest
    | true =>
      obtain ⟨o128, hfind128, h128_none, h128_some⟩ := find_v6_at_spec (routeRoom := routeRoom)
        hPorts t hrel htime routes hidx bytes 128#u8 (by decide)
      cases o128 with
      | some r =>
        obtain ⟨hlr, hlen_r, before, after, hsplit, hbef⟩ := h128_some r rfl
        have h128v : (128#u8 : U8).val = 128 := by decide
        refine ⟨some r, ?_, (fun h => by cases h), fun r1 hr1 => ?_⟩
        · dsimp only
          simp only [hv4_le, ↓reduceIte, bind_ok, hfind128]
        · obtain rfl := Option.some.inj hr1
          refine ⟨hlr, fun r' hlr' => by
            have hk' := (covers_v6_iff_key r' bytes).mp hlr'.2.2.2.1; omega,
            before, after, hsplit, ?_⟩
          intro r' hr' hlr'
          have hk' := (covers_v6_iff_key r' bytes).mp hlr'.2.2.2.1
          have hne' : r'.2.cidr.length.val ≠ 128 := by
            intro heq
            rw [heq] at hk'
            exact hbef r' hr' (by simpa [h128v] using hk'.2) hlr'
          omega
      | none =>
        have hlt128 : ∀ r, v.Leads r (addrOctets (.V6 bytes)) → r.2.cidr.length.val < 128 := by
          intro r hlr
          have hk := (covers_v6_iff_key r bytes).mp hlr.2.2.2.1
          have h128v : (128#u8 : U8).val = 128 := by decide
          by_contra hge
          have heq128 : r.2.cidr.length.val = 128 := by omega
          rw [heq128] at hk
          exact h128_none rfl r (by simpa [h128v] using hk.2) hlr
        obtain ⟨o, hrest, hnone, hsome⟩ := hv6_not128 hlt128
        refine ⟨o, ?_, hnone, hsome⟩
        dsimp only
        simp only [hv4_le, ↓reduceIte, bind_ok, hfind128]
        exact hrest

end RouteForV6Specs

end RouterProofs.Contained.Ways
