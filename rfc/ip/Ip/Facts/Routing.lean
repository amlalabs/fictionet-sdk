module

public import AddressesRoutes
public import Ip.Spec.Routing

section

@[expose] public section

namespace FictionetSpec.Ip
/-! ## Equivalence with `AddressesRoutes` -/

theorem bitvec_and_cidrMask_iff_div {w : Nat} (net dst : BitVec w) (k : Nat) (hk : k ≤ w) :
    (net &&& (if k = 0 then 0#w else if k ≥ w then BitVec.allOnes w else BitVec.allOnes w <<< (w - k)) =
     dst &&& (if k = 0 then 0#w else if k ≥ w then BitVec.allOnes w else BitVec.allOnes w <<< (w - k))) ↔
      net.toNat / 2 ^ (w - k) = dst.toNat / 2 ^ (w - k) := by
  have hmask : ∀ i, i < w →
      (if k = 0 then 0#w else if k ≥ w then BitVec.allOnes w else BitVec.allOnes w <<< (w - k)).getLsbD i =
        decide (w - k ≤ i) := by
    intro i hi
    by_cases h0 : k = 0
    · subst h0
      simp only [↓reduceIte, BitVec.getLsbD_zero, Nat.sub_zero]
      exact (decide_eq_false (by omega)).symm
    · simp only [h0, ↓reduceIte]
      by_cases hw : k ≥ w
      · have hwk : w - k = 0 := by omega
        simp only [hw, ↓reduceIte, BitVec.getLsbD_allOnes, hi, hwk, Nat.zero_le, decide_true]
      · simp only [hw, ↓reduceIte, BitVec.getLsbD_shiftLeft, hi, BitVec.getLsbD_allOnes]
        by_cases hlt : i < w - k
        · have hnge : ¬ (w - k ≤ i) := by omega
          simp [hlt, hnge]
        · have hge : w - k ≤ i := by omega
          have hsub : i - (w - k) < w := by omega
          simp [hlt, hge, hsub]
  constructor
  · intro heq
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    by_cases hj : j + (w - k) < w
    · have hbit := congrArg (fun bv => bv.getLsbD (j + (w - k))) heq
      simp only [BitVec.getLsbD_and, hmask (j + (w - k)) hj, Nat.le_add_left, decide_true,
        Bool.and_true] at hbit
      simpa only [BitVec.getLsbD] using hbit
    · have hge : w ≤ j + (w - k) := by omega
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le net.isLt (Nat.pow_le_pow_right (by omega) hge)),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le dst.isLt (Nat.pow_le_pow_right (by omega) hge))]
  · intro hdiv
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, hmask i hi]
    by_cases hge : w - k ≤ i
    · simp only [hge, decide_true, Bool.and_true, BitVec.getLsbD]
      have htb := congrArg (fun n => n.testBit (i - (w - k))) hdiv
      rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at htb
      have hadd : i - (w - k) + (w - k) = i := by omega
      rw [hadd] at htb
      exact htb
    · simp only [hge, decide_false, Bool.and_false]

/-- `cidrMask4` prefix matching agrees with `AddressesRoutes.contains`. -/
theorem cidrMask4_iff_contains (net dst : BitVec 32) (k : Nat) (hk : k ≤ 32) :
    (net &&& cidrMask4 k = dst &&& cidrMask4 k) ↔
      AddressesRoutes.contains ⟨.v4 net, ⟨k, Nat.lt_succ_of_le hk⟩⟩ (.v4 dst) = true := by
  rw [cidrMask4, bitvec_and_cidrMask_iff_div net dst k hk]
  simp [AddressesRoutes.contains, AddressesRoutes.Address.width, AddressesRoutes.Address.value]

/-- `cidrMask6` prefix matching agrees with `AddressesRoutes.contains`. -/
theorem cidrMask6_iff_contains (net dst : BitVec 128) (k : Nat) (hk : k ≤ 128) :
    (net &&& cidrMask6 k = dst &&& cidrMask6 k) ↔
      AddressesRoutes.contains ⟨.v6 net, ⟨k, Nat.lt_succ_of_le hk⟩⟩ (.v6 dst) = true := by
  rw [cidrMask6, bitvec_and_cidrMask_iff_div net dst k hk]
  simp [AddressesRoutes.contains, AddressesRoutes.Address.width, AddressesRoutes.Address.value]

/-- `validUnicast4` agrees with `AddressesRoutes.thisNetwork4` and
`AddressesRoutes.classify`: excludes `0/8` (`thisNetwork4`), `127/8`
(`.loopback`), `224/4` (`.multicast`, `dst.toNat / 2^28 = 14`), Class E /
limited broadcast `240/4` (`dst.toNat ≥ 15 * 2^28`, i.e. `dst.toNat / 2^28 ≥ 15`), and
169.254.255.255, which `classify` calls link-local. -/
theorem validUnicast4_iff_classify (dst : BitVec 32) :
    validUnicast4 dst ↔
      AddressesRoutes.thisNetwork4 dst = false ∧
      AddressesRoutes.classify (.v4 dst) ≠ .loopback ∧
      AddressesRoutes.classify (.v4 dst) ≠ .multicast ∧
      dst.toNat / 2 ^ 28 < 14 ∧ dst ≠ 0xA9FEFFFF#32 := by
  unfold validUnicast4 AddressesRoutes.thisNetwork4 AddressesRoutes.classify
  simp only [beq_eq_false_iff_ne]
  constructor
  · rintro ⟨h0, h127, h14, single⟩
    have hnz : dst.toNat ≠ 0 := by omega
    have hne14 : dst.toNat / 2 ^ 28 ≠ 14 := by omega
    refine ⟨h0, ?_, ?_, h14, single⟩
    · simp only [hnz, h127, hne14, ↓reduceIte]
      split <;> [decide; (split <;> decide)]
    · simp only [hnz, h127, hne14, ↓reduceIte]
      split <;> [decide; (split <;> decide)]
  · rintro ⟨h0, hlb, _, h14⟩
    have hnz : dst.toNat ≠ 0 := by omega
    refine ⟨h0, ?_, h14⟩
    intro h127
    simp only [hnz, h127, ↓reduceIte] at hlb
    exact hlb rfl

/-- `validUnicast6` agrees with `AddressesRoutes.classify`: excludes `::`
(`.unspecified`), `::1` (`.loopback`), and `ff00::/8` (`.multicast`). -/
theorem validUnicast6_iff_classify (dst : BitVec 128) :
    validUnicast6 dst ↔
      AddressesRoutes.classify (.v6 dst) ≠ .unspecified ∧
      AddressesRoutes.classify (.v6 dst) ≠ .loopback ∧
      AddressesRoutes.classify (.v6 dst) ≠ .multicast := by
  unfold validUnicast6 AddressesRoutes.classify
  have h0_iff : dst ≠ 0#128 ↔ dst.toNat ≠ 0 := by
    constructor
    · intro h heq; exact h (BitVec.eq_of_toNat_eq heq)
    · intro h heq; exact h (by rw [heq]; rfl)
  have h1_iff : dst ≠ 1#128 ↔ dst.toNat ≠ 1 := by
    constructor
    · intro h heq; exact h (BitVec.eq_of_toNat_eq heq)
    · intro h heq; exact h (by rw [heq]; rfl)
  rw [h0_iff, h1_iff]
  constructor
  · rintro ⟨h0, h1, h255⟩
    simp only [h0, h1, h255, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩ <;> (split <;> decide)
  · rintro ⟨hu, hlb, hm⟩
    have h0 : dst.toNat ≠ 0 := by
      intro h; simp only [h, ↓reduceIte] at hu; exact hu rfl
    have h1 : dst.toNat ≠ 1 := by
      intro h; simp only [h, ↓reduceIte] at hlb; exact hlb rfl
    have h255 : dst.toNat / 2 ^ 120 ≠ 255 := by
      intro h; simp only [h0, h1, h, ↓reduceIte] at hm; exact hm rfl
    exact ⟨h0, h1, h255⟩

/-- `LongestPrefixRoute4` on static routes with expiry agrees with
`AddressesRoutes.LongestMatch` on the active route table `activeRoutes4`. -/
theorem longestPrefixRoute4_iff_longestMatch
    (routes : List StaticRoute4) (dst : BitVec 32) (now : Nat)
    (res : Option (BitVec 32)) :
    LongestPrefixRoute4 routes dst now res ↔
      match res with
      | none =>
        AddressesRoutes.LongestMatch (activeRoutes4 routes now) (.v4 dst) none
      | some gw =>
        ∃ row, AddressesRoutes.LongestMatch (activeRoutes4 routes now) (.v4 dst) (some row) ∧
          row.action = .forward gw := by
  cases res with
  | none =>
    simp only [LongestPrefixRoute4, AddressesRoutes.LongestMatch, activeRoutes4,
      List.mem_filterMap]
    constructor
    · intro hnone row hmem
      rcases hmem with ⟨r, hr, hsome⟩
      split at hsome
      · rename_i hact
        cases hsome
        cases hcont : AddressesRoutes.contains ⟨.v4 r.netPrefix, ⟨r.prefixLen, Nat.lt_succ_of_le hact.2.1⟩⟩ (.v4 dst)
        · rfl
        · exfalso
          exact hnone r hr ⟨hact.1, hact.2.1, hact.2.2,
            (cidrMask4_iff_contains r.netPrefix dst r.prefixLen hact.2.1).mpr hcont⟩
      · cases hsome
    · intro hnone r hr hm
      have hact : now < r.expiresAt ∧ r.prefixLen ≤ 32 ∧ r.gateway ≠ 0#32 :=
        ⟨hm.1, hm.2.1, hm.2.2.1⟩
      have hrow : AddressesRoutes.Route.mk
          (AddressesRoutes.Prefix.mk (.v4 r.netPrefix) ⟨r.prefixLen, Nat.lt_succ_of_le hm.2.1⟩)
          (.forward r.gateway) ∈
          routes.filterMap (fun r =>
            if h : now < r.expiresAt ∧ r.prefixLen ≤ 32 ∧ r.gateway ≠ 0#32 then
              some ⟨⟨.v4 r.netPrefix, ⟨r.prefixLen, Nat.lt_succ_of_le h.2.1⟩⟩, .forward r.gateway⟩
            else none) := by
        rw [List.mem_filterMap]
        exact ⟨r, hr, by simp [hact]⟩
      have hfalse := hnone _ (List.mem_filterMap.mp hrow)
      have htrue := (cidrMask4_iff_contains r.netPrefix dst r.prefixLen hm.2.1).mp hm.2.2.2
      rw [htrue] at hfalse
      cases hfalse
  | some gw =>
    simp only [LongestPrefixRoute4, AddressesRoutes.LongestMatch, activeRoutes4]
    constructor
    · rintro ⟨r, hr, hm, hgw, hmax⟩
      have hact : now < r.expiresAt ∧ r.prefixLen ≤ 32 ∧ r.gateway ≠ 0#32 :=
        ⟨hm.1, hm.2.1, hm.2.2.1⟩
      refine ⟨⟨⟨.v4 r.netPrefix, ⟨r.prefixLen, Nat.lt_succ_of_le hm.2.1⟩⟩, .forward r.gateway⟩,
        ⟨?_, ?_, ?_⟩, by simp [hgw]⟩
      · rw [List.mem_filterMap]
        exact ⟨r, hr, by simp [hact]⟩
      · exact (cidrMask4_iff_contains r.netPrefix dst r.prefixLen hm.2.1).mp hm.2.2.2
      · intro other hmem hcont
        rw [List.mem_filterMap] at hmem
        rcases hmem with ⟨r', hr', hsome⟩
        split at hsome
        · rename_i hact'
          cases hsome
          exact hmax r' hr' ⟨hact'.1, hact'.2.1, hact'.2.2,
            (cidrMask4_iff_contains r'.netPrefix dst r'.prefixLen hact'.2.1).mpr hcont⟩
        · cases hsome
    · rintro ⟨row, ⟨hmem, hcont, hmax⟩, hact_eq⟩
      rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨r, hr, hsome⟩
      split at hsome
      · rename_i hact
        cases hsome
        simp only [AddressesRoutes.Action.forward.injEq] at hact_eq
        refine ⟨r, hr, ⟨hact.1, hact.2.1, hact.2.2,
          (cidrMask4_iff_contains r.netPrefix dst r.prefixLen hact.2.1).mpr hcont⟩, hact_eq, ?_⟩
        intro r' hr' hm'
        have hact' : now < r'.expiresAt ∧ r'.prefixLen ≤ 32 ∧ r'.gateway ≠ 0#32 :=
          ⟨hm'.1, hm'.2.1, hm'.2.2.1⟩
        have hmem' : AddressesRoutes.Route.mk
            (AddressesRoutes.Prefix.mk (.v4 r'.netPrefix) ⟨r'.prefixLen, Nat.lt_succ_of_le hm'.2.1⟩)
            (.forward r'.gateway) ∈
            routes.filterMap (fun r =>
              if h : now < r.expiresAt ∧ r.prefixLen ≤ 32 ∧ r.gateway ≠ 0#32 then
                some ⟨⟨.v4 r.netPrefix, ⟨r.prefixLen, Nat.lt_succ_of_le h.2.1⟩⟩, .forward r.gateway⟩
              else none) := by
          rw [List.mem_filterMap]
          exact ⟨r', hr', by simp [hact']⟩
        exact hmax _ hmem' ((cidrMask4_iff_contains r'.netPrefix dst r'.prefixLen hm'.2.1).mp hm'.2.2.2)
      · cases hsome

/-- `LongestPrefixRoute6` on static routes with expiry agrees with
`AddressesRoutes.LongestMatch` on the active route table `activeRoutes6`. -/
theorem longestPrefixRoute6_iff_longestMatch
    (routes : List StaticRoute6) (dst : BitVec 128) (now : Nat)
    (res : Option (BitVec 128)) :
    LongestPrefixRoute6 routes dst now res ↔
      match res with
      | none =>
        AddressesRoutes.LongestMatch (activeRoutes6 routes now) (.v6 dst) none
      | some gw =>
        ∃ row, AddressesRoutes.LongestMatch (activeRoutes6 routes now) (.v6 dst) (some row) ∧
          row.action = .forward gw := by
  cases res with
  | none =>
    simp only [LongestPrefixRoute6, AddressesRoutes.LongestMatch, activeRoutes6,
      List.mem_filterMap]
    constructor
    · intro hnone row hmem
      rcases hmem with ⟨r, hr, hsome⟩
      split at hsome
      · rename_i hact
        cases hsome
        cases hcont : AddressesRoutes.contains ⟨.v6 r.netPrefix, ⟨r.prefixLen, Nat.lt_succ_of_le hact.2.1⟩⟩ (.v6 dst)
        · rfl
        · exfalso
          exact hnone r hr ⟨hact.1, hact.2.1, hact.2.2,
            (cidrMask6_iff_contains r.netPrefix dst r.prefixLen hact.2.1).mpr hcont⟩
      · cases hsome
    · intro hnone r hr hm
      have hact : now < r.expiresAt ∧ r.prefixLen ≤ 128 ∧ r.gateway ≠ 0#128 :=
        ⟨hm.1, hm.2.1, hm.2.2.1⟩
      have hrow : AddressesRoutes.Route.mk
          (AddressesRoutes.Prefix.mk (.v6 r.netPrefix) ⟨r.prefixLen, Nat.lt_succ_of_le hm.2.1⟩)
          (.forward r.gateway) ∈
          routes.filterMap (fun r =>
            if h : now < r.expiresAt ∧ r.prefixLen ≤ 128 ∧ r.gateway ≠ 0#128 then
              some ⟨⟨.v6 r.netPrefix, ⟨r.prefixLen, Nat.lt_succ_of_le h.2.1⟩⟩, .forward r.gateway⟩
            else none) := by
        rw [List.mem_filterMap]
        exact ⟨r, hr, by simp [hact]⟩
      have hfalse := hnone _ (List.mem_filterMap.mp hrow)
      have htrue := (cidrMask6_iff_contains r.netPrefix dst r.prefixLen hm.2.1).mp hm.2.2.2
      rw [htrue] at hfalse
      cases hfalse
  | some gw =>
    simp only [LongestPrefixRoute6, AddressesRoutes.LongestMatch, activeRoutes6]
    constructor
    · rintro ⟨r, hr, hm, hgw, hmax⟩
      have hact : now < r.expiresAt ∧ r.prefixLen ≤ 128 ∧ r.gateway ≠ 0#128 :=
        ⟨hm.1, hm.2.1, hm.2.2.1⟩
      refine ⟨⟨⟨.v6 r.netPrefix, ⟨r.prefixLen, Nat.lt_succ_of_le hm.2.1⟩⟩, .forward r.gateway⟩,
        ⟨?_, ?_, ?_⟩, by simp [hgw]⟩
      · rw [List.mem_filterMap]
        exact ⟨r, hr, by simp [hact]⟩
      · exact (cidrMask6_iff_contains r.netPrefix dst r.prefixLen hm.2.1).mp hm.2.2.2
      · intro other hmem hcont
        rw [List.mem_filterMap] at hmem
        rcases hmem with ⟨r', hr', hsome⟩
        split at hsome
        · rename_i hact'
          cases hsome
          exact hmax r' hr' ⟨hact'.1, hact'.2.1, hact'.2.2,
            (cidrMask6_iff_contains r'.netPrefix dst r'.prefixLen hact'.2.1).mpr hcont⟩
        · cases hsome
    · rintro ⟨row, ⟨hmem, hcont, hmax⟩, hact_eq⟩
      rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨r, hr, hsome⟩
      split at hsome
      · rename_i hact
        cases hsome
        simp only [AddressesRoutes.Action.forward.injEq] at hact_eq
        refine ⟨r, hr, ⟨hact.1, hact.2.1, hact.2.2,
          (cidrMask6_iff_contains r.netPrefix dst r.prefixLen hact.2.1).mpr hcont⟩, hact_eq, ?_⟩
        intro r' hr' hm'
        have hact' : now < r'.expiresAt ∧ r'.prefixLen ≤ 128 ∧ r'.gateway ≠ 0#128 :=
          ⟨hm'.1, hm'.2.1, hm'.2.2.1⟩
        have hmem' : AddressesRoutes.Route.mk
            (AddressesRoutes.Prefix.mk (.v6 r'.netPrefix) ⟨r'.prefixLen, Nat.lt_succ_of_le hm'.2.1⟩)
            (.forward r'.gateway) ∈
            routes.filterMap (fun r =>
              if h : now < r.expiresAt ∧ r.prefixLen ≤ 128 ∧ r.gateway ≠ 0#128 then
                some ⟨⟨.v6 r.netPrefix, ⟨r.prefixLen, Nat.lt_succ_of_le h.2.1⟩⟩, .forward r.gateway⟩
              else none) := by
          rw [List.mem_filterMap]
          exact ⟨r', hr', by simp [hact']⟩
        exact hmax _ hmem' ((cidrMask6_iff_contains r'.netPrefix dst r'.prefixLen hm'.2.1).mp hm'.2.2.2)
      · cases hsome

namespace Witnesses
/-! ### 1. `routeMatches4` witnesses -/

/-- Positive witness: active `/24` IPv4 route matches destination inside prefix. -/
theorem routeMatches4_pos_active :
    routeMatches4 500 dst4Rfc1812 route4Slash24 := by
  unfold routeMatches4 route4Slash24 dst4Rfc1812 gw4A cidrMask4
  decide

/-- Negative witness: IPv4 route at exact expiry boundary (`now = expiresAt`) does not match. -/
theorem routeMatches4_neg_expired :
    ¬ routeMatches4 1000 dst4Rfc1812 route4Slash24 := by
  intro h
  exact absurd h.1 (by decide)

/-- Negative witness: IPv4 route with non-matching prefix does not match. -/
theorem routeMatches4_neg_nonmatching_prefix :
    ¬ routeMatches4 500 dst4Other route4Slash24 := by
  unfold routeMatches4 route4Slash24 dst4Other gw4A cidrMask4
  decide

/-- Negative witness: IPv4 route with zero gateway (`0.0.0.0`) does not match. -/
theorem routeMatches4_neg_zero_gateway :
    ¬ routeMatches4 500 dst4Rfc1812 route4ZeroGw := by
  unfold routeMatches4 route4ZeroGw
  decide

/-! ### 2. `routeMatches6` witnesses -/

/-- Positive witness: active `/48` IPv6 route matches destination inside prefix. -/
theorem routeMatches6_pos_active :
    routeMatches6 500 dst6Doc route6Slash48 := by
  unfold routeMatches6 route6Slash48 dst6Doc gw6A cidrMask6
  decide

/-- Negative witness: IPv6 route at exact expiry boundary (`now = expiresAt`) does not match. -/
theorem routeMatches6_neg_expired :
    ¬ routeMatches6 1000 dst6Doc route6Slash48 := by
  intro h
  exact absurd h.1 (by decide)

/-- Negative witness: IPv6 route with non-matching `/48` prefix does not match. -/
theorem routeMatches6_neg_nonmatching_prefix :
    ¬ routeMatches6 500 dst6Other route6Slash48 := by
  unfold routeMatches6 route6Slash48 dst6Other gw6A cidrMask6
  decide

/-! ### 3. `LongestPrefixRoute4` witnesses -/

/-- Positive witness (RFC 1812 §5.2.4.3): `/24` beats `/16` and `/8` for `10.144.2.5`. -/
theorem longestPrefixRoute4_pos_slash24_beats_16_and_8 :
    LongestPrefixRoute4 [route4Slash8, route4Slash16, route4Slash24] dst4Rfc1812 500 (some gw4A) := by
  refine ⟨route4Slash24, by simp, routeMatches4_pos_active, rfl, ?_⟩
  intro r' hr' _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl | rfl <;> decide

/-- Negative witness: `/16` gateway is rejected when `/24` also matches `10.144.2.5`. -/
theorem longestPrefixRoute4_neg_slash16_rejected :
    ¬ LongestPrefixRoute4 [route4Slash8, route4Slash16, route4Slash24] dst4Rfc1812 500 (some gw4B) := by
  rintro ⟨r, hr, _, hgw, hmax⟩
  have hle : route4Slash24.prefixLen ≤ r.prefixLen :=
    hmax route4Slash24 (by simp) routeMatches4_pos_active
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact absurd hle (by decide)
  · exact absurd hle (by decide)
  · exact absurd hgw (by decide)

/-- Positive witness: returns `none` when all matching IPv4 routes have expired. -/
theorem longestPrefixRoute4_pos_none_when_expired :
    LongestPrefixRoute4 [route4Slash8, route4Slash16, route4Slash24] dst4Rfc1812 1000 none := by
  intro r hr hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> exact absurd hm.1 (by decide)

/-! ### 4. `LongestPrefixRoute6` witnesses -/

/-- Positive witness: `/48` beats `/32` for `2001:db8:abcd:1::5`. -/
theorem longestPrefixRoute6_pos_slash48_beats_32 :
    LongestPrefixRoute6 [route6Slash32, route6Slash48] dst6Doc 500 (some gw6A) := by
  refine ⟨route6Slash48, by simp, routeMatches6_pos_active, rfl, ?_⟩
  intro r' hr' _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl <;> decide

/-- Negative witness: `/32` gateway is rejected when `/48` also matches. -/
theorem longestPrefixRoute6_neg_slash32_rejected :
    ¬ LongestPrefixRoute6 [route6Slash32, route6Slash48] dst6Doc 500 (some gw6B) := by
  rintro ⟨r, hr, _, hgw, hmax⟩
  have hle : route6Slash48.prefixLen ≤ r.prefixLen :=
    hmax route6Slash48 (by simp) routeMatches6_pos_active
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact absurd hle (by decide)
  · exact absurd hgw (by decide)

/-- Positive witness: returns `none` when all matching IPv6 routes have expired. -/
theorem longestPrefixRoute6_pos_none_when_expired :
    LongestPrefixRoute6 [route6Slash32, route6Slash48] dst6Doc 1000 none := by
  intro r hr hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> exact absurd hm.1 (by decide)

/-! ### 5. `validUnicast4` witnesses -/

/-- Positive witness: `192.0.2.1` is a valid IPv4 unicast address. -/
theorem validUnicast4_pos_doc : validUnicast4 0xc0000201#32 := by
  unfold validUnicast4; decide

/-- Negative witness: `0.0.0.1` (`0/8`) is not a valid IPv4 unicast address. -/
theorem validUnicast4_neg_this_network : ¬ validUnicast4 0x00000001#32 := by
  unfold validUnicast4; decide

/-- Negative witness: `127.0.0.1` (`127/8` loopback) is not a valid IPv4 unicast address. -/
theorem validUnicast4_neg_loopback : ¬ validUnicast4 0x7f000001#32 := by
  unfold validUnicast4; decide

/-- Negative witness: `224.0.0.1` (`224/4` multicast) is not a valid IPv4 unicast address. -/
theorem validUnicast4_neg_multicast : ¬ validUnicast4 0xe0000001#32 := by
  unfold validUnicast4; decide

/-- Negative witness: `255.255.255.255` (limited broadcast / `240/4`) is not valid IPv4 unicast. -/
theorem validUnicast4_neg_limited_broadcast : ¬ validUnicast4 0xffffffff#32 := by
  unfold validUnicast4; decide

/-- Negative witness: 169.254.255.255, the broadcast address of the Link-Local prefix, is not valid IPv4 unicast. -/
theorem validUnicast4_neg_link_local_broadcast : ¬ validUnicast4 0xa9feffff#32 := by
  unfold validUnicast4; decide

/-! ### 6. `validUnicast6` witnesses -/

/-- Positive witness: `2001:db8::1` is a valid IPv6 unicast address. -/
theorem validUnicast6_pos_doc : validUnicast6 0x20010db8000000000000000000000001#128 := by
  unfold validUnicast6; decide

/-- Negative witness: `::` (unspecified) is not a valid IPv6 unicast address. -/
theorem validUnicast6_neg_unspecified : ¬ validUnicast6 0#128 := by
  unfold validUnicast6; decide

/-- Negative witness: `::1` (loopback) is not a valid IPv6 unicast address. -/
theorem validUnicast6_neg_loopback : ¬ validUnicast6 1#128 := by
  unfold validUnicast6; decide

/-- Negative witness: `ff02::1` (multicast) is not a valid IPv6 unicast address. -/
theorem validUnicast6_neg_multicast : ¬ validUnicast6 0xff020000000000000000000000000001#128 := by
  unfold validUnicast6; decide

/-! ### 7. `AnyIpAccepts4` witnesses -/

/-- Positive witness: `AnyIpAccepts4` accepts when `anyIp = true`, unicast,
`linkBroadcast = false`, and LPM gateway is an own address. -/
theorem anyIpAccepts4_pos_accepted :
    AnyIpAccepts4 true [gw4A] [route4Slash24] dst4Rfc1812 500 false true := by
  refine ⟨fun _ => ⟨rfl, rfl, by unfold validUnicast4 dst4Rfc1812; decide,
    ⟨gw4A, ⟨route4Slash24, by simp, routeMatches4_pos_active, rfl, by
      intro r' hr' _; simp at hr'; subst hr'; exact Nat.le_refl _⟩, by simp⟩⟩,
    fun _ => rfl⟩

/-- Negative witness: `AnyIpAccepts4` rejects acceptance when `anyIp = false`. -/
theorem anyIpAccepts4_neg_disabled :
    ¬ AnyIpAccepts4 false [gw4A] [route4Slash24] dst4Rfc1812 500 false true := by
  rintro ⟨h, _⟩
  exact Bool.false_ne_true (h rfl).1

/-- Negative witness: `AnyIpAccepts4` rejects acceptance on link-layer broadcast. -/
theorem anyIpAccepts4_neg_link_broadcast :
    ¬ AnyIpAccepts4 true [gw4A] [route4Slash24] dst4Rfc1812 500 true true := by
  rintro ⟨h, _⟩
  exact Bool.noConfusion (h rfl).2.1

/-- Negative witness: `AnyIpAccepts4` rejects acceptance when LPM gateway is foreign. -/
theorem anyIpAccepts4_neg_foreign_gateway :
    ¬ AnyIpAccepts4 true [gw4B] [route4Slash24] dst4Rfc1812 500 false true := by
  rintro ⟨h, _⟩
  rcases (h rfl).2.2.2 with ⟨gw, ⟨r, hr, _, hgw, _⟩, hown⟩
  simp only [List.mem_singleton] at hr hown
  subst hr
  rw [hown] at hgw
  exact absurd hgw (by decide)

/-! ### 8. `AnyIpAccepts6` witnesses -/

/-- Positive witness: `AnyIpAccepts6` accepts when `anyIp = true`, unicast,
not duplicate, and LPM gateway is an own address. -/
theorem anyIpAccepts6_pos_accepted :
    AnyIpAccepts6 true [gw6A] [] [route6Slash48] dst6Doc 500 true := by
  refine ⟨fun _ => ⟨rfl, by unfold validUnicast6 dst6Doc; decide, by simp,
    ⟨gw6A, ⟨route6Slash48, by simp, routeMatches6_pos_active, rfl, by
      intro r' hr' _; simp at hr'; subst hr'; exact Nat.le_refl _⟩, by simp⟩⟩,
    fun _ => rfl⟩

/-- Positive witness: `AnyIpAccepts6` still accepts when another address is duplicate. -/
theorem anyIpAccepts6_pos_other_duplicate :
    AnyIpAccepts6 true [gw6A] [dst6Other] [route6Slash48] dst6Doc 500 true := by
  refine ⟨fun _ => ⟨rfl, by unfold validUnicast6 dst6Doc; decide,
    by unfold dst6Doc dst6Other; decide,
    ⟨gw6A, ⟨route6Slash48, by simp, routeMatches6_pos_active, rfl, by
      intro r' hr' _; simp at hr'; subst hr'; exact Nat.le_refl _⟩, by simp⟩⟩,
    fun _ => rfl⟩

/-- Negative witness: `AnyIpAccepts6` rejects acceptance when `anyIp = false`. -/
theorem anyIpAccepts6_neg_disabled :
    ¬ AnyIpAccepts6 false [gw6A] [] [route6Slash48] dst6Doc 500 true := by
  rintro ⟨h, _⟩
  exact Bool.false_ne_true (h rfl).1

/-- Negative witness: `AnyIpAccepts6` rejects acceptance when `dst` is a duplicate. -/
theorem anyIpAccepts6_neg_duplicate :
    ¬ AnyIpAccepts6 true [gw6A] [dst6Doc] [route6Slash48] dst6Doc 500 true := by
  rintro ⟨h, _⟩
  exact (h rfl).2.2.1 (by simp)

/-- Negative witness: `AnyIpAccepts6` rejects acceptance when LPM gateway is foreign. -/
theorem anyIpAccepts6_neg_foreign_gateway :
    ¬ AnyIpAccepts6 true [gw6B] [] [route6Slash48] dst6Doc 500 true := by
  rintro ⟨h, _⟩
  rcases (h rfl).2.2.2 with ⟨gw, ⟨r, hr, _, hgw, _⟩, hown⟩
  simp only [List.mem_singleton] at hr hown
  subst hr
  rw [hown] at hgw
  exact absurd hgw (by decide)

/-! ### 9. `rfc6724Scope6` witnesses -/

/-- Positive witness: loopback `::1` has RFC 6724 link-local scope (2). -/
theorem rfc6724Scope6_pos_loopback : rfc6724Scope6 1#128 = 2 := by
  unfold rfc6724Scope6; decide

/-- Positive witness: link-local unicast `fe80::1` has scope 2. -/
theorem rfc6724Scope6_pos_link_local :
    rfc6724Scope6 0xfe800000000000000000000000000001#128 = 2 := by
  unfold rfc6724Scope6; decide

/-- Positive witness: multicast `ff05::1` extracts its 4-bit scope nibble (5). -/
theorem rfc6724Scope6_pos_multicast_nibble :
    rfc6724Scope6 0xff050000000000000000000000000001#128 = 5 := by
  unfold rfc6724Scope6; decide

/-- Positive witness: global unicast `2001:db8::1` has scope 14. -/
theorem rfc6724Scope6_pos_global :
    rfc6724Scope6 0x20010db8000000000000000000000001#128 = 14 := by
  unfold rfc6724Scope6; decide

/-- Negative witness: global unicast `2001:db8::1` does not have link-local scope. -/
theorem rfc6724Scope6_neg_global_not_link_local :
    rfc6724Scope6 0x20010db8000000000000000000000001#128 ≠ 2 := by
  unfold rfc6724Scope6; decide

/-! ### 10. `rfc6724CommonPrefixLen6` witnesses -/

/-- Positive witness (RFC 6724 §2.2): `CommonPrefixLen(fe80::1, fe80::2)` is capped at `/64`. -/
theorem rfc6724CommonPrefixLen6_pos_capped_64 :
    rfc6724CommonPrefixLen6
      0xfe800000000000000000000000000001#128 64
      0xfe800000000000000000000000000002#128 = 64 := by
  decide

/-- Negative witness: addresses differing in bit 0 (`2001:...` vs `fe80:...`) have common prefix 0. -/
theorem rfc6724CommonPrefixLen6_neg_first_bit_differs :
    rfc6724CommonPrefixLen6
      0x20010db8000000000000000000000001#128 64
      0xfe800000000000000000000000000001#128 = 0 := by
  decide

/-- Positive witness: global unicast candidate is valid under RFC 6724 §4. -/
theorem rfc6724CandidateValid6_pos_global : rfc6724CandidateValid6 cand6GlobalA := by
  unfold rfc6724CandidateValid6 cand6GlobalA; decide

/-- Negative witness: unspecified `::` is not a valid RFC 6724 §4 candidate. -/
theorem rfc6724CandidateValid6_neg_unspecified : ¬ rfc6724CandidateValid6 cand6Unspec := by
  unfold rfc6724CandidateValid6 cand6Unspec; decide

/-- Negative witness: multicast `ff02::1` is not a valid RFC 6724 §4 candidate. -/
theorem rfc6724CandidateValid6_neg_multicast : ¬ rfc6724CandidateValid6 cand6Multicast := by
  unfold rfc6724CandidateValid6 cand6Multicast; decide

/-- Positive witness (Rule 1): same address beats a different address. -/
theorem rfc6724Prefer6_pos_rule1_same_addr :
    Rfc6724Prefer6 cand6GlobalA cand6GlobalB cand6GlobalA.address := by
  unfold Rfc6724Prefer6 cand6GlobalA cand6GlobalB
  decide

/-- Positive witness (Rule 2): matching link-local scope beats larger global scope for link-local dst. -/
theorem rfc6724Prefer6_pos_rule2_matching_scope :
    Rfc6724Prefer6 cand6LinkLocal cand6GlobalA dst6LinkLocalPeer := by
  unfold Rfc6724Prefer6 rfc6724Scope6 cand6LinkLocal cand6GlobalA dst6LinkLocalPeer
  decide

/-- Positive witness (Rule 2): global scope beats too-small link-local scope for global dst. -/
theorem rfc6724Prefer6_pos_rule2_sufficient_scope :
    Rfc6724Prefer6 cand6GlobalA cand6LinkLocal dst6GlobalPeer := by
  unfold Rfc6724Prefer6 rfc6724Scope6 cand6GlobalA cand6LinkLocal dst6GlobalPeer
  decide

/-- Positive witness (Rule 8): longer common prefix beats shorter common prefix within same scope. -/
theorem rfc6724Prefer6_pos_rule8_longer_prefix :
    Rfc6724Prefer6 cand6GlobalA cand6GlobalB dst6GlobalPeer := by
  unfold Rfc6724Prefer6 rfc6724Scope6 cand6GlobalA cand6GlobalB dst6GlobalPeer
  decide

/-- Positive witness (Rule 3): a preferred address beats a deprecated one of
the same scope, though the deprecated one has the longer common prefix
(Rule 8 comes after Rule 3). -/
theorem rfc6724Prefer6_pos_rule3_avoid_deprecated :
    Rfc6724Prefer6 cand6GlobalB cand6GlobalADeprecated dst6GlobalPeer := by
  unfold Rfc6724Prefer6 rfc6724Scope6 cand6GlobalB cand6GlobalADeprecated dst6GlobalPeer
  decide

/-- Negative witness (Rule 3): a deprecated address is not preferred over a
preferred one of the same scope, whatever its common prefix. -/
theorem rfc6724Prefer6_neg_rule3_deprecated_not_preferred :
    ¬ Rfc6724Prefer6 cand6GlobalADeprecated cand6GlobalB dst6GlobalPeer := by
  unfold Rfc6724Prefer6 rfc6724Scope6 cand6GlobalB cand6GlobalADeprecated dst6GlobalPeer
  decide

/-- Positive witness (Rule 6): the address with the destination's label beats
the 6to4 address, though the 6to4 one has the longer common prefix (Rule 8 comes
after Rule 6). -/
theorem rfc6724Prefer6_pos_rule6_matching_label :
    rfc6724CommonPrefixLen6 cand6SixToFour.address 64 dst6Label1 >
      rfc6724CommonPrefixLen6 cand6Native.address 64 dst6Label1 ∧
    Rfc6724Prefer6 cand6Native cand6SixToFour dst6Label1 := by
  unfold Rfc6724Prefer6 cand6Native cand6SixToFour dst6Label1
  decide

/-- Negative witness (Rule 6): the 6to4 address is not preferred for a
destination with another label. -/
theorem rfc6724Prefer6_neg_rule6_other_label :
    ¬ Rfc6724Prefer6 cand6SixToFour cand6Native dst6Label1 := by
  unfold Rfc6724Prefer6 cand6Native cand6SixToFour dst6Label1
  decide

/-- Negative witness: `Rfc6724Prefer6` is irreflexive (`¬ Prefer sa sa dst`). -/
theorem rfc6724Prefer6_neg_irreflexive :
    ¬ Rfc6724Prefer6 cand6GlobalA cand6GlobalA dst6GlobalPeer := by
  unfold Rfc6724Prefer6 rfc6724Scope6 cand6GlobalA dst6GlobalPeer
  decide

/-- Negative witness: reverse of Rule 8 preference is false. -/
theorem rfc6724Prefer6_neg_reverse_false :
    ¬ Rfc6724Prefer6 cand6GlobalB cand6GlobalA dst6GlobalPeer := by
  unfold Rfc6724Prefer6 rfc6724Scope6 cand6GlobalA cand6GlobalB dst6GlobalPeer
  decide

/-! ### 13. `Rfc6724SourceSelect6` witnesses -/

/-- Positive witness: selects global candidate over link-local for global destination. -/
theorem rfc6724SourceSelect6_pos_global_over_link_local :
    Rfc6724SourceSelect6 [cand6LinkLocal, cand6GlobalA] dst6GlobalPeer (some cand6GlobalA.address) := by
  refine ⟨cand6GlobalA, by simp, rfc6724CandidateValid6_pos_global, rfl, ?_⟩
  intro c hc _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · unfold Rfc6724Prefer6 rfc6724Scope6 cand6LinkLocal cand6GlobalA dst6GlobalPeer; decide
  · exact rfc6724Prefer6_neg_irreflexive

/-- Negative witness: rejects link-local candidate when global candidate is available for global dst. -/
theorem rfc6724SourceSelect6_neg_link_local_rejected :
    ¬ Rfc6724SourceSelect6 [cand6LinkLocal, cand6GlobalA] dst6GlobalPeer (some cand6LinkLocal.address) := by
  rintro ⟨s, hs, _, haddr, hmax⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hmax cand6GlobalA (by simp) rfc6724CandidateValid6_pos_global
      rfc6724Prefer6_pos_rule2_sufficient_scope
  · exact absurd haddr (by decide)

/-- Positive witness (Rule 6): of 2001:db8::1 and 2002::1, the source for
2003::1 is 2001:db8::1. -/
theorem rfc6724SourceSelect6_pos_matching_label :
    Rfc6724SourceSelect6 [cand6Native, cand6SixToFour] dst6Label1 (some cand6Native.address) := by
  refine ⟨cand6Native, by simp, by unfold rfc6724CandidateValid6 cand6Native; decide, rfl, ?_⟩
  intro c hc _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · unfold Rfc6724Prefer6 cand6Native dst6Label1; decide
  · exact rfc6724Prefer6_neg_rule6_other_label

/-- Negative witness (Rule 6): 2002::1 is not the source for 2003::1. -/
theorem rfc6724SourceSelect6_neg_other_label :
    ¬ Rfc6724SourceSelect6 [cand6Native, cand6SixToFour] dst6Label1 (some cand6SixToFour.address) := by
  rintro ⟨s, hs, _, haddr, hmax⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact absurd haddr (by decide)
  · exact hmax cand6Native (by simp) (by unfold rfc6724CandidateValid6 cand6Native; decide)
      rfc6724Prefer6_pos_rule6_matching_label.2

/-- Positive witness: returns `none` when no candidate is valid under RFC 6724 §4. -/
theorem rfc6724SourceSelect6_pos_none_when_no_valid :
    Rfc6724SourceSelect6 [cand6Unspec, cand6Multicast] dst6GlobalPeer none := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact rfc6724CandidateValid6_neg_unspecified
  · exact rfc6724CandidateValid6_neg_multicast

/-- Positive witness: `192.0.2.10/24` matches destination `192.0.2.99`. -/
theorem ip4PrefixMatches_pos_matching_24 :
    ip4PrefixMatches dst4Same24 cand4Net24 := by
  unfold ip4PrefixMatches validUnicast4 cand4Net24 dst4Same24 cidrMask4
  decide

/-- Negative witness: `192.0.2.10/24` does not match destination `203.0.113.1`. -/
theorem ip4PrefixMatches_neg_different_subnet :
    ¬ ip4PrefixMatches dst4OffLink cand4Net24 := by
  unfold ip4PrefixMatches validUnicast4 cand4Net24 dst4OffLink cidrMask4
  decide

/-! ### 15. `SourceSelect4` witnesses -/

/-- Positive witness: exact address match wins in `SourceSelect4`. -/
theorem sourceSelect4_pos_exact_match :
    SourceSelect4 [cand4OtherNet, cand4Net24] cand4Net24.address (some cand4Net24.address) := by
  refine ⟨⟨cand4Net24, by simp, by unfold validUnicast4 cand4Net24; decide, rfl⟩,
    fun _ => rfl,
    fun hno _ => False.elim (hno ⟨cand4Net24, by simp, by unfold validUnicast4 cand4Net24; decide, rfl⟩)⟩

/-- Positive witness: longest connected prefix (`/24`) beats `/16` and unrelated subnet. -/
theorem sourceSelect4_pos_longest_prefix_wins :
    SourceSelect4 [cand4OtherNet, cand4Net16, cand4Net24] dst4Same24 (some cand4Net24.address) := by
  refine ⟨⟨cand4Net24, by simp, by unfold validUnicast4 cand4Net24; decide, rfl⟩,
    ?_, ?_⟩
  · rintro ⟨c, hc, _, heq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact absurd heq (by decide)
  · intro _ _
    refine ⟨cand4Net24, by simp, ip4PrefixMatches_pos_matching_24, rfl, ?_⟩
    intro c hc _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide

/-- Negative witness: non-matching subnet candidate is rejected when a matching prefix exists. -/
theorem sourceSelect4_neg_other_subnet_rejected :
    ¬ SourceSelect4 [cand4OtherNet, cand4Net24] dst4Same24 (some cand4OtherNet.address) := by
  rintro ⟨_, _, hpref⟩
  have hnoExact : ¬ ∃ c ∈ [cand4OtherNet, cand4Net24], validUnicast4 c.address ∧ c.address = dst4Same24 := by
    rintro ⟨c, hc, _, heq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact absurd heq (by decide)
  have hex : ∃ c ∈ [cand4OtherNet, cand4Net24], ip4PrefixMatches dst4Same24 c :=
    ⟨cand4Net24, by simp, ip4PrefixMatches_pos_matching_24⟩
  rcases hpref hnoExact hex with ⟨s, hs, hsm, hsaddr, _⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact absurd hsm (by unfold ip4PrefixMatches validUnicast4 cand4OtherNet dst4Same24 cidrMask4; decide)
  · exact absurd hsaddr (by decide)

/-- Positive witness: falls back to first valid unicast candidate when no prefix matches. -/
theorem sourceSelect4_pos_fallback_first_valid :
    SourceSelect4 [cand4OtherNet, cand4Net24] dst4OffLink (some cand4OtherNet.address) := by
  refine ⟨⟨cand4OtherNet, by simp, by unfold validUnicast4 cand4OtherNet; decide, rfl⟩,
    ?_, ?_⟩
  · rintro ⟨c, hc, _, heq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact absurd heq (by decide)
  · intro _ ⟨c, hc, hcm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact absurd hcm (by unfold ip4PrefixMatches validUnicast4 cand4OtherNet dst4OffLink cidrMask4; decide)
    · exact absurd hcm ip4PrefixMatches_neg_different_subnet

end Witnesses
end FictionetSpec.Ip

end
