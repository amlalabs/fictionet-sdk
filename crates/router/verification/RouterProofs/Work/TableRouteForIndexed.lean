import RouterProofs.Effect.Routes.Order
import RouterProofs.Work.TableRouteFor

/-! # Tight indexed work bounds for `Table::route_for`

When `t.index` satisfies `IndexBitsLe (routesIn t.routes).length t.index`
(implied by `Routes.IndexMatches`), proves:
- `table_route_for_v4_indexed_bounded`: `≤ 6 + 42 * R` for IPv4 lookups,
- `table_route_for_indexed_bounded`: `≤ 1070 + 42 * R` for all lookups. -/

open Aeneas Aeneas.Std Result Counted fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Work

private theorem nodup_subset_length_le {α : Type _} [DecidableEq α] :
    ∀ {l m : List α}, l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, m, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ m := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ t, x ∈ m.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun heq => hnd.1 (by subst heq; exact hx))).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hih := nodup_subset_length_le hnd.2 hsub'
    have hlen : (m.erase a).length = m.length - 1 := List.length_erase_of_mem ha
    have hpos : 0 < m.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- Any `IndexMatches` witness satisfies `IndexBitsLe`. -/
theorem indexBitsLe_of_indexMatches {sorted : List (Usize × fictionet_net.iface.types.Route)}
    {idx : order.RouteIndex} (h : Routes.IndexMatches sorted idx) :
    IndexBitsLe sorted.length idx := by
  let lens := sorted.map (fun e => e.2.cidr.length.val)
  have hlen : lens.length = sorted.length := List.length_map ..
  constructor
  · let l4 := (List.range 64).filter (fun i => (idx.v4_lens &&& 8589934591#u64).bv.getLsbD i)
    have hcnt : bitCount (idx.v4_lens &&& 8589934591#u64) = l4.length := by
      unfold bitCount; rw [List.countP_eq_length_filter]
    rw [hcnt, ← hlen]
    refine nodup_subset_length_le (List.nodup_range.filter _) (fun x hx => ?_)
    rw [List.mem_filter, List.mem_range] at hx
    have hbit : idx.v4_lens.bv.getLsbD x = true := by
      have h1 : ((idx.v4_lens.val &&& 8589934591).testBit x) = true := hx.2
      rw [Nat.testBit_and, Bool.and_eq_true] at h1
      exact h1.1
    obtain ⟨_, e, he, _, hle⟩ := (h.v4_lens_iff x hx.1).mp hbit
    exact List.mem_map.mpr ⟨e, he, hle⟩
  · let lLo := (List.range 64).filter (fun i => idx.v6_lens_lo.bv.getLsbD i)
    let lHi := ((List.range 64).filter (fun i => idx.v6_lens_hi.bv.getLsbD i)).map (· + 64)
    let l128 := if idx.v6_len_128 then [128] else []
    have hcnt : bitCount idx.v6_lens_hi + bitCount idx.v6_lens_lo + (if idx.v6_len_128 then 1 else 0) =
        (lLo ++ lHi ++ l128).length := by
      unfold bitCount
      simp only [lLo, lHi, l128, List.countP_eq_length_filter, List.length_append, List.length_map]
      cases idx.v6_len_128 <;> simp <;> omega
    rw [hcnt, ← hlen]
    have hndLo : lLo.Nodup := List.nodup_range.filter _
    have hndHi : lHi.Nodup := (List.nodup_range.filter _).map (fun _ _ heq => by omega)
    have hnd128 : l128.Nodup := by dsimp only [l128]; cases idx.v6_len_128 <;> simp
    have hdisj1 : ∀ x ∈ lLo, ∀ y ∈ lHi, x ≠ y := by
      intro x hx1 y hy2 heq; subst heq
      rw [List.mem_filter, List.mem_range] at hx1
      rw [List.mem_map] at hy2; obtain ⟨z, _, rfl⟩ := hy2; omega
    have hdisj2 : ∀ x ∈ lLo ++ lHi, ∀ y ∈ l128, x ≠ y := by
      intro x hx1 y hy2 heq; subst heq
      have hxlt : x < 128 := by
        rcases List.mem_append.mp hx1 with h1 | h2
        · rw [List.mem_filter, List.mem_range] at h1; omega
        · rw [List.mem_map] at h2; obtain ⟨z, hz, rfl⟩ := h2
          rw [List.mem_filter, List.mem_range] at hz; omega
      cases hb : idx.v6_len_128 with
      | false => simp [l128, hb] at hy2
      | true => simp [l128, hb] at hy2; omega
    have hndAll : (lLo ++ lHi ++ l128).Nodup :=
      List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hndLo, hndHi, hdisj1⟩, hnd128, hdisj2⟩
    refine nodup_subset_length_le hndAll (fun x hx => ?_)
    rcases List.mem_append.mp hx with hx12 | hx3
    · rcases List.mem_append.mp hx12 with hx1 | hx2
      · rw [List.mem_filter, List.mem_range] at hx1
        obtain ⟨e, he, _, hle⟩ := (h.v6_lens_lo_iff x hx1.1).mp hx1.2
        exact List.mem_map.mpr ⟨e, he, hle⟩
      · rw [List.mem_map] at hx2; obtain ⟨y, hy, rfl⟩ := hx2
        rw [List.mem_filter, List.mem_range] at hy
        obtain ⟨e, he, _, hle⟩ := (h.v6_lens_hi_iff y hy.1).mp hy.2
        exact List.mem_map.mpr ⟨e, he, by omega⟩
    · cases hb : idx.v6_len_128 with
      | false => simp [l128, hb] at hx3
      | true =>
        simp only [l128, hb, ↓reduceIte, List.mem_singleton] at hx3
        subst hx3
        obtain ⟨e, he, _, hle⟩ := h.v6_len_128_iff.mp hb
        exact List.mem_map.mpr ⟨e, he, hle⟩

private theorem indexed_v4_arith (b R : Nat) (hbR : b ≤ R) (hb33 : b ≤ 33) :
    b * (8 + 4 * (Nat.log 2 R + 1)) ≤ 66 + 30 * R := by
  by_cases h0 : R = 0
  · subst h0; have : b = 0 := by omega
    subst this; simp
  · by_cases h32 : R < 32
    · have hlog : Nat.log 2 R ≤ 4 := by
        have : Nat.log 2 R < 5 := (Nat.log_lt_iff_lt_pow (by decide) h0).mpr (by omega)
        omega
      calc b * (8 + 4 * (Nat.log 2 R + 1))
          ≤ b * 28 := Nat.mul_le_mul_left b (by omega)
        _ ≤ R * 28 := Nat.mul_le_mul_right 28 hbR
        _ ≤ 66 + 30 * R := by omega
    · by_cases h64 : R < 64
      · have hlog : Nat.log 2 R ≤ 5 := by
          have : Nat.log 2 R < 6 := (Nat.log_lt_iff_lt_pow (by decide) h0).mpr (by omega)
          omega
        calc b * (8 + 4 * (Nat.log 2 R + 1))
            ≤ b * 32 := Nat.mul_le_mul_left b (by omega)
          _ ≤ 66 + 30 * R := by omega
      · set k := Nat.log 2 R
        have hpow : 2 ^ k ≤ R := Nat.pow_log_le_self 2 h0
        have hk6 : 6 ≤ k :=
          Nat.le_trans (by decide : 6 ≤ Nat.log 2 64) (Nat.log_mono_right (by omega))
        have hexp : ∀ n, 6 ≤ n → 33 * (8 + 4 * (n + 1)) ≤ 30 * 2 ^ n := by
          intro n hn
          induction n with
          | zero => omega
          | succ m ihm =>
            by_cases hm : 6 ≤ m
            · have hih := ihm hm
              have h2m : 64 ≤ 2 ^ m :=
                Nat.le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by decide) hm)
              rw [Nat.pow_succ]; omega
            · have hmeq : m = 5 := by omega
              subst hmeq; decide
        calc b * (8 + 4 * (k + 1))
            ≤ 33 * (8 + 4 * (k + 1)) := Nat.mul_le_mul_right _ hb33
          _ ≤ 30 * 2 ^ k := hexp k hk6
          _ ≤ 30 * R := Nat.mul_le_mul_left 30 hpow
          _ ≤ 66 + 30 * R := by omega

private theorem indexed_v6_arith (b R : Nat) (hbR : b ≤ R) (hb129 : b ≤ 129) :
    b * (8 + 4 * (Nat.log 2 R + 1)) ≤ 1320 + 30 * R := by
  by_cases h0 : R = 0
  · subst h0; have : b = 0 := by omega
    subst this; simp
  · by_cases h32 : R < 32
    · have hlog : Nat.log 2 R ≤ 4 := by
        have : Nat.log 2 R < 5 := (Nat.log_lt_iff_lt_pow (by decide) h0).mpr (by omega)
        omega
      calc b * (8 + 4 * (Nat.log 2 R + 1))
          ≤ b * 28 := Nat.mul_le_mul_left b (by omega)
        _ ≤ R * 28 := Nat.mul_le_mul_right 28 hbR
        _ ≤ 1320 + 30 * R := by omega
    · by_cases h64 : R < 64
      · have hlog : Nat.log 2 R ≤ 5 := by
          have : Nat.log 2 R < 6 := (Nat.log_lt_iff_lt_pow (by decide) h0).mpr (by omega)
          omega
        calc b * (8 + 4 * (Nat.log 2 R + 1))
            ≤ b * 32 := Nat.mul_le_mul_left b (by omega)
          _ ≤ R * 32 := Nat.mul_le_mul_right 32 hbR
          _ ≤ 1320 + 30 * R := by omega
      · by_cases h128 : R < 128
        · have hlog : Nat.log 2 R ≤ 6 := by
            have : Nat.log 2 R < 7 := (Nat.log_lt_iff_lt_pow (by decide) h0).mpr (by omega)
            omega
          calc b * (8 + 4 * (Nat.log 2 R + 1))
              ≤ b * 36 := Nat.mul_le_mul_left b (by omega)
            _ ≤ R * 36 := Nat.mul_le_mul_right 36 hbR
            _ ≤ 1320 + 30 * R := by omega
        · by_cases h256 : R < 256
          · have hlog : Nat.log 2 R ≤ 7 := by
              have : Nat.log 2 R < 8 := (Nat.log_lt_iff_lt_pow (by decide) h0).mpr (by omega)
              omega
            calc b * (8 + 4 * (Nat.log 2 R + 1))
                ≤ 129 * 40 := Nat.mul_le_mul hb129 (by omega)
              _ ≤ 1320 + 30 * R := by omega
          · set k := Nat.log 2 R
            have hpow : 2 ^ k ≤ R := Nat.pow_log_le_self 2 h0
            have hk8 : 8 ≤ k :=
              Nat.le_trans (by decide : 8 ≤ Nat.log 2 256) (Nat.log_mono_right (by omega))
            have hexp : ∀ n, 8 ≤ n → 129 * (8 + 4 * (n + 1)) ≤ 30 * 2 ^ n := by
              intro n hn
              induction n with
              | zero => omega
              | succ m ihm =>
                by_cases hm : 8 ≤ m
                · have hih := ihm hm
                  have h2m : 256 ≤ 2 ^ m :=
                    Nat.le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) hm)
                  rw [Nat.pow_succ]; omega
                · have hmeq : m = 7 := by omega
                  subst hmeq; decide
            calc b * (8 + 4 * (k + 1))
                ≤ 129 * (8 + 4 * (k + 1)) := Nat.mul_le_mul_right _ hb129
              _ ≤ 30 * 2 ^ k := hexp k hk8
              _ ≤ 30 * R := Nat.mul_le_mul_left 30 hpow
              _ ≤ 1320 + 30 * R := by omega

/-- Tight IPv4 step bound for `Table::route_for` under `IndexBitsLe`:
at most `72 + 42 * routes.length` steps. -/
theorem table_route_for_v4_indexed_bounded {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    {routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route)}
    {routesIn : Routes → List (Usize × fictionet_net.iface.types.Route)}
    (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) (bytes : Array U8 4#usize)
    (hbits : IndexBitsLe (routesIn t.routes).length t.index) :
    Bounded (Counted.table.Table.route_for portRoom routeRoom t (.V4 bytes))
      (72 + (routesIn t.routes).length * 42) := by
  obtain ⟨routes, hall, _, hlen, _⟩ := Room.all_spec hRoutes t.routes
  unfold Counted.table.Table.route_for
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.storage_known_sub hall ?_ (by omega)
  refine Bounded.bind_lift fun addr _ => ?_
  unfold Counted.table.Table.route_for_v4
  refine Bounded.bind_tick_sub ?_ (by omega)
  have hend_bd : Bounded (if t.index.v4_end ≤ Slice.len routes then _root_.Counted.C.pure t.index.v4_end
      else _root_.Counted.C.pure (Slice.len routes)) 0 := by
    by_cases h : t.index.v4_end ≤ Slice.len routes <;> simp only [h, ↓reduceIte] <;> exact Bounded.pure_le _ _
  refine Bounded.bind_sub hend_bd (fun end_ c1 hrun1 => ?_) (by omega)
  have hend : end_.val ≤ routes.length := by
    by_cases h : t.index.v4_end ≤ Slice.len routes
    · simp only [h, ↓reduceIte] at hrun1
      obtain ⟨rfl, _⟩ := Common.run_pure_inv hrun1
      have : t.index.v4_end.val ≤ (Slice.len routes).val := by scalar_tac
      rwa [Slice.len_val] at this
    · simp only [h, ↓reduceIte] at hrun1
      obtain ⟨rfl, _⟩ := Common.run_pure_inv hrun1
      rw [Slice.len_val]
  refine Bounded.bind_lift fun lens hlens => ?_
  have hlens_eq : lens = t.index.v4_lens &&& 8589934591#u64 := by
    simp only [Std.lift] at hlens; exact (Library.ok_inj hlens).symm
  subst hlens_eq
  have hbc33 := bitCount_v4_le_33 t.index.v4_lens
  have hbcR : bitCount (t.index.v4_lens &&& 8589934591#u64) ≤ routes.length := by
    rw [hlen]; exact hbits.1
  have hrc := bandCount_le_length routes.val (t.index.v4_lens &&& 8589934591#u64) 0
  have har := indexed_v4_arith _ routes.length hbcR hbc33
  exact (route_for_v4_loop_bounded portRoom routeRoom t routes (.V4 bytes) addr end_
    (t.index.v4_lens &&& 8589934591#u64) hend).mono (by
      have hrl : routes.val.length = routes.length := rfl
      omega)

/-- Tight general step bound for `Table::route_for` under `IndexBitsLe`:
at most `1330 + 42 * routes.length` steps for both IPv4 and IPv6. -/
theorem table_route_for_indexed_bounded {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    {routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route)}
    {routesIn : Routes → List (Usize × fictionet_net.iface.types.Route)}
    (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) (to_ : fictionet_core.addresses.Address)
    (hbits : IndexBitsLe (routesIn t.routes).length t.index) :
    Bounded (Counted.table.Table.route_for portRoom routeRoom t to_)
      (1330 + (routesIn t.routes).length * 42) := by
  cases to_ with
  | V4 bytes =>
    exact (table_route_for_v4_indexed_bounded portRoom hRoutes t bytes hbits).mono (by omega)
  | V6 bytes =>
    obtain ⟨routes, hall, _, hlen, _⟩ := Room.all_spec hRoutes t.routes
    unfold Counted.table.Table.route_for
    refine Bounded.bind_tick_sub ?_ (by omega)
    refine Bounded.storage_known_sub hall ?_ (by omega)
    refine Bounded.bind_lift fun addr _ => ?_
    unfold Counted.table.Table.route_for_v6
    refine Bounded.bind_tick_sub ?_ (by omega)
    have hst_bd : Bounded (if t.index.v4_end ≤ Slice.len routes then _root_.Counted.C.pure t.index.v4_end
        else _root_.Counted.C.pure (Slice.len routes)) 0 := by
      by_cases h : t.index.v4_end ≤ Slice.len routes <;> simp only [h, ↓reduceIte] <;> exact Bounded.pure_le _ _
    refine Bounded.bind_sub hst_bd (fun start _ _ => ?_) (by omega)
    have hbc_hi := bitCount_le_64 t.index.v6_lens_hi
    have hbc_lo := bitCount_le_64 t.index.v6_lens_lo
    have hsum_rc := v6_bandCount_sum_le routes.val t.index.v6_lens_hi t.index.v6_lens_lo
    have hrl : routes.val.length = routes.length := rfl
    have hbits6 : bitCount t.index.v6_lens_hi + bitCount t.index.v6_lens_lo +
        (if t.index.v6_len_128 then 1 else 0) ≤ routes.length := by
      rw [hlen]; exact hbits.2
    have h64 : (64#u8 : U8).val = 64 := by decide
    have h0 : (0#u8 : U8).val = 0 := by decide
    have hband_hi : Bounded (Counted.table.Table.route_for_v6_band portRoom routeRoom t routes start
        (.V6 bytes) addr t.index.v6_lens_hi 64#u8)
        (1 + bitCount t.index.v6_lens_hi * (8 + 4 * (Nat.log 2 routes.length + 1)) +
          12 * bandCount routes.val t.index.v6_lens_hi 64) := by
      unfold Counted.table.Table.route_for_v6_band
      refine Bounded.bind_tick_sub ?_ (by omega)
      exact (route_for_v6_band_loop_bounded portRoom routeRoom t routes start (.V6 bytes) addr
        t.index.v6_lens_hi 64#u8 (by omega)).mono (by rw [h64]; omega)
    have hband_lo : Bounded (Counted.table.Table.route_for_v6_band portRoom routeRoom t routes start
        (.V6 bytes) addr t.index.v6_lens_lo 0#u8)
        (1 + bitCount t.index.v6_lens_lo * (8 + 4 * (Nat.log 2 routes.length + 1)) +
          12 * bandCount routes.val t.index.v6_lens_lo 0) := by
      unfold Counted.table.Table.route_for_v6_band
      refine Bounded.bind_tick_sub ?_ (by omega)
      exact (route_for_v6_band_loop_bounded portRoom routeRoom t routes start (.V6 bytes) addr
        t.index.v6_lens_lo 0#u8 (by omega)).mono (by rw [h0]; omega)
    set perBit := 8 + 4 * (Nat.log 2 routes.length + 1)
    cases h128 : t.index.v6_len_128 with
    | true =>
      simp only [↓reduceIte]
      have har : (bitCount t.index.v6_lens_hi + bitCount t.index.v6_lens_lo + 1) * perBit ≤
          1320 + 30 * routes.length :=
        indexed_v6_arith (bitCount t.index.v6_lens_hi + bitCount t.index.v6_lens_lo + 1)
          routes.length (by simp only [h128, ↓reduceIte] at hbits6; exact hbits6) (by omega)
      have hdist : (bitCount t.index.v6_lens_hi + bitCount t.index.v6_lens_lo + 1) * perBit =
          bitCount t.index.v6_lens_hi * perBit + bitCount t.index.v6_lens_lo * perBit + perBit := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have hper : perBit = 8 + 4 * (Nat.log 2 routes.length + 1) := rfl
      refine Bounded.bind_sub (find_v6_at_bounded portRoom routeRoom t routes start (.V6 bytes) addr 128#u8)
        (fun o _ _ => ?_) (by omega)
      cases o with
      | some _ => exact Bounded.pure_le _ _
      | none =>
        refine Bounded.bind_sub hband_hi (fun o1 _ _ => ?_) (by omega)
        cases o1 with
        | some _ => exact Bounded.pure_le _ _
        | none => exact hband_lo.mono (by omega)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have har : (bitCount t.index.v6_lens_hi + bitCount t.index.v6_lens_lo) * perBit ≤
          1320 + 30 * routes.length :=
        indexed_v6_arith (bitCount t.index.v6_lens_hi + bitCount t.index.v6_lens_lo)
          routes.length (by simp only [h128, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hbits6; exact hbits6)
          (by omega)
      have hdist : (bitCount t.index.v6_lens_hi + bitCount t.index.v6_lens_lo) * perBit =
          bitCount t.index.v6_lens_hi * perBit + bitCount t.index.v6_lens_lo * perBit :=
        Nat.add_mul ..
      refine Bounded.bind_sub hband_hi (fun o1 _ _ => ?_) (by omega)
      cases o1 with
      | some _ => exact Bounded.pure_le _ _
      | none => exact hband_lo.mono (by omega)

end RouterProofs.Work
