import IpRustStarts

/-! # The configuration check is the RFC limits

`valid_spec`: the translated `config.valid c S Q F H` returns `true` exactly when
`conf c Q S F H` meets `IpSpec.Config.Valid`, and `new_starts` puts it together
with `new_related`: the constructor gives an engine related to the spec's
start state exactly when the configuration is valid (and the clock is below
2^62), and otherwise refuses. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

/-- The sixteen octets of an IPv6 address are the eight of its high half,
then the eight of its low half. -/
theorem a16_split (x : U128) : a16 x = FictionetSpec.Ip.natBytes 8 (x.val / 2 ^ 64) ++
    FictionetSpec.Ip.natBytes 8 (x.val % 2 ^ 64) := by
  have hx : x.val < 2 ^ 128 := by scalar_tac
  simp only [a16, FictionetSpec.Ip.natBytes, List.range_succ, List.range_zero,
    List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.cons.injEq, and_true,
    Nat.reducePow, Nat.reduceSub, Nat.sub_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat']; omega)

theorem a8_inj (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : FictionetSpec.Ip.natBytes 8 x = FictionetSpec.Ip.natBytes 8 y) : x = y := by
  have b : ∀ i, FictionetSpec.Ip.byteAt (FictionetSpec.Ip.natBytes 8 x) i =
      FictionetSpec.Ip.byteAt (FictionetSpec.Ip.natBytes 8 y) i := fun i => by rw [h]
  have b0 := b 0
  have b1 := b 1
  have b2 := b 2
  have b3 := b 3
  have b4 := b 4
  have b5 := b 5
  have b6 := b 6
  have b7 := b 7
  simp [FictionetSpec.Ip.natBytes, FictionetSpec.Ip.byteAt, List.range_succ] at b0 b1 b2 b3 b4 b5 b6 b7
  omega

theorem a16_inj {x y : U128} (h : a16 x = a16 y) : x = y := by
  have hx : x.val < 2 ^ 128 := by scalar_tac
  have hy : y.val < 2 ^ 128 := by scalar_tac
  rw [a16_split, a16_split] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [FictionetSpec.Ip.natBytes])
  have e1 := a8_inj _ _ (by omega) (by omega) h1
  have e2 := a8_inj _ _ (by omega) (by omega) h2
  apply UScalar.eq_of_val_eq
  omega

theorem a16_zero_bytes : a16 0#u128 = List.replicate 16 0 := by rfl

theorem a16_zero {x : U128} : (a16 x).all (· == 0) = true ↔ x.val = 0 := by
  constructor
  · intro h
    have flat : a16 x = List.replicate 16 0 :=
      List.eq_replicate_iff.mpr ⟨length_a16 x, by simpa [List.all_eq_true] using h⟩
    have := a16_inj (flat.trans a16_zero_bytes.symm)
    rw [this]
    rfl
  · intro h
    have : x = 0#u128 := UScalar.eq_of_val_eq (by simpa using h)
    subst this
    rw [a16_zero_bytes]
    decide

theorem a16_loopback {x : U128} : a16 x = List.replicate 15 0 ++ [1] ↔ x.val = 1 := by
  constructor
  · intro h
    have one : a16 x = a16 1#u128 := by rw [h]; rfl
    have := a16_inj one
    rw [this]
    rfl
  · intro h
    have : x = 1#u128 := UScalar.eq_of_val_eq (by simpa using h)
    subst this
    rfl


/-- What `config.usable_source6` checks of an own IPv6 address. -/
abbrev Usable (anycast : config.List U128) (x : U128) : Prop :=
  x.val / 1329227995784915872903807060280344576 ≠ 255 ∧ x.val ≠ 0 ∧ x.val ≠ 1 ∧
    x ∉ listed anycast

theorem usable_spec (a : config.List U128) (x : U128) :
    config.usable_source6 a x = ok (decide (Usable a x)) := by
  unfold config.usable_source6
  obtain ⟨y, hy, hyv⟩ := shift120 x
  have one : config.LOOPBACK6 = 1#u128 := by unfold config.LOOPBACK6; rfl
  simp only [hy, bind_ok, has128_spec, one]
  split_ifs <;> simp_all [u_eq]

theorem own6_loop (l : config.List U128) (n : Usize) (hn : n.val ≤ 8) :
    ∀ k (i : Usize), n.val - i.val = k → i.val ≤ n.val →
      config.own6_valid_loop l n i = ok (decide (∀ x ∈ (l.items.val.take n.val).drop i.val,
        x.val / 1329227995784915872903807060280344576 ≠ 255 ∧ x.val ≠ 0)) := by
  have length := items_length l
  intro k
  induction k with
  | zero =>
    intro i hk hi
    unfold config.own6_valid_loop
    have stop : ¬ i < n := fun h => by have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [stop, ↓reduceIte, drop_past _ n.val i.val (by omega)]
    simp
  | succ k ih =>
    intro i hk hi
    unfold config.own6_valid_loop
    have go : i < n := (UScalar.lt_equiv _ _).mpr (by omega)
    have inside : i.val < l.items.val.length := by omega
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Array.index_usize_spec l.items i inside)
    obtain ⟨y, hy, hyv⟩ := shift120 x
    obtain ⟨j, hj, hjv⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hjv' : j.val = i.val + 1 := by simpa using hjv
    have rest := ih j (by omega) (by omega)
    rw [hjv'] at rest
    simp only [go, ↓reduceIte, hx, bind_ok, hy]
    rw [split_at _ n.val i.val (by omega) (by omega), ← hxv]
    clear ih
    by_cases big : y = 255#u128
    · have hb : x.val / 1329227995784915872903807060280344576 = 255 := by
        rw [← hyv]; exact (u_eq _ _).mp big
      simp [big, hb]
    · have hb : x.val / 1329227995784915872903807060280344576 ≠ 255 := fun h =>
        big ((u_eq _ _).mpr (by rw [hyv, h]; rfl))
      by_cases z : x = 0#u128
      · simp [big, z]
      · have hz : x.val ≠ 0 := fun h => z ((u_eq _ _).mpr (by rw [h]; rfl))
        simp only [big, z, ↓reduceIte, hj, bind_ok, rest]
        simp [hb, hz]

theorem locals_loop (l : config.List config.Local4) (b : config.List U32) (n : Usize)
    (hn : n.val ≤ 8) :
    ∀ k (i : Usize), n.val - i.val = k → i.val ≤ n.val →
      config.locals4_valid_loop l b n i =
      ok (decide (∀ e ∈ (l.items.val.take n.val).drop i.val, LocalOk b e.address)) := by
  have length := items_length l
  intro k
  induction k with
  | zero =>
    intro i hk hi
    unfold config.locals4_valid_loop
    have stop : ¬ i < n := fun h => by have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [stop, ↓reduceIte, drop_past _ n.val i.val (by omega)]
    simp
  | succ k ih =>
    intro i hk hi
    unfold config.locals4_valid_loop
    have go : i < n := (UScalar.lt_equiv _ _).mpr (by omega)
    have inside : i.val < l.items.val.length := by omega
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Array.index_usize_spec l.items i inside)
    obtain ⟨j, hj, hjv⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hjv' : j.val = i.val + 1 := by simpa using hjv
    have rest := ih j (by omega) (by omega)
    rw [hjv'] at rest
    simp only [go, ↓reduceIte, hx, bind_ok, local4_valid_spec, hj, rest]
    rw [split_at _ n.val i.val (by omega) (by omega), ← hxv]
    by_cases good : LocalOk b x.address
    · simp only [decide_eq_true good, ↓reduceIte]
      simp [good]
    · simp only [decide_eq_false good]
      simp [good]

theorem source6_loop (l a : config.List U128) (n : Usize) (hn : n.val ≤ 8) :
    ∀ k (i : Usize), n.val - i.val = k → i.val ≤ n.val →
      ∃ o, config.first_source6_loop l a n i = ok o ∧
      (o.isSome = true ↔ ∃ x ∈ (l.items.val.take n.val).drop i.val, Usable a x) := by
  have length := items_length l
  intro k
  induction k with
  | zero =>
    intro i hk hi
    unfold config.first_source6_loop
    have stop : ¬ i < n := fun h => by have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [stop, ↓reduceIte, drop_past _ n.val i.val (by omega)]
    exact ⟨none, rfl, by simp⟩
  | succ k ih =>
    intro i hk hi
    unfold config.first_source6_loop
    have go : i < n := (UScalar.lt_equiv _ _).mpr (by omega)
    have inside : i.val < l.items.val.length := by omega
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Array.index_usize_spec l.items i inside)
    simp only [go, ↓reduceIte, hx, bind_ok, usable_spec]
    rw [split_at _ n.val i.val (by omega) (by omega), ← hxv]
    by_cases good : Usable a x
    · simp only [decide_eq_true good, ↓reduceIte]
      exact ⟨some x, rfl, by simp; exact Or.inl good⟩
    · simp only [decide_eq_false good, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨j, hj, hjv⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp only [hj, bind_ok]
      have hjv' : j.val = i.val + 1 := by simpa using hjv
      obtain ⟨o, ho, hiff⟩ := ih j (by omega) (by omega)
      refine ⟨o, ho, ?_⟩
      rw [hiff, hjv']
      constructor
      · rintro ⟨y, hy, hu⟩; exact ⟨y, List.mem_cons_of_mem _ hy, hu⟩
      · rintro ⟨y, hy, hu⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact absurd hu good
        · exact ⟨y, hy, hu⟩

/-- The table checks: every queue has a row, the fragment table has the 70
rows a 576-octet datagram in 8-octet fragments needs, and each table of `H`
rows (recent Identifications, paths, routes, failed gateways and the sent
history) has a row. -/
def Tables (Q F H : Usize) : Prop :=
  Q.val ≠ 0 ∧ 70 ≤ F.val ∧ H.val ≠ 0

instance (Q F H : Usize) : Decidable (Tables Q F H) := by
  unfold Tables; infer_instance

theorem min_state_budget_val : config.MIN_STATE_BUDGET.val = 2330 := by
  unfold config.MIN_STATE_BUDGET; rfl

theorem min_fragment_rows_val : config.MIN_FRAGMENT_ROWS.val = 70 := by
  unfold config.MIN_FRAGMENT_ROWS; rfl

theorem tables_spec (Q F H : Usize) :
    config.tables_valid Q F H = ok (decide (Tables Q F H)) := by
  unfold config.tables_valid
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold Tables
  simp [u_eq, and_assoc, min_fragment_rows_val]

/-- The checks of `config.valid`, read as numbers. -/
def Checks (c : config.Config) (Q S F H : Usize) : Prop :=
  68 ≤ c.mtu4.val ∧ 1280 ≤ c.mtu6.val ∧ 576 ≤ c.emtu4.val ∧ c.mtu4.val ≤ c.emtu4.val ∧
  1500 ≤ c.emtu6.val ∧ c.mtu6.val ≤ c.emtu6.val ∧ c.timeout4.val ≠ 0 ∧ c.slots.val ≠ 0 ∧
  S.val ≠ 0 ∧ c.timeout4.val ≤ 60000 + c.mdl_beyond_minute.val ∧ c.default_ttl.val ≠ 0 ∧
  c.error_rate.val ≠ 0 ∧ c.error_burst.val ≠ 0 ∧ 60000 ≤ c.probe_interval.val ∧
  2330 ≤ c.state_budget.val ∧
  (∀ age, c.pmtu_age = some age → 300000 ≤ age.val) ∧
  (∀ l ∈ listed c.local4, LocalOk c.broadcast4 l.address) ∧
  (∀ x ∈ listed c.own6, x.val / 1329227995784915872903807060280344576 ≠ 255 ∧ x.val ≠ 0) ∧
  (∃ x ∈ listed c.own6, Usable c.anycast6 x) ∧ Tables Q F H

theorem valid_checks (c : config.Config) (Q S F H : Usize) :
    ∃ b, config.valid c S Q F H = ok b ∧ (b = true ↔ Checks c Q S F H) := by
  obtain ⟨n4, hn4, hn4v⟩ := count_spec config.Local4.Insts.CoreMarkerCopy c.local4
  obtain ⟨n6, hn6, hn6v⟩ := count_spec core.marker.CopyU128 c.own6
  have locals := locals_loop c.local4 c.broadcast4 n4 (by omega) _ 0#usize rfl (by simp)
  have owns := own6_loop c.own6 n6 (by omega) _ 0#usize rfl (by simp)
  obtain ⟨o, ho, hsome⟩ := source6_loop c.own6 c.anycast6 n6 (by omega) _ 0#usize rfl (by simp)
  have lv : config.locals4_valid c =
      ok (decide (∀ l ∈ listed c.local4, LocalOk c.broadcast4 l.address)) := by
    unfold config.locals4_valid
    rw [hn4, bind_ok, locals]
    simp [listed_eq, hn4v]
  have ov : config.own6_valid c = ok (decide (∀ x ∈ listed c.own6,
      x.val / 1329227995784915872903807060280344576 ≠ 255 ∧ x.val ≠ 0)) := by
    unfold config.own6_valid
    rw [hn6, bind_ok, owns]
    simp [listed_eq, hn6v]
  have sv : config.first_source6 c = ok o := by
    unfold config.first_source6
    rw [hn6, bind_ok, ho]
  have sv' : o.isSome = true ↔ ∃ x ∈ listed c.own6, Usable c.anycast6 x := by
    rw [hsome]; simp [listed_eq, hn6v]
  obtain ⟨t, ht, htv⟩ := ok_of_spec (UScalar.cast_inBounds_spec .U64 c.timeout4 (by scalar_tac))
  obtain ⟨m, hm, hmv⟩ := ok_of_spec (UScalar.cast_inBounds_spec .U64 c.mdl_beyond_minute
    (by scalar_tac))
  have mbound : c.mdl_beyond_minute.val < 2 ^ 32 := by scalar_tac
  obtain ⟨mdl, hmdl, hmdlv⟩ := ok_of_spec (UScalar.add_spec (x := 60000#u64) (y := m)
    (by simp [hmv]; scalar_tac))
  have mdlv : config.Config.mdl c = ok mdl := by
    unfold config.Config.mdl; rw [hm, bind_ok, hmdl]
  have hmdlv' : mdl.val = 60000 + c.mdl_beyond_minute.val := by simpa [hmv] using hmdlv
  have av : config.age_valid c.pmtu_age =
      ok (decide (∀ age, c.pmtu_age = some age → 300000 ≤ age.val)) := by
    unfold config.age_valid
    cases c.pmtu_age with
    | none => simp
    | some a =>
      have e : (a ≥ 300000#u32) = (300000 ≤ a.val) := propext (UScalar.le_equiv _ _)
      simp [e]
  unfold config.valid
  simp only [ht, bind_ok, mdlv, av, lv, ov, sv, tables_spec]
  refine ⟨_, rfl, ?_⟩
  unfold Checks
  rw [← sv']
  have ge32 : ∀ x y : U32, (x ≥ y) = (y.val ≤ x.val) := fun x y => propext (UScalar.le_equiv _ _)
  have ge64 : ∀ x y : U64, (x ≥ y) = (y.val ≤ x.val) := fun x y => propext (UScalar.le_equiv _ _)
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge32, ge64, bne_iff_ne, ne_eq, u_eq, htv,
    hmdlv', min_state_budget_val, core.option.Option.is_some, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h0, h15, h16, h17, h18,
      h19⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h15, h16, h17, h18, h19⟩ <;>
      scalar_tac
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h0, h15, h16, h17, h18,
      h19⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h15, h16, h17, h18, h19⟩ <;>
      scalar_tac

/-! ## The checks are the RFC limits -/

theorem find_getD (l : List Nat) (p : Nat → Bool) (hl : ∀ x ∈ l, 68 ≤ x) :
    68 ≤ (l.find? p).getD 68 ∧ ((l.find? p).getD 68 = 68 ∨ p ((l.find? p).getD 68) = true) := by
  cases hf : l.find? p with
  | none => simp
  | some n => exact ⟨hl n (List.mem_of_find?_eq_some hf), Or.inr (List.find?_some hf)⟩

theorem legacy_ok (current total h : Nat) (low : 68 ≤ current) :
    68 ≤ IpSpec.legacyMtu current total h ∧ IpSpec.legacyMtu current total h ≤ current ∧
    (68 < current → IpSpec.legacyMtu current total h < current) := by
  unfold IpSpec.legacyMtu
  generalize (if current ≤ total then total - h else total) = corrected
  obtain ⟨ge, e⟩ := find_getD [65535, 32000, 17914, 8166, 4352, 2002, 1492, 1006, 508, 296, 68]
    (fun n => decide (n < min current corrected)) (by simp)
  generalize (List.find? (fun n => decide (n < min current corrected))
    [65535, 32000, 17914, 8166, 4352, 2002, 1492, 1006, 508, 296, 68]).getD 68 = r at ge e ⊢
  rcases e with e | e
  · omega
  · simp only [decide_eq_true_eq] at e
    omega

theorem local4_conf {c : config.Config} {Q S F H : Usize} {a : List UInt8}
    (h : (conf c Q S F H).local4 a = true) : ∃ l ∈ listed c.local4, a = a4 l.address := by
  simp [conf] at h
  obtain ⟨l, hl, e⟩ := h
  exact ⟨l, hl, e⟩

theorem own6_conf {c : config.Config} {Q S F H : Usize} {a : List UInt8}
    (h : (conf c Q S F H).own6 a = true) : ∃ x ∈ listed c.own6, a = a16 x := by
  simp [conf] at h
  obtain ⟨x, hx, e⟩ := h
  exact ⟨x, hx, e⟩

theorem broadcast_conf (c : config.Config) (Q S F H : Usize) (x : U32) :
    (conf c Q S F H).broadcast4 (a4 x) = decide (x ∈ listed c.broadcast4) := by
  simp only [conf]
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, e⟩; rw [a4_inj e]; exact hy
  · intro hx; exact ⟨x, hx, rfl⟩

theorem anycast_conf (c : config.Config) (Q S F H : Usize) (x : U128) :
    (conf c Q S F H).anycast6 (a16 x) = decide (x ∈ listed c.anycast6) := by
  simp only [conf]
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, e⟩; rw [a16_inj e]; exact hy
  · intro hx; exact ⟨x, hx, rfl⟩

theorem checks_valid (c : config.Config) (Q S F H : Usize) :
    Checks c Q S F H ↔ (conf c Q S F H).Valid := by
  constructor
  · rintro ⟨m4, m6, e4, e4', e6, e6', t, sl, cap, md, ttl, rate, burst, probe, bud, age, locs, owns,
      src, rows, frags, hist⟩
    have ttlb := c.default_ttl.hBounds
    have hopb := c.default_hop_limit.hBounds
    refine
      { mtu4 := m4, mtu6 := m6, emtu4 := ⟨e4, e4'⟩, emtu6 := ⟨e6, e6'⟩
        timeout4 := by simp [conf]; omega
        slots := by simp [conf]; omega
        mdl := by simp [conf]; omega
        ttl := by have : c.default_ttl.val < 256 := by scalar_tac
                  simp [conf]; omega
        hopLimit := by have : c.default_hop_limit.val < 256 := by scalar_tac
                       simp [conf]; omega
        errorRate := by simp [conf]; omega
        errorBurst := by simp [conf]; omega
        probeInterval := probe
        pmtuAge := ?_, icmpHeader := by simp [conf], udpHeader := by simp [conf]
        tcpHeader := by simp [conf], local4 := ?_, own6 := ?_, source6 := ?_
        oldMtu := fun current total h low => legacy_ok current total h low
        allNodes6 := by simp [conf], solicitedNodes6 := ?_
        rows := by simp only [conf]; omega
        history := fun _ => by simp only [conf]; omega
        paths := fun _ => by simp only [conf]; omega
        fragments := by simp only [conf]; omega
        budget := by simp only [conf, IpSpec.datagramBudget]; omega
        recent := by simp only [conf]; omega
        routes := by simp only [conf]; omega }
    · intro interval hi
      simp [conf] at hi
      obtain ⟨x, hx, rfl⟩ := hi
      exact age x hx
    · intro a h
      obtain ⟨l, hl, rfl⟩ := local4_conf h
      obtain ⟨b0, b127, b224, nb⟩ := locs l hl
      refine ⟨length_a4 _, ?_, ?_, ?_, ?_⟩
      · rw [byte0_a4]; exact b0
      · rw [byte0_a4]; exact b127
      · rw [byte0_a4]; exact b224
      · rw [broadcast_conf]; simpa using nb
    · intro a h
      obtain ⟨x, hx, rfl⟩ := own6_conf h
      obtain ⟨b255, nz⟩ := owns x hx
      refine ⟨length_a16 _, by rw [byte0_a16]; exact b255, ?_⟩
      cases hz : (a16 x).all (· == 0)
      · rfl
      · exact absurd (a16_zero.mp hz) nz
    · obtain ⟨x, hx, b255, nz, n1, nany⟩ := src
      refine ⟨a16 x, length_a16 _, ?_, by rw [byte0_a16]; exact b255, ?_, ?_, ?_⟩
      · simp [conf]; exact ⟨x, hx, rfl⟩
      · rw [anycast_conf]; simpa using nany
      · cases hz : (a16 x).all (· == 0)
        · rfl
        · exact absurd (a16_zero.mp hz) nz
      · intro e; exact n1 (a16_loopback.mp e)
    · intro a h _
      obtain ⟨x, hx, rfl⟩ := own6_conf h
      simp only [conf, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
      left; right
      exact ⟨x, hx, rfl⟩
  · intro v
    have t := v.timeout4
    have sl := v.slots
    have md := v.mdl
    have ttl := v.ttl
    have rate := v.errorRate
    have burst := v.errorBurst
    simp only [conf] at t sl md ttl rate burst
    refine ⟨v.mtu4, v.mtu6, v.emtu4.1, v.emtu4.2, v.emtu6.1, v.emtu6.2, by omega,
      by omega, by omega, md.2, by omega, by omega, by omega, v.probeInterval,
      by have b := v.budget; simp only [conf, IpSpec.datagramBudget] at b; omega, ?_, ?_, ?_, ?_,
      ?_⟩
    rotate_right
    · have rows := v.rows.1
      have frags := v.fragments
      have hist := v.routes.1
      simp only [conf] at rows frags hist
      exact ⟨by omega, by omega, by omega⟩
    · intro age h
      exact v.pmtuAge age.val (by simp [conf, h])
    · intro l hl
      obtain ⟨_, b0, b127, b224, nb⟩ := v.local4 (a4 l.address) (by simp [conf]; exact ⟨l, hl, rfl⟩)
      rw [byte0_a4] at b0 b127 b224
      rw [broadcast_conf] at nb
      exact ⟨b0, b127, b224, by simpa using nb⟩
    · intro x hx
      obtain ⟨_, b255, nz⟩ := v.own6 (a16 x) (by simp [conf]; exact ⟨x, hx, rfl⟩)
      rw [byte0_a16] at b255
      refine ⟨b255, fun z => ?_⟩
      have : (a16 x).all (· == 0) = true := a16_zero.mpr z
      rw [this] at nz
      exact Bool.noConfusion nz
    · obtain ⟨a, _, own, b255, nany, nz, nl⟩ := v.source6
      obtain ⟨x, hx, rfl⟩ := own6_conf own
      rw [byte0_a16] at b255
      rw [anycast_conf] at nany
      refine ⟨x, hx, b255, fun z => ?_, fun e => nl (a16_loopback.mpr e), by simpa using nany⟩
      have : (a16 x).all (· == 0) = true := a16_zero.mpr z
      rw [this] at nz
      exact Bool.noConfusion nz

/-- The check the constructor makes is exactly `IpSpec.Config.Valid`. -/
theorem valid_spec (c : config.Config) (Q S F H : Usize) :
    ∃ b, config.valid c S Q F H = ok b ∧ (b = true ↔ (conf c Q S F H).Valid) := by
  obtain ⟨b, hb, hiff⟩ := valid_checks c Q S F H
  exact ⟨b, hb, hiff.trans (checks_valid c Q S F H)⟩

/-- The constructor starts in the spec's start state: it returns normally on
every configuration and clock; it gives an engine exactly when the
configuration is valid, the clock is below 2^62 and no table has more than
`END` rows, and that engine is the spec's start state
`IpSpec.Interface.start`, which is `IpSpec.Initial`. -/
theorem new_starts {B Draft : Type} (bytes : B → List U8) (inst : buffer.Buffer B Draft)
    (Q S F H : Usize) (c : config.Config) (now : U64) :
    ∃ r, engine.Ip.new Q S F H inst c now = ok r ∧
      match r with
      | some s => s.config = c ∧
          IpSpec.Initial (conf c Q S F H) (IpSpec.Interface.start (conf c Q S F H) now.val) ∧
          Rel bytes s (IpSpec.Interface.start (conf c Q S F H) now.val)
      | none => ¬ ((conf c Q S F H).Valid ∧ now.val < 2 ^ 62 ∧
          Q.val ≤ endRow ∧ S.val ≤ endRow ∧ F.val ≤ endRow) := by
  obtain ⟨b, hb, hiff⟩ := valid_spec c Q S F H
  cases b with
  | true =>
    by_cases early : now.val < 2 ^ 62
    · by_cases small : Q.val ≤ endRow ∧ S.val ≤ endRow ∧ F.val ≤ endRow
      · obtain ⟨s, hs, cfg, rel⟩ := new_related bytes inst Q S F H c now hb (hiff.mp rfl) early small
        exact ⟨some s, hs, cfg, IpSpec.Interface.start_initial _ (hiff.mp rfl) _, rel⟩
      · refine ⟨none, ?_, fun h => small h.2.2⟩
        unfold engine.Ip.new
        rw [hb, bind_ok]
        have late : ¬ now ≥ 4611686018427387904#u64 := by
          intro h; have := (UScalar.le_equiv _ _).mp h; simp at this; omega
        simp only [↓reduceIte, time_limit, late]
        by_cases q : Q > types.END
        · simp [q]
        · by_cases s : S > types.END
          · simp [q, s]
          · have f : F > types.END := by
              have hq : Q.val ≤ endRow := by
                have := (UScalar.le_equiv _ _).mp (not_lt.mp q); rw [end_val] at this; exact this
              have hs : S.val ≤ endRow := by
                have := (UScalar.le_equiv _ _).mp (not_lt.mp s); rw [end_val] at this; exact this
              apply (UScalar.lt_equiv _ _).mpr
              rw [end_val]
              omega
            simp [q, s, f]
    · refine ⟨none, ?_, fun h => early h.2.1⟩
      unfold engine.Ip.new
      rw [hb, bind_ok]
      have late : now ≥ 4611686018427387904#u64 :=
        (UScalar.le_equiv _ _).mpr (by simp; omega)
      simp [time_limit, late]
  | false =>
    refine ⟨none, ?_, fun h => Bool.noConfusion (hiff.mpr h.1)⟩
    unfold engine.Ip.new
    rw [hb, bind_ok]
    simp

end IpRust
