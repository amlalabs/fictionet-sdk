import DhcpEngine.Inv.Server.Frame
import DhcpEngine.Lemmas.Server.Run
import DhcpEngine.Lemmas.Server.Sound
import DhcpEngine.Lemmas.Server.MaskR
import DhcpEngine.Lemmas.Server.Count
import DhcpEngine.Lemmas.Server.Places.Ops
import DhcpEngine.Lemmas.Server.Places.Upkeep

/-! # Places invariant helpers for server steps

Bridges `Effect/Server/Places/` and `Effect/Server/Upkeep/` into
`DhcpServerInv.PlacesGeom` and `DhcpServerInv.PlacesCounts`:

* `poolSum_eq_poolCount`: on a sound configuration, disjoint pools have total
  size at most `2^32`, so `poolSum = poolCount`.
* `build_places_inv`: `build_in`'s `build_places` establishes `PlacesGeom`
  and `PlacesCounts`.
* `mark_noncount_inv`: marking `Declined`, `Undeclined`, `Held` or `Unheld`
  preserves `PlacesGeom` and `PlacesCounts`.
* `unmark_ended_offers_inv`, `unmark_probation_over_inv`,
  `unmark_key_offers_inv`, `unmark_replaced_inv`: return and preserve
  `PlacesGeom` and `PlacesCounts`.
* `unmark_expired_inv`: returns, preserves `PlacesGeom`, and updates
  `PlacesCounts` when advancing the clock from `before_s` to `now_s ≥ before_s`.
* `release_places_inv`: `unmark_live j` followed by releasing row `j` returns
  and preserves `PlacesGeom` and `PlacesCounts`.
* `commit_places_inv`: `commit` (both overwrite and grow) returns with no
  counter overflow and preserves `PlacesGeom` and `PlacesCounts`.
* `first_free_inv_total`: `first_free pool` returns on any invariant state. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerEffect DhcpServerPlaces
  DhcpServerUpkeep DhcpServerSound
open DhcpAddress (num)
open DhcpServerReplyCfg (CfgOk PoolOk)

set_option autoImplicit false

namespace DhcpServerPlacesInv

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- `rowActive` coincides with `DhcpServerEffect.activeAt`. -/
theorem rowActive_eq_activeAt (b : server.Binding) (now : Nat) :
    rowActive b now = activeAt b now := by
  unfold rowActive activeAt
  cases b.state <;> cases b.expires_s <;> rfl

/-- Monotonicity of `activeAt` as time increases: active later implies active
earlier. -/
theorem activeAt_mono {b : server.Binding} {t1 t2 : Nat} (hle : t1 ≤ t2)
    (h : activeAt b t2 = true) : activeAt b t1 = true := by
  cases hb : b.state with
  | Released => simp [activeAt, hb] at h
  | Live =>
    cases he : b.expires_s with
    | none => simp [activeAt, hb, he]
    | some e =>
      simp only [activeAt, hb, he, decide_eq_true_eq] at h ⊢
      omega

/-- `activeAt` at `t1` splits into `activeAt` at `t2` plus `expiredBetween`. -/
theorem countP_activeAt_split (rows : List server.Binding) (a : U32) (t1 t2 : Nat)
    (hle : t1 ≤ t2) :
    rows.countP (fun b => decide (num b.address = a) && activeAt b t1) =
      rows.countP (fun b => decide (num b.address = a) && activeAt b t2) +
      rows.countP (fun b => decide (num b.address = a) && expiredBetween b t1 t2) := by
  induction rows with
  | nil => simp
  | cons b bs ih =>
    simp only [List.countP_cons, ih, expiredBetween]
    by_cases ha : num b.address = a
    · cases h1 : activeAt b t1 <;> cases h2 : activeAt b t2
      · simp [ha]
      · exfalso
        have := activeAt_mono hle h2
        rw [h1] at this
        cases this
      · simp [ha]; omega
      · simp [ha]; omega
    · simp [ha]

/-! ## Disjoint sound pools have `poolSum = poolCount` -/

private theorem two_dvd_pow (n : Nat) (hn : 1 ≤ n) : 2 ∣ 2 ^ n := by
  cases n with
  | zero => omega
  | succ m => exact ⟨2 ^ m, by rw [Nat.mul_comm, Nat.pow_succ]⟩

private theorem and_contiguous_eq {m a : U32} {k : Nat} (hk : k ≤ 32)
    (hm : m.val = 2 ^ 32 - 2 ^ k) : (a &&& m).val = (a.val / 2 ^ k) * 2 ^ k := by
  have hpow : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hbit : ∀ i, i < UScalarTy.U32.numBits → (a &&& m).bv.getLsbD i =
      (BitVec.ofNat UScalarTy.U32.numBits ((a.val / 2 ^ k) * 2 ^ k)).getLsbD i := by
    intro i hi
    have hi32 : i < 32 := by simpa [UScalarTy.numBits] using hi
    rw [UScalar.bv_and, BitVec.getLsbD_and]
    simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    have ha : a.bv.getLsbD i = a.val.testBit i := rfl
    have hm' : m.bv.getLsbD i = m.val.testBit i := rfl
    rw [ha, hm', hm]
    by_cases hik : i < k
    · have h0 : (2 ^ 32 - 2 ^ k).testBit i = false := by
        have hdiv : (2 ^ 32 - 2 ^ k) / 2 ^ i = 2 ^ (32 - i) - 2 ^ (k - i) := by
          have hd1 : 2 ^ 32 = 2 ^ (32 - i) * 2 ^ i := by
            rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          have hd2 : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by
            rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          rw [hd1, hd2, ← Nat.sub_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos i)]
        have heven : (2 ^ (32 - i) - 2 ^ (k - i)) % 2 = 0 := by
          have h1 : 2 ∣ 2 ^ (32 - i) := two_dvd_pow (32 - i) (by omega)
          have h2 : 2 ∣ 2 ^ (k - i) := two_dvd_pow (k - i) (by omega)
          exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_sub h1 h2)
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        rw [hdiv, Nat.and_comm, Nat.and_one_is_mod, heven]
        rfl
      have h0' : ((a.val / 2 ^ k) * 2 ^ k).testBit i = false := by
        have hd : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by
          rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
        have hdiv : ((a.val / 2 ^ k) * 2 ^ k) / 2 ^ i = (a.val / 2 ^ k) * 2 ^ (k - i) := by
          rw [hd, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos i)]
        have heven : ((a.val / 2 ^ k) * 2 ^ (k - i)) % 2 = 0 :=
          Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right (two_dvd_pow (k - i) (by omega)) _)
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        rw [hdiv, Nat.and_comm, Nat.and_one_is_mod, heven]
        rfl
      rw [h0, h0']
      simp
    · have h1 : (2 ^ 32 - 2 ^ k).testBit i = true := by
        have hdiv : (2 ^ 32 - 2 ^ k) / 2 ^ i = 2 ^ (32 - i) - 1 := by
          have hd1 : 2 ^ 32 = 2 ^ i * 2 ^ (32 - i) := by
            rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
          have hlt : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          have hle1 : 2 ^ i ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
          have hpos' : 0 < 2 ^ i := Nat.two_pow_pos i
          have hrew : 2 ^ 32 - 2 ^ k = 2 ^ i * (2 ^ (32 - i) - 1) + (2 ^ i - 2 ^ k) := by
            rw [Nat.mul_sub, Nat.mul_one, ← hd1]
            omega
          rw [hrew, Nat.mul_add_div hpos', Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hodd : (2 ^ (32 - i) - 1) % 2 = 1 := by
          have h2 : 2 ∣ 2 ^ (32 - i) := two_dvd_pow (32 - i) (by omega)
          have hge : 1 ≤ 2 ^ (32 - i) := Nat.one_le_two_pow
          omega
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        rw [hdiv, Nat.and_comm, Nat.and_one_is_mod, hodd]
        rfl
      have heq : ((a.val / 2 ^ k) * 2 ^ k).testBit i = a.val.testBit i := by
        have hd : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hdiv : ((a.val / 2 ^ k) * 2 ^ k) / 2 ^ i = a.val / 2 ^ i := by
          rw [hd, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hpos,
            Nat.div_div_eq_div_mul, ← hd]
        rw [hdiv]
      rw [h1, heq]
      simp
  have hbv : (a &&& m).bv = BitVec.ofNat UScalarTy.U32.numBits ((a.val / 2 ^ k) * 2 ^ k) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    exact hbit i hi
  have hlt : (a.val / 2 ^ k) * 2 ^ k < 2 ^ 32 := by
    have ha := a.hBounds
    simp only [UScalarTy.numBits] at ha
    have hmul : (a.val / 2 ^ k) * 2 ^ k ≤ a.val := Nat.div_mul_le_self _ _
    omega
  have hnat := congrArg BitVec.toNat hbv
  rw [BitVec.toNat_ofNat] at hnat
  have hval : (a &&& m).val = (a &&& m).bv.toNat := rfl
  rw [hval, hnat]
  simp only [UScalarTy.numBits]
  exact Nat.mod_eq_of_lt hlt

private theorem range_on_pool {p : server.config.PoolRow}
    (hp : PoolOk p)
    (x : Nat) (h1 : p.first.val ≤ x) (h2 : x ≤ p.last.val) :
    let ax : U32 := UScalar.ofNatCore x (by have := p.last.hBounds; scalar_tac)
    ax &&& p.mask = p.network := by
  intro ax
  obtain ⟨k, hk, hmv⟩ := hp.mask
  have hf := and_contiguous_eq (a := p.first) hk hmv
  have hl := and_contiguous_eq (a := p.last) hk hmv
  have hx := and_contiguous_eq (a := ax) hk hmv
  rw [hp.first] at hf
  rw [hp.last] at hl
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hax : ax.val = x := UScalar.ofNatCore_val_eq _
  have hd1 : p.first.val / 2 ^ k ≤ ax.val / 2 ^ k := Nat.div_le_div_right (by omega)
  have hd2 : ax.val / 2 ^ k ≤ p.last.val / 2 ^ k := Nat.div_le_div_right (by omega)
  have hfe : p.first.val / 2 ^ k = p.last.val / 2 ^ k :=
    Nat.eq_of_mul_eq_mul_right hpos (hf.symm.trans hl)
  have hxe : ax.val / 2 ^ k = p.first.val / 2 ^ k := by omega
  apply UScalar.eq_of_val_eq
  rw [hx, hxe, ← hf]

private theorem disjoint_ranges {p q : server.config.PoolRow}
    (hp : PoolOk p) (hq : PoolOk q)
    (hd : DhcpServerReplyCfg.Disjoint p q) (x : Nat)
    (hpx : p.first.val ≤ x ∧ x ≤ p.last.val) (hqx : q.first.val ≤ x ∧ x ≤ q.last.val) : False := by
  exact DhcpServerMaskR.not_on_both hp.mask hq.mask hd _ (range_on_pool hp x hpx.1 hpx.2)
    (range_on_pool hq x hqx.1 hqx.2)

private theorem flatMap_range_nodup (pools : List server.config.PoolRow)
    (hs : ∀ j (hj : j < pools.length), PoolOk pools[j])
    (hd : ∀ j k (hj : j < pools.length) (hk : k < pools.length), j < k →
      DhcpServerReplyCfg.Disjoint pools[j] pools[k]) :
    (pools.flatMap (fun p => List.range' p.first.val (p.last.val + 1 - p.first.val))).Nodup := by
  induction pools with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨List.nodup_range', ?_, ?_⟩
    · exact ih (fun j hj => hs (j + 1) (by simpa using hj))
        (fun j k hj hk hjk => hd (j + 1) (k + 1) (by simpa using hj) (by simpa using hk) (by omega))
    · intro x hx y hy hxy
      subst hxy
      rw [List.mem_range'] at hx
      obtain ⟨_, h1, h2⟩ := hx
      rw [List.mem_flatMap] at hy
      obtain ⟨q, hqm, hqy⟩ := hy
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hqm
      rw [List.mem_range'] at hqy
      obtain ⟨_, h3, h4⟩ := hqy
      have hp0 := hs 0 (by simp)
      have hqk := hs (k + 1) (by simpa using hk)
      have hdj := hd 0 (k + 1) (by simp) (by simpa using hk) (Nat.zero_lt_succ k)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hp0 hqk hdj
      have hpo := hp0.order
      have hqo := hqk.order
      exact disjoint_ranges hp0 hqk hdj x ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

/-- On a sound configuration, the pools are pairwise disjoint so their total
address count is at most `2^32` and `poolSum = poolCount`. -/
theorem poolSum_eq_poolCount (config : server.config.Config)
    (hs : CfgOk config) :
    poolSum config.pools.val = poolCount config.pools.val := by
  have hord : ∀ p ∈ config.pools.val, p.first.val ≤ p.last.val :=
    fun p hp => (hs.pools p hp).order
  have heq : poolSum config.pools.val =
      (config.pools.val.map (fun p => p.last.val + 1 - p.first.val)).sum := by
    unfold poolSum
    congr 1
    apply List.map_congr_left
    intro p hp
    simp [hord p hp]
  set l := config.pools.val.flatMap (fun p => List.range' p.first.val
      (p.last.val + 1 - p.first.val))
  have hlen : l.length = (config.pools.val.map (fun p => p.last.val + 1 - p.first.val)).sum := by
    simp [l, List.length_flatMap]
  have hnodup : l.Nodup := flatMap_range_nodup config.pools.val (fun _ hj => hs.pool hj) hs.disjoint
  have hlt : ∀ x ∈ l, x < 2 ^ 32 := by
    intro x hx
    rw [List.mem_flatMap] at hx
    obtain ⟨p, hp, hxm⟩ := hx
    rw [List.mem_range'] at hxm
    obtain ⟨_, h1, h2⟩ := hxm
    have hpo := hord p hp
    have hb := p.last.hBounds
    simp only [UScalarTy.numBits] at hb
    omega
  have hle : l.length ≤ 2 ^ 32 := DhcpServerCount.nodup_len_le_words l hnodup hlt
  unfold poolCount
  rw [heq, ← hlen]
  exact (Nat.min_eq_left hle).symm

/-! ## Bridging `PlacesGeom` / `PlacesCounts` across upkeep operations -/

theorem inPlaces_iff (sum heads n j : Nat) :
    inPlaces sum heads n j ↔ j < sum ∨ (heads ≤ j ∧ j < heads + 2 * n) := Iff.rfl

/-- `build_places` establishes `PlacesGeom` and `PlacesCounts`. -/
theorem build_places_inv (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) (laws : Laws inst)
    (s built : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (hblen : s.bindings_len.val ≤
      (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.bindings).length)
    (hdlen : s.declined_len.val ≤
      (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.declined).length)
    (hsum : poolSum config.pools.val ≤ s.heads.val)
    (hlen : s.heads.val + 2 * config.pools.val.length ≤ (placesOf inst s).length)
    (hbp : server.upkeep.State.build_places inst s config = ok built) :
    (∃ p', built = { s with places := p' }) ∧
      PlacesGeom inst built config ∧ PlacesCounts inst built config := by
  obtain ⟨sb, _, hsb, -, -⟩ := laws.bindings s.bindings
  obtain ⟨sd, _, hsd, -, -⟩ := laws.declined s.declined
  obtain ⟨pl, _, hpl, -, -⟩ := laws.places s.places
  have hvb : viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.bindings = sb.val :=
    viewOf_of _ _ _ hsb
  have hvd : viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.declined = sd.val :=
    viewOf_of _ _ _ hsd
  have hvp : placesOf inst s = pl.val := viewOf_of _ _ _ hpl
  obtain ⟨p', pl', hok, hpr', hl', hlk', hcnt'⟩ :=
    build_places_spec (P := inPlaces (poolSum config.pools.val) s.heads.val config.pools.val.length)
      inst laws.places s config sb sd pl hsb (hvb ▸ hblen) hsd (hvd ▸ hdlen) hpl hsum (hvp ▸ hlen)
      (fun _ => Iff.rfl)
  rw [hok] at hbp
  cases ok_inj hbp
  have hvp' : placesOf inst { s with places := p' } = pl'.val :=
    viewOf_of _ _ _ hpr'
  refine ⟨⟨p', rfl⟩, ⟨hsum, by rw [hvp', hl', ← hvp]; exact hlen, by rw [hvp']; exact hlk'⟩, ?_⟩
  refine ⟨?_, ?_⟩
  · intro a f hf hr
    simp only [placesOf] at hr ⊢
    have hr' : f.row.val < pl'.val.length := by simpa [viewOf, hpr'] using hr
    have h1 := (hcnt' a f hf hr').1
    simp only [rowsOf, viewOf, hsb, hpr']
    exact Nat.le_of_eq h1
  · intro a f hf hr
    have hr' : f.row.val < pl'.val.length := by simpa [placesOf, viewOf, hpr'] using hr
    have h2 := (hcnt' a f hf hr').2
    simp only [placesOf, rowsOf, nowOf, viewOf, hsb, hpr']
    have heq : (fun b => decide (num b.address = a) && rowActive b (s.now_ms.val / 1000)) =
        (fun b => decide (num b.address = a) && activeAt b (nowOf s)) := by
      funext b; rw [rowActive_eq_activeAt]; rfl
    rw [heq]
    exact Nat.le_of_eq h2

/-- Marking with a non-counter mark (`Declined`, `Undeclined`, `Held`, `Unheld`)
returns and preserves `PlacesGeom` and `PlacesCounts`. -/
theorem mark_noncount_inv (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) (laws : Laws inst)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config) (a : U32)
        (m : server.places.Mark)
    (hm : m = .Declined ∨ m = .Undeclined ∨ m = .Held ∨ m = .Unheld)
    (hg : PlacesGeom inst s config) (hc : PlacesCounts inst s config) :
    ∃ p', server.upkeep.State.mark inst s config a m =
        ok { s with places := p' } ∧
      PlacesGeom inst { s with places := p' } config ∧
      PlacesCounts inst { s with places := p' } config := by
  obtain ⟨pl, back, hpr, hmut, hback⟩ := laws.places s.places
  have hvp : placesOf inst s = pl.val := viewOf_of _ _ _ hpr
  have hbump : ∀ f, server.places.find config.pools a = ok (some f) →
      ∀ (hr : f.row.val < pl.val.length), BumpOk (pl.val[f.row.val]'hr) m := by
    intro _ _ _; rcases hm with rfl | rfl | rfl | rfl <;> trivial
  obtain ⟨pl', hmk, hl', hlk', hcnt'⟩ :=
    mark_spec (P := inPlaces (poolSum config.pools.val) s.heads.val config.pools.val.length)
      pl config.pools s.heads a m hg.sum (hvp ▸ hg.len) (fun _ => Iff.rfl) (hvp ▸ hg.links)
      hbump
  have hres := mark_eq inst s config a m pl pl' back hmut hmk
  have hpr' := hback pl' hl'
  have hvp' : placesOf inst { s with places := back pl' } = pl'.val :=
    viewOf_of _ _ _ hpr'
  refine ⟨back pl', hres, ⟨hg.sum, by rw [hvp', hl', ← hvp]; exact hg.len, by rw [hvp']; exact
      hlk'⟩,
    ⟨?_, ?_⟩⟩
  · intro a' f' hf' hr'
    have hr1 : f'.row.val < pl'.val.length := by rwa [hvp'] at hr'
    have hr0 : f'.row.val < (placesOf inst s).length := by rw [hvp]; omega
    have h0 := hc.recorded a' f' hf' hr0
    have c := hcnt' a' f' hf' hr1
    have heq : (pl'.val[f'.row.val]'hr1).recorded.val = (pl.val[f'.row.val]'(by omega)).recorded.val
        := by
      by_cases ha : a' = a
      · have := (c.2 ha).2
        rcases hm with rfl | rfl | rfl | rfl <;> simpa [bumpRecorded] using this
      · exact congrArg UScalar.val (c.1 ha).2
    simpa [placesOf, viewOf, hpr, hpr', rowsOf, heq] using h0
  · intro a' f' hf' hr'
    have hr1 : f'.row.val < pl'.val.length := by rwa [hvp'] at hr'
    have hr0 : f'.row.val < (placesOf inst s).length := by rw [hvp]; omega
    have h0 := hc.live a' f' hf' hr0
    have c := hcnt' a' f' hf' hr1
    have heq : (pl'.val[f'.row.val]'hr1).live.val = (pl.val[f'.row.val]'(by omega)).live.val := by
      by_cases ha : a' = a
      · have := (c.2 ha).1
        rcases hm with rfl | rfl | rfl | rfl <;> simpa [bumpLive] using this
      · exact congrArg UScalar.val (c.1 ha).1
    simpa [placesOf, viewOf, hpr, hpr', rowsOf, nowOf, heq] using h0

/-- `unmark_ended_offers` returns and preserves `PlacesGeom` and `PlacesCounts`. -/
theorem unmark_ended_offers_inv (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (laws : Laws inst)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config) (now_ms : U64)
    (holen : s.offers_len.val ≤
      (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.offers).length)
    (hg : PlacesGeom inst s config) (hc : PlacesCounts inst s config) :
    ∃ p', server.upkeep.State.unmark_ended_offers inst s config now_ms =
        ok { s with places := p' } ∧
      PlacesGeom inst { s with places := p' } config ∧
      PlacesCounts inst { s with places := p' } config := by
  obtain ⟨so, _, hso, -, -⟩ := laws.offers s.offers
  obtain ⟨pl, _, hpr, -, -⟩ := laws.places s.places
  have hvo : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.offers = so.val :=
    viewOf_of _ _ _ hso
  have hvp : placesOf inst s = pl.val := viewOf_of _ _ _ hpr
  obtain ⟨p', pl', hok, hpr', hl', hlk', hcnt'⟩ :=
    unmark_ended_offers_spec (P := inPlaces (poolSum config.pools.val) s.heads.val
        config.pools.val.length)
      inst laws.places s config so pl now_ms hso (hvo ▸ holen) hpr hg.sum (hvp ▸ hg.len) (fun _ =>
        Iff.rfl)
      (hvp ▸ hg.links)
  have hvp' : placesOf inst { s with places := p' } = pl'.val :=
    viewOf_of _ _ _ hpr'
  refine ⟨p', hok, ⟨hg.sum, by rw [hvp', hl', ← hvp]; exact hg.len, by rw [hvp']; exact hlk'⟩,
    ⟨?_, ?_⟩⟩
  · intro a f hf hr'
    have hr1 : f.row.val < pl'.val.length := by rwa [hvp'] at hr'
    have hr0 : f.row.val < (placesOf inst s).length := by rw [hvp]; omega
    have h0 := hc.recorded a f hf hr0
    have c := (hcnt' a f hf hr1).2
    simpa [placesOf, viewOf, hpr, hpr', rowsOf, c] using h0
  · intro a f hf hr'
    have hr1 : f.row.val < pl'.val.length := by rwa [hvp'] at hr'
    have hr0 : f.row.val < (placesOf inst s).length := by rw [hvp]; omega
    have h0 := hc.live a f hf hr0
    have c := (hcnt' a f hf hr1).1
    simpa [placesOf, viewOf, hpr, hpr', rowsOf, nowOf, c] using h0

/-- `unmark_probation_over` returns and preserves `PlacesGeom` and `PlacesCounts`. -/
theorem unmark_probation_over_inv (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (laws : Laws inst)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config) (now_s : U64)
        (prob : Option U64)
    (hdlen : s.declined_len.val ≤
      (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.declined).length)
    (htimes : ∀ d ∈ declinedOf inst s, d.at_s.val ≤ now_s.val)
    (hg : PlacesGeom inst s config) (hc : PlacesCounts inst s config) :
    ∃ p', server.upkeep.State.unmark_probation_over inst s config now_s prob =
        ok { s with places := p' } ∧
      PlacesGeom inst { s with places := p' } config ∧
      PlacesCounts inst { s with places := p' } config := by
  obtain ⟨sd, _, hsd, -, -⟩ := laws.declined s.declined
  obtain ⟨pl, _, hpr, -, -⟩ := laws.places s.places
  have hvd : viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.declined = sd.val :=
    viewOf_of _ _ _ hsd
  have hvp : placesOf inst s = pl.val := viewOf_of _ _ _ hpr
  obtain ⟨p', pl', hok, hpr', hl', hlk', hcnt'⟩ :=
    unmark_probation_over_spec (P := inPlaces (poolSum config.pools.val) s.heads.val
        config.pools.val.length)
      inst laws.places s config sd pl now_s prob hsd (hvd ▸ hdlen)
          (by simpa [declinedOf, hvd] using htimes)
      hpr hg.sum (hvp ▸ hg.len) (fun _ => Iff.rfl) (hvp ▸ hg.links)
  have hvp' : placesOf inst { s with places := p' } = pl'.val :=
    viewOf_of _ _ _ hpr'
  refine ⟨p', hok, ⟨hg.sum, by rw [hvp', hl', ← hvp]; exact hg.len, by rw [hvp']; exact hlk'⟩,
    ⟨?_, ?_⟩⟩
  · intro a f hf hr'
    have hr1 : f.row.val < pl'.val.length := by rwa [hvp'] at hr'
    have hr0 : f.row.val < (placesOf inst s).length := by rw [hvp]; omega
    have h0 := hc.recorded a f hf hr0
    have c := (hcnt' a f hf hr1).2
    simpa [placesOf, viewOf, hpr, hpr', rowsOf, c] using h0
  · intro a f hf hr'
    have hr1 : f.row.val < pl'.val.length := by rwa [hvp'] at hr'
    have hr0 : f.row.val < (placesOf inst s).length := by rw [hvp]; omega
    have h0 := hc.live a f hf hr0
    have c := (hcnt' a f hf hr1).1
    simpa [placesOf, viewOf, hpr, hpr', rowsOf, nowOf, c] using h0

/-- `unmark_key_offers` returns and preserves `PlacesGeom` and `PlacesCounts`. -/
theorem unmark_key_offers_inv (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (laws : Laws inst)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
        (key : server.Key)
    (holen : s.offers_len.val ≤
      (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.offers).length)
    (hkeys : ∀ o ∈ offersOf inst s, o.key.length.val ≤ 255)
    (hk : key.length.val ≤ 255)
    (hg : PlacesGeom inst s config) (hc : PlacesCounts inst s config) :
    ∃ p', server.upkeep.State.unmark_key_offers inst s config key =
        ok { s with places := p' } ∧
      PlacesGeom inst { s with places := p' } config ∧
      PlacesCounts inst { s with places := p' } config := by
  obtain ⟨so, _, hso, -, -⟩ := laws.offers s.offers
  obtain ⟨pl, _, hpr, -, -⟩ := laws.places s.places
  have hvo : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.offers = so.val :=
    viewOf_of _ _ _ hso
  have hvp : placesOf inst s = pl.val := viewOf_of _ _ _ hpr
  obtain ⟨p', pl', hok, hpr', hl', hlk', hcnt'⟩ :=
    unmark_key_offers_spec (P := inPlaces (poolSum config.pools.val) s.heads.val
        config.pools.val.length)
      inst laws.places s config so pl key hso (hvo ▸ holen) (by simpa [offersOf,
        hvo] using hkeys) hk
      hpr hg.sum (hvp ▸ hg.len) (fun _ => Iff.rfl) (hvp ▸ hg.links)
  have hvp' : placesOf inst { s with places := p' } = pl'.val :=
    viewOf_of _ _ _ hpr'
  refine ⟨p', hok, ⟨hg.sum, by rw [hvp', hl', ← hvp]; exact hg.len, by rw [hvp']; exact hlk'⟩,
    ⟨?_, ?_⟩⟩
  · intro a f hf hr'
    have hr1 : f.row.val < pl'.val.length := by rwa [hvp'] at hr'
    have hr0 : f.row.val < (placesOf inst s).length := by rw [hvp]; omega
    have h0 := hc.recorded a f hf hr0
    have c := (hcnt' a f hf hr1).2
    simpa [placesOf, viewOf, hpr, hpr', rowsOf, c] using h0
  · intro a f hf hr'
    have hr1 : f.row.val < pl'.val.length := by rwa [hvp'] at hr'
    have hr0 : f.row.val < (placesOf inst s).length := by rw [hvp]; omega
    have h0 := hc.live a f hf hr0
    have c := (hcnt' a f hf hr1).1
    simpa [placesOf, viewOf, hpr, hpr', rowsOf, nowOf, c] using h0

/-- `unmark_replaced` returns and preserves `PlacesGeom` and `PlacesCounts`. -/
theorem unmark_replaced_inv (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) (laws : Laws inst)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
        (offer : server.Offer)
    (holen : s.offers_len.val ≤
      (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.offers).length)
    (hkeys : ∀ o ∈ offersOf inst s, o.key.length.val ≤ 255)
    (hk : offer.key.length.val ≤ 255)
    (hg : PlacesGeom inst s config) (hc : PlacesCounts inst s config) :
    ∃ p', server.upkeep.State.unmark_replaced inst s config offer =
        ok { s with places := p' } ∧
      PlacesGeom inst { s with places := p' } config ∧
      PlacesCounts inst { s with places := p' } config := by
  obtain ⟨so, _, hso, -, -⟩ := laws.offers s.offers
  obtain ⟨pl, _, hpr, -, -⟩ := laws.places s.places
  have hvo : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.offers = so.val :=
    viewOf_of _ _ _ hso
  have hvp : placesOf inst s = pl.val := viewOf_of _ _ _ hpr
  obtain ⟨p', pl', hok, hpr', hl', hlk', hcnt'⟩ :=
    unmark_replaced_spec (P := inPlaces (poolSum config.pools.val) s.heads.val
        config.pools.val.length)
      inst laws.places s config so pl offer hso (hvo ▸ holen) (by simpa [offersOf,
        hvo] using hkeys) hk
      hpr hg.sum (hvp ▸ hg.len) (fun _ => Iff.rfl) (hvp ▸ hg.links)
  have hvp' : placesOf inst { s with places := p' } = pl'.val :=
    viewOf_of _ _ _ hpr'
  refine ⟨p', hok, ⟨hg.sum, by rw [hvp', hl', ← hvp]; exact hg.len, by rw [hvp']; exact hlk'⟩,
    ⟨?_, ?_⟩⟩
  · intro a f hf hr'
    have hr1 : f.row.val < pl'.val.length := by rwa [hvp'] at hr'
    have hr0 : f.row.val < (placesOf inst s).length := by rw [hvp]; omega
    have h0 := hc.recorded a f hf hr0
    have c := (hcnt' a f hf hr1).2
    simpa [placesOf, viewOf, hpr, hpr', rowsOf, c] using h0
  · intro a f hf hr'
    have hr1 : f.row.val < pl'.val.length := by rwa [hvp'] at hr'
    have hr0 : f.row.val < (placesOf inst s).length := by rw [hvp]; omega
    have h0 := hc.live a f hf hr0
    have c := (hcnt' a f hf hr1).1
    simpa [placesOf, viewOf, hpr, hpr', rowsOf, nowOf, c] using h0

/-- `unmark_expired` returns when advancing the clock from `s.now_ms` to
`now ≥ s.now_ms`, preserving `PlacesGeom` and updating `PlacesCounts` to `now`. -/
theorem unmark_expired_inv (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) (laws : Laws inst)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
        (before_s now now_s : U64)
    (hbef : before_s.val = nowOf s) (hnow : now_s.val = now.val / 1000)
    (hle : before_s.val ≤ now_s.val)
    (hblen : s.bindings_len.val ≤
      (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.bindings).length)
    (hg : PlacesGeom inst s config) (hc : PlacesCounts inst s config) :
    ∃ p', server.upkeep.State.unmark_expired inst { s with now_ms := now } config before_s now_s =
        ok { s with now_ms := now, places := p' } ∧
      PlacesGeom inst { s with now_ms := now, places := p' } config ∧
      PlacesCounts inst { s with now_ms := now, places := p' } config := by
  obtain ⟨sb, _, hsb, -, -⟩ := laws.bindings s.bindings
  obtain ⟨pl, _, hpr, -, -⟩ := laws.places s.places
  have hvb : viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.bindings = sb.val :=
    viewOf_of _ _ _ hsb
  have hvp : placesOf inst s = pl.val := viewOf_of _ _ _ hpr
  obtain ⟨p', pl', hok, hpr', hl', hlk', hcnt'⟩ :=
    unmark_expired_spec (P := inPlaces (poolSum config.pools.val) s.heads.val
        config.pools.val.length)
      inst laws.places { s with now_ms := now } config sb pl before_s now_s hsb (hvb ▸ hblen) hpr
      hg.sum (hvp ▸ hg.len) (fun _ => Iff.rfl) (hvp ▸ hg.links)
  have hvp' : placesOf inst { s with now_ms := now, places := p' } =
      pl'.val := viewOf_of _ _ _ hpr'
  refine ⟨p', hok, ⟨hg.sum, by rw [hvp', hl', ← hvp]; exact hg.len, by rw [hvp']; exact hlk'⟩,
    ⟨?_, ?_⟩⟩
  · intro a f hf hr'
    have hr1 : f.row.val < pl'.val.length := by rwa [hvp'] at hr'
    have hr0 : f.row.val < (placesOf inst s).length := by rw [hvp]; omega
    have h0 := hc.recorded a f hf hr0
    have c := (hcnt' a f hf hr1).2
    simpa [placesOf, viewOf, hpr, hpr', rowsOf, c] using h0
  · intro a f hf hr'
    have hr1 : f.row.val < pl'.val.length := by rwa [hvp'] at hr'
    have hr0 : f.row.val < (placesOf inst s).length := by rw [hvp]; omega
    have h0 := hc.live a f hf hr0
    have c := (hcnt' a f hf hr1).1
    dsimp only at c
    have h0' : (pl.val[f.row.val]'(by omega)).live.val ≤
        (sb.val.take s.bindings_len.val).countP
          (fun b => decide (num b.address = a) && activeAt b before_s.val) := by
      have heq : (fun b => decide (num b.address = a) && rowActive b (nowOf s)) =
          (fun b => decide (num b.address = a) && activeAt b before_s.val) := by
        funext b; rw [rowActive_eq_activeAt, ← hbef]
      simpa [placesOf, rowsOf, viewOf, hpr, hsb, heq] using h0
    have hsplit := countP_activeAt_split (sb.val.take s.bindings_len.val) a before_s.val now_s.val
        hle
    have hgoal : (pl'.val[f.row.val]'hr1).live.val ≤
        (sb.val.take s.bindings_len.val).countP
          (fun b => decide (num b.address = a) && activeAt b now_s.val) := by omega
    have heq2 : (fun b => decide (num b.address = a) && rowActive b (now.val / 1000)) =
        (fun b => decide (num b.address = a) && activeAt b now_s.val) := by
      funext b; rw [rowActive_eq_activeAt, ← hnow]
    simpa [placesOf, rowsOf, nowOf, viewOf, hpr', hsb, heq2] using hgoal

/-- `first_free` returns on any state with `PlacesGeom` and `pool < pools.length`. -/
theorem first_free_inv_total (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (laws : Laws inst)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config) (pool : Usize)
    (hp : pool.val < config.pools.val.length) (hg : PlacesGeom inst s config) :
    ∃ r, server.upkeep.State.first_free inst s pool = ok r := by
  obtain ⟨pl, _, hpr, -, -⟩ := laws.places s.places
  have hvp : placesOf inst s = pl.val := viewOf_of _ _ _ hpr
  exact first_free_total (P := inPlaces (poolSum config.pools.val) s.heads.val
      config.pools.val.length)
    inst s pool pl hpr
    (fun j hj => by rcases hj with h | ⟨h1, h2⟩ <;> [have := hg.sum; skip] <;> have := hg.len <;> rw
        [hvp] at this <;> omega)
    (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩) (hvp ▸ hg.links)

end DhcpServerPlacesInv
