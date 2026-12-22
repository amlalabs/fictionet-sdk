import IpLayer.Lemmas.Pmtu4Cache
import IpLayer.Lemmas.PmtuHeld
import IpLayer.Effect.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerPmtu

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The DF choice recorded with the normalized report. -/
def lower4Df (mtu : U16) : Df :=
  if mtu.val < 552 then .Clear else .Set

/-- An equal estimate can acquire a lock immediately. A matching live bucket with the same
lock status can renew after half the expiry interval. -/
def lower4Renew (prev : PathMtu4) (dst : U32) (now expiry : U64) (mtu : U16) : Prop :=
  (mtu.val < 552 ∧ (¬ holds4 prev dst now expiry ∨ pmtu4RowLock prev = false)) ∨
  (holds4 prev dst now expiry ∧ pmtu4RowLock prev = decide (mtu.val < 552) ∧
    expiry.val / 2 ≤ now.val - prev.set_at.val)

/-- Whether the normalized candidate writes the selected IPv4 path MTU bucket. -/
def lower4Updated (entries : Slice PathMtu4) (count link : Nat)
    (now expiry : U64) (dst : U32) (mtu : U16) : Prop :=
  0 < count ∧
  let cache := ipv4CacheAt entries count now expiry
  let cur := cache.limit link dst.bv
  let candidate := cache.candidate link dst.bv mtu.val
  candidate < cur ∨
  (candidate = cur ∧ lower4Renew (pathSlot4 entries count dst) dst now expiry mtu)

structure LowerPmtu4Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (dst : U32) (mtu : U16) (link : Nat)
    (entries : Slice PathMtu4) (out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (updated : Slice PathMtu4) : Prop where
  run : Host.lower_pmtu4 mem h dst mtu = ok out
  frame : out = { h with pmtu4 := out.pmtu4, has_pmtu4 := out.has_pmtu4 }
  view : Pmtu4View mem out updated
  cache_eq : ipv4CacheAt updated out.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1 =
    (ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1).lower link dst.bv mtu.val
  bounds : ∀ row ∈ updated.val.take out.path_mtu_entries.1.val,
    row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val ∧ row.mtu.val ≤ link
  slot_on_update :
    lower4Updated entries h.path_mtu_entries.1.val link h.now h.config.path_mtu_expiry_ms.1 dst mtu →
    let row := pathSlot4 updated h.path_mtu_entries.1.val dst
    row.destination = dst ∧
      row.mtu.val = (ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1).candidate
        link dst.bv mtu.val ∧ row.set_at = h.now ∧ row.df = lower4Df mtu
  other_slots : ∀ other : U32,
    other.val % h.path_mtu_entries.1.val ≠ dst.val % h.path_mtu_entries.1.val →
    pathSlot4 updated h.path_mtu_entries.1.val other =
      pathSlot4 entries h.path_mtu_entries.1.val other
  unchanged_otherwise :
    ¬ lower4Updated entries h.path_mtu_entries.1.val link h.now h.config.path_mtu_expiry_ms.1 dst mtu →
    out = h ∧ updated = entries
  /-- Every bucket but the destination's keeps its row. -/
  rows_other : ∀ i, (h.path_mtu_entries.1.val ≤ i ∨ i ≠ dst.val % h.path_mtu_entries.1.val) →
    updated.val[i]? = entries.val[i]?

/-- Normalize a low IPv4 report before applying the selected bucket's update rule. -/
theorem lower_pmtu4_observed
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (dst : U32) (mtu : U16) (link : Nat)
    (hlink : 68 ≤ link) (hwidth : link ≤ 65535)
    (hpayload : h.payload_max.1.val = link - 20) (hmtu : 68 ≤ mtu.val)
    (hexp : 0 < h.config.path_mtu_expiry_ms.1.val)
    (entries : Slice PathMtu4) (view : Pmtu4View mem h entries)
    (bounds : ∀ row ∈ entries.val.take h.path_mtu_entries.1.val,
      row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val ∧ row.mtu.val ≤ link) :
    ∃ out updated, LowerPmtu4Post mem h dst mtu link entries out updated := by
  classical
  have floor : ∀ row ∈ entries.val.take h.path_mtu_entries.1.val,
      row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val :=
    fun row hmem hne => (bounds row hmem hne).1
  obtain ⟨r, hr, hrv⟩ := payload_max4_native mem h entries view dst
  have hlimit : r.val + 20 =
      (ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1).limit link dst.bv := by
    rw [ipv4CacheAt_limit, hrv, hpayload]
    split
    · rename_i hh
      have := pathSlot4_floor_take entries _ _ floor hh.1
      omega
    · omega
  have hrbound : r.val ≤ link - 20 := by
    rw [hrv, hpayload]
    split
    · exact min_le_left _ _
    · exact Nat.le_refl _
  have hcur_le :
      (ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1).limit link dst.bv ≤ link := by
    rw [ipv4CacheAt_limit]
    split
    · exact Nat.min_le_left _ _
    · exact Nat.le_refl _
  have h20 : v4.HEADER.val = 20 := by rw [IpEffect.v4_HEADER_eq]; rfl
  have hwidth32 : 65535 < 2 ^ UScalarTy.U32.numBits := by decide
  have hcast : (UScalar.cast .U32 v4.HEADER).val = 20 := by
    rw [UScalar.cast_val_eq, h20, Nat.mod_eq_of_lt (by omega)]
  let cache := ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1
  let current := cache.limit link dst.bv
  let candidate := cache.candidate link dst.bv mtu.val
  have currentFloor : 68 ≤ current := by
    dsimp only [current, cache]
    rw [ipv4CacheAt_limit]
    split
    · rename_i held
      exact Nat.le_min.mpr ⟨hlink, pathSlot4_floor_take entries _ dst floor held.1⟩
    · exact hlink
  have currentWidth : current ≤ 65535 := Nat.le_trans hcur_le hwidth
  obtain ⟨threshold, hthreshold, htval⟩ :=
    ok_of_spec (UScalar.add_spec (x := r) (y := UScalar.cast .U32 v4.HEADER) (by scalar_tac))
  have htotal : threshold.val = current := by rw [htval, hcast, hlimit]
  have hmin : MIN_PMTU4.val = 552 := by rw [IpEffect.MIN_PMTU4_eq]; rfl
  have cast16 (x : U16) : (core.convert.num.FromU32U16.from x).val = x.val :=
    U16.cast_U32_val_eq x
  have minCast : (core.convert.num.FromU32U16.from MIN_PMTU4).val = 552 := by
    rw [cast16, hmin]
  let norm := if mtu.val < 552 then
      (if current < 552 then UScalar.cast .U16 threshold else MIN_PMTU4)
    else mtu
  have normVal : norm.val = candidate := by
    dsimp only [norm, candidate, Whole.Pmtu4Cache.candidate, current]
    by_cases low : mtu.val < 552
    · rw [ite_eq_left low, ite_eq_left low]
      by_cases small : current < 552
      · rw [ite_eq_left small, Nat.min_eq_left (Nat.le_of_lt small), UScalar.cast_val_eq, htotal]
        change current % 65536 = current
        exact Nat.mod_eq_of_lt (by omega)
      · rw [ite_eq_right small, hmin, Nat.min_eq_right (Nat.le_of_not_gt small)]
    · rw [ite_eq_right low, ite_eq_right low]
  have normalized :
      (if mtu < MIN_PMTU4 then
        (do
          let m ← lift (core.convert.num.FromU32U16.from MIN_PMTU4)
          let n ← if threshold < m then ok (UScalar.cast .U16 threshold) else ok MIN_PMTU4
          ok (n, Df.Clear))
      else ok (mtu, Df.Set)) = ok (norm, lower4Df mtu) := by
    have low : mtu < MIN_PMTU4 ↔ mtu.val < 552 := by
      change mtu.val < MIN_PMTU4.val ↔ _
      rw [hmin]
    have small : threshold < core.convert.num.FromU32U16.from MIN_PMTU4 ↔ current < 552 := by
      change threshold.val < (core.convert.num.FromU32U16.from MIN_PMTU4).val ↔ _
      rw [htotal, minCast]
    by_cases hlow : mtu.val < 552
    · by_cases hs : current < 552
      · simp only [ite_eq_left (low.mpr hlow), lift, bind_ok, ite_eq_left (small.mpr hs),
          norm, lower4Df, ite_eq_left hlow, ite_eq_left hs]
      · simp only [ite_eq_left (low.mpr hlow), lift, bind_ok, ite_eq_right (fun h => hs (small.mp h)),
          norm, lower4Df, ite_eq_left hlow, ite_eq_right hs]
    · simp only [ite_eq_right (fun h => hlow (low.mp h)), norm, lower4Df, ite_eq_right hlow]
  have gt : core.convert.num.FromU32U16.from norm > threshold ↔ current < candidate := by
    change threshold.val < (core.convert.num.FromU32U16.from norm).val ↔ _
    rw [cast16, normVal, htotal]
  have eq : core.convert.num.FromU32U16.from norm = threshold ↔ candidate = current :=
    ⟨fun h => by simpa only [cast16, normVal, htotal] using congrArg UScalar.val h,
      fun h => UScalar.eq_of_val_eq (by rw [cast16, normVal, htotal, h])⟩
  have liftHeader : lift (UScalar.cast .U32 v4.HEADER) = ok (UScalar.cast .U32 v4.HEADER) := rfl
  rcases capacities : h.path_mtu_entries with ⟨count, count6⟩
  rcases expiries : h.config.path_mtu_expiry_ms with ⟨expiry, expiry6⟩
  have amount : h.path_mtu_entries.1 = count := by rw [capacities]
  have exp1 : h.config.path_mtu_expiry_ms.1 = expiry := by rw [expiries]
  have unchanged (run : Host.lower_pmtu4 mem h dst mtu = ok h)
      (notUpdated : ¬ lower4Updated entries h.path_mtu_entries.1.val link h.now h.config.path_mtu_expiry_ms.1 dst mtu)
      (same : cache = cache.lower link dst.bv mtu.val) :
      ∃ out updated, LowerPmtu4Post mem h dst mtu link entries out updated :=
    ⟨h, entries, run, rfl, view, same, bounds, fun hu => absurd hu notUpdated,
      fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  by_cases disabled : count = 0#usize
  · have zero : cache.count = 0 := by
      change h.path_mtu_entries.1.val = 0
      rw [amount, disabled]
      rfl
    apply unchanged
    · simp [Host.lower_pmtu4, capacities, disabled]
    · simp [lower4Updated, amount, disabled]
    · simp [Whole.Pmtu4Cache.lower, zero]
  have positive : 0 < count.val := Nat.pos_of_ne_zero fun zero => disabled (UScalar.eq_of_val_eq zero)
  have countNe : cache.count ≠ 0 := by
    change h.path_mtu_entries.1.val ≠ 0
    rw [amount]
    exact Nat.ne_of_gt positive
  have pos : 0 < h.path_mtu_entries.1.val := by rw [amount]; exact positive
  by_cases higher : current < candidate
  · apply unchanged
    · unfold Host.lower_pmtu4
      simp only [capacities, Std.uncurry_apply_pair, disabled, ↓reduceIte, hr, liftHeader, bind_ok,
        hthreshold, normalized]
      simp only [lift, bind_ok, gt.mpr higher, ↓reduceIte]
    · have hlt : ¬ candidate < current := by omega
      have heq : candidate ≠ current := by omega
      change ¬ (0 < h.path_mtu_entries.1.val ∧ (candidate < current ∨ (candidate = current ∧ _)))
      simp [hlt, heq]
    · have hlt : ¬ candidate < current := by omega
      have heq : candidate ≠ current := by omega
      change cache = if cache.count ≠ 0 ∧ (candidate < current ∨ (candidate = current ∧ mtu.val < 552)) then _ else cache
      simp [hlt, heq]
  obtain ⟨index, hash, indexEq⟩ := bucket4_spec dst count positive
  have indexInCache : index.val < h.path_mtu_entries.1.val := by
    rw [amount, indexEq]
    exact Nat.mod_lt _ positive
  have indexInArena := Nat.lt_of_lt_of_le indexInCache view.fits
  obtain ⟨entry, entryRead, entryVal⟩ := ok_of_spec (Slice.index_usize_spec entries index indexInArena)
  have entrySelected : entry = pathSlot4 entries h.path_mtu_entries.1.val dst := by
    rw [entryVal, pathSlot4, amount, ← indexEq, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by simpa [amount] using indexInCache), List.getElem?_eq_getElem indexInArena]
    rfl
  obtain ⟨half, hhalf, halfVal⟩ := ok_of_spec (U64.div_spec (x := expiry) (y := 2#u64) (by decide))
  let elapsed : U64 := core.num.U64.saturating_sub h.now entry.set_at
  have elapsedVal : elapsed.val = h.now.val - entry.set_at.val :=
    Library.u64_saturating_sub_val h.now entry.set_at
  have holdVal :
      (entry.mtu.val ≠ 0 ∧ entry.destination = dst ∧ elapsed.val < expiry.val) ↔
        holds4 entry dst h.now expiry := by
    have nonempty : entry.mtu.val ≠ 0 ↔ entry.mtu ≠ 0#u16 :=
      ⟨fun h hv => h (congrArg UScalar.val hv), fun h hv => h (UScalar.eq_of_val_eq hv)⟩
    rw [elapsedVal, nonempty]
    rfl
  have early : elapsed.val < half.val ↔ ¬ expiry.val / 2 ≤ h.now.val - entry.set_at.val := by
    rw [elapsedVal, halfVal]
    change h.now.val - entry.set_at.val < expiry.val / 2 ↔ _
    omega
  let row : PathMtu4 := ⟨dst, norm, h.now, lower4Df mtu⟩
  let write := do
    let (s, back) ← mem.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst.as_mut h.pmtu4
    let updated ← Slice.update s index row
    ok { h with has_pmtu4 := true, pmtu4 := back updated }
  let should := lower4Updated entries h.path_mtu_entries.1.val link h.now h.config.path_mtu_expiry_ms.1 dst mtu
  have shouldIff : should ↔ candidate < current ∨ (candidate = current ∧ lower4Renew entry dst h.now expiry mtu) := by
    change (0 < h.path_mtu_entries.1.val ∧ (candidate < current ∨
      candidate = current ∧ lower4Renew (pathSlot4 entries h.path_mtu_entries.1.val dst) dst h.now
        h.config.path_mtu_expiry_ms.1 mtu)) ↔ _
    rw [and_iff_right pos, ← entrySelected, exp1]
  have dfEq : ∀ a b : Df, Df.Insts.CoreCmpPartialEqDf.eq a b =
      ok (pmtu4RowLock { row with df := a } == pmtu4RowLock { row with df := b }) := by
    intro a b
    cases a <;> cases b <;>
      simp [Df.Insts.CoreCmpPartialEqDf.eq, Df.read_discriminant, pmtu4RowLock]
  have run_if : Host.lower_pmtu4 mem h dst mtu = if should then write else ok h := by
    unfold Host.lower_pmtu4
    simp only [capacities, Std.uncurry_apply_pair, disabled, ↓reduceIte, hr, liftHeader, bind_ok,
      hthreshold, normalized]
    simp only [lift, bind_ok, gt, higher, ↓reduceIte, hash, expiries, eq, shouldIff]
    by_cases equal : candidate = current
    · simp only [equal, eq_self, lt_self_iff_false, false_or, view.read, bind_ok, entryRead,
        show core.num.U64.saturating_sub h.now entry.set_at = elapsed from rfl]
      by_cases low : mtu.val < 552 <;>
        by_cases held : holds4 entry dst h.now expiry <;>
        by_cases halfPassed : expiry.val / 2 ≤ h.now.val - entry.set_at.val <;>
        cases rowDf : entry.df <;>
        simp [low, held, halfPassed, rowDf, early, holdVal, lower4Renew, lower4Df, pmtu4RowLock,
          dfEq, hhalf, write, row, capacities, Std.uncurry_apply_pair] <;>
        congr 1
    · have strict : candidate < current := by omega
      simp [equal, strict, write, row, capacities, Std.uncurry_apply_pair]
      congr 1
  have select : cache.slot dst.bv = index.val := by
    change dst.val % h.path_mtu_entries.1.val = index.val
    rw [amount, indexEq]
  have oldRow : (entries.val.take h.path_mtu_entries.1.val)[index.val]? = some entry := by
    rw [List.getElem?_take_of_lt indexInCache, List.getElem?_eq_getElem indexInArena, entryVal]
  have cacheSame (equal : candidate = current) (held : holds4 entry dst h.now expiry)
      (sameLock : pmtu4RowLock entry = decide (mtu.val < 552)) :
      Whole.Pmtu4Cache.mk cache.count
        (fun i => if i = index.val then some (dst.bv, norm.val) else cache.entry i) (fun _ => none)
        (fun i => if i = index.val then pmtu4RowLock row else cache.floorHeldAt i) = cache := by
    have entryMem := List.mem_of_getElem? oldRow
    have entryBound := (bounds entry entryMem held.1).2
    have currentEq : current = entry.mtu.val := by
      dsimp only [current, cache]
      rw [ipv4CacheAt_limit, ← entrySelected, exp1, ite_eq_left held, Nat.min_eq_right entryBound]
    have live : entry.mtu ≠ 0#u16 ∧ h.now.val - entry.set_at.val < h.config.path_mtu_expiry_ms.1.val :=
      ⟨held.1, exp1.symm ▸ held.2.2⟩
    have nonempty : entry.mtu.val ≠ 0 := fun h => live.1 (UScalar.eq_of_val_eq h)
    have rowLock : pmtu4RowLock row = decide (mtu.val < 552) := by
      by_cases low : mtu.val < 552 <;> simp [row, lower4Df, pmtu4RowLock, low]
    dsimp only [cache, ipv4CacheAt, ipv4CacheAtN]
    congr 1 <;> funext i <;> by_cases atIndex : i = index.val
    all_goals first
    | subst i
      simp [oldRow, nonempty, live.2, held.2.1, normVal, equal, currentEq, rowLock, sameLock]
    | simp [atIndex]
  by_cases doesUpdate : should
  · have updateCases := shouldIff.mp doesUpdate
    have candidateLower : candidate ≤ current := by
      rcases updateCases with hlt | ⟨heq, _⟩ <;> omega
    have candidateFloor : 68 ≤ candidate := by
      by_cases low : mtu.val < 552
      · change 68 ≤ if mtu.val < 552 then min current 552 else mtu.val
        rw [ite_eq_left low]
        exact Nat.le_min.mpr ⟨currentFloor, by decide⟩
      · change 68 ≤ if mtu.val < 552 then min current 552 else mtu.val
        rw [ite_eq_right low]
        exact hmtu
    have rowMtu : row.mtu.val = candidate := normVal
    have occupied : row.mtu ≠ 0#u16 := fun zero => by
      rw [zero] at rowMtu
      change 0 = candidate at rowMtu
      omega
    have unexpired : h.now.val - row.set_at.val < h.config.path_mtu_expiry_ms.1.val := by
      change h.now.val - h.now.val < _
      simpa
    obtain ⟨s, back, law⟩ := laws.lawP4.fields_at h.pmtu4
    have sEq : s = entries := by
      have eq := law.ref_eq.symm.trans view.read
      rwa [ok.injEq] at eq
    subst s
    obtain ⟨updated, update, updateEq⟩ := ok_of_spec
      (Slice.update_spec entries index row indexInArena)
    have sameSize : updated.length = entries.length := by rw [updateEq]; simp
    let out := { h with has_pmtu4 := true, pmtu4 := back updated }
    have hrun : Host.lower_pmtu4 mem h dst mtu = ok out := by
      rw [run_if, ite_eq_left doesUpdate]
      simp [write, law.mut_eq, update, out]
    have hslot : pathSlot4 updated h.path_mtu_entries.1.val dst = row := by
      rw [updateEq, pathSlot4, amount, ← indexEq, Slice.set_val_eq, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by simpa [amount] using indexInCache), List.getElem?_set_self indexInArena]
      rfl
    have cacheWrite : ipv4CacheAt updated h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1 =
        Whole.Pmtu4Cache.mk cache.count
          (fun i => if i = index.val then some (dst.bv, norm.val) else cache.entry i) (fun _ => none)
          (fun i => if i = index.val then pmtu4RowLock row else cache.floorHeldAt i) := by
      rw [updateEq, ipv4CacheAt_write entries _ h.now h.config.path_mtu_expiry_ms.1 index
        indexInCache indexInArena row occupied unexpired]
      rfl
    have rowLock : pmtu4RowLock row = decide (mtu.val < 552) := by
      by_cases low : mtu.val < 552 <;> simp [row, lower4Df, pmtu4RowLock, low]
    have postCache : ipv4CacheAt updated h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1 =
        cache.lower link dst.bv mtu.val := by
      have effect : candidate < current ∨ candidate = current ∧ mtu.val < 552 →
          ipv4CacheAt updated h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1 =
            cache.lower link dst.bv mtu.val := by
        intro replace
        rw [cacheWrite]
        unfold Whole.Pmtu4Cache.lower
        rw [ite_eq_left ⟨countNe, replace⟩, select, normVal, rowLock]
        rfl
      rcases updateCases with less | ⟨equal, renewal⟩
      · exact effect (Or.inl less)
      · by_cases low : mtu.val < 552
        · exact effect (Or.inr ⟨equal, low⟩)
        · rcases renewal with blocked | ⟨held, sameLock, _⟩
          · exact (low blocked.1).elim
          · rw [cacheWrite, cacheSame equal held sameLock]
            change cache = if cache.count ≠ 0 ∧ (candidate < current ∨ (candidate = current ∧ mtu.val < 552)) then _ else cache
            have hlt : ¬ candidate < current := by omega
            simp [hlt, low]
    refine ⟨out, updated, hrun, rfl, ?_, postCache, ?_, ?_, ?_, fun hn => absurd doesUpdate hn, ?_⟩
    · refine ⟨law.back_ref updated sameSize, ?_, ?_, by simp [out]⟩
      · simpa [out, sameSize] using view.fits
      · simpa [out, amount] using positive
    · intro e inside nonempty
      change e ∈ updated.val.take h.path_mtu_entries.1.val at inside
      rw [updateEq, Slice.set_val_eq, List.take_set] at inside
      rcases List.mem_or_eq_of_mem_set inside with previous | rfl
      · exact bounds e previous nonempty
      · rw [rowMtu]
        exact ⟨candidateFloor, candidateLower.trans hcur_le⟩
    · intro _
      rw [hslot]
      exact ⟨rfl, normVal, rfl, rfl⟩
    · intro other different
      have differentIndex : index.val ≠ other.val % h.path_mtu_entries.1.val := by
        rw [amount] at different ⊢
        rw [indexEq]
        exact Ne.symm different
      simp only [updateEq, pathSlot4, Slice.set_val_eq, List.take_set, List.getD_eq_getElem?_getD,
        List.getElem?_set_ne differentIndex]
    · intro i other
      have differentIndex : index.val ≠ i := by
        rw [amount] at other
        rw [indexEq]
        rcases other with outside | different
        · have := Nat.mod_lt dst.val positive
          omega
        · exact Ne.symm different
      rw [updateEq, Slice.set_val_eq, List.getElem?_set_ne differentIndex]
  · apply unchanged (by rw [run_if, ite_eq_right doesUpdate]) doesUpdate
    have notLess : ¬ candidate < current := fun lt => doesUpdate (shouldIff.mpr (Or.inl lt))
    by_cases locked : candidate = current ∧ mtu.val < 552
    · have held : holds4 entry dst h.now expiry := by
        by_contra notHeld
        exact doesUpdate (shouldIff.mpr (Or.inr ⟨locked.1, Or.inl ⟨locked.2, Or.inl notHeld⟩⟩))
      have oldLock : pmtu4RowLock entry = true := by
        cases hlock : pmtu4RowLock entry
        · exact (doesUpdate (shouldIff.mpr (Or.inr ⟨locked.1, Or.inl ⟨locked.2, Or.inr hlock⟩⟩))).elim
        · rfl
      have sameLock : pmtu4RowLock entry = decide (mtu.val < 552) := by simp [oldLock, locked.2]
      have rowLock : pmtu4RowLock row = decide (mtu.val < 552) := by
        simp [row, lower4Df, pmtu4RowLock, locked.2]
      unfold Whole.Pmtu4Cache.lower
      rw [ite_eq_left ⟨countNe, Or.inr locked⟩, select, show cache.candidate link dst.bv mtu.val = norm.val from normVal.symm, ← rowLock]
      exact (cacheSame locked.1 held sameLock).symm
    · change cache = if cache.count ≠ 0 ∧ (candidate < current ∨ (candidate = current ∧ mtu.val < 552)) then _ else cache
      simp [notLess, locked]

/-- Preserve the time bound after updating a bucket or recording an equal report. A report
at the held floor which would unlock its entry leaves the recorded time alone. -/
theorem times4_lower_pmtu4
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {dst : U32} {mtu : U16} {link : Nat}
    {entries updated : Slice PathMtu4}
    (post : LowerPmtu4Post mem h dst mtu link entries out updated)
    (hexp4 : 600000 ≤ h.config.path_mtu_expiry_ms.1.val)
    {c c' : Whole.Pmtu4Cache}
    (est : estimates4 c = ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1)
    (times : Times4 entries h.path_mtu_entries.1.val h.now.val h.config.path_mtu_expiry_ms.1 c)
    (est' : estimates4 c' = ipv4CacheAt updated h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1)
    (time' : ∀ i, c'.tooBigAt i = if c.count ≠ 0 ∧ i = c.slot dst.bv ∧
        (c'.entry i).any (fun e => e.1 == dst.bv) = true ∧ c.reaches link dst.bv mtu.val = true
      then some h.now.val else c.tooBigAt i) :
    Times4 updated h.path_mtu_entries.1.val h.now.val h.config.path_mtu_expiry_ms.1 c' := by
  have hcount : c.count = h.path_mtu_entries.1.val := congrArg Whole.Pmtu4Cache.count est
  have hslot : c.slot dst.bv = dst.val % h.path_mtu_entries.1.val := by
    rw [Whole.Pmtu4Cache.slot, hcount]
    rfl
  let cache := ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1
  let current := cache.limit link dst.bv
  let candidate := cache.candidate link dst.bv mtu.val
  have reach :
      c.reaches link dst.bv mtu.val = true ↔
        candidate ≤ current ∧ ¬ (552 ≤ mtu.val ∧ candidate = current ∧ cache.floorHeld dst.bv = true) := by
    have noTimes : c.reaches link dst.bv mtu.val = (estimates4 c).reaches link dst.bv mtu.val := rfl
    rw [noTimes, est]
    change cache.reaches link dst.bv mtu.val = true ↔ _
    unfold Whole.Pmtu4Cache.reaches
    change (decide (candidate ≤ current) &&
      !(decide (552 ≤ mtu.val ∧ candidate = current) && cache.floorHeld dst.bv)) = true ↔ _
    by_cases low : 552 ≤ mtu.val <;> by_cases equal : candidate = current <;>
      cases floor : cache.floorHeld dst.bv <;> simp_all
  have hentry' : ∀ i row, (updated.val.take h.path_mtu_entries.1.val)[i]? = some row → row.mtu ≠ 0#u16 →
      h.now.val - row.set_at.val < h.config.path_mtu_expiry_ms.1.val →
      c'.entry i = some (row.destination.bv, row.mtu.val) := by
    intro i row hrow hne hheld
    have he : (estimates4 c').entry i =
        (ipv4CacheAt updated h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1).entry i :=
      congrArg (fun x : Whole.Pmtu4Cache => x.entry i) est'
    rw [show c'.entry i = (estimates4 c').entry i from rfl, he]
    show ((updated.val.take h.path_mtu_entries.1.val)[i]?).bind _ = _
    rw [hrow]
    exact ite_eq_left ⟨hne, hheld⟩
  have tag : ∀ row : PathMtu4, row.destination.bv = dst.bv → row.destination = dst :=
    fun _ eq => UScalar.eq_of_val_eq (congrArg BitVec.toNat eq)
  intro i row hrow hne hheld
  rw [time' i]
  by_cases hi : i = dst.val % h.path_mtu_entries.1.val
  · subst hi
    have hprev : pathSlot4 updated h.path_mtu_entries.1.val dst = row := by
      unfold pathSlot4
      rw [List.getD_eq_getElem?_getD, hrow]
      rfl
    by_cases hupd : lower4Updated entries h.path_mtu_entries.1.val link h.now h.config.path_mtu_expiry_ms.1 dst mtu
    · have updatedRow := post.slot_on_update hupd
      rw [hprev] at updatedRow
      have hcond : c.count ≠ 0 ∧ dst.val % h.path_mtu_entries.1.val = c.slot dst.bv ∧
          (c'.entry (dst.val % h.path_mtu_entries.1.val)).any (fun e => e.1 == dst.bv) = true ∧
          c.reaches link dst.bv mtu.val = true := by
        refine ⟨by rw [hcount]; exact Nat.ne_of_gt hupd.1, hslot.symm, ?_, ?_⟩
        · rw [hentry' _ row hrow hne hheld, updatedRow.1]
          simp
        · apply reach.mpr
          have update := hupd.2
          change candidate < current ∨ candidate = current ∧
            lower4Renew (pathSlot4 entries h.path_mtu_entries.1.val dst) dst h.now
              h.config.path_mtu_expiry_ms.1 mtu at update
          rcases update with lesser | ⟨equal, renewal⟩
          · exact ⟨Nat.le_of_lt lesser, fun lock => (Nat.ne_of_lt lesser) lock.2.1⟩
          · refine ⟨Nat.le_of_eq equal, ?_⟩
            intro lock
            rcases renewal with low | ⟨held, sameLock, _⟩
            · omega
            · have notLow : ¬ mtu.val < 552 := Nat.not_lt.mpr lock.1
              have oldLock := lock.2.2
              change (ipv4CacheAt entries _ h.now _).floorHeld dst.bv = true at oldLock
              rw [ipv4CacheAt_floorHeld, ite_eq_left held, sameLock, decide_eq_false notLow] at oldLock
              cases oldLock
      rw [ite_eq_left hcond]
      refine ⟨h.now.val, rfl, ?_⟩
      rw [updatedRow.2.2.1]
      omega
    · obtain ⟨-, hsame⟩ := post.unchanged_otherwise hupd
      rw [hsame] at hrow hprev hentry'
      obtain ⟨t0, ht0, hle0⟩ := times _ row hrow hne hheld
      split
      · rename_i hcond
        refine ⟨h.now.val, rfl, ?_⟩
        have htag : row.destination = dst := by
          have h3 := hcond.2.2.1
          rw [hentry' _ row hrow hne hheld] at h3
          simp only [Option.any_some, beq_iff_eq] at h3
          exact tag row h3
        obtain ⟨reachesCurrent, canKeepLock⟩ := reach.mp hcond.2.2.2
        have hpos : 0 < h.path_mtu_entries.1.val := by
          have := hcond.1
          rw [hcount] at this
          omega
        have held : holds4 (pathSlot4 entries h.path_mtu_entries.1.val dst) dst h.now h.config.path_mtu_expiry_ms.1 := by
          rw [hprev]
          exact ⟨hne, htag, hheld⟩
        have hnot : ¬ (h.config.path_mtu_expiry_ms.1.val / 2 ≤ h.now.val - row.set_at.val) := by
          intro hhalf
          apply hupd
          refine ⟨hpos, ?_⟩
          change candidate < current ∨ candidate = current ∧
            lower4Renew (pathSlot4 entries h.path_mtu_entries.1.val dst) dst h.now
              h.config.path_mtu_expiry_ms.1 mtu
          by_cases strict : candidate < current
          · exact Or.inl strict
          · have equal : candidate = current := by omega
            refine Or.inr ⟨equal, ?_⟩
            by_cases low : mtu.val < 552
            · cases lock : pmtu4RowLock (pathSlot4 entries h.path_mtu_entries.1.val dst)
              · exact Or.inl ⟨low, Or.inr lock⟩
              · exact Or.inr ⟨held, by simp [lock, low], by rwa [hprev]⟩
            · have notLocked : pmtu4RowLock (pathSlot4 entries h.path_mtu_entries.1.val dst) ≠ true := by
                intro lock
                apply canKeepLock
                refine ⟨Nat.le_of_not_gt low, equal, ?_⟩
                change (ipv4CacheAt entries _ h.now _).floorHeld dst.bv = true
                rw [ipv4CacheAt_floorHeld, ite_eq_left held, lock]
              exact Or.inr ⟨held, by simp [low, Bool.eq_false_iff.mpr notLocked], by rwa [hprev]⟩
        omega
      · exact ⟨t0, ht0, hle0⟩
  · rw [ite_eq_right (fun hc => hi (hc.2.1.trans hslot))]
    have hrow0 : (entries.val.take h.path_mtu_entries.1.val)[i]? = some row := by
      by_cases hic : i < h.path_mtu_entries.1.val
      · rw [List.getElem?_take_of_lt hic] at hrow ⊢
        rw [← post.rows_other i (Or.inr hi)]
        exact hrow
      · rw [List.getElem?_eq_none (by rw [List.length_take]; omega)] at hrow
        cases hrow
    exact times i row hrow0 hne hheld

end IpLayerPmtu
