import IpLayer.Lemmas.Pmtu4Cache
import IpLayer.Lemmas.PmtuHeld

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerPmtu

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Whether `Host.lower_pmtu4` writes the selected IPv4 path MTU bucket: either
the reported MTU strictly lowers the current limit, or it equals an unexpired
matching entry that has aged at least half its expiry interval. -/
def lower4Updated (entries : Slice PathMtu4) (count link : Nat)
    (now expiry : U64) (dst : U32) (mtu : U16) : Prop :=
  0 < count ∧
  let cur := (ipv4CacheAt entries count now expiry).limit link dst.bv
  let prev := pathSlot4 entries count dst
  mtu.val < cur ∨
  (mtu.val = cur ∧ holds4 prev dst now expiry ∧ expiry.val / 2 ≤ now.val - prev.set_at.val)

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
    pathSlot4 updated h.path_mtu_entries.1.val dst = ⟨dst, mtu, h.now⟩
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

/-- A lower IPv4 estimate replaces the selected destination's bucket with
`set_at := h.now`; an equal estimate renews `set_at` only when it is held and
at least half the expiry interval has elapsed. Other cache buckets are untouched. -/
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
  have h20 : v4.HEADER.val = 20 := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hwidth32 : 65535 < 2 ^ UScalarTy.U32.numBits := by decide
  have hcast : (UScalar.cast .U32 v4.HEADER).val = 20 := by
    rw [UScalar.cast_val_eq, h20, Nat.mod_eq_of_lt (by omega)]
  have hmtuCast : (UScalar.cast .U32 mtu).val = mtu.val := by
    have := mtu.hmax
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
  obtain ⟨threshold, hthreshold, htval⟩ :=
    ok_of_spec (UScalar.add_spec (x := r) (y := UScalar.cast .U32 v4.HEADER) (by scalar_tac))
  have htotal : threshold.val =
      (ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1).limit link dst.bv := by
    rw [htval, hcast, hlimit]
  have hgt : (UScalar.cast .U32 mtu > threshold) ↔
      (ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1).limit link dst.bv < mtu.val := by
    change threshold.val < (UScalar.cast .U32 mtu).val ↔ _
    rw [hmtuCast, htotal]
  have heq : (UScalar.cast .U32 mtu = threshold) ↔
      mtu.val = (ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1).limit link dst.bv := by
    constructor
    · intro hEq
      have := congrArg UScalar.val hEq
      rw [hmtuCast, htotal] at this
      exact this
    · intro hEq
      exact UScalar.eq_of_val_eq (by rw [hmtuCast, htotal, hEq])
  rcases capacities : h.path_mtu_entries with ⟨count, count6⟩
  rcases expiries : h.config.path_mtu_expiry_ms with ⟨expiry, expiry6⟩
  have amount : h.path_mtu_entries.1 = count := by rw [capacities]
  have exp1 : h.config.path_mtu_expiry_ms.1 = expiry := by rw [expiries]
  by_cases disabled : count = 0#usize
  · have zero : (ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1).count = 0 := by
      change h.path_mtu_entries.1.val = 0
      rw [amount, disabled]
      rfl
    have hnot : ¬ lower4Updated entries h.path_mtu_entries.1.val link h.now h.config.path_mtu_expiry_ms.1 dst mtu := by
      intro hupd
      have hpos := hupd.1
      rw [amount, disabled] at hpos
      exact Nat.lt_irrefl 0 hpos
    refine ⟨h, entries, ?_, rfl, view, ?_, bounds, fun hu => absurd hu hnot,
      fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
    · simp [Host.lower_pmtu4, capacities, disabled]
    · simp [Whole.Pmtu4Cache.lower, zero]
  have positive : 0 < count.val := Nat.pos_of_ne_zero fun zero =>
    disabled (UScalar.eq_of_val_eq zero)
  have countNe : (ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1).count ≠ 0 := by
    change h.path_mtu_entries.1.val ≠ 0
    rw [amount]
    exact Nat.ne_of_gt positive
  have convert : core.convert.num.FromU32U16.from mtu = UScalar.cast .U32 mtu := rfl
  by_cases higher : (ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1).limit link dst.bv < mtu.val
  · have hnot : ¬ lower4Updated entries h.path_mtu_entries.1.val link h.now h.config.path_mtu_expiry_ms.1 dst mtu := by
      intro hupd
      rcases hupd.2 with hlt | ⟨heqv, _, _⟩ <;> omega
    have hrun : Host.lower_pmtu4 mem h dst mtu = ok h := by
      unfold Host.lower_pmtu4
      simp only [capacities, Std.uncurry_apply_pair, disabled, ↓reduceIte, hr, lift, bind_ok,
        hthreshold, convert, hgt.mpr higher]
    refine ⟨h, entries, hrun, rfl, view, ?_, bounds, fun hu => absurd hu hnot,
      fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
    have hnotlt : ¬ mtu.val <
        (ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1).limit link dst.bv := by omega
    simp [Whole.Pmtu4Cache.lower, hnotlt]
  obtain ⟨index, hash, indexEq⟩ := bucket4_spec dst count positive
  have indexInCache : index.val < h.path_mtu_entries.1.val := by
    rw [amount, indexEq]
    exact Nat.mod_lt _ positive
  have indexInArena := Nat.lt_of_lt_of_le indexInCache view.fits
  have unexpired : h.now.val - h.now.val < h.config.path_mtu_expiry_ms.1.val := by omega
  have occupied : mtu ≠ 0#u16 := fun zero => by
    rw [zero] at hmtu
    contradiction
  have hmtuLeLink : mtu.val ≤ link := by omega
  have hotherOfSet : ∀ (row : PathMtu4) (other : U32),
      other.val % h.path_mtu_entries.1.val ≠ dst.val % h.path_mtu_entries.1.val →
      pathSlot4 (entries.set index row) h.path_mtu_entries.1.val other =
        pathSlot4 entries h.path_mtu_entries.1.val other := by
    intro row other hne
    have hne' : index.val ≠ other.val % h.path_mtu_entries.1.val := by
      rw [amount] at hne ⊢
      rw [indexEq]
      exact Ne.symm hne
    simp only [pathSlot4, Slice.set_val_eq, List.take_set, List.getD_eq_getElem?_getD,
      List.getElem?_set_ne hne']
  have hrowsOfSet : ∀ (row : PathMtu4) (i : Nat),
      (h.path_mtu_entries.1.val ≤ i ∨ i ≠ dst.val % h.path_mtu_entries.1.val) →
      (entries.set index row).val[i]? = entries.val[i]? := by
    intro row i hi
    have hne' : index.val ≠ i := by
      rw [amount] at hi
      rw [indexEq]
      rcases hi with hi | hi
      · have := Nat.mod_lt dst.val positive
        omega
      · exact Ne.symm hi
    rw [Slice.set_val_eq, List.getElem?_set_ne hne']
  by_cases equal : mtu.val =
      (ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1).limit link dst.bv
  · obtain ⟨entry, entryRead, entryVal⟩ := ok_of_spec (Slice.index_usize_spec entries index indexInArena)
    have entrySelected : entry = pathSlot4 entries h.path_mtu_entries.1.val dst := by
      rw [entryVal, pathSlot4, amount, ← indexEq, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by simpa [amount] using indexInCache), List.getElem?_eq_getElem indexInArena]
      rfl
    obtain ⟨half, hhalf, halfVal⟩ := ok_of_spec (U64.div_spec (x := expiry) (y := 2#u64) (by decide))
    let elapsed : U64 := core.num.U64.saturating_sub h.now entry.set_at
    have elapsedVal : elapsed.val = h.now.val - entry.set_at.val :=
      Library.u64_saturating_sub_val h.now entry.set_at
    have halfEq : half.val = expiry.val / 2 := halfVal
    have hhold_iff :
        (((entry.mtu != 0#u16) && decide (entry.destination = dst)) && decide (elapsed < expiry)) = true ↔
          holds4 entry dst h.now expiry := by
      have hlt : (elapsed < expiry) ↔ h.now.val - entry.set_at.val < expiry.val := by
        change elapsed.val < expiry.val ↔ _
        rw [elapsedVal]
      simp only [holds4, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, hlt]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    have hnotgt : ¬ (UScalar.cast .U32 mtu > threshold) := fun c => higher (hgt.mp c)
    have hpre : Host.lower_pmtu4 mem h dst mtu =
        (if (decide (¬ (((entry.mtu != 0#u16) && decide (entry.destination = dst)) &&
            decide (elapsed < expiry)) = true) || decide (elapsed < half)) = true
         then ok h
         else do
           let (s1, as_mut_back) ← mem.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst.as_mut h.pmtu4
           let s2 ← Slice.update s1 index ({ destination := dst, mtu := mtu, set_at := h.now } : PathMtu4)
           ok { h with has_pmtu4 := true, pmtu4 := as_mut_back s2 }) := by
      unfold Host.lower_pmtu4
      simp only [capacities, Std.uncurry_apply_pair, disabled, ↓reduceIte, hr, lift, bind_ok,
        hthreshold, convert, hnotgt, hash, expiries]
      simp only [heq.mpr equal, ↓reduceIte, view.read, bind_ok, entryRead, hhalf]
      rfl
    by_cases renew : holds4 entry dst h.now expiry ∧ expiry.val / 2 ≤ h.now.val - entry.set_at.val
    · have hcondF : (decide (¬ (((entry.mtu != 0#u16) && decide (entry.destination = dst)) &&
          decide (elapsed < expiry)) = true) || decide (elapsed < half)) = false := by
        rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        refine ⟨not_not.mpr (hhold_iff.mpr renew.1), ?_⟩
        change ¬ elapsed.val < half.val
        rw [elapsedVal, halfEq]
        omega
      obtain ⟨s, back, law⟩ := laws.lawP4.fields_at h.pmtu4
      have sEq : s = entries := by
        have eq := law.ref_eq.symm.trans view.read
        rwa [ok.injEq] at eq
      subst s
      let row : PathMtu4 := ⟨dst, mtu, h.now⟩
      obtain ⟨updated, update, updateEq⟩ := ok_of_spec
        (Slice.update_spec entries index row indexInArena)
      have sameSize : updated.length = entries.length := by rw [updateEq]; simp
      let out := { h with has_pmtu4 := true, pmtu4 := back updated }
      have hrun : Host.lower_pmtu4 mem h dst mtu = ok out := by
        rw [hpre, hcondF]
        simp only [Bool.false_eq_true, ↓reduceIte, law.mut_eq, bind_ok, Std.uncurry_apply_pair,
          update, out, row]
      have hentry_mem : entry ∈ entries.val.take h.path_mtu_entries.1.val := by
        have hlt : index.val < (entries.val.take h.path_mtu_entries.1.val).length := by
          rw [List.length_take_of_le view.fits]
          exact indexInCache
        have hget : (entries.val.take h.path_mtu_entries.1.val)[index.val]'hlt = entry := by
          rw [List.getElem_take, entryVal]
        rw [← hget]
        exact List.getElem_mem hlt
      have hentry_le : entry.mtu.val ≤ link := (bounds entry hentry_mem renew.1.1).2
      have hcur_eq : (ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1).limit link dst.bv =
          entry.mtu.val := by
        rw [ipv4CacheAt_limit, ← entrySelected, exp1, ite_eq_left renew.1]
        exact Nat.min_eq_right hentry_le
      have hmtu_eq : mtu.val = entry.mtu.val := equal.trans hcur_eq
      have hcache_same : ipv4CacheAt updated h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1 =
          ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1 := by
        rw [updateEq, ipv4CacheAt_write entries _ h.now h.config.path_mtu_expiry_ms.1 index
          indexInCache indexInArena row occupied unexpired]
        apply congrArg (fun f => Whole.Pmtu4Cache.mk h.path_mtu_entries.1.val f (fun _ => none))
        funext i
        by_cases hi : i = index.val
        · subst hi
          simp only [↓reduceIte]
          change some (row.destination.bv, row.mtu.val) =
            ((entries.val.take h.path_mtu_entries.1.val)[index.val]?).bind fun r =>
              if r.mtu ≠ 0#u16 ∧ h.now.val - r.set_at.val < h.config.path_mtu_expiry_ms.1.val
              then some (r.destination.bv, r.mtu.val) else none
          rw [List.getElem?_take_of_lt indexInCache, List.getElem?_eq_getElem indexInArena,
            Option.bind_some, ← entryVal, exp1]
          have hlive : entry.mtu ≠ 0#u16 ∧ h.now.val - entry.set_at.val < expiry.val :=
            ⟨renew.1.1, renew.1.2.2⟩
          rw [ite_eq_left hlive]
          simp only [row, renew.1.2.1, hmtu_eq]
        · simp only [hi, ↓reduceIte]; rfl
      have hnotlt : ¬ mtu.val <
          (ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1).limit link dst.bv := by omega
      have hslot : pathSlot4 updated h.path_mtu_entries.1.val dst = row := by
        rw [updateEq, pathSlot4, amount, ← indexEq, Slice.set_val_eq, List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt (by simpa [amount] using indexInCache), List.getElem?_set_self indexInArena]
        rfl
      have hupd : lower4Updated entries h.path_mtu_entries.1.val link h.now h.config.path_mtu_expiry_ms.1 dst mtu := by
        refine ⟨by rw [amount]; exact positive, Or.inr ⟨equal, ?_, ?_⟩⟩
        · rw [← entrySelected, exp1]; exact renew.1
        · rw [← entrySelected, exp1]; exact renew.2
      refine ⟨out, updated, hrun, rfl, ?_, ?_, ?_, ?_, ?_, fun hn => absurd hupd hn,
      fun i hi => by rw [updateEq]; exact hrowsOfSet row i hi⟩
      · refine ⟨law.back_ref updated sameSize, ?_, ?_, by simp [out]⟩
        · simpa [out, sameSize] using view.fits
        · simpa [out, amount] using positive
      · change ipv4CacheAt updated h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1 = _
        rw [hcache_same]
        simp [Whole.Pmtu4Cache.lower, hnotlt]
      · intro e inside nonempty
        change e ∈ updated.val.take h.path_mtu_entries.1.val at inside
        rw [updateEq, Slice.set_val_eq, List.take_set] at inside
        rcases List.mem_or_eq_of_mem_set inside with previous | rfl
        · exact bounds e previous nonempty
        · exact ⟨hmtu, hmtuLeLink⟩
      · intro _
        exact hslot
      · intro other hne
        rw [updateEq]
        exact hotherOfSet row other hne
    · have hcondT : (decide (¬ (((entry.mtu != 0#u16) && decide (entry.destination = dst)) &&
          decide (elapsed < expiry)) = true) || decide (elapsed < half)) = true := by
        rw [Bool.or_eq_true]
        by_cases hhold : holds4 entry dst h.now expiry
        · right
          rw [decide_eq_true_eq]
          change elapsed.val < half.val
          rw [elapsedVal, halfEq]
          have : ¬ expiry.val / 2 ≤ h.now.val - entry.set_at.val := fun hle => renew ⟨hhold, hle⟩
          omega
        · left
          rw [decide_eq_true_eq]
          exact fun ht => hhold (hhold_iff.mp ht)
      have hrun : Host.lower_pmtu4 mem h dst mtu = ok h := by
        rw [hpre, hcondT]
        rfl
      have hnot : ¬ lower4Updated entries h.path_mtu_entries.1.val link h.now h.config.path_mtu_expiry_ms.1 dst mtu := by
        intro hupd
        rcases hupd.2 with hlt | ⟨_, hh, hle⟩
        · omega
        · rw [← entrySelected, exp1] at hh hle
          exact renew ⟨hh, hle⟩
      have hnotlt : ¬ mtu.val <
          (ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1).limit link dst.bv := by omega
      refine ⟨h, entries, hrun, rfl, view, ?_, bounds, fun hu => absurd hu hnot,
        fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
      simp [Whole.Pmtu4Cache.lower, hnotlt]
  · have lower : mtu.val <
        (ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1).limit link dst.bv := by omega
    have hnotgt : ¬ (UScalar.cast .U32 mtu > threshold) := fun c => higher (hgt.mp c)
    have hnoteq : ¬ (UScalar.cast .U32 mtu = threshold) := fun c => equal (heq.mp c)
    obtain ⟨s, back, law⟩ := laws.lawP4.fields_at h.pmtu4
    have sEq : s = entries := by
      have eq := law.ref_eq.symm.trans view.read
      rwa [ok.injEq] at eq
    subst s
    let row : PathMtu4 := ⟨dst, mtu, h.now⟩
    obtain ⟨updated, update, updateEq⟩ := ok_of_spec
      (Slice.update_spec entries index row indexInArena)
    have sameSize : updated.length = entries.length := by rw [updateEq]; simp
    let out := { h with has_pmtu4 := true, pmtu4 := back updated }
    have hrun : Host.lower_pmtu4 mem h dst mtu = ok out := by
      unfold Host.lower_pmtu4
      simp only [capacities, Std.uncurry_apply_pair, disabled, ↓reduceIte, hr, lift, bind_ok,
        hthreshold, convert, hnotgt, hash, expiries, hnoteq, law.mut_eq, update, out, row]
    have hslot : pathSlot4 updated h.path_mtu_entries.1.val dst = row := by
      rw [updateEq, pathSlot4, amount, ← indexEq, Slice.set_val_eq, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by simpa [amount] using indexInCache), List.getElem?_set_self indexInArena]
      rfl
    have hupd : lower4Updated entries h.path_mtu_entries.1.val link h.now h.config.path_mtu_expiry_ms.1 dst mtu :=
      ⟨by rw [amount]; exact positive, Or.inl lower⟩
    refine ⟨out, updated, hrun, rfl, ?_, ?_, ?_, ?_, ?_, fun hn => absurd hupd hn,
      fun i hi => by rw [updateEq]; exact hrowsOfSet row i hi⟩
    · refine ⟨law.back_ref updated sameSize, ?_, ?_, by simp [out]⟩
      · simpa [out, sameSize] using view.fits
      · simpa [out, amount] using positive
    · change ipv4CacheAt updated h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1 = _
      rw [updateEq, ipv4CacheAt_write entries _ h.now h.config.path_mtu_expiry_ms.1 index
        indexInCache indexInArena row occupied unexpired]
      have slotEq : (ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1).slot dst.bv =
          index.val := by
        simpa [Whole.Pmtu4Cache.slot, ipv4CacheAt, amount] using indexEq.symm
      rw [Whole.Pmtu4Cache.lower, ite_eq_left ⟨countNe, lower⟩, slotEq]
      rfl
    · intro e inside nonempty
      change e ∈ updated.val.take h.path_mtu_entries.1.val at inside
      rw [updateEq, Slice.set_val_eq, List.take_set] at inside
      rcases List.mem_or_eq_of_mem_set inside with previous | rfl
      · exact bounds e previous nonempty
      · exact ⟨hmtu, hmtuLeLink⟩
    · intro _
      exact hslot
    · intro other hne
      rw [updateEq]
      exact hotherOfSet row other hne

/-- **The bucket times after `Host.lower_pmtu4` (RFC 1191 3).** A spec cache `c` whose estimates
the entries represent at `h.now`, with each held bucket's last Datagram Too Big at least five
minutes before its native expiry, and a cache `c'` that represents the updated entries and restarts
the time of the destination's bucket exactly when a report of `mtu` reaches its held estimate:
`c'` keeps that property of the updated entries. A rewritten bucket is set at `h.now`; an equal
report the native host does not renew comes less than half the expiry after the bucket was set,
which leaves at least five minutes with an expiry of at least ten. -/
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
        (c'.entry i).any (fun e => e.1 == dst.bv) = true ∧ mtu.val ≤ c.limit link dst.bv
      then some h.now.val else c.tooBigAt i) :
    Times4 updated h.path_mtu_entries.1.val h.now.val h.config.path_mtu_expiry_ms.1 c' := by
  have hcount : c.count = h.path_mtu_entries.1.val := congrArg Whole.Pmtu4Cache.count est
  have hslot : c.slot dst.bv = dst.val % h.path_mtu_entries.1.val := by
    rw [Whole.Pmtu4Cache.slot, hcount]
    rfl
  have hlimit : c.limit link dst.bv =
      (ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1).limit link dst.bv := by
    rw [← limit_estimates4, est]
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
    · have hrowEq : row = ⟨dst, mtu, h.now⟩ := by
        rw [← hprev]
        exact post.slot_on_update hupd
      have hcond : c.count ≠ 0 ∧ dst.val % h.path_mtu_entries.1.val = c.slot dst.bv ∧
          (c'.entry (dst.val % h.path_mtu_entries.1.val)).any (fun e => e.1 == dst.bv) = true ∧
          mtu.val ≤ c.limit link dst.bv := by
        refine ⟨by rw [hcount]; exact Nat.ne_of_gt hupd.1, hslot.symm, ?_, ?_⟩
        · rw [hentry' _ row hrow hne hheld, hrowEq]
          simp
        · rw [hlimit]
          have h2 := hupd.2
          dsimp only at h2
          rcases h2 with hlt | ⟨heq, _⟩ <;> omega
      rw [ite_eq_left hcond]
      refine ⟨h.now.val, rfl, ?_⟩
      rw [hrowEq]
      dsimp only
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
        have hle : mtu.val ≤
            (ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1).limit link dst.bv := by
          rw [← hlimit]
          exact hcond.2.2.2
        have hpos : 0 < h.path_mtu_entries.1.val := by
          have := hcond.1
          rw [hcount] at this
          omega
        have hnot : ¬ (h.config.path_mtu_expiry_ms.1.val / 2 ≤ h.now.val - row.set_at.val) := by
          intro hhalf
          apply hupd
          refine ⟨hpos, ?_⟩
          dsimp only
          by_cases hlt : mtu.val <
              (ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1).limit link dst.bv
          · exact Or.inl hlt
          · refine Or.inr ⟨by omega, ?_, ?_⟩
            · rw [hprev]
              exact ⟨hne, htag, hheld⟩
            · rw [hprev]
              exact hhalf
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
