import FictionetLayerIp.Groups.Host_payload_max4
import FictionetLayerIp.Groups.Host_df4
import IpLayer.Lemmas.Wire
import CodecMeaning.Emit
import Library
import IpLayer.Effect.Constants

/-! `payload_max4_native` reads the selected bucket of the configured IPv4 cache.
A bucket holds an estimate only for the destination it names. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire

set_option autoImplicit false

namespace IpLayerPmtu

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- An IPv4 bucket that has no estimate. -/
def empty4 : PathMtu4 := ⟨0#u32, 0#u16, 0#u64, .Set⟩

/-- Whether an IPv4 cache bucket holds an unexpired estimate for `dst` at `now`
under expiry duration `expiry`. -/
def holds4 (e : PathMtu4) (dst : U32) (now expiry : U64) : Prop :=
  e.mtu ≠ 0#u16 ∧ e.destination = dst ∧ now.val - e.set_at.val < expiry.val

instance (e : PathMtu4) (dst : U32) (now expiry : U64) : Decidable (holds4 e dst now expiry) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The selected bucket of the configured prefix of the arena. -/
def pathSlot4 (entries : Slice PathMtu4) (count : Nat) (destination : U32) : PathMtu4 :=
  (entries.val.take count).getD (destination.val % count) empty4

/-- The IPv4 cache's configured prefix, including what the empty fast path promises. -/
structure Pmtu4Storage (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (arena : P4) (count : Usize) (learned : Bool) (entries : Slice PathMtu4) : Prop where
  read : mem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst.as_ref arena = ok entries
  fits : count.val ≤ entries.length
  enabled : learned = true → 0 < count.val
  empty : learned = false →
    ∀ e ∈ entries.val.take count.val, e.mtu = 0#u16

/-- Read the cache fields that this IPv4 host gives to the arena. -/
abbrev Pmtu4View (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (entries : Slice PathMtu4) : Prop :=
  Pmtu4Storage mem host.pmtu4 host.path_mtu_entries.1 host.has_pmtu4 entries

/-- The translated IPv4 hash uses the configured capacity. -/
theorem bucket4_spec (destination : U32) (count : Usize) (positive : 0 < count.val) :
    ∃ i : Usize, UScalar.cast .Usize destination % count = ok i ∧
      i.val = destination.val % count.val := by
  have dstVal : (UScalar.cast .Usize destination).val = destination.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq .Usize destination (by
      cases System.Platform.numBits_eq <;> simp_all)
  obtain ⟨i, run, value⟩ := ok_of_spec (UScalar.rem_spec (UScalar.cast .Usize destination)
    (y := count) (Nat.ne_of_gt positive))
  exact ⟨i, run, by rw [value, dstVal]⟩

private theorem unlearned_slot (entries : Slice PathMtu4) (count : Nat) (destination : U32)
    (empty : ∀ e ∈ entries.val.take count, e.mtu = 0#u16) :
    (pathSlot4 entries count destination).mtu = 0#u16 := by
  unfold pathSlot4
  rw [List.getD_eq_getElem?_getD]
  cases h : (entries.val.take count)[destination.val % count]? with
  | none => rfl
  | some e => exact empty e (List.mem_of_getElem? h)

/-- Use the matching unexpired learned MTU to reduce the link ceiling. -/
theorem payload_max4_native
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (entries : Slice PathMtu4)
    (cache : Pmtu4View mem h entries) (dst : U32) :
    let e := pathSlot4 entries h.path_mtu_entries.1.val dst
    ∃ r, Host.payload_max4 mem h dst = ok r ∧
      r.val = if holds4 e dst h.now h.config.path_mtu_expiry_ms.1
        then min h.payload_max.1.val (e.mtu.val - 20) else h.payload_max.1.val := by
  dsimp only
  cases learned : h.has_pmtu4 with
  | false =>
    have noEstimate := unlearned_slot _ _ dst (cache.empty learned)
    refine ⟨h.payload_max.1, ?_, ?_⟩
    · rcases payload : h.payload_max with ⟨link, other⟩
      simp [Host.payload_max4, learned, payload]
    · have hnot : ¬ holds4 (pathSlot4 entries h.path_mtu_entries.1.val dst) dst h.now
          h.config.path_mtu_expiry_ms.1 := fun hh => hh.1 noEstimate
      simp [hnot]
  | true =>
    have positive := cache.enabled learned
    obtain ⟨i, hash, index⟩ := bucket4_spec dst h.path_mtu_entries.1 positive
    have bound : i.val < h.path_mtu_entries.1.val := by rw [index]; exact Nat.mod_lt _ positive
    have inArena : i.val < entries.length := Nat.lt_of_lt_of_le bound cache.fits
    obtain ⟨e, eRead, eVal⟩ := ok_of_spec (Slice.index_usize_spec entries i inArena)
    have eSelected : e = pathSlot4 entries h.path_mtu_entries.1.val dst := by
      rw [eVal, pathSlot4, ← index, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt bound,
        List.getElem?_eq_getElem inArena]
      rfl
    unfold Host.payload_max4
    rcases payload : h.payload_max with ⟨link, other⟩
    rcases capacities : h.path_mtu_entries with ⟨count, otherCount⟩
    rcases expiries : h.config.path_mtu_expiry_ms with ⟨expiry, otherExpiry⟩
    simp only [capacities] at hash eSelected
    simp only [learned, ↓reduceIte, cache.read, bind_ok, lift]
    change ∃ r, (do
      let pos ← UScalar.cast .Usize dst % count
      let entry ← Slice.index_usize entries pos
      if ((entry.mtu != 0#u16) && (entry.destination = dst)) &&
          (core.num.U64.saturating_sub h.now entry.set_at < expiry) then
        let n := core.num.U32.saturating_sub (UScalar.cast .U32 entry.mtu) (UScalar.cast .U32 v4.HEADER)
        if n < link then ok n else ok link
      else ok link) = ok r ∧ _
    rw [hash, bind_ok, eRead, bind_ok, ← eSelected]
    have hsub : (core.num.U64.saturating_sub h.now e.set_at).val = h.now.val - e.set_at.val :=
      Library.u64_saturating_sub_val h.now e.set_at
    have hlt_iff : (core.num.U64.saturating_sub h.now e.set_at < expiry) ↔
        h.now.val - e.set_at.val < expiry.val := by
      change (core.num.U64.saturating_sub h.now e.set_at).val < expiry.val ↔ _
      rw [hsub]
    have hcond_iff :
        (((e.mtu != 0#u16) && decide (e.destination = dst)) &&
          decide (core.num.U64.saturating_sub h.now e.set_at < expiry)) = true ↔
          holds4 e dst h.now expiry := by
      simp only [holds4, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, hlt_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    by_cases samePath : holds4 e dst h.now expiry
    · have hcond : (((e.mtu != 0#u16) && decide (e.destination = dst)) &&
          decide (core.num.U64.saturating_sub h.now e.set_at < expiry)) = true :=
        hcond_iff.mpr samePath
      simp only [hcond, ↓reduceIte, samePath]
      let limit := core.num.U32.saturating_sub (UScalar.cast .U32 e.mtu) (UScalar.cast .U32 v4.HEADER)
      have value : limit.val = e.mtu.val - 20 := by
        unfold limit
        rw [CodecMeaning.u32_sat_sub_val, UScalar.cast_val_eq, UScalar.cast_val_eq]
        have mtuFits : e.mtu.val < 2 ^ UScalarTy.U32.numBits := by scalar_tac
        have headerSize : v4.HEADER.val = 20 := by rw [IpEffect.v4_HEADER_eq]; rfl
        rw [Nat.mod_eq_of_lt mtuFits, headerSize]
        rfl
      change ∃ r, (if limit < link then ok limit else ok link) = ok r ∧
        r.val = min link.val (e.mtu.val - 20)
      by_cases lower : limit < link
      · exact ⟨limit, by simp [lower], by rw [← value, min_eq_right (Nat.le_of_lt lower)]⟩
      · exact ⟨link, by simp [lower], by rw [← value, min_eq_left (Nat.le_of_not_gt lower)]⟩
    · have hcond : (((e.mtu != 0#u16) && decide (e.destination = dst)) &&
          decide (core.num.U64.saturating_sub h.now e.set_at < expiry)) = false :=
        Bool.eq_false_iff.mpr fun ht => samePath (hcond_iff.mp ht)
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, samePath]
      exact ⟨link, rfl, rfl⟩

/-- The destination's estimate is locked only while its tagged bucket is held. -/
def floorHeld4 (entries : Slice PathMtu4) (count : Nat) (dst : U32) (now expiry : U64) : Bool :=
  let e := pathSlot4 entries count dst
  if holds4 e dst now expiry then
    match e.df with
    | .Set => false
    | .Clear => true
  else false

/-- The cache query used by a `Want` send agrees with the held floor tag. -/
theorem df4_native
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (entries : Slice PathMtu4)
    (cache : Pmtu4View mem h entries) (dst : U32) :
    (if h.has_pmtu4 then Host.df4 mem h dst else ok Df.Set) =
      ok (if floorHeld4 entries h.path_mtu_entries.1.val dst h.now h.config.path_mtu_expiry_ms.1
          then Df.Clear else Df.Set) := by
  cases learned : h.has_pmtu4 with
  | false =>
    have noEstimate := unlearned_slot _ _ dst (cache.empty learned)
    have hnot : ¬ holds4 (pathSlot4 entries h.path_mtu_entries.1.val dst) dst
        h.now h.config.path_mtu_expiry_ms.1 := fun held => held.1 noEstimate
    simp [floorHeld4, hnot]
  | true =>
    have positive := cache.enabled learned
    obtain ⟨i, hash, index⟩ := bucket4_spec dst h.path_mtu_entries.1 positive
    have bound : i.val < h.path_mtu_entries.1.val := by
      rw [index]
      exact Nat.mod_lt _ positive
    have inArena : i.val < entries.length := Nat.lt_of_lt_of_le bound cache.fits
    obtain ⟨e, eRead, eVal⟩ := ok_of_spec (Slice.index_usize_spec entries i inArena)
    have eSelected : e = pathSlot4 entries h.path_mtu_entries.1.val dst := by
      rw [eVal, pathSlot4, ← index, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt bound,
        List.getElem?_eq_getElem inArena]
      rfl
    rcases capacities : h.path_mtu_entries with ⟨count, otherCount⟩
    rcases expiries : h.config.path_mtu_expiry_ms with ⟨expiry, otherExpiry⟩
    simp only [capacities] at hash positive eSelected
    have count_ne : count ≠ 0#usize := by
      intro eq
      rw [eq] at positive
      exact (Nat.lt_irrefl 0) positive
    simp only [Host.df4, capacities, expiries, count_ne, ↓reduceIte, cache.read,
      bind_ok, lift, hash, eRead, Std.uncurry_apply_pair, floorHeld4, ← eSelected]
    have hsub := Library.u64_saturating_sub_val h.now e.set_at
    have hlt_iff : core.num.U64.saturating_sub h.now e.set_at < expiry ↔
        h.now.val - e.set_at.val < expiry.val := by
      change (core.num.U64.saturating_sub h.now e.set_at).val < expiry.val ↔ _
      rw [hsub]
    have hcond_iff :
        (((e.mtu != 0#u16) && decide (e.destination = dst)) &&
          decide (core.num.U64.saturating_sub h.now e.set_at < expiry)) = true ↔
          holds4 e dst h.now expiry := by
      simp only [holds4, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, hlt_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    by_cases held : holds4 e dst h.now expiry
    · have hcond := hcond_iff.mpr held
      cases e.df <;> simp only [hcond, held, ↓reduceIte, Bool.false_eq_true]
    · have hcond := Bool.eq_false_iff.mpr fun ht => held (hcond_iff.mp ht)
      simp only [hcond, held, Bool.false_eq_true, ↓reduceIte]

/-- The path is read without the messages owed and the count of errors. -/
theorem payload_max4_with_ring (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (limit4 : icmp.Limit) (dst : U32) :
    Host.payload_max4 mem { host with icmp := ring, limit4 } dst = Host.payload_max4 mem host dst := by
  rfl

/-- Any successful cache lookup is bounded by the link payload ceiling. -/
theorem payload_max4_le {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {dst r : U32}
    (run : Host.payload_max4 mem host dst = ok r) : r.val ≤ host.payload_max.1.val := by
  rcases payload : host.payload_max with ⟨link, v6⟩
  rcases capacity : host.path_mtu_entries with ⟨count, count6⟩
  rcases expiries : host.config.path_mtu_expiry_ms with ⟨exp4, exp6⟩
  cases learned : host.has_pmtu4
  · simp [Host.payload_max4, payload, learned] at run
    subst r
    exact le_rfl
  · simp only [Host.payload_max4, payload, capacity, expiries, learned, ↓reduceIte, lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨entry, _, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    split at run
    · split at run
      · rename_i smaller
        have eq := Result.ok_injective run
        rw [← eq]
        exact Nat.le_of_lt smaller
      · rw [← Result.ok_injective run]
    · rw [← Result.ok_injective run]

end IpLayerPmtu
