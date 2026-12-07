import FictionetLayerIp.Groups.Host_pmtu6_entries
import FictionetLayerIp.Groups.Host_path_mtu_clock
import IpLayer.Lemmas.Wire
import CodecMeaning.Emit
import Library

/-! `holds6_eq`, `path_payload6_spec`, `payload_max6_native`, `owed_cache6_spec`,
and `path_mtu_clock_eq`: read the configured IPv6 path MTU cache with expiry
and the IP host's path MTU clock advance. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire

set_option autoImplicit false

namespace IpLayerPmtu

/-- An entry with nothing learned. -/
def none6 : Pmtu6 := ⟨0#u32, 0#u64⟩

/-- Slot `i` of the entries `t`. -/
def slot (t : List Pmtu6) (i : Nat) : Pmtu6 := t.getD i none6

/-- Whether an IPv6 path MTU entry holds at `now` for expiry duration `expiry`. -/
def holds6Spec (e : Pmtu6) (now expiry : U64) : Prop :=
  e.mtu.val ≠ 0 ∧ now.val - e.too_big_at.val < expiry.val

instance (e : Pmtu6) (now expiry : U64) : Decidable (holds6Spec e now expiry) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Exact boolean readback of `holds6`. -/
theorem holds6_eq (entry : Pmtu6) (now expiry : U64) :
    holds6 entry now expiry = ok (decide (holds6Spec entry now expiry)) := by
  unfold holds6 holds6Spec
  simp only [lift, bind_ok]
  apply congrArg ok
  have hsub : (core.num.U64.saturating_sub now entry.too_big_at).val = now.val - entry.too_big_at.val :=
    Library.u64_saturating_sub_val now entry.too_big_at
  have hlt : (core.num.U64.saturating_sub now entry.too_big_at < expiry) ↔
      now.val - entry.too_big_at.val < expiry.val := by
    change (core.num.U64.saturating_sub now entry.too_big_at).val < expiry.val ↔ _
    rw [hsub]
  have hne : (entry.mtu ≠ 0#u32) ↔ entry.mtu.val ≠ 0 :=
    ⟨fun h hv => h (UScalar.eq_of_val_eq hv), fun hv h => hv (congrArg UScalar.val h)⟩
  by_cases h1 : entry.mtu.val ≠ 0 <;> by_cases h2 : now.val - entry.too_big_at.val < expiry.val
  · simp [h1, h2, hne.mpr h1, hlt.mpr h2]
  · simp [h1, h2, show ¬ (core.num.U64.saturating_sub now entry.too_big_at < expiry) from fun c => h2 (hlt.mp c)]
  · simp [show entry.mtu = 0#u32 from Classical.byContradiction fun c => h1 (hne.mp c)]
  · simp [show entry.mtu = 0#u32 from Classical.byContradiction fun c => h1 (hne.mp c)]

/-- Hashing a destination into a nonempty cache yields a representable index. -/
theorem bucket6_spec (destination : U128) (count : Usize) (positive : 0 < count.val) :
    ∃ rem : U128, destination % UScalar.cast .U128 count = ok rem ∧
      (UScalar.cast .Usize rem : Usize).val = destination.val % count.val := by
  have countVal : (UScalar.cast .U128 count).val = count.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq .U128 count (by
      cases System.Platform.numBits_eq <;> simp_all)
  obtain ⟨rem, run, value⟩ := ok_of_spec (UScalar.rem_spec destination
    (y := UScalar.cast .U128 count) (by
      rw [countVal]
      exact Nat.ne_of_gt positive))
  refine ⟨rem, run, ?_⟩
  rw [UScalar.cast_val_eq, value, countVal]
  apply Nat.mod_eq_of_lt
  exact Nat.lt_trans (Nat.mod_lt _ positive) (by scalar_tac)

/-- The link's payload ceiling, reduced to the selected bucket's unexpired estimate. -/
theorem path_payload6_spec (entries : Slice Pmtu6) (link : U32) (destination : U128)
    (now expiry : U64) :
    ∃ r : U32, path_payload6 entries link destination now expiry = ok r ∧
      r.val = (if holds6Spec (slot entries.val (destination.val % entries.length)) now expiry
        then min ((slot entries.val (destination.val % entries.length)).mtu.val - 40) link.val
        else link.val) := by
  by_cases empty : entries.length = 0
  · have noEntries : entries.val = [] := List.length_eq_zero_iff.mp empty
    exact ⟨link, by simp [path_payload6, core.slice.Slice.is_empty, empty],
      by simp [noEntries, slot, none6, holds6Spec]⟩
  have positive : 0 < entries.length := Nat.pos_of_ne_zero empty
  obtain ⟨rem, hash, slotVal⟩ := bucket6_spec destination (Slice.len entries) positive
  let pos : Usize := UScalar.cast .Usize rem
  have posLt : pos.val < entries.length := by
    change (UScalar.cast .Usize rem : Usize).val < entries.length
    rw [slotVal]
    exact Nat.mod_lt _ positive
  obtain ⟨entry, entryRead, entryVal⟩ := ok_of_spec (Slice.index_usize_spec entries pos posLt)
  have slotVal' : pos.val = destination.val % entries.length := slotVal
  have slotRead : entry = slot entries.val pos.val := by
    rw [entryVal, slot, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem posLt]
    rfl
  have nonempty : core.slice.Slice.is_empty entries = ok false := by
    simp [core.slice.Slice.is_empty, empty]
  unfold path_payload6
  rw [nonempty, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
  rw [hash, bind_ok, entryRead, bind_ok, holds6_eq, bind_ok, ← slotVal', ← slotRead]
  by_cases hlive : holds6Spec entry now expiry
  · simp only [hlive, ↓reduceIte]
    have sub : (core.num.U32.saturating_sub entry.mtu 40#u32).val = entry.mtu.val - 40 :=
      CodecMeaning.u32_sat_sub_val entry.mtu 40#u32
    by_cases less : core.num.U32.saturating_sub entry.mtu 40#u32 < link
    · refine ⟨core.num.U32.saturating_sub entry.mtu 40#u32, by simp [less], ?_⟩
      have values : (core.num.U32.saturating_sub entry.mtu 40#u32).val < link.val := less
      rw [sub] at values ⊢
      exact (Nat.min_eq_left (Nat.le_of_lt values)).symm
    · refine ⟨link, by simp [less], ?_⟩
      have values : ¬ (core.num.U32.saturating_sub entry.mtu 40#u32).val < link.val := less
      rw [sub] at values
      exact (Nat.min_eq_right (Nat.le_of_not_gt values)).symm
  · simp only [hlive, ↓reduceIte]
    exact ⟨link, rfl, rfl⟩

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The configured prefix of the native arena and its empty-cache guarantee. -/
structure Pmtu6Storage (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (arena : P6) (count : Usize) (learned : Bool) (entries : Slice Pmtu6) : Prop where
  read : mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref arena = ok entries
  fits : count.val ≤ entries.length
  empty : learned = false →
    ∀ row ∈ entries.val.take count.val, row.mtu = 0#u32

/-- Read the cache fields that this IPv6 host gives to the arena. -/
abbrev Pmtu6View (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (entries : Slice Pmtu6) : Prop :=
  Pmtu6Storage mem host.pmtu6 host.path_mtu_entries.2 host.has_pmtu6 entries

theorem pmtu6_entries_spec (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (entries : Slice Pmtu6)
    (view : Pmtu6View mem host entries) :
    ∃ active, Host.pmtu6_entries mem host = ok active ∧
      active.val = entries.val.take host.path_mtu_entries.2.val ∧
      active.length = host.path_mtu_entries.2.val := by
  obtain ⟨active, read, value, size⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := host.path_mtu_entries.2 } entries view.fits)
  refine ⟨active, ?_, by simpa only [List.slice_zero_j] using value, size⟩
  rcases capacity : host.path_mtu_entries with ⟨count4, count6⟩
  simpa [Host.pmtu6_entries, view.read, capacity] using read

/-- IPv6 output uses the selected unexpired bucket, subject to the current link ceiling. -/
theorem payload_max6_native (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (entries : Slice Pmtu6)
    (view : Pmtu6View mem host entries) (dst : U128) :
    let count := host.path_mtu_entries.2.val
    let entry := slot (entries.val.take count) (dst.val % count)
    ∃ r, Host.payload_max6 mem host dst = ok r ∧
      r.val = if holds6Spec entry host.now host.config.path_mtu_expiry_ms.2
        then min (entry.mtu.val - 40) host.payload_max.2.val
        else host.payload_max.2.val := by
  dsimp only
  rcases payload : host.payload_max with ⟨v4, v6⟩
  cases learned : host.has_pmtu6 with
  | false =>
    have noEstimate :
        (slot (entries.val.take host.path_mtu_entries.2.val)
          (dst.val % host.path_mtu_entries.2.val)).mtu.val = 0 := by
      unfold slot
      rw [List.getD_eq_getElem?_getD]
      cases selected : (entries.val.take host.path_mtu_entries.2.val)[dst.val % host.path_mtu_entries.2.val]? with
      | none => rfl
      | some row =>
        change row.mtu.val = 0
        rw [view.empty learned row (List.mem_of_getElem? selected)]
        rfl
    exact ⟨v6, by simp [Host.payload_max6, payload, learned], by simp [holds6Spec, noEstimate]⟩
  | true =>
    obtain ⟨active, read, prefixVal, count⟩ := pmtu6_entries_spec mem host entries view
    rcases expiries : host.config.path_mtu_expiry_ms with ⟨exp4, exp6⟩
    obtain ⟨r, run, value⟩ := path_payload6_spec active v6 dst host.now exp6
    refine ⟨r, by simp [Host.payload_max6, payload, learned, read, expiries, run], ?_⟩
    rw [prefixVal, count] at value
    exact value

/-- The owed queue reads only buckets that may contain a learned estimate.
When no IPv6 path MTU has been learned, `path_payload6` returns the link
ceiling at every clock `now'`. -/
theorem owed_cache6_spec (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (entries : Slice Pmtu6)
    (view : Pmtu6View mem host entries) :
    let count := if host.has_pmtu6 then host.path_mtu_entries.2 else 0#usize
    ∃ active,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
        entries { «end» := count } = ok active ∧
      (∀ dst, path_payload6 active host.payload_max.2 dst host.now host.config.path_mtu_expiry_ms.2 =
        Host.payload_max6 mem host dst) ∧
      (host.has_pmtu6 = false → ∀ dst now',
        path_payload6 active host.payload_max.2 dst now' host.config.path_mtu_expiry_ms.2 =
          Host.payload_max6 mem host dst) := by
  dsimp only
  cases learned : host.has_pmtu6
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨active, read, _, size⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := 0#usize } entries (Nat.zero_le _))
    refine ⟨active, read, ?_, ?_⟩
    · intro dst
      rcases payload : host.payload_max with ⟨v4, v6⟩
      have empty : active.length = 0 := size
      simp [Host.payload_max6, payload, learned, path_payload6, core.slice.Slice.is_empty, empty]
    · intro _ dst now'
      rcases payload : host.payload_max with ⟨v4, v6⟩
      have empty : active.length = 0 := size
      simp [Host.payload_max6, payload, learned, path_payload6, core.slice.Slice.is_empty, empty]
  · simp only [↓reduceIte]
    obtain ⟨active, run, _, _⟩ := pmtu6_entries_spec mem host entries view
    have read : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
        entries { «end» := host.path_mtu_entries.2 } = ok active := by
      rcases capacity : host.path_mtu_entries with ⟨count4, count6⟩
      simpa [Host.pmtu6_entries, capacity, view.read] using run
    refine ⟨active, read, ?_, fun h => by cases h⟩
    intro dst
    rcases payload : host.payload_max with ⟨v4, v6⟩
    rcases expiries : host.config.path_mtu_expiry_ms with ⟨exp4, exp6⟩
    simp [Host.payload_max6, payload, learned, run, expiries]

/-- `Host.path_mtu_clock` ticks the host clock when either IPv4 or IPv6 has a
learned path MTU, and leaves the host untouched otherwise. -/
theorem path_mtu_clock_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) :
    Host.path_mtu_clock mem host now =
      if host.has_pmtu4 || host.has_pmtu6 then
        do let (_, h1) ← Host.tick mem host now; ok h1
      else ok host := by
  unfold Host.path_mtu_clock
  rfl

/-- When no path MTU is learned, `Host.path_mtu_clock` is a no-op. -/
theorem path_mtu_clock_idle (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (h4 : host.has_pmtu4 = false) (h6 : host.has_pmtu6 = false) :
    Host.path_mtu_clock mem host now = ok host := by
  rw [path_mtu_clock_eq, h4, h6]
  rfl

end IpLayerPmtu
