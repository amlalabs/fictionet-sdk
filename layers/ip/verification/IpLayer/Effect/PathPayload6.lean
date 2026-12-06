import FictionetLayerIp.Groups.Host_pmtu6_entries
import IpLayer.Lemmas.Wire
import CodecMeaning.Emit

/-! `path_payload6_spec` reads the configured IPv6 cache, with the link ceiling
for an empty cache or an empty bucket. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire

set_option autoImplicit false

namespace IpLayerPmtu

/-- An entry with nothing learned. -/
def none6 : Pmtu6 := ⟨0#u32, 0#u64⟩

/-- Slot `i` of the entries `t`. -/
def slot (t : List Pmtu6) (i : Nat) : Pmtu6 := t.getD i none6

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

/-- The link's payload ceiling, reduced to the selected bucket's estimate. -/
theorem path_payload6_spec (entries : Slice Pmtu6) (link : U32) (destination : U128) :
    ∃ r : U32, path_payload6 entries link destination = ok r ∧
      r.val = (if (slot entries.val (destination.val % entries.length)).mtu.val = 0 then link.val
        else min ((slot entries.val (destination.val % entries.length)).mtu.val - 40) link.val) := by
  by_cases empty : entries.length = 0
  · have noEntries : entries.val = [] := List.length_eq_zero_iff.mp empty
    exact ⟨link, by simp [path_payload6, core.slice.Slice.is_empty, empty],
      by simp [noEntries, slot, none6]⟩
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
  rw [hash, bind_ok, entryRead, bind_ok, ← slotVal', ← slotRead]
  by_cases missing : entry.mtu = 0#u32
  · exact ⟨link, by simp [missing], by simp [missing]⟩
  · have nonzero : entry.mtu.val ≠ 0 := fun h => missing (UScalar.eq_of_val_eq (by simpa using h))
    simp only [missing, ↓reduceIte, nonzero]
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

/-- IPv6 output uses the selected bucket, subject to the current link ceiling. -/
theorem payload_max6_native (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (entries : Slice Pmtu6)
    (view : Pmtu6View mem host entries) (dst : U128) :
    let count := host.path_mtu_entries.2.val
    let entry := slot (entries.val.take count) (dst.val % count)
    ∃ r, Host.payload_max6 mem host dst = ok r ∧
      r.val = if entry.mtu.val = 0 then host.payload_max.2.val
        else min (entry.mtu.val - 40) host.payload_max.2.val := by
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
    exact ⟨v6, by simp [Host.payload_max6, payload, learned], by simp [noEstimate]⟩
  | true =>
    obtain ⟨active, read, prefixVal, count⟩ := pmtu6_entries_spec mem host entries view
    obtain ⟨r, run, value⟩ := path_payload6_spec active v6 dst
    refine ⟨r, by simp [Host.payload_max6, payload, learned, read, run], ?_⟩
    rw [prefixVal, count] at value
    exact value

/-- The owed queue reads only buckets that may contain a learned estimate. -/
theorem owed_cache6_spec (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (entries : Slice Pmtu6)
    (view : Pmtu6View mem host entries) :
    let count := if host.has_pmtu6 then host.path_mtu_entries.2 else 0#usize
    ∃ active,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
        entries { «end» := count } = ok active ∧
      ∀ dst, path_payload6 active host.payload_max.2 dst = Host.payload_max6 mem host dst := by
  dsimp only
  cases learned : host.has_pmtu6
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨active, read, _, size⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := 0#usize } entries (Nat.zero_le _))
    refine ⟨active, read, ?_⟩
    intro dst
    rcases payload : host.payload_max with ⟨v4, v6⟩
    have empty : active.length = 0 := size
    simp [Host.payload_max6, payload, learned, path_payload6, core.slice.Slice.is_empty, empty]
  · simp only [↓reduceIte]
    obtain ⟨active, run, _, _⟩ := pmtu6_entries_spec mem host entries view
    have read : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
        entries { «end» := host.path_mtu_entries.2 } = ok active := by
      rcases capacity : host.path_mtu_entries with ⟨count4, count6⟩
      simpa [Host.pmtu6_entries, capacity, view.read] using run
    refine ⟨active, read, ?_⟩
    intro dst
    rcases payload : host.payload_max with ⟨v4, v6⟩
    simp [Host.payload_max6, payload, learned, run]

end IpLayerPmtu
