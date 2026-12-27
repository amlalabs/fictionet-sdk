import FictionetLayerIp.Groups.Host_pmtu6_entries
import Library

/-! Read the configured prefix of the IPv6 path MTU arena. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerPmtu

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

/-- Read the configured prefix of the IPv6 path MTU arena. -/
theorem pmtu6_entries_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Host.pmtu6_entries mem host = (do
      let entries ← mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref host.pmtu6
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
        entries { «end» := host.path_mtu_entries.2 }) := by
  unfold Host.pmtu6_entries
  cases host.path_mtu_entries
  rfl

theorem pmtu6_entries_spec (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (entries : Slice Pmtu6)
    (view : Pmtu6View mem host entries) :
    ∃ active, Host.pmtu6_entries mem host = ok active ∧
      active.val = entries.val.take host.path_mtu_entries.2.val ∧
      active.length = host.path_mtu_entries.2.val := by
  obtain ⟨active, read, value, size⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := host.path_mtu_entries.2 } entries view.fits)
  refine ⟨active, ?_, by simpa only [List.slice_zero_j] using value, size⟩
  simpa [pmtu6_entries_eq, view.read, bind_ok] using read

end IpLayerPmtu
