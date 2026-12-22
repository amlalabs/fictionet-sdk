import FictionetLayerIp.Groups.reasm_Reassembly_covers
import FictionetLayerIp.Groups.v4_fragment

/-! IPv4 coverage tests the occupied bitmap blocks inside a fragment range.

`covers_eq` is the only proof that unfolds the coverage query. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

def coversQuery
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (idx start stop : Usize) : Result Bool := do
  let base ← reasm.Reassembly.base mem r idx
  let afterHeaders ← base + reasm.HEAD
  let blocks ← afterHeaders + r.data_max
  let bytes ← mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory
  let first ← start / 8#usize
  let lo ← blocks + first
  let last ← core.num.Usize.div_ceil stop 8#usize
  let hi ← blocks + last
  let range ← core.slice.index.Slice.index
    (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := lo, «end» := hi }
  reasm.all_marked range

theorem covers_eq
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (idx start stop : Usize) :
    reasm.Reassembly.covers mem r idx start stop = coversQuery mem r idx start stop := by
  unfold reasm.Reassembly.covers coversQuery
  rfl

end IpEffect
