import IpLayer.Lemmas.Reassemble.AllMarkedLoop

/-! # What `free`, `abandon`, and `ends` of a reassembly slot return

This file: `FreeWfPost`, `FreeOtherPost`, `AbandonPost`, `EndsPost`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerReassemble

section Engine

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open FictionetSpec.Ip FictionetSpec.Ip.Host

/-- What `reasm.Reassembly.free` of slot `idx` returns: a well-formed `r'` of the same size and holding,
whose slot `idx` is `Free`, `earliest` recounted, and every other slot's bytes untouched. -/
structure FreeWfPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (idx : Usize)
    (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  ok_eq : reasm.Reassembly.free mem r idx = ok r'
  wf : ReasmWf mem r'
  count_eq : r'.count = r.count
  data_max_eq : r'.data_max = r.data_max
  holding_eq : r'.holding = r.holding
  slices_after : ∀ ss bs ss' bs',
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs' →
      r'.earliest.val = minWake (ss'.val.take r'.count.val) ∧
      ss'.length = ss.length ∧
      bs'.length = bs.length ∧
      (∀ (h : idx.val < ss.val.length),
        ss'.val = ss.val.set idx.val { ss.val[idx.val]'h with phase := .Free }) ∧
      (∀ j, j ≠ idx.val → ∀ p, slotBase r.data_max.val j ≤ p →
        p < slotBase r.data_max.val (j + 1) → bs'.val[p]? = bs.val[p]?)
  /-- Only the slot's block marks are written: its headers and data stay. -/
  before_marks : ∀ bs bs',
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs' →
      ∀ p < slotBlocksOff r.data_max.val idx.val, bs'.val[p]? = bs.val[p]?

/-- What `reasm.Reassembly.free` of slot `idx` returns when the other active slots match `qrRest`: `r'`
of the same size and holding, matching `qrRest`. -/
structure FreeOtherPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qrRest : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)) (idx : Usize)
    (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  ok_eq : reasm.Reassembly.free mem r idx = ok r'
  inv : ReasmInv mem cfg r' qrRest
  count_eq : r'.count = r.count
  data_max_eq : r'.data_max = r.data_max
  holding_eq : r'.holding = r.holding

/-- What `reasm.Reassembly.abandon` of slot `idx` returns: `r'` keeps every field of `r` but the slots,
where slot `idx` is `Abandoned`. -/
structure AbandonPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (idx : Usize)
    (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  ok_eq : reasm.Reassembly.abandon mem r idx = ok r'
  wf : ReasmWf mem r'
  count_eq : r'.count = r.count
  data_max_eq : r'.data_max = r.data_max
  holding_eq : r'.holding = r.holding
  earliest_eq : r'.earliest = r.earliest
  memory_eq : r'.memory = r.memory
  slots_after : ∀ ss ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
      ss'.length = ss.length ∧
      ∀ (h : idx.val < ss.val.length),
        ss'.val = ss.val.set idx.val { ss.val[idx.val]'h with phase := .Abandoned }

/-- What `reasm.Reassembly.ends` returns: `r'` keeps every field of `r` but the slots; `okFlag` says whether
the fragment's end fits slot `idx`, and a last fragment that fits sets the slot's `total`. -/
structure EndsPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (idx endPos : Usize) (more : Bool) (okFlag : Bool)
    (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  ok_eq : reasm.Reassembly.ends mem r idx endPos more = ok (okFlag, r')
  wf : ReasmWf mem r'
  count_eq : r'.count = r.count
  data_max_eq : r'.data_max = r.data_max
  holding_eq : r'.holding = r.holding
  earliest_eq : r'.earliest = r.earliest
  memory_eq : r'.memory = r.memory
  slots_after : ∀ ss ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
      ss'.length = ss.length ∧
      ∀ (h : idx.val < ss.val.length),
        let sl := ss.val[idx.val]'h
        (more = true →
          (okFlag = true ↔ sl.total = reasm.UNKNOWN ∨ endPos.val ≤ sl.total.val) ∧
          ss'.val = ss.val) ∧
        (more = false →
          (okFlag = true ↔ (sl.total = reasm.UNKNOWN ∨ sl.total = endPos) ∧ sl.reach.val ≤ endPos.val) ∧
          (okFlag = false → ss'.val = ss.val) ∧
          (okFlag = true → ss'.val = ss.val.set idx.val { sl with total := endPos } ∧
            endPos ≠ reasm.UNKNOWN))

end Engine

end IpLayerReassemble
