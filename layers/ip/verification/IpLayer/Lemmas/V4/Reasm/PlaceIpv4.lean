import IpLayer.Effect.Reasm.PlaceIpv4
import IpLayer.Lemmas.V4.Reasm.Covers
import IpLayer.Lemmas.Reassemble.ReasmPlaceExc

/-! An IPv4 fragment keeps a covered range or goes through overlap-refusing placement. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerReassemble

set_option autoImplicit false

namespace IpLayerV4

open IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

inductive PlaceIpv4Branch
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (idx start stop : Usize) (data bs : Slice U8) :
    reasm.Placed → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Prop where
  | repeated (nonempty : 0 < data.length) (coverage : CoversPost mem r idx start stop bs true) :
      PlaceIpv4Branch mem r idx start stop data bs .In r
  | tried {placed next}
      (notCovered : 0 < data.length →
        ¬ ∀ block, start.val / 8 ≤ block → block < ceilDiv8 stop.val →
          bs.val[slotBlocksOff r.data_max.val idx.val + block]? = some 1#u8)
      (placement : PlacePost mem r idx start data .Refused placed next) :
      PlaceIpv4Branch mem r idx start stop data bs placed next

structure PlaceIpv4Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (idx start stop : Usize) (data bs : Slice U8)
    (placed : reasm.Placed) (next : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : reasm.Reassembly.place_ipv4 mem r idx start stop data = ok (placed, next)
  branch : PlaceIpv4Branch mem r idx start stop data bs placed next

theorem place_ipv4_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (idx start stop : Usize) (data bs : Slice U8)
    (wf : ReasmWf mem r) (idxFit : idx.val < r.count.val)
    (stopEq : stop.val = start.val + data.length) (fit : stop.val ≤ r.data_max.val)
    (read : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs)
    (gathering : ∀ slots, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok slots →
      ∀ (h : idx.val < slots.val.length), (slots.val[idx.val]'h).phase = .Gathering)
    (withinLast : ∀ slots, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok slots →
      ∀ (h : idx.val < slots.val.length),
        (slots.val[idx.val]'h).total = reasm.UNKNOWN ∨ stop.val ≤ (slots.val[idx.val]'h).total.val) :
    ∃ placed next, PlaceIpv4Post mem r idx start stop data bs placed next := by
  have place := reasm_place_spec mem r idx start data .Refused wf idxFit
    (by rw [← stopEq]; exact fit) gathering (by simpa only [stopEq] using withinLast)
  by_cases beyond : stop > start
  · obtain ⟨covered, coverage⟩ :=
      covers_spec mem r idx start stop wf idxFit (by omega) fit bs read
    cases covered with
    | true =>
      refine ⟨.In, r, ⟨?_, .repeated (by have h : start.val < stop.val := beyond; omega) coverage⟩⟩
      exact (place_ipv4_effect mem r idx start stop data _ _).mpr (.repeated beyond coverage.run)
    | false =>
      obtain ⟨placed, next, placement⟩ := place
      refine ⟨placed, next, ⟨?_, .tried (fun _ => ?_) placement⟩⟩
      · exact (place_ipv4_effect mem r idx start stop data _ _).mpr
          (.uncovered beyond coverage.run placement.ok_eq)
      · intro all
        cases coverage.marked.mpr all
  · obtain ⟨placed, next, placement⟩ := place
    refine ⟨placed, next, ⟨?_, .tried (fun positive => ?_) placement⟩⟩
    · exact (place_ipv4_effect mem r idx start stop data _ _).mpr (.empty beyond placement.ok_eq)
    · exact (beyond (show start < stop from by scalar_tac)).elim

end IpLayerV4
