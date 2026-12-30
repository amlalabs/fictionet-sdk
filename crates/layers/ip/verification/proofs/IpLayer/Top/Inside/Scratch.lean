import IpLayer.Lemmas.Reassemble.Scratch
import IpLayer.Top.Routed.At

/-! # The room for a packet that stays inside the host

It is there for a packet no longer than a reassembly takes, and writing in it changes nothing that the rules see. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerReassemble

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState}

/-- **`local_scratch` finds room** within the octets for a packet no longer than a reassembly takes. -/
theorem RoutedAt.finds_place (at_ : RoutedAt mem c₀ h s st) {total : Usize} (fits : total.val ≤ 128 + s.reasm.data_max.val) :
    ∃ place stop, reasm.Reassembly.local_scratch mem s.reasm total = ok (some place) ∧ place + total = ok stop ∧
      ∀ octets, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok octets → stop.val ≤ octets.length := by
  obtain ⟨_, reasm⟩ := at_.inv.reasm
  obtain ⟨_, _, slices⟩ := reasm.wf.memSlices
  obtain ⟨_, run, some_, stands⟩ := local_scratch_returns total reasm.wf slices.memory_ref
  obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.mp (some_ fits)
  obtain ⟨stop, reach, inside⟩ := stands _ rfl
  exact ⟨_, stop, run, reach, fun _ read => Library.ok_inj (slices.memory_ref.symm.trans read) ▸ inside⟩

/-- **Writing in the room that `local_scratch` found** is no part of a reassembly. -/
theorem RoutedAt.scratch {memory : Re} {bytes bytes' : Slice U8} {total place : Usize} (at_ : RoutedAt mem c₀ h s st)
    (gives : reasm.Reassembly.local_scratch mem s.reasm total = ok (some place))
    (before : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bytes)
    (after : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref memory = ok bytes')
    (long : bytes'.val.length = bytes.val.length) (same : ∀ p < place.val, bytes'.val[p]? = bytes.val[p]?) :
    RoutedAt mem c₀ h { s with reasm := { s.reasm with memory } } st :=
  { at_ with inv := { at_.inv with
      reasm := at_.inv.reasm.imp fun _ kept =>
        kept.scratch before after long fun p below => same p (local_scratch_place kept.wf gives ▸ below)
      pmax := at_.inv.pmax.frame rfl rfl rfl } }

end IpLayerTop
