import IpLayer.Inv.IpInv

/-! # What IP's relation says of the slots that gather -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- A slot that gathers is of IPv6 when every reassembly there is, is. -/
theorem gathers_six {cfg : HostConfig} {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {held}
    (inv : ReasmInv mem cfg r held) (six : ∀ one ∈ held, ∃ s d i, one.1 = .v6 s d i)
    {ss : Slice reasm.Slot} {bs : Slice U8}
    (slots : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss)
    (bytes : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs)
    {i : Nat} (here : i < ss.val.length) (within : i < r.count.val) (phase : ss.val[i].phase = .Gathering) :
    ss.val[i].key.version = .V6 := by
  obtain ⟨_, one, -⟩ := (inv.matchSlices ss bs slots bytes).2.1 i within here (by rw [phase]; rfl)
  obtain ⟨_, _, _, key⟩ := six _ one
  unfold keyOf at key
  cases version : ss.val[i].key.version with
  | V4 => rw [version] at key; cases key
  | V6 => rfl

#print axioms gathers_six

end IpLayerTop
