import StackProofs.Top.Glue.PollNativeIpAdmissionKept
import StackProofs.Top.Glue.PollNativeReassembledV6Destination
import IpLayer.Lemmas.V6.Arrive.V6GatherCarriedEntry

/-! What a gathering slot keeps of an IPv6 datagram's first fragment, through the placing of one more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {r after : StackReasm R MB} {slot : Usize} {destination : U128} {n : Nat}

/-- The kept headers read the octets in front of the slot's data, and no others. -/
theorem slotHeadBytes_same {octets later : Slice U8} {dataMax i head : Nat} (short : head ≤ 128)
    (same : ∀ p, slotBase dataMax i ≤ p → p < slotBase dataMax i + 128 → later.val[p]? = octets.val[p]?) :
    slotHeadBytes later dataMax i head = slotHeadBytes octets dataMax i head := by
  unfold slotHeadBytes List.slice
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · by_cases low : slotBase dataMax i ≤ slotBase dataMax i + 128 - head + k
    · exact same _ low (by omega)
    · omega
  · rfl

theorem gathers_of_ref {slots : Slice reasm.Slot}
    (ref : (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok slots)
    (here : slot.val < slots.val.length) (gathers : (slots.val[slot.val]'here).phase = .Gathering) :
    ∀ other, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok other →
      ∀ h : slot.val < other.val.length, (other.val[slot.val]'h).phase = .Gathering := by
  intro other again h; cases Library.ok_inj (ref.symm.trans again); exact gathers

end StackGlue.Poll
