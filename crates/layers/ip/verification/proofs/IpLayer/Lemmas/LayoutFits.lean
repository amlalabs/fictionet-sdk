import IpLayer.Effect.ArenasFit
import IpLayer.Effect.MemoryLayout
import IpLayer.Lemmas.Build

/-! # Arenas that fit a layout hold every slot, one packet more, and every message

`memory::layout` gives `usize::MAX` for octets that do not fit a `usize`, and
`memory::Arenas::fit` refuses it. So arenas that fit the layout of `limits` have
the octets of `limits.slots` slots and of one packet that stays inside the host, as a number without a bound, and
the octets the messages need from the start (`layout_fits`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerReassemble

set_option autoImplicit false

namespace IpLayerLayoutFits

theorem layout_fits {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {limits : memory.Limits} {layout : memory.Layout} {re mb : Slice U8}
    (laid : memory.layout limits = ok layout)
    (fit : memory.Arenas.fit mem arenas layout = ok true)
    (reassembly : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref arenas.reassembly = ok re)
    (messageBytes :
      mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref arenas.message_bytes = ok mb) :
    (limits.slots.val + 1) * slotBytesNat layout.data_max.val ≤ re.length ∧
      layout.messages_bytes.val ≠ Usize.max ∧
      (mem.MESSAGE_BYTES_GROW = ok true ∧ layout.first_messages_bytes.val ≤ mb.length ∨
        layout.messages_bytes.val ≤ mb.length) := by
  obtain ⟨w, lay⟩ := IpEffect.layout_to_run limits layout laid
  cases IpEffect.arenas_fit_to_run mem arenas layout true fit with
  | @fits _ _ _ _ _ _ _ _ _ _ grows _ _ _ _ _ _ _ _ _ _ refRe roomRe _ _ grow refMb roomMb _ _ _ _ =>
  obtain rfl := Result.ok_injective (reassembly.symm.trans refRe)
  obtain rfl := Result.ok_injective (messageBytes.symm.trans refMb)
  obtain ⟨reNotMax, reRoom⟩ := not_or.mp roomRe
  obtain ⟨mbNotMax, mbRoom⟩ := not_or.mp roomMb
  replace mbRoom := Nat.le_of_not_lt mbRoom
  obtain ⟨sb, slotBytes, slotBytesVal⟩ := slot_bytes_spec layout.data_max lay.data_max_le
  rw [lay.slotBytesCall, Result.ok.injEq] at slotBytes
  rw [lay.reassemblyBytesEq] at reNotMax reRoom
  have reVal := CoreEffect.satMul_val_of_ne_max reNotMax
  rw [slotBytes, slotBytesVal] at reVal
  rw [slotBytes] at reRoom
  refine ⟨?_, fun is => mbNotMax (UScalar.eq_of_val_eq (by simp [is, core.num.Usize.MAX])), ?_⟩
  · have octets : 128 ≤ slotBytesNat layout.data_max.val := by unfold slotBytesNat; omega
    have places := Nat.mul_le_mul_left (core.num.Usize.saturating_add limits.slots 1#usize).val octets
    rw [← reVal, IpEffect.places_val] at places
    have slots : (core.num.Usize.saturating_add limits.slots 1#usize).val = limits.slots.val + 1 := by
      rw [IpEffect.places_val]; scalar_tac
    rw [← slots, ← reVal]; scalar_tac
  · cases grows with
    | true => exact .inl ⟨grow, mbRoom⟩
    | false => exact .inr mbRoom

end IpLayerLayoutFits
