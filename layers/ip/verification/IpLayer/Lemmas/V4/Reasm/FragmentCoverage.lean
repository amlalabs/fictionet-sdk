import IpLayer.Lemmas.Reassemble.AllMarkedLoop

/-! A marked fragment block witnesses each requested octet through the end of the datagram. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerReassemble
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerV4

theorem marked_fragment_octet
    {destined : List UInt8 → Bool} {capacity slotIndex stop position : Nat}
    {bytes : Slice U8} {slot : reasm.Slot} {entry : Reassembly}
    (gathering : SlotGathering destined capacity bytes slotIndex slot entry)
    (capacityAligned : capacity % 8 = 0)
    (fit : stop ≤ capacity)
    (withinLast : ∀ last, entry.last = some last → stop ≤ last)
    (marked : bytes.val[slotBlocksOff capacity slotIndex + position / 8]? = some 1#u8)
    (beforeStop : position < stop) :
    ∃ fragment ∈ entry.fragments, fragment.start ≤ position ∧ position < fragment.finish := by
  have blockFit : position / 8 < capacity / 8 := by omega
  obtain ⟨fragment, present, _, firstBlock, lastBlock⟩ :=
    (gathering.blocks_marked _ blockFit).mp marked
  obtain ⟨aligned, startAligned, _, _, lastRecorded⟩ := gathering.fragments_ok fragment present
  refine ⟨fragment, present, by omega, ?_⟩
  cases more : fragment.more with
  | false =>
    have ends := withinLast _ (lastRecorded more)
    omega
  | true =>
    have lenAligned := aligned more
    simp only [ceilDiv8, Fragment.finish] at lastBlock ⊢
    omega

/-- Both a marked block and a missing block prove partial overlap for an aligned range. -/
theorem partial_overlap_of_blocks
    {destined : List UInt8 → Bool} {capacity slotIndex : Nat}
    {bytes : Slice U8} {slot : reasm.Slot} {entry : Reassembly} {incoming : Fragment}
    (gathering : SlotGathering destined capacity bytes slotIndex slot entry)
    (capacityAligned : capacity % 8 = 0)
    (startAligned : incoming.start % 8 = 0)
    (fit : incoming.finish ≤ capacity)
    (withinLast : ∀ last, entry.last = some last → incoming.finish ≤ last)
    (marked : ∃ block, incoming.start / 8 ≤ block ∧ block < ceilDiv8 incoming.finish ∧
      bytes.val[slotBlocksOff capacity slotIndex + block]? = some 1#u8)
    (missing : ∃ block, incoming.start / 8 ≤ block ∧ block < ceilDiv8 incoming.finish ∧
      bytes.val[slotBlocksOff capacity slotIndex + block]? ≠ some 1#u8) :
    incoming.PartialOverlap entry.fragments := by
  obtain ⟨present, presentStart, presentEnd, presentBit⟩ := marked
  obtain ⟨absent, absentStart, absentEnd, absentBit⟩ := missing
  unfold ceilDiv8 at presentEnd absentEnd
  constructor
  · refine ⟨present * 8, by omega, by omega, ?_⟩
    apply marked_fragment_octet gathering capacityAligned fit withinLast
    · simpa only [Nat.mul_div_cancel _ (by decide : 0 < 8)] using presentBit
    · omega
  · refine ⟨absent * 8, by omega, by omega, ?_⟩
    rintro ⟨fragment, membership, coversStart, coversEnd⟩
    apply absentBit
    apply (gathering.blocks_marked _ (by omega)).mpr
    exact ⟨fragment, membership, by omega, by omega, by unfold ceilDiv8; omega⟩

end IpLayerV4
