import UdpLayer.Effect.Refit
import UdpLayer.Top.Form.Refit

/-! # Queues of one size -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {queues : memory.RowMemory M P} {o : QueueSlices}

/-- Queues that a socket can have are of one size. -/
theorem Matched.of_fit (reads : ReadAs mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    queues.rx queues.tx o) (fit : o.Fit) : Matched mem queues := by
  refine ⟨_, _, ⟨?_, ?_⟩, ?_, fit.entries_half, fit.octets_half⟩
  · simpa using ⟨⟨_, reads.rx_meta, rfl⟩, _, reads.tx_meta, fit.entries⟩
  · simpa using ⟨⟨_, reads.rx_payload, rfl⟩, _, reads.tx_payload, fit.octets⟩
  · have := fit.size; simp only [SizeFits] at this; omega

/-- Queues of one size that a socket can't have are too small. -/
theorem Matched.small (matched : Matched mem queues)
    (reads : ReadAs mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      queues.rx queues.tx o) (unfit : ¬ o.Fit) : ¬ Udp.Host.HoldsLeast o.rxp.length := by
  obtain ⟨entries, octets, sizes, alike, half, half'⟩ := matched
  obtain ⟨_, rxm, _⟩ := sizes.places queues.rx (by simp)
  obtain ⟨_, txm, _⟩ := sizes.places queues.tx (by simp)
  obtain ⟨_, rxp, _⟩ := sizes.bytes queues.rx (by simp)
  obtain ⟨_, txp, _⟩ := sizes.bytes queues.tx (by simp)
  obtain rfl := Library.ok_inj (reads.rx_meta.symm.trans rxm)
  obtain rfl := Library.ok_inj (reads.tx_meta.symm.trans txm)
  obtain rfl := Library.ok_inj (reads.rx_payload.symm.trans rxp)
  obtain rfl := Library.ok_inj (reads.tx_payload.symm.trans txp)
  intro least
  refine unfit ⟨by omega, by omega, ?_, by omega, by omega⟩
  rcases least with none_ | least
  · exact .inl ⟨by omega, none_⟩
  · have least : 1452 ≤ o.rxp.length := least
    exact .inr ⟨by omega, least⟩

/-- Queues of a size that a socket can have. -/
theorem _root_.UdpLayerSim.HasSizes.fits {entries octets : Nat} (has : HasSizes mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst queues entries octets) (size : SizeFits entries octets)
    (half : entries ≤ Usize.max / 2) (half' : octets ≤ Usize.max / 2) :
    ∃ o : QueueSlices, ReadAs mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      queues.rx queues.tx o ∧ o.Fit ∧ o.rxm.length = entries ∧ o.rxp.length = octets := by
  obtain ⟨rxm, readRxm, rfl⟩ := has.places queues.rx (by simp)
  obtain ⟨txm, readTxm, same_⟩ := has.places queues.tx (by simp)
  obtain ⟨rxp, readRxp, rfl⟩ := has.bytes queues.rx (by simp)
  obtain ⟨txp, readTxp, same_'⟩ := has.bytes queues.tx (by simp)
  exact ⟨⟨rxm, rxp, txm, txp⟩, ⟨readRxm, readRxp, readTxm, readTxp⟩, ⟨same_, same_', size, half, half'⟩, rfl, rfl⟩

theorem octetsOf_eq (reads : ReadAs mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    queues.rx queues.tx o) : octetsOf mem queues = o.rxp.length := by
  rw [octetsOf, Udp.Host.readOr_ok _ reads.rx_payload]

end UdpLayerTop
