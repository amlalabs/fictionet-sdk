import UdpLayer.Top.RefitRow
import UdpLayer.Top.UnboundRowStands

/-! # A socket that got other queues stands for no port, no datagram and no send -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpLayerSim

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {sizes : memory.QueueSizes} {old next : Socket M P}

/-- An unbound socket is one that just got its queues. -/
theorem _root_.UdpLayerSim.UnboundRow.gotQueues (size : SizesFit sizes) (unbound : UnboundRow
    mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sizes old) :
    RowRefit mem sizes old old where
  port := unbound.off.1
  idle := congrArg (·.tx.len) unbound.unbound
  is := by rw [unbound.unbound]; rfl
  queues :=
    have ⟨_, slices, fits⟩ := unbound.queues
    ⟨slices, { fits with
      rx_meta_half := fits.rx_entries ▸ size.entries
      tx_meta_half := fits.tx_entries ▸ size.entries
      rx_payload_half := fits.rx_bytes ▸ size.octets
      tx_payload_half := fits.tx_bytes ▸ size.octets }⟩

/-- `rfc/udp` calls it a socket with such queues, bound to nothing. -/
theorem RowRefit.socketIs (refit : RowRefit mem sizes old next) (size : SizesFit sizes) :
    SocketIs mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst next
      { datagrams := sizes.entries.val, octets := sizes.payload_bytes.val } := by
  obtain ⟨_, fits⟩ := refit.queues
  have ⟨reads, fit⟩ := fits.fit size.size
  exact fits.rx_entries ▸ fits.rx_bytes ▸ .of_fit reads fit refit.off.1

/-- Nothing is queued on it. -/
theorem RowRefit.row (refit : RowRefit mem sizes old next) (size : SizesFit sizes) {c : Cfg} {q : Udp.Host.Run}
    {ups : List Up'} {i : Usize} (handle : handlePort ups i = nullPort) :
    Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c q ups i next [] := by
  obtain ⟨_, fits⟩ := refit.queues
  have ⟨reads, fit⟩ := fits.fit size.size
  have is : next = { next with rx := UdpQueue.cleared next.rx, tx := UdpQueue.cleared next.tx } := by rw [refit.is]; rfl
  rw [is]
  exact .unbound reads ⟨fit.entries_half, fit.entries ▸ fit.entries_half⟩ ⟨fit.octets_half, fit.octets ▸ fit.octets_half⟩
    refit.off.1 handle

end UdpLayerTop
