import UdpLayer.Inv.Sim
import UdpLayer.Lemmas.MemoryFits
import UdpLayer.Top.UnboundRow

/-! # An unbound row stands for no port, no datagram and no send -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace UdpLayerSim

variable {M P : Type} {refM : core.convert.AsRef M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}

/-- An empty queue reads as no entries. -/
theorem cleared_reads {tx : Queue M P} {met : Slice Meta} {pay : Slice U8} (metas : refM.as_ref tx.meta = ok met)
    (octets : refP.as_ref tx.payload = ok pay)
    (halfM : met.length ≤ Usize.max / 2) (halfP : pay.length ≤ Usize.max / 2) :
    View refM refP (cleared tx) [] met pay where
  hmeta := metas
  hpay := octets
  len := by simp
  room := by simp
  start := id
  slots := fun _ below => by simp at below
  layout := by simp [UdpRing.Layout]
  fitsP := by omega
  fitsM := by omega

variable {c : Cfg} {q : Udp.Host.Run} {ups : List Up'} {i : Usize}

/-- A socket with no port whose queues are empty and can be read. -/
theorem Row.unbound {sock : Socket M P} {o : QueueSlices} (reads : ReadAs refM refP sock.rx sock.tx o)
    (metas : o.rxm.length ≤ Usize.max / 2 ∧ o.txm.length ≤ Usize.max / 2)
    (octets : o.rxp.length ≤ Usize.max / 2 ∧ o.txp.length ≤ Usize.max / 2) (port : sock.port = 0#u16)
    (handle : handlePort ups i = nullPort) :
    Row refM refP c q ups i { sock with rx := cleared sock.rx, tx := cleared sock.tx } [] where
  handle := by rw [ite_eq_left port]; exact handle
  rx := ⟨[], _, _, { view := cleared_reads reads.rx_meta reads.rx_payload metas.1 octets.1, datagrams := by simp
                     unbound := fun _ => rfl, held := fun bound => absurd port bound }⟩
  tx := ⟨[], _, _, { view := cleared_reads reads.tx_meta reads.tx_payload metas.2 octets.2, sends := .nil, fixed := .nil, packed := trivial }⟩
  slot := by simp

/-- A closed socket whose queues can be read. -/
theorem Row.closed {sock : Socket M P} {o : QueueSlices} (reads : ReadAs refM refP sock.rx sock.tx o)
    (metas : o.rxm.length ≤ Usize.max / 2 ∧ o.txm.length ≤ Usize.max / 2)
    (octets : o.rxp.length ≤ Usize.max / 2 ∧ o.txp.length ≤ Usize.max / 2) (handle : handlePort ups i = nullPort) :
    Row refM refP c q ups i { UdpQueue.closed sock with waiting := 0#usize, tx := cleared sock.tx } [] :=
  .unbound (sock := { UdpQueue.closed sock with waiting := 0#usize, rx := sock.rx }) reads metas octets rfl handle

/-- A row without memory is the socket that `Sockets.grow` makes. -/
theorem UnboundRow.socketIs {sock : Socket M P} (h : UnboundRow refM refP ⟨0#usize, 0#usize⟩ sock) :
    SocketIs refM refP sock { datagrams := 0, octets := 0 } := by
  obtain ⟨_, o, fit⟩ := h.queues
  have rxm : o.rxm.length = 0 := fit.rx_entries
  have rxp : o.rxp.length = 0 := fit.rx_bytes
  have txm : o.txm.length = 0 := fit.tx_entries
  have txp : o.txp.length = 0 := fit.tx_bytes
  have is := SocketIs.of_fit ⟨fit.rx_meta, fit.rx_payload, fit.tx_meta, fit.tx_payload⟩
    ⟨by omega, by omega, .inl ⟨rxm, rxp⟩, by omega, by omega⟩ h.off.1
  rwa [rxm, rxp] at is

theorem UnboundRow.row {sizes : memory.QueueSizes} {sock : Socket M P} (h : UnboundRow refM refP sizes sock)
    (entries : sizes.entries.val ≤ Usize.max / 2) (octets : sizes.payload_bytes.val ≤ Usize.max / 2)
    (handle : handlePort ups i = nullPort) : Row refM refP c q ups i sock [] := by
  obtain ⟨is, _, o, fit⟩ := h
  rw [is]
  exact .closed (o := o) ⟨fit.rx_meta, fit.rx_payload, fit.tx_meta, fit.tx_payload⟩
    ⟨fit.rx_entries ▸ entries, fit.tx_entries ▸ entries⟩ ⟨fit.rx_bytes ▸ octets, fit.tx_bytes ▸ octets⟩ handle

end UdpLayerSim
