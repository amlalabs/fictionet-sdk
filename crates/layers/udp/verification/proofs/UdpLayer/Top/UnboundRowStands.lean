import UdpLayer.Inv.Sim
import UdpLayer.Top.UnboundRow

/-! # An unbound row stands for no port, no datagram and no send -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace UdpLayerSim

variable {M P : Type} {refM : core.convert.AsRef M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}

/-- An empty queue reads as no entries. -/
private theorem View.cleared {tx : Queue M P} {met : Slice Meta} {pay : Slice U8} (metas : refM.as_ref tx.meta = ok met)
    (octets : refP.as_ref tx.payload = ok pay) (entries : 0 < met.length)
    (halfM : met.length ≤ Usize.max / 2) (halfP : pay.length ≤ Usize.max / 2) :
    View refM refP (cleared tx) [] met pay where
  hmeta := metas
  hpay := octets
  entries := entries
  len := by simp
  room := by simp
  start := entries
  slots := fun _ below => by simp at below
  layout := by simp [UdpRing.Layout]
  fitsP := by omega
  fitsM := by omega

theorem UnboundRow.row {config : memory.Config} {sock : Socket M P} (h : UnboundRow refM refP config sock) {c : Cfg}
    (entries : config.entries.val ≠ 0) (cap : c.cap ≤ config.payload_bytes.val)
    (halfM : config.entries.val ≤ Usize.max / 2) (halfP : config.payload_bytes.val ≤ Usize.max / 2)
    {q : Udp.Host.Run} {ups : List Up'} {i : Usize} (handle : handlePort ups i = nullPort) :
    Row refM refP c q ups i sock [] := by
  obtain ⟨is, _, slices, fit⟩ := h
  have rx := View.cleared fit.rx_meta fit.rx_payload (by have := fit.rx_entries; omega)
    (fit.rx_entries ▸ halfM) (fit.rx_bytes ▸ halfP)
  have tx := View.cleared fit.tx_meta fit.tx_payload (by have := fit.tx_entries; omega)
    (fit.tx_entries ▸ halfM) (fit.tx_bytes ▸ halfP)
  rw [is]
  exact {
    handle := handle
    rx := ⟨[], _, _, { view := rx, cap := fit.rx_bytes ▸ cap, datagrams := fun _ mem => (nomatch mem),
                       unbound := fun _ => rfl, held := fun bound => absurd rfl bound }⟩
    tx := ⟨[], _, _, { view := tx, cap := fit.tx_bytes ▸ cap, sends := .nil }⟩ }

end UdpLayerSim
