import RfcFormUdpReading
import UdpLayer.Top.Limits

/-! # The sockets a table begins with -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The sockets of `rows`, each with the size of its receive queue, which its send queue has as well. -/
def socketsMade (rows : R) : Udp.Host.Sockets :=
  Udp.Host.udpSocketsMade mem.fictionet_corelayerRowsSelf_RowsSocketInst
    (fun socket => mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref socket.rx.meta)
    (fun socket => mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref socket.rx.payload) rows

variable {mem} {rows : R} {n : Usize}

theorem socketsMade_length (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count rows = ok n) :
    (socketsMade mem rows).length = n.val := by
  simp [socketsMade, Udp.Host.udpSocketsMade, Udp.Host.readOr_ok _ count]

theorem socketsMade_get (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count rows = ok n) {i : Usize}
    (inside : i.val < n.val) {sock : Socket M P} {places : Slice Meta} {octets : Slice U8}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some sock))
    (metas : mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref sock.rx.meta = ok places)
    (payload : mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref sock.rx.payload = ok octets) :
    (socketsMade mem rows)[i.val]? = some { datagrams := places.length, octets := octets.length } := by
  have below : i.val < (socketsMade mem rows).length := (socketsMade_length count).symm ▸ inside
  have here : UScalar.ofNatCore i.val i.hBounds = i := UScalar.eq_of_val_eq (UScalar.ofNatCore_val_eq _)
  rw [List.getElem?_eq_getElem below]
  simp only [socketsMade, Udp.Host.udpSocketsMade, List.getElem_map, List.getElem_finRange, here,
    Udp.Host.readOr_ok _ read, Option.map_some, Udp.Host.readOr_ok _ metas, Udp.Host.readOr_ok _ payload, Option.getD_some, Fin.val_cast]

end UdpLayerTop
