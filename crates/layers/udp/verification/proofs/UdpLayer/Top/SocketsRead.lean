import StorageLaws
import UdpLayer.Inv.Sim.Memory

/-! # What a row says of its socket in `rfc/udp`, and a socket of its row -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {t : R} {sockets : Udp.Host.Sockets} {i : Usize}
  {sock : Socket M P}

local notation "rowOf" => mem.fictionet_corelayerRowsSelf_RowsSocketInst.row
local notation "refM" => mem.coreconvertAsRefSelf_MetaSliceMetaInst
local notation "refP" => mem.coreconvertAsRefSelf_PayloadSliceU8Inst

/-- The socket has the port that the row is bound to, and the octets of each of its queues. -/
theorem SocketsAre.at_row (are : SocketsAre mem t sockets) (read : rowOf t i = ok (some sock)) :
    ∃ octets, sockets[i.val]? = some { octets, port := if sock.port = 0#u16 then none else some (portOfSock sock) } ∧
      ∀ queue ∈ [sock.rx, sock.tx], ∃ list, (refP).as_ref queue.payload = ok list ∧ list.length = octets := by
  obtain ⟨⟨octets, port⟩, there, is⟩ := are.socket read
  obtain ⟨_, rx, _, readRx, sizeRx, _⟩ := is.rx
  obtain ⟨_, tx, _, readTx, sizeTx, _⟩ := is.tx
  exact ⟨octets, there.trans (congrArg (fun port => some (Udp.Host.SocketMemory.mk octets port)) is.port),
    by simpa using ⟨⟨rx, readRx, sizeRx⟩, tx, readTx, sizeTx⟩⟩

/-- Where a datagram waits in a send queue of its size, it has some octets. -/
theorem SocketsAre.at_sends (are : SocketsAre mem t sockets) (read : rowOf t i = ok (some sock)) {queue : Queue M P}
    (sizes : UdpQueue.SameSizes refM refP sock.tx queue) {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (view : UdpQueue.View refM refP queue es met pay) (some_ : es ≠ []) :
    ∃ entry, sockets[i.val]? = some entry ∧ entry.octets = pay.length ∧ entry.octets ≠ 0 :=
  have ⟨entry, there, is⟩ := are.socket read
  ⟨entry, there, (is.tx.same_ sizes).of_view view some_⟩

/-- Each socket has a row. -/
theorem SocketsAre.there (are : SocketsAre mem t sockets)
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) (inside : i.val < sockets.length) :
    ∃ sock, rowOf t i = ok (some sock) := by
  obtain ⟨_ | sock, _, read, -⟩ := laws.1 t i
  · exact absurd (List.getElem?_eq_none_iff.mp (are.none read)) (Nat.not_le.mpr inside)
  · exact ⟨sock, read⟩

end UdpLayerSim
