import UdpLayer.Inv.Sim.Ports
import UdpLayer.Lemmas.QueueAt
import UdpLayer.Lemmas.Sim.SendOptions
import UdpLayer.Lemmas.Sim.SendSource
import UdpLayer.Lemmas.Sim.Sockets
import RfcFormUdp.SendQueues

/-! # A send that no queue takes

`rfc/udp` may refuse a send for want of room when every queue it may wait in is full for its options and data. A queue in which
`Queue::place` finds no run is full (`Sim.queue_full`). An ordinary send may go to each socket (`Sim.none_takes`), and one under
the bootstrap permission goes to the socket that has it (`Sim.holder_full`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc
open fictionet_interface_datagrams (Leading)

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run}
  {ups : List Up'} {n : Usize} {g : Nat → List Udp.Host.Taken}
  {req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8)}

private theorem limitedBroadcast_iff {a : Udp.Host.Address} :
    a.limitedBroadcast = true ↔ a.octets = [255, 255, 255, 255] := by
  cases a with
  | v4 octets four =>
    obtain ⟨_, _, _, _, rfl⟩ := List.length_eq_four.mp four
    simp [Udp.Host.Address.limitedBroadcast, Udp.Host.Address.octets, ← UInt8.toNat_inj]
  | v6 octets sixteen =>
    simp only [Udp.Host.Address.limitedBroadcast, Udp.Host.Address.octets, Bool.false_eq_true, false_iff]
    rintro rfl
    cases sixteen

/-- What `rfc/udp` reads to refuse the send `req` in the run `q`. -/
abbrev refusalFacts (c : Cfg) (q : Udp.Host.Run) (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8)) :
    Udp.Host.SendFacts :=
  { sendFactsOf c q.host.ports q.host.bootstrap (sendOf req) with sendQueues := some (q.sendQueues (sendOf req)) }

/-- The sends of the row `i` are those that `rfc/udp` holds in the socket there. -/
theorem sends_at (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (view : RowsWithSends mem c s q ups n g) {i : Nat} (inside : i < n.val) :
    (q.sending.filter (·.slot == i)).Perm (g i) := by
  have slots {j : Nat} (below : j < n.val) : ∀ t ∈ g j, t.slot = j := by
    obtain ⟨j, rfl⟩ : ∃ j' : Usize, j'.val = j := ⟨Usize.ofNatCore j (by scalar_tac), by simp⟩
    obtain ⟨_ | sock, _, access⟩ := laws.law.agree s.rows j
    · simp [(view.2.1 j below access.row).1]
    · exact (view.1 j sock below access.row).slot
  refine (view.2.2.symm.filter _).trans ?_
  obtain ⟨before, after, split_⟩ := List.append_of_mem (List.mem_range.mpr inside)
  have apart := List.nodup_range (n := n.val)
  rw [split_, List.nodup_append] at apart
  have others {js : List Nat} (sub : ∀ j ∈ js, j < n.val ∧ j ≠ i) : (js.flatMap g).filter (·.slot == i) = [] := by
    simp only [List.filter_eq_nil_iff, List.mem_flatMap, beq_iff_eq]
    rintro t ⟨j, among, queued⟩ rfl
    exact (sub j among).2 (slots (sub j among).1 t queued).symm
  have below {j : Nat} (among : j ∈ before ++ i :: after) : j < n.val := List.mem_range.mp (split_ ▸ among)
  rw [split_, List.flatMap_append, List.flatMap_cons, List.filter_append, List.filter_append,
    others fun j among => ⟨below (by simp [among]), apart.2.2 j among i List.mem_cons_self⟩,
    others fun j among => ⟨below (by simp [among]), fun same_ => (List.nodup_cons.mp apart.2.1).1 (same_ ▸ among)⟩,
    List.filter_eq_self.mpr fun t queued => beq_iff_eq.mpr (slots inside t queued)]
  simp

/-- An entry is as long as its send. -/
theorem TxQueue.lengths {M P : Type} {refM : core.convert.AsRef M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}
    {tx : Queue M P} {sends : List Udp.Host.Taken} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (queue : TxQueue refM refP c tx sends es met pay) : es.map (·.len.val) = sends.map (Udp.Host.queuedLen ·.req) := by
  refine List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
    (List.forall₂_iff_get.mpr ⟨queue.sends.length_eq, fun k below there => ?_⟩))
  have whole := congrArg List.length (queue.sends.get below there).data
  rw [List.get_eq_getElem] at whole ⊢
  rwa [octs_length, UdpQueue.octetsOf_length _ _ queue.view (List.getElem_mem below), List.length_append,
    Udp.Host.length_optionOctets] at whole

/-- **A queue with no place for the octets `unit` is full** for them. -/
theorem Sim.queue_full (sim : Sim mem c s q ups n) (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (view : RowsWithSends mem c s q ups n g) {i : Usize} {sock : Socket M P} (inside : i.val < n.val)
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock)) {unit : Slice U8}
    (none_ : Queue.place mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx (Slice.len unit) = ok none)
    {memory : Udp.Host.SocketMemory} (at_ : q.sockets[i.val]? = some memory) :
    Udp.Host.SendQueue.Full { toQueueSize := memory.toQueueSize, waiting := (q.sending.filter (·.slot == i.val)).map (Udp.Host.queuedLen ·.req) }
      unit.length := by
  obtain ⟨_, there, is⟩ := sim.sockets.socket read
  cases at_.symm.trans there
  obtain ⟨es, met, pay, tx⟩ := (view.1 i sock inside read).tx
  obtain ⟨_, _, places, list, many, long⟩ := is.tx
  obtain rfl := Library.ok_inj (tx.view.hmeta.symm.trans places)
  obtain rfl := Library.ok_inj (tx.view.hpay.symm.trans list)
  have waits := ((sends_at laws view inside).map (Udp.Host.queuedLen ·.req)).trans (.of_eq tx.lengths.symm)
  have full := UdpLayerTop.place_none tx.view tx.packed none_
  rw [slice_len_val, many, long] at full
  refine full.imp (fun whole => ?_) (.imp_right fun ⟨some_, short⟩ => ⟨?_, ?_⟩)
  · rw [waits.length_eq, List.length_map, whole]
  · exact fun empty => some_ (List.map_eq_nil_iff.mp (waits.symm.trans (.of_eq empty)).eq_nil)
  · rwa [waits.sum_eq]

/-- **The queue of the socket with the permission is full**, so `rfc/udp` may refuse the send. -/
theorem Sim.holder_full (sim : Sim mem c s q ups n) (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (view : RowsWithSends mem c s q ups n g) {j : Usize} {a : fictionet_core.addresses.Address} {sock : Socket M P}
    (holder : AcquiringSender mem c s.rows n req.source req.src_port req.destination j a sock)
    {count : Leading} {front unit : Slice U8} (is_ : SendUnit req count front unit)
    (none_ : Queue.place mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx (Slice.len unit) = ok none) :
    Udp.Host.RefusalAllowed (refusalFacts c q req) (sendOf req) .bufferFull := by
  refine ⟨_, rfl, fun queue among => is_.length ▸ ?_⟩
  obtain ⟨slot, other, there, may, rfl⟩ := Udp.Host.Run.mem_sendQueues.mp among
  obtain ⟨memory, at_, is⟩ := sim.sockets.socket holder.row
  have asks := bootSendOf_true holder.boot_send
  have bound : sock.port ≠ 0#u16 := holder.port_eq ▸ holder.port_ne
  have port : memory.port = some (portOfSock sock) := by rw [is.port, ite_eq_right bound]
  have boots : portOfSock sock ∈ q.host.bootstrap :=
    (sim.boot.ports _).mpr ⟨j, sock, ⟨holder.lt, holder.row, bound, holder.acquiring, holder.boot⟩, rfl⟩
  have named : (portOfSock sock).port = (sendOf req).srcPort := by simp [portOfSock, sendOf, holder.port_eq]
  have permits : q.permits (sendOf req) memory = true := by
    simpa [Udp.Host.Run.permits, sendOf, holder.src, asks.v4, asks.zero, port, boots] using
      And.intro (limitedBroadcast_iff.mp asks.broadcast) named
  have may := may.resolve_right fun none_ => Bool.false_ne_true ((none_ _ (List.mem_of_getElem? at_)).symm.trans permits)
  obtain ⟨_, of_, boots', named'⟩ : ∃ p, other.port = some p ∧ p ∈ q.host.bootstrap ∧ p.port = (sendOf req).srcPort := by
    simp only [Udp.Host.Run.permits, Bool.and_eq_true, Option.any_eq_true, List.contains_iff_mem, beq_iff_eq] at may
    exact may.2
  have all {p : Udp.Host.ReceivePort} (mem_ : p ∈ q.host.bootstrap) : p = ⟨none, p.port, none⟩ := by
    obtain ⟨i, holder, at_, rfl⟩ := (sim.boot.ports p).mp mem_
    have wild := sim.boot.acquiring i holder at_.lt at_.row at_.acquiring
    simp [portOfSock, remoteOf, wild.address, wild.remote]
  rw [all boots', named', ← named, ← all boots] at of_
  obtain rfl := sim.one_socket laws at_ there port of_
  exact sim.queue_full laws view holder.lt holder.row none_ there

/-- **Each queue is full**, so `rfc/udp` may refuse an ordinary send. -/
theorem Sim.none_takes (sim : Sim mem c s q ups n) (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (view : RowsWithSends mem c s q ups n g) {count : Leading} {front unit : Slice U8} (is_ : SendUnit req count front unit)
    (none_ : ∀ (i : Usize) sock, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      Queue.place mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx (Slice.len unit) = ok none) :
    Udp.Host.RefusalAllowed (refusalFacts c q req) (sendOf req) .bufferFull := by
  refine ⟨_, rfl, fun queue among => is_.length ▸ ?_⟩
  obtain ⟨_, _, at_, _, rfl⟩ := Udp.Host.Run.mem_sendQueues.mp among
  obtain ⟨i, sock, rfl, inside, read, _⟩ := sim.sockets.row laws sim.count at_
  exact sim.queue_full laws view inside read (none_ i sock inside read) at_

end UdpLayerSim
