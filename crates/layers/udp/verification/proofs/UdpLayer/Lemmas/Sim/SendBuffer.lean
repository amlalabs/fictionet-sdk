import UdpLayer.Inv.Sim.Ports
import UdpLayer.Lemmas.Sim.SendOptions
import UdpLayer.Lemmas.Sim.SendSource
import UdpLayer.Lemmas.Sim.Sockets

/-! # A send that no queue takes

`rfc/udp` may refuse a send for want of room when a datagram still waits, when no socket has memory, or when its options and data
are longer than the longest queue it may go to. An ordinary send may go to each socket (`Sim.none_takes`), and one under the
bootstrap permission goes to the socket that has it (`Sim.holder_full`). -/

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
  { sendFactsOf c q.host.ports q.host.bootstrap (sendOf req) with
    sendQueueBusy := !q.sending.isEmpty || q.sockets.places == 0
    sendBuffer := q.sockets.sendBuffer q.host.bootstrap (sendOf req) }

/-- A queue that is full holds a datagram, or it is none or shorter than the octets `data`. -/
theorem Sim.queue_full (sim : Sim mem c s q ups n) (view : RowsWithSends mem c s q ups n g) {i : Usize}
    {sock : Socket M P} (inside : i.val < n.val)
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock)) {data : Slice U8}
    {es : List Meta} {met : Slice Meta} {pay : Slice U8} (full : TxFull mem sock.tx data es met pay) :
    q.sending ≠ [] ∨ ∃ memory, q.sockets[i.val]? = some memory ∧
      SocketIs mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock memory ∧
      (memory.octets = 0 ∨ memory.octets < data.length) := by
  obtain ⟨memory, at_, is⟩ := sim.sockets.socket read
  obtain ⟨places, list, metas, octets, length, none_⟩ := is.tx
  obtain rfl := Library.ok_inj (full.view.hpay.symm.trans octets)
  rcases full.full with some_ | empty | short
  · left
    obtain ⟨es', met', pay', tx⟩ := (view.1 i sock inside read).tx
    obtain ⟨rfl, _, _⟩ := view_det full.view tx.view
    obtain ⟨m, held⟩ := List.exists_mem_of_ne_nil _ some_
    obtain ⟨place, there, _⟩ := List.getElem_of_mem held
    exact List.ne_nil_of_mem (view.2.2.mem_iff.mp (List.mem_flatMap.mpr
      ⟨i.val, List.mem_range.mpr inside, List.getElem_mem (tx.sends.length_eq ▸ there)⟩))
  · exact .inr ⟨memory, at_, is, .inl (none_.mp (empty places metas))⟩
  · exact .inr ⟨memory, at_, is, .inr (length ▸ short)⟩

/-- A send with the bootstrap permission is judged by the socket that has it. -/
theorem Sim.holder_buffer (sim : Sim mem c s q ups n) (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {j : Usize} {a : fictionet_core.addresses.Address} {sock : Socket M P}
    (holder : AcquiringSender mem c s.rows n req.source req.src_port req.destination j a sock)
    {memory : Udp.Host.SocketMemory} (at_ : q.sockets[j.val]? = some memory)
    (is : SocketIs mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock memory) :
    q.sockets.sendBuffer q.host.bootstrap (sendOf req) = some memory.octets := by
  have asks := bootSendOf_true holder.boot_send
  have bound : sock.port ≠ 0#u16 := holder.port_eq ▸ holder.port_ne
  have port : memory.port = some (portOfSock sock) := by rw [is.port, ite_eq_right bound]
  have boots : portOfSock sock ∈ q.host.bootstrap :=
    (sim.boot.ports _).mpr ⟨j, sock, ⟨holder.lt, holder.row, bound, holder.acquiring, holder.boot⟩, rfl⟩
  have initializes : ((sendOf req).source.any (fun a => a.isV4 && a.zero) &&
      (sendOf req).destination.octets == [255, 255, 255, 255]) = true := by
    simpa [sendOf, holder.src, asks.v4, asks.zero] using limitedBroadcast_iff.mp asks.broadcast
  dsimp only [Udp.Host.Sockets.sendBuffer]
  simp only [initializes, Bool.true_and]
  have named : (portOfSock sock).port = (sendOf req).srcPort := by simp [portOfSock, sendOf, holder.port_eq]
  obtain ⟨found, first⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr
    (⟨memory, List.mem_of_getElem? at_, by simp [port, boots, named]⟩ : ∃ x ∈ q.sockets,
      (x.port.any fun p => q.host.bootstrap.contains p && p.port == (sendOf req).srcPort) = true))
  rw [first]
  obtain ⟨slot, there⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some first)
  have holds := List.find?_some first
  obtain ⟨other, of_, boots', named'⟩ : ∃ p, found.port = some p ∧ p ∈ q.host.bootstrap ∧ p.port = (sendOf req).srcPort := by
    simpa [Option.any_eq_true] using holds
  have all {p : Udp.Host.ReceivePort} (mem_ : p ∈ q.host.bootstrap) : p.address = none ∧ p.remote = none := by
    obtain ⟨i, holder, at_, rfl⟩ := (sim.boot.ports p).mp mem_
    have wild := sim.boot.acquiring i holder at_.lt at_.row at_.acquiring
    simp [portOfSock, remoteOf, wild.address, wild.remote]
  obtain rfl : other = portOfSock sock := by
    have here := all boots
    have here' := all boots'
    generalize portOfSock sock = p at here named
    cases p; cases other
    simp_all
  obtain rfl := sim.one_socket laws at_ there port of_
  cases at_.symm.trans there
  rfl

/-- **The queue of the socket with the permission is full**, so `rfc/udp` may refuse the send. -/
theorem Sim.holder_full (sim : Sim mem c s q ups n) (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (view : RowsWithSends mem c s q ups n g) {j : Usize} {a : fictionet_core.addresses.Address} {sock : Socket M P}
    (holder : AcquiringSender mem c s.rows n req.source req.src_port req.destination j a sock)
    {count : Leading} {front unit : Slice U8} (is_ : SendUnit req count front unit) {es : List Meta}
    {met : Slice Meta} {pay : Slice U8} (full : TxFull mem sock.tx unit es met pay) :
    Udp.Host.RefusalAllowed (refusalFacts c q req) (sendOf req) .bufferFull := by
  rcases sim.queue_full view holder.lt holder.row full with some_ | ⟨memory, at_, is, none_ | short⟩
  · exact .inl (by simpa using .inl some_)
  · exact absurd none_ (is.bound (holder.port_eq ▸ holder.port_ne))
  · exact .inr ⟨_, sim.holder_buffer laws holder at_ is, is_.length ▸ short⟩

/-- **Each queue is full**, so `rfc/udp` may refuse an ordinary send. -/
theorem Sim.none_takes (sim : Sim mem c s q ups n) (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (view : RowsWithSends mem c s q ups n g)
    (ordinary : ∀ a, req.source = some a → bootSendOf .Acquiring a req.destination = true →
      q.host.bootstrap.any (fun p => p.port == req.src_port.val) = false)
    {count : Leading} {front unit : Slice U8} (is_ : SendUnit req count front unit)
    (full : ∀ (i : Usize) sock, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      ∃ es met pay, TxFull mem sock.tx unit es met pay) :
    Udp.Host.RefusalAllowed (refusalFacts c q req) (sendOf req) .bufferFull := by
  by_cases waits : q.sending = []
  swap
  · exact .inl (by simpa using .inl waits)
  by_cases places : q.sockets.places = 0
  · exact .inl (by simp [places])
  have short {memory : Udp.Host.SocketMemory} (mem_ : memory ∈ q.sockets) :
      memory.octets = 0 ∨ memory.octets < unit.length := by
    obtain ⟨slot, at_⟩ := List.mem_iff_getElem?.mp mem_
    obtain ⟨i, sock, rfl, inside, read, _⟩ := sim.sockets.row laws sim.count at_
    obtain ⟨es, met, pay, full⟩ := full i sock inside read
    obtain ⟨_, there, _, small⟩ := (sim.queue_full view inside read full).resolve_left (absurd waits)
    cases at_.symm.trans there
    exact small
  obtain ⟨some_, held, memory⟩ : ∃ s ∈ q.sockets, s.octets ≠ 0 := by
    simpa [Udp.Host.Sockets.places, List.countP_eq_zero] using places
  have passes : ∀ s : Udp.Host.SocketMemory, ((((sendOf req).source.any fun a => a.isV4 && a.zero) &&
      (sendOf req).destination.octets == [255, 255, 255, 255]) &&
      s.port.any fun p => q.host.bootstrap.contains p && p.port == (sendOf req).srcPort) = false := by
    intro s
    by_contra holds
    simp only [Bool.not_eq_false, Bool.and_eq_true, Option.any_eq_true] at holds
    obtain ⟨⟨⟨_, is, v4, zero⟩, broadcast⟩, p, _, boots, named⟩ := holds
    obtain ⟨a, asked, rfl⟩ := Option.map_eq_some_iff.mp (show req.source.map toAddress = _ from is)
    have none_ := ordinary a asked (bootSendOf_of v4 zero (limitedBroadcast_iff.mpr (beq_iff_eq.mp broadcast)))
    exact absurd named (by simpa [sendOf] using List.any_eq_false.mp none_ p (by simpa using boots))
  obtain ⟨longest, is⟩ : ∃ longest, (q.sockets.map (·.octets)).max? = some longest :=
    Option.isSome_iff_exists.mp (by simpa [List.isSome_max?_iff] using List.ne_nil_of_mem held)
  refine .inr ⟨longest, ?_, ?_⟩
  · dsimp only [Udp.Host.Sockets.sendBuffer]
    simpa only [passes, show q.sockets.find? (fun _ => false) = none by simp] using is
  · obtain ⟨holds, most⟩ := List.max?_eq_some_iff.mp is
    obtain ⟨socket, mem_, rfl⟩ := List.mem_map.mp holds
    have := most _ (List.mem_map_of_mem held)
    exact is_.length ▸ (short mem_).resolve_left (by omega)

end UdpLayerSim
