import UdpLayer.Inv.Sim.Memory
import UdpLayer.Lemmas.Sim.Bind

/-! # The ports of the sockets

`Sim.sockets` read by the ports. No two sockets hold one port (`Sim.one_socket`), so the receive buffer of a port is
that of its socket (`Sim.receiveBuffer`) and a close changes one socket (`Sim.closed`). A place that `bind` takes is
free (`SocketsAre.free`), and when it finds none there are as many ports as places (`Sim.places_le`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

/-- `Socket::unbound` tells a socket with memory that is bound to nothing. -/
theorem SocketIs.unbound {refM : core.convert.AsRef M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}
    (mutM : core.convert.AsMut M (Slice Meta)) (mutP : core.convert.AsMut P (Slice U8)) {s : Socket M P}
    {held : Udp.Host.SocketMemory} (is : SocketIs refM refP s held) :
    Socket.unbound refM mutM refP mutP s = ok (decide (held.port = none ∧ held.octets ≠ 0)) := by
  obtain ⟨places, list, read, read', many, size⟩ := is.rx
  have none_ := is.least.none_iff
  have places0 : Slice.len places = 0#usize ↔ places.length = 0 := by simp [UScalar.eq_equiv, Slice.length]
  have list0 : Slice.len list = 0#usize ↔ list.length = 0 := by simp [UScalar.eq_equiv, Slice.length]
  rw [Socket.unbound, is.port]
  by_cases free : s.port = 0#u16 <;>
    simp [free, Queue.sizes, read, read', memory.QueueSizes.none, places0, list0, many, size, none_]

variable {t : R} {sockets : Udp.Host.Sockets} {n : Usize}

theorem SocketsAre.unbound_answers (are : SocketsAre mem t sockets) : UnboundAnswers mem t :=
  fun read => have ⟨_, _, is⟩ := are.socket read; ⟨_, is.unbound _ _⟩

/-- A place that `bind` takes is free. -/
theorem SocketsAre.free (are : SocketsAre mem t sockets) {i : Usize} (free : Free mem t i) : sockets.Free i.val := by
  obtain ⟨s, read, tells⟩ := free
  obtain ⟨memory, at_, is⟩ := are.socket read
  exact ⟨memory, at_, by simpa using Library.ok_inj ((is.unbound _ _).symm.trans tells)⟩

/-- Each socket is in the row at its slot. -/
theorem SocketsAre.row (are : SocketsAre mem t sockets) (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count t = ok n) {slot : Nat}
    {memory : Udp.Host.SocketMemory} (at_ : sockets[slot]? = some memory) :
    ∃ (i : Usize) (s : Socket M P), i.val = slot ∧ i.val < n.val ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some s) ∧
      SocketIs mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst s memory := by
  have inside : slot < n.val := by
    have past := List.getElem?_eq_none_iff.mp (are.none (laws.past t n n count (Nat.le_refl _)))
    have := (List.getElem?_eq_some_iff.mp at_).1
    omega
  obtain ⟨i, rfl⟩ : ∃ i : Usize, i.val = slot := ⟨Usize.ofNatCore slot (by scalar_tac), by simp⟩
  obtain ⟨found, _, access⟩ := laws.law.agree t i
  cases found with
  | none => cases at_.symm.trans (are.none access.row)
  | some s =>
    obtain ⟨_, there, is⟩ := are.socket access.row
    cases at_.symm.trans there
    exact ⟨i, s, rfl, inside, access.row, is⟩

variable {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}

/-- Each port of a socket is one of the host's, bound at the row. -/
theorem Sim.bound_at (sim : Sim mem c s q ups n) (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {slot : Nat} {memory : Udp.Host.SocketMemory} (at_ : q.sockets[slot]? = some memory) {port : Udp.Host.ReceivePort}
    (holds : memory.port = some port) :
    ∃ (i : Usize) (sock : Socket M P), i.val = slot ∧ BoundAt mem s.rows n i sock ∧ port = portOfSock sock := by
  obtain ⟨i, sock, here, inside, read, is⟩ := sim.sockets.row laws sim.count at_
  have bound := is.port.symm.trans holds
  split at bound
  · cases bound
  · next some_ => exact ⟨i, sock, here, ⟨inside, read, some_⟩, (Option.some.inj bound).symm⟩

/-- No two sockets hold one port. -/
theorem Sim.one_socket (sim : Sim mem c s q ups n) (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {slot slot' : Nat} {memory memory' : Udp.Host.SocketMemory} (at_ : q.sockets[slot]? = some memory)
    (at_' : q.sockets[slot']? = some memory') {port : Udp.Host.ReceivePort} (holds : memory.port = some port)
    (holds' : memory'.port = some port) : slot = slot' := by
  obtain ⟨i, sock, rfl, bound, is⟩ := sim.bound_at laws at_ holds
  obtain ⟨j, sock', rfl, bound', is'⟩ := sim.bound_at laws at_' holds'
  by_contra other
  exact sim.apart i j sock sock' bound.lt bound'.lt bound.row bound'.row bound.bound bound'.bound
    (fun same_ => other (same_ ▸ rfl)) (is ▸ is' ▸ overlaps_refl _)

/-- The receive buffer of a port is that of its socket. -/
theorem Sim.receiveBuffer (sim : Sim mem c s q ups n) (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {slot : Nat} {memory : Udp.Host.SocketMemory} (at_ : q.sockets[slot]? = some memory) {port : Udp.Host.ReceivePort}
    (holds : memory.port = some port) : q.sockets.receiveBuffer port = some memory.octets := by
  obtain ⟨found, is⟩ : ∃ found, q.sockets.find? (·.port = some port) = some found :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨memory, List.mem_of_getElem? at_, by simpa using holds⟩)
  obtain ⟨slot', there⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some is)
  obtain rfl := sim.one_socket laws at_ there holds (by simpa using List.find?_some is)
  cases at_.symm.trans there
  rw [Udp.Host.Sockets.receiveBuffer, is, Option.map_some]

/-- A close of the port of a socket changes that socket alone. -/
theorem Sim.closed (sim : Sim mem c s q ups n) (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {slot : Nat} {memory : Udp.Host.SocketMemory} (at_ : q.sockets[slot]? = some memory) {port : Udp.Host.ReceivePort}
    (holds : memory.port = some port) : q.sockets.close port = q.sockets.modify slot ({ · with port := none }) := by
  refine List.ext_getElem? fun slot' => ?_
  rw [Udp.Host.Sockets.close, List.getElem?_map, List.getElem?_modify]
  cases there : q.sockets[slot']? with
  | none => rfl
  | some memory' =>
    by_cases same_ : slot = slot'
    · subst same_
      cases at_.symm.trans there
      simp [holds]
    · have other : memory'.port ≠ some port := fun holds' => same_ (sim.one_socket laws at_ there holds holds')
      simp [same_, other]

/-- When `bind` finds no place to take, each place holds one of the host's ports. -/
theorem Sim.places_le (sim : Sim mem c s q ups n) (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (full : ∀ i : Usize, i.val < n.val → ¬ Free mem s.rows i) : q.sockets.places ≤ q.host.ports.length := by
  have held : q.sockets.places ≤ (q.sockets.filterMap (·.port)).length := by
    rw [List.length_filterMap_eq_countP]
    refine List.countP_mono_left fun memory mem_ some_ => ?_
    obtain ⟨slot, at_⟩ := List.mem_iff_getElem?.mp mem_
    obtain ⟨i, sock, _, inside, read, is⟩ := sim.sockets.row laws sim.count at_
    by_contra free
    exact full i inside ⟨sock, read, (is.unbound _ _).trans (by simpa using ⟨by simpa using free, by simpa using some_⟩)⟩
  have once : (q.sockets.filterMap (·.port)).Nodup := by
    refine List.pairwise_filterMap.mpr (List.pairwise_iff_getElem.mpr fun i j hi hj before p here p' there same_ => ?_)
    subst same_
    exact Nat.ne_of_lt before (sim.one_socket laws (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) here there)
  refine held.trans (once.length_le_of_subset fun port mem_ => ?_)
  obtain ⟨memory, mem_, holds⟩ := List.mem_filterMap.mp mem_
  obtain ⟨slot, at_⟩ := List.mem_iff_getElem?.mp mem_
  obtain ⟨i, sock, _, bound, is⟩ := sim.bound_at laws at_ holds
  exact (sim.ports port).mpr ⟨i, sock, bound, is⟩

end UdpLayerSim
