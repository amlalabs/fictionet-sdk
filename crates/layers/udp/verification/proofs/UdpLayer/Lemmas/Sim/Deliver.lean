import UdpLayer.Inv.Sim.Ports
import UdpLayer.Lemmas.Sim.Sockets

/-! # A datagram for a socket

A datagram that a socket takes goes to its receive queue (`Sim.delivered`). When it has no room there, `rfc/udp` may lose
it: one waits already, or it is longer than the queue (`Sim.may_lose`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run}
  {ups : List Up'} {n : Usize}

/-- The settings of a receive: the buffer of a port is that of its socket. -/
abbrev receiveSettings (q : Udp.Host.Run) : Udp.Host.ReceiveSettings := { receiveBuffer := q.sockets.receiveBuffer }

variable {j : Usize} {sock : Socket M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8} {first second : Slice U8}

theorem Sim.may_lose (sim : Sim mem c s q ups n) (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sock)) (bound : sock.port ≠ 0#u16)
    (rx : RxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q.host.held sock
      es met pay)
    (full : es ≠ [] ∨ NoPlaces mem.coreconvertAsRefSelf_MetaSliceMetaInst sock.rx ∨
      pay.length < first.length + second.length)
    {arrival : Udp.Host.Arrival} {datagram : Udp.Delivered} (options : arrival.options.length = first.length)
    (data : datagram.data.length = second.length) :
    q.host.Waiting (portOfSock sock) ∨ (receiveSettings q).ExceedsBuffer (portOfSock sock) arrival datagram := by
  obtain ⟨memory, at_, is⟩ := sim.sockets.socket read
  obtain ⟨places, list, metas, octets, many, length⟩ := is.rx
  obtain rfl := Library.ok_inj (rx.view.hpay.symm.trans octets)
  rcases full with waits | empty | short
  · obtain ⟨m, held⟩ := List.exists_mem_of_ne_nil _ waits
    have kept := (rx.held bound).symm ▸ List.mem_map_of_mem (f := heldOfEntry sock pay.val) held
    exact .inl ⟨_, (List.mem_filter.mp kept).1, of_decide_eq_true (List.mem_filter.mp kept).2⟩
  · exact absurd (is.least.none_iff.mp (many.symm.trans (empty places metas))) (is.bound bound)
  · right
    have least := is.least.resolve_left fun none_ => is.bound bound none_.2
    simp only [Udp.Host.ReceiveSettings.ExceedsBuffer, sim.receiveBuffer laws at_ (is.port.trans (ite_eq_right bound))]
    refine ⟨?_, by omega⟩
    cases datagram.addrs <;> simp only [Udp.Host.minReceiveBuffer, Bool.false_eq_true, ↓reduceIte] at least ⊢ <;> omega

/-- `Sim` once the datagram `held` is in the queue. -/
theorem Sim.delivered (sim : Sim mem c s q ups n) (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payloads : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (inside : j.val < n.val) (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sock))
    {back : Option (Socket M P) → R}
    (edit : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows j = ok (some sock, back))
    (bound : sock.port ≠ 0#u16)
    (was : RxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q.host.held sock
      es met pay) {m : Meta} {rx : Queue M P}
    (push : Queue.push_parts mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.rx m first second =
      ok (true, rx)) {offset len : Usize} {gap : Nat} {met' : Slice Meta} {pay' : Slice U8}
    (new : PushQueued mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst es rx m first
      second pay offset len gap met' pay')
    (datagram : ∃ sp ch k, DatagramAt { m with offset, len } sp ch k) {held : Udp.Host.Held}
    (reads : heldOfEntry sock pay'.val { m with offset, len } = held) :
    Sim mem c { s with rows := back (some { sock with rx }) }
      { q with host := { q.host with held := q.host.held ++ [held] } } ups n := by
  have port : held.port = portOfSock sock := by rw [← reads]; rfl
  obtain ⟨count, rows⟩ := laws.law.write s.rows j sock back edit { sock with rx }
  have bindings : EachSocket mem SameSocket s.rows (back (some { sock with rx })) n :=
    .write laws .refl edit ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨g, some_, none_, perm⟩ := sim.rows
  refine sim_frame sim [.rows] [.held] (by sim_same) (by sim_kept) ?_
  sim_rest
  case waits => exact sim.waits.write laws read edit id
  case count => exact count.trans sim.count
  case sockets => exact sim.sockets.kept read rows { rx := push_parts_sizes metas payloads _ push }
  case ports => exact fun p => (sim.ports p).trans bindings.bound.symm
  case apart => exact bindings.apart sim.apart
  case boot => exact boot_congr sim.boot rfl (fun _ _ => bindings.forward) fun _ _ => bindings.back
  case heldPorts =>
    intro h mem_
    rcases List.mem_append.mp mem_ with old | new
    · exact sim.heldPorts h old
    · obtain rfl := List.mem_singleton.mp new
      exact port ▸ (sim.ports _).mpr ⟨j, sock, ⟨inside, read, bound⟩, rfl⟩
  case rows =>
    refine ⟨g, fun i other within now_ => ?_, fun i within now_ => none_ i within (bindings.empty within now_), perm⟩
    change mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some { sock with rx })) i = _ at now_
    rw [rows] at now_
    by_cases here : i = j
    · subst here
      obtain rfl := Option.some.inj (Library.ok_inj ((ite_eq_left rfl).symm.trans now_))
      refine { some_ i sock inside read with rx := ⟨_, met', pay', { view := new.view, datagrams := ?_, unbound := (absurd · bound), held := fun _ => ?_ }⟩ }
      · simp only [List.mem_append, List.mem_map, List.mem_singleton]
        rintro _ (⟨old, mem_, rfl⟩ | rfl)
        · obtain ⟨sp, ch, k, is⟩ := was.datagrams old mem_
          exact ⟨sp, ch, k, is.entry, is.options_le⟩
        · exact datagram
      · change (q.host.held ++ [held]).filter (fun h => decide (h.port = portOfSock sock)) = _
        have kept := was.held bound
        rw [List.filter_append, kept, List.map_append, List.map_map]
        simp only [List.filter_cons, port, decide_true, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil]
        congr 1
        · refine List.map_congr_left fun old mem_ => ?_
          simp only [Function.comp, heldOfEntry, new.keeps old mem_]
          rfl
        · exact congrArg (· :: []) reads.symm
    · rw [ite_eq_right here] at now_
      have row := some_ i other within now_
      obtain ⟨es', met'', pay'', old⟩ := row.rx
      refine { row with rx := ⟨es', met'', pay'', { old with held := fun bound' => ?_ }⟩ }
      change (q.host.held ++ [held]).filter (fun h => decide (h.port = portOfSock other)) = _
      have apart : held.port ≠ portOfSock other := fun same_ =>
        sim.apart i j other sock within inside now_ read bound' bound here (by rw [← same_, port]; exact overlaps_refl _)
      rw [List.filter_append, old.held bound']
      simp [apart]

end UdpLayerSim
