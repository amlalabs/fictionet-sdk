import UdpLayer.Lemmas.QueueSizes
import UdpLayer.Top.SendAddresses
import UdpLayer.Lemmas.QueueRemove
import UdpLayer.Lemmas.Sim.Lookup
import UdpLayer.Effect.Deferred
import UdpLayer.Effect.Refuse
import UdpLayer.Effect.Unsent
import UdpLayer.Record.Clause.Proto
import UdpLayer.Step.Emit

/-! # What becomes of the datagram a socket sends next

- it leaves the queue: `udp_refuse_next`, `udp_emit_next` with the octets written, `udp_unsent_next`
  with the refusal owed;
- it waits for the layer below: `udp_waiting_next` for an IPv6 lookup, `udp_deferred_next`.

Every other socket stays as it is. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open UdpLayerSim UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

/-- From `s` to `s'` the socket `sock` of row `i` became `new`, and nothing else changed. -/
structure OneRow (mem : memory.Memory X M P R AD) (s s' : Udp X M P R AD) (i : Usize) (sock new : Socket M P) : Prop where
  fields : s' = { s with rows := s'.rows }
  count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s'.rows = mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows
  read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock)
  written : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows i = ok (some new)
  other : ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows j =
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j

/-- The datagram row `i` sends next left its queue, now `tx`. -/
structure NextLeft (mem : memory.Memory X M P R AD) (s s' : Udp X M P R AD) (i : Usize) (sock : Socket M P)
    (tx : Queue M P) : Prop where
  row : OneRow mem s s' i sock { sock with tx }
  drop : Queue.remove mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx sock.waiting = ok tx

/-- What native `emit` did: the octets `wire`, the IP options `options` and the datagram `d` between `addrs` behind
them, and the state `s'` without the datagram. -/
structure Emitted (mem : memory.Memory X M P R AD) (s s' : Udp X M P R AD) (options : Udp.Bytes)
    (d : Udp.Datagram) (addrs : Udp.IpAddrs) (wire : Slice U8) : Prop where
  /-- The layout of RFC 768 with its checksum, over the address that a source route in the options ends at. -/
  layout : octs wire.val = options ++ Udp.layout d (Udp.transmittedChecksum
    (Udp.computedChecksum (Udp.sourceRouted addrs options) (Udp.layout d 0)))
  encodes : Udp.Encodes { addrs, options } d (octs (wire.val.drop options.length))
  frame : s' = { s with rows := s'.rows, turn := s'.turn, chosen := core.num.Usize.MAX }
  turn : s'.turn.val = s.chosen.val + 1
  left_ : ∃ sock tx, NextLeft mem s { s with rows := s'.rows } s.chosen sock tx

/-- What native `unsent` did: the datagram left, and `why` is owed for its socket. -/
structure Refused (mem : memory.Memory X M P R AD) (s s' : Udp X M P R AD)
    (why : fictionet_interface_datagrams.SendRefusal) : Prop where
  frame : s' = { s with rows := s'.rows, turn := s'.turn, chosen := core.num.Usize.MAX, send_error := some why, send_error_at := s.chosen }
  turn : s'.turn.val = s.chosen.val + 1
  left_ : ∃ sock tx, NextLeft mem s { s with rows := s'.rows } s.chosen sock tx

theorem Emitted.length {s s' : Udp X M P R AD} {options : Udp.Bytes} {d : Udp.Datagram} {addrs : Udp.IpAddrs} {wire : Slice U8}
    (emitted : Emitted mem s s' options d addrs wire) : wire.length = options.length + (8 + d.data.length) := by
  change wire.val.length = _
  rw [← octs_length, emitted.layout, Udp.layout_eq, List.length_append, List.length_append, Udp.length_headerBytes]
  rfl

theorem Emitted.payload {s s' : Udp X M P R AD} {options : Udp.Bytes} {d : Udp.Datagram} {addrs : Udp.IpAddrs} {wire : Slice U8}
    (emitted : Emitted mem s s' options d addrs wire) :
    octs (wire.val.drop (options.length + 8)) = d.data := by
  rw [List.map_drop, emitted.layout, ← List.drop_drop, List.drop_left' rfl, Udp.layout_eq]
  exact List.drop_left' (Udp.length_headerBytes _)

variable {s s' : Udp X M P R AD} {i : Usize} {sock : Socket M P} {now : U64}

section Leaves

variable (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
include rows

/-- One row written back. -/
theorem OneRow.of_write {new : Socket M P} {put : Option (Socket M P) → R}
    (edit : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows i = ok (some sock, put)) :
    OneRow mem s { s with rows := put (some new) } i sock new := by
  obtain ⟨_, _, access⟩ := rows.law.agree s.rows i
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (access.row_mut.symm.trans edit)
  have wrote := rows.law.write s.rows i sock _ edit new
  exact ⟨rfl, wrote.count, access.row, (wrote.rows i).trans (ite_eq_left rfl),
    fun j other => (wrote.rows j).trans (ite_eq_right other)⟩

/-- `refuse` takes out the datagram the socket of row `i` sends next. -/
theorem udp_refuse_next (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock))
    (run : Udp.refuse mem s i = ok s') : ∃ tx, NextLeft mem s s' i sock tx := by
  obtain ⟨_, _, access⟩ := rows.law.agree s.rows i
  obtain rfl := Library.ok_inj (access.row.symm.trans read)
  cases (refuse_effect mem s i s').1 run with
  | absent edit => cases (Library.ok_pair_inj (access.row_mut.symm.trans edit)).1
  | dropped edit drop =>
    obtain rfl := Option.some.inj (Library.ok_pair_inj (access.row_mut.symm.trans edit)).1
    exact ⟨_, .of_write rows edit, drop⟩

/-- `unsent` takes it out of the chosen socket, and owes the refusal, said of the datagram without its options. -/
theorem udp_unsent_next {why : fictionet_interface_datagrams.SendRefusal}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows s.chosen = ok (some sock))
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent mem s now why = ok s') :
    ∃ first, Udp.first mem { s with chosen := core.num.Usize.MAX } s.chosen = ok first ∧
      Refused mem s s' (UdpLayerSim.behindOptions (first.elim 0#usize optionsOf) why) := by
  obtain ⟨first, _, turn, reads, refused, after, rfl⟩ := (UdpLayerSim.unsent_effect mem s s' now why).1 run
  obtain ⟨tx, row, drop⟩ := udp_refuse_next rows (s := { s with chosen := core.num.Usize.MAX }) read refused
  have sum := UScalar.add_equiv s.chosen 1#usize
  rw [after] at sum
  exact ⟨first, reads, by conv_lhs => rw [row.fields], sum.2.1, sock, tx,
    ⟨rfl, row.count, read, row.written, row.other⟩, drop⟩

/-- `emit` writes the datagram the chosen socket sends next, from the source it finds for it, and takes it out. -/
theorem udp_emit_from
    (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payloads : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    {len : Usize} {es : List Meta} {met : Slice Meta} {pay out : Slice U8} {m : Meta} {port : U16} {check : SourceCheck}
    {tos : U8} {ttl : Option U8} {df : fictionet_interface_datagrams.DfMode} {opts : fictionet_interface_datagrams.Leading} {addrs : Udp.IpAddrs}
    {source : fictionet_core.addresses.Address}
    (sourced : Udp.first mem s s.chosen = ok (some m) →
      ∃ boots, Udp.first_boots mem { s with chosen := core.num.Usize.MAX } s.chosen = ok boots ∧
        (if boots then ok m.local else resolved m.local s.source4 s.source6) = ok source)
    (within : s.chosen.val < Usize.max)
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows s.chosen = ok (some sock))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay)
    (place : es[sock.waiting.val]? = some m) (entry : m.entry = .Outbound port check tos ttl df opts)
    (few : (optionsOf m).val ≤ m.len.val)
    (sameIp : SameIp source m.remote addrs) (total : HEADER + m.len = ok len) (small : len.val ≤ Udp.maxLength)
    (size : out.length = len.val) :
    ∃ s' wire, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem s now out = ok (s', wire) ∧
      Emitted mem s s' (octs ((octetsOf pay.val m).take (optionsOf m).val))
        ⟨port.val, m.port.val, octs ((octetsOf pay.val m).drop (optionsOf m).val)⟩ addrs wire := by
  obtain ⟨_, put, access⟩ := rows.law.agree s.rows s.chosen
  obtain rfl := Library.ok_inj (access.row.symm.trans read)
  obtain ⟨tx, _, _, _, out_⟩ := remove_view _ _ _ _ metas payloads view (List.getElem?_eq_some_iff.1 place).1
  obtain ⟨turn, after, next⟩ := ok_of_spec (Usize.add_spec (x := s.chosen) (y := 1#usize) (by scalar_tac))
  obtain ⟨front, data, reads, isFront, isData⟩ := emit_reads mem sourced rows access.row_mut view place
    ⟨_, _, _, _, _, entry⟩ few sameIp total small out_.call after
  obtain ⟨wire, run, layout⟩ := emit_spec mem reads now size
  have sized := reads.sized
  have whole := reads.length_eq
  simp only [Slice.length, isFront, isData, Udp.maxLength] at layout sized small
  refine ⟨_, wire, run, layout, ?_, rfl, next, sock, tx, .of_write rows access.row_mut, out_.call⟩
  rw [List.map_drop (l := wire.val), layout, List.drop_left' rfl]
  exact UdpClause.encodes_layout (by scalar_tac) (by scalar_tac) (by simp only [List.length_map]; omega)

/-- **`emit` writes the datagram `prepare` headed and takes it out**, given a buffer of the header's length. -/
theorem udp_emit_next
    (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payloads : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    {n : Usize} {boot : Bootstrap} {header : fictionet_core.layer.Header Rd} {es : List Meta} {met : Slice Meta}
    {pay out : Slice U8} {m : Meta} {port : U16} {check : SourceCheck} {tos : U8} {ttl : Option U8}
    {df : fictionet_interface_datagrams.DfMode} {opts : fictionet_interface_datagrams.Leading} {addrs : Udp.IpAddrs}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n) (mode : mem.BOOTSTRAP = ok boot)
    (bootstrap : s.bootstrap.mode = boot) (ready : Ready mem s n header)
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows s.chosen = ok (some sock))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay)
    (place : es[sock.waiting.val]? = some m) (entry : m.entry = .Outbound port check tos ttl df opts)
    (few : (optionsOf m).val ≤ m.len.val)
    (sameIp : SameIp header.requested.source header.requested.destination addrs) (size : out.length = header.len.val) :
    ∃ s' wire, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem s now out = ok (s', wire) ∧
      Emitted mem s s' (octs ((octetsOf pay.val m).take (optionsOf m).val))
        ⟨port.val, m.port.val, octs ((octetsOf pay.val m).drop (optionsOf m).val)⟩ addrs wire := by
  obtain ⟨_, _, sock', _, _, _, m', source, _, rfl, within, read', view', place', allowed, total, asked, _, goes⟩ := ready
  obtain rfl := Option.some.inj (Library.ok_inj (read'.symm.trans read))
  obtain ⟨rfl, rfl, rfl⟩ := view_det view' view
  obtain rfl := Option.some.inj (place'.symm.trans place)
  obtain ⟨hSource, hDestination⟩ := UdpEffect.send_of_addresses asked
  rw [hSource, hDestination] at sameIp
  exact udp_emit_from rows metas payloads (goes.boots mem rows count mode bootstrap)
    (within.trans_le (by have := n.hBounds; scalar_tac)) read view place entry few sameIp total (allowed.whole total) size

/-- `waiting_for_v6` has it wait for the lookup `token`. -/
theorem udp_waiting_next {token : U128}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows s.chosen = ok (some sock))
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6 mem s token = ok s') :
    ∃ tx, OneRow mem s s' s.chosen sock { sock with tx } ∧
      Queue.set_wait mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx sock.waiting
        (.Resolving token) = ok tx := by
  obtain ⟨_, put, access⟩ := rows.law.agree s.rows s.chosen
  obtain rfl := Library.ok_inj (access.row.symm.trans read)
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6 at run
  rw [access.row_mut, bind_ok] at run
  obtain ⟨tx, marked, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  exact ⟨tx, .of_write rows access.row_mut, marked⟩

/-- `deferred` changes only how many datagrams of the chosen socket wait. -/
theorem udp_deferred_next (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows s.chosen = ok (some sock))
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.deferred mem s now = ok s') :
    s' = { s with rows := s'.rows, chosen := core.num.Usize.MAX, deferred_at := s'.deferred_at } ∧
      ∃ waiting, OneRow mem s { s with rows := s'.rows } s.chosen sock { sock with waiting } := by
  obtain ⟨_, put, access⟩ := rows.law.agree s.rows s.chosen
  obtain rfl := Library.ok_inj (access.row.symm.trans read)
  obtain ⟨_, _, _, _, edit, one, rfl⟩ | rfl := UdpEffect.deferred_chosen_run mem run
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (access.row_mut.symm.trans edit)
    cases one with
    | socket more =>
      rename_i new
      refine ⟨rfl, new.waiting, ?_⟩
      rw [← more.others]
      exact .of_write rows edit
  · exact ⟨rfl, sock.waiting, rfl, rfl, read, read, fun _ _ => rfl⟩

/-- The queue once the datagram the chosen socket sends next waits for the lookup `token`. -/
theorem udp_waiting_queue {token : U128}
    (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows s.chosen = ok (some sock))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6 mem s token = ok s') :
    ∃ tx met', OneRow mem s s' s.chosen sock { sock with tx } ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst tx
        (es.mapIdx fun k m => if k = sock.waiting.val then waitingFor (.Resolving token) m else m) met' pay ∧
      SameSizes mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx tx := by
  obtain ⟨tx, row, marked⟩ := udp_waiting_next rows read run
  obtain ⟨_, met', set_, _, view'⟩ := set_wait_view _ _ _ _ metas view sock.waiting (.Resolving token)
  obtain rfl := Library.ok_inj (set_.symm.trans marked)
  exact ⟨_, met', row, view', set_wait_sizes metas _ marked⟩

end Leaves

/-- The queue without the datagram. -/
theorem NextLeft.removed
    (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payloads : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    {tx : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8} (left_ : NextLeft mem s s' i sock tx)
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay)
    (here : sock.waiting.val < es.length) :
    ∃ es' met' pay', RemoveOut mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx es met pay sock.waiting
      tx es' met' pay' := by
  obtain ⟨_, es', met', pay', out⟩ := remove_view _ _ _ _ metas payloads view here
  obtain rfl := Library.ok_inj (out.call.symm.trans left_.drop)
  exact ⟨es', met', pay', out⟩

#print axioms udp_unsent_next
#print axioms udp_emit_next
#print axioms udp_waiting_next
#print axioms udp_deferred_next

end UdpLayerTop
