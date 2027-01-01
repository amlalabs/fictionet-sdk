import UdpLayer.Lemmas.Sim.Answer
import UdpLayer.Lemmas.Sim.Emit
import UdpLayer.Effect.Emit
import UdpLayer.Lemmas.Memory
import UdpLayer.Effect.MetaOptions

/-! # Emit keeps `Sim`

`emit_sim`: `Layer.emit` writes the prepared datagram, takes its entry off the queue, logs one
`rfc/udp` `.send` event (adding one to `host.sent`), and keeps `Sim`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The event `ev` an emit of the prepared datagram `hd` into `out'` is,
from run `q` to `q2`: `out'` as long as `hd` says, a factual `rfc/udp` event
and its run step, nothing from below, from above or up, the datagram given
down, `Sim` after it, and one send fewer taken. -/
structure EmitStep (facts : Udp.Host.Facts) (q : Udp.Host.Run) (hd : fictionet_core.layer.Header Rd)
    (out' : Slice U8) (c : Cfg) (s2 : Udp X M P R AD) (ups : List Up') (n : Usize)
    (ev : Udp.Host.Ev Msg) (q2 : Udp.Host.Run) : Prop where
  /-- The datagram written is as long as `hd` says. -/
  length : out'.length = hd.len.val
  /-- The event is factual under `facts`. -/
  factual : ev.Factual facts q
  /-- The run steps on the event. -/
  step : Udp.Host.RunStep (Message := Msg) q ev q2
  /-- The event takes nothing from below. -/
  below : ev.below = []
  /-- The event takes nothing from above. -/
  above : ev.above = []
  /-- The event hands nothing up. -/
  up : ev.up = []
  /-- The event gives the datagram down. -/
  down : List.Forall₂ downRel [.unit hd.requested out'.val] ev.down
  /-- `Sim` after the emit. -/
  sim : Sim mem c s2 q2 ups n
  /-- One send fewer is taken. -/
  shrinks : q2.sending.length < q.sending.length

/-- `emit` finds the source `prepare` gave the datagram. -/
theorem GoesFrom.boots {s : Udp X M P R AD} {n at_ : Usize} {m : Meta} {boot : Bootstrap}
    {source : fictionet_core.addresses.Address} {initializing : Bool} (goes : GoesFrom mem s n m source initializing)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n) (mode : mem.BOOTSTRAP = ok boot)
    (bootstrap : s.bootstrap.mode = boot) (first : Udp.first mem s at_ = ok (some m)) :
    ∃ boots, Udp.first_boots mem { s with chosen := core.num.Usize.MAX } at_ = ok boots ∧
      (if boots then ok m.local else resolved m.local s.source4 s.source6) = ok source := by
  have first : Udp.first mem { s with chosen := core.num.Usize.MAX } at_ = ok (some m) := first
  rcases goes with ⟨_, own, from_⟩ | ⟨_, rfl, isBoot, acquiring, held⟩
  · refine ⟨false, first_boots_of mem first (boots_false_of mem _ m ?_), from_⟩
    rw [← UdpLayerMemory.with_boot mem mode, unspecified_source_spec mem boot m _ bootstrap, own boot mode]
  · have is_ : boot = .Acquiring := Library.ok_inj (mode.symm.trans acquiring)
    obtain ⟨boots, run, yes⟩ := boots_spec mem .Acquiring { s with chosen := core.num.Usize.MAX }
      (bootstrap.trans is_) m n count fun i =>
        let ⟨slot, _, access⟩ := rows.law.agree s.rows i
        ⟨slot, access.row⟩
    rw [UdpLayerMemory.with_boot mem acquiring, yes.2 ⟨by simp [isBoot, acquiringOf], held⟩] at run
    exact ⟨true, first_boots_of mem first run, rfl⟩

/-- **What `emit` reads of the datagram `prepare` chose**: the entry `m` the chosen socket sends next, which goes from
`source`, its IP options and data and the queue `rest` without it. -/
theorem emit_reads {s : Udp X M P R AD} {turn length : Usize} {sock : Socket M P}
    {back : Option (Socket M P) → R} {es : List Meta} {met : Slice Meta} {pay : Slice U8} {m : Meta} {port : U16}
    {source : fictionet_core.addresses.Address} {A : Udp.IpAddrs} {rest : Queue M P}
    (sourced : Udp.first mem s s.chosen = ok (some m) →
      ∃ boots, Udp.first_boots mem { s with chosen := core.num.Usize.MAX } s.chosen = ok boots ∧
        (if boots then ok m.local else resolved m.local s.source4 s.source6) = ok source)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (slot : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows s.chosen = ok (some sock, back))
    (queue : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay)
    (place : es[sock.waiting.val]? = some m) (entry : ∃ check tos hop_limit df opts, m.entry = .Outbound port check tos hop_limit df opts)
    (few : (optionsOf m).val ≤ m.len.val)
    (addresses : SameIp source m.remote A) (total : HEADER + m.len = ok length) (fits : length.val ≤ Udp.maxLength)
    (dropped : Queue.remove mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx sock.waiting = ok rest)
    (after : s.chosen + 1#usize = ok turn) :
    ∃ front data, EmitReads mem s s.chosen sock back m port source A front data rest turn length ∧
      front.val = (octetsOf pay.val m).take (optionsOf m).val ∧ data.val = (octetsOf pay.val m).drop (optionsOf m).val := by
  obtain ⟨_, _, access⟩ := rows.law.agree s.rows s.chosen
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (access.row_mut.symm.trans slot)
  have next : Queue.at mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx sock.waiting =
        ok (some m) := by
    rw [at_view _ _ _ _ queue, place]
  have queued := List.mem_of_getElem? place
  obtain ⟨front, data, options, octets, isFront, isData⟩ := data_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst queue queued few
  have whole := octetsOf_length _ _ queue queued
  have counted : front.length = (optionsOf m).val := by rw [Slice.length, isFront, List.length_take]; omega
  have sized : front.length + data.length = m.len.val := by
    rw [counted, Slice.length, isData, List.length_drop]; omega
  have headed := (first_effect mem s s.chosen (some m)).2 (.socket access.row next)
  have length_eq : length.val = 8 + m.len.val := by
    have sum := UScalar.add_equiv HEADER m.len
    rw [total] at sum
    rw [sum.2.1, UdpLayerSend.header_val]
  exact ⟨front, data,
    { chosen := rfl, slot, next, entry, sourced := sourced headed, addresses, options, counted, octets, sized, total
      length_eq, fits, dropped, after },
    isFront, isData⟩

/-- `Layer.emit` writes the prepared datagram, takes its entry off the queue,
logs one `rfc/udp` `.send` event (adding one to `host.sent`), and preserves
`Sim`; `g` are the sends of each row before it. -/
theorem emit_sim_from_rows
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s1 : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} {hd : fictionet_core.layer.Header Rd}
    (hs : Sim mem c s1 q ups n) (hready : Ready mem s1 n hd)
    {g : Nat → List Udp.Host.Taken}
    (rowView : RowsWithSends mem c s1 q ups n g)
    (now : U64) (out : Slice U8) (hout : out.length = hd.len.val)
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c) :
    ∃ s2 out', Returns (Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem s1 now out) (s2, out')
      (∃ request source slot packet at_ old new q2,
        EmitStep mem facts q hd out' c s2 ups n
          (.send (sendFactsOf c q.host.ports q.host.bootstrap request) request source packet) q2 ∧
        ConsumedSend mem c s1 s2 q q2 ups n g ⟨request, source, slot, false⟩ at_ old.waiting.val old new) := by
  obtain ⟨sock, es, met, pay, m, req, rep, slot, source, _, A, port, next, goes, total, sends⟩ := hready.sends hs rowView
  obtain ⟨turn, after, _⟩ := ok_of_spec (Usize.add_spec (x := s1.chosen) (y := 1#usize) (by
    have := next.within
    have := n.hBounds
    scalar_tac))
  obtain ⟨back, tx, sending, write, drop, consumed, sim⟩ := next.removed hM hP hRows hs rowView turn core.num.Usize.MAX
    s1.send_error s1.send_error_at (q.host.sent + 1) q.errors hs.errs (Nat.le_succ_of_le hs.sentBound)
  obtain ⟨earlier, later, split, rfl⟩ := consumed.split
  obtain ⟨o, outbound⟩ := next.send.outbound
  obtain rfl : o.srcPort = port := UScalar.eq_of_val_eq (outbound.src_port.trans sends.src_port.symm)
  have carried := next.send.data
  have count : (optionsOf m).val = (Udp.Host.optionOctets req).length := by
    simp only [optionsOf, outbound.entry, U8.cast_Usize_val_eq]; exact outbound.options
  have whole : m.len.val = (Udp.Host.optionOctets req).length + req.data.length := by
    rw [← List.length_append, ← octetsOf_length _ _ next.queue.view (List.mem_of_getElem? next.place), ← octs_length]
    exact congrArg List.length carried
  have few : (optionsOf m).val ≤ m.len.val := by omega
  obtain ⟨front, data, reads, isFront, isData⟩ := emit_reads mem
    (goes.boots mem hRows hs.count hs.boot.mode hs.bootstrapMode) hRows write next.queue.view
    next.place ⟨_, _, _, _, _, outbound.entry⟩ few sends.same_ip total sends.fits_length drop after
  have given : octs data.val = req.data := by rw [isData, List.map_drop, carried]; exact List.drop_left' count.symm
  have options : octs front.val = Udp.Host.optionOctets req := by
    rw [isFront, List.map_take, carried]; exact List.take_left' count.symm
  obtain ⟨out', emitted, written⟩ := emit_spec mem reads now hout
  have datagram : (⟨o.srcPort.val, m.port.val, octs data.val⟩ : Udp.Datagram) = ⟨req.srcPort, req.dstPort, req.data⟩ := by
    rw [outbound.src_port, next.send.dst_port, given]
  rw [datagram, options] at written
  obtain ⟨packet, allowed, _, down⟩ := sends.sends _ rfl
  exact ⟨_, out', emitted, req, rep, slot, packet, s1.chosen, sock, _,
    { q with host := { q.host with sent := q.host.sent + 1 }, sending := earlier ++ later }, {
    length := by
      show out'.val.length = _
      rw [← octs_length, written, List.length_append, Udp.layout_eq, List.length_append, Udp.length_headerBytes, sends.len]
      exact Nat.add_left_comm ..
    factual := by show _ = facts.sendFacts _ _ _; rw [hsendFacts]
    step := Udp.Host.runStep_send_iff.mpr
      { held := ⟨earlier, slot, later, split, rfl⟩, step := ⟨allowed, rfl⟩, errors := rfl, ephemeral_binds := rfl
        sockets := rfl }
    below := rfl, above := rfl, up := rfl, down := .cons (down _ written) .nil, sim, shrinks := by simp [split] }, consumed⟩

/-- `Layer.emit` returns, and does what `EmitStep` says. -/
theorem emit_sim
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s1 : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} {hd : fictionet_core.layer.Header Rd}
    (hs : Sim mem c s1 q ups n) (hready : Ready mem s1 n hd)
    (now : U64) (out : Slice U8) (hout : out.length = hd.len.val)
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c) :
    ∃ s2 out', Returns (Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem s1 now out) (s2, out')
      (∃ ev q2, EmitStep mem facts q hd out' c s2 ups n ev q2) := by
  obtain ⟨g, view⟩ := hs.rows
  obtain ⟨next, encoded, result⟩ :=
    emit_sim_from_rows mem hM hP hRows hs hready view now out hout facts hsendFacts
  obtain ⟨request, source, _, packet, _, _, _, after, emit, _⟩ := result.after
  exact ⟨next, encoded, result.returns, .send _ request source packet, after, emit⟩

end UdpLayerSim
