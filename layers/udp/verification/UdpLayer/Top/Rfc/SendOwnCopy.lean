import UdpLayer.Effect.SendOf
import UdpLayer.Step.Prepare
import UdpLayer.Step.Emit
import UdpLayer.Lemmas.Sim.Bind
import UdpLayer.Inv.Sim.Addresses

/-! # What UDP sends, with `any_ip` on or off in its own copy of the addresses

`send_rfc` speaks of sources that are the interface's or listed.
`send_from_own_copy` speaks of any source the layer's own copy of the host's
addresses allows, so also of one it takes only because `any_ip` is on there.
It asks nothing of the addresses IP has. A layer the constructor built reaches a
state with `any_ip` on there: `new_then_any_ip_on`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- Where the datagram `hd` that `prepare` gave comes from: `m`, the first
entry of the chosen row's send queue. Its source is `m`'s own. Either `own`
answers yes for it on the layer's copy of the addresses, and it is one of the
host's there; or it is the IPv4 zero address, sent while the host acquires its
address. -/
structure SentFrom (c : Cfg) (s : Udp X M P R AD) (hd : fictionet_core.layer.Header Rd) (m : Meta) : Prop where
  /-- `m` is first in the chosen row's send queue. -/
  front : ∃ sock rest met pay, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows s.chosen = ok (some sock) ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx
      (m :: rest) met pay
  /-- The source is the entry's. -/
  source : hd.requested.source = m.local
  /-- So is the destination. -/
  destination : hd.requested.destination = m.remote
  /-- The source is the host's, or the send is part of the address acquisition. -/
  admitted : (hd.requested.initializing = false ∧ Udp.own mem s m.local = ok true ∧
      toAddress m.local ∈ hostAddressesOf c) ∨
    (hd.requested.initializing = true ∧ bootOf m.entry = true ∧ c.boot = .Acquiring)

/-- What `emit` does with the datagram `hd` from `m`: it writes the octets of a
send `rfc/udp` allows for this host, from `m`'s source, and the state stands
for the host after that send. -/
structure WrittenAs (c : Cfg) (s : Udp X M P R AD) (q : Udp.Host.Run) (ups : List Up') (n : Usize)
    (hd : fictionet_core.layer.Header Rd) (m : Meta) (now : U64) (out : Slice U8) : Prop where
  /-- The call, the octets and the send. -/
  written : ∃ s' out' request reported packet q',
    Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem s now out = ok (s', out') ∧
    Udp.Host.SendAllowed (sendFactsOf c q.host.ports q.host.bootstrap request) request (.sent packet reported) ∧
    packet.source = (toAddress m.local).octets ∧ packet.destination = (toAddress m.remote).octets ∧
    packet.payload = octs out'.val ∧ Sim mem c s' q' ups n

/-- `prepare` then `emit` from any state that stands for `rfc/udp`'s host, with
`any_ip` on or off in the layer's copy. A datagram it gives goes from an address
that copy allows, and what is written is a send the RFC allows. -/
theorem send_from_own_copy
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize} (hs : Sim mem c s q ups n)
    (facts : Udp.Host.Facts) (configured : facts.sendFacts = sendFactsOf c) (now : U64) :
    ∃ o s1, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = ok (o, s1) ∧
      Sim mem c s1 q ups n ∧
      ∀ hd, o = some hd → ∃ m, SentFrom mem c s1 hd m ∧
        ∀ (later : U64) (out : Slice U8), out.length = hd.len.val → WrittenAs mem c s1 q ups n hd m later out := by
  obtain ⟨o, s1, prepared⟩ := prepare_sim mem hM hRows hs now
  refine ⟨o, s1, prepared.prepare, prepared.sim, fun hd given => ?_⟩
  have sim := prepared.sim
  have ready := (prepared.ready hd given).2
  obtain ⟨-, at_, sock, met, pay, m, rest, source, initializing, chosen, below, row, view, -, length, request,
    -, kind⟩ := id ready
  obtain ⟨g, rows, -, -⟩ := sim.rows
  obtain ⟨es, met', pay', queue⟩ := (rows at_ sock below row).tx
  -- the first entry of the row, read through the state's own view of it
  have entry : es.head? = some m := by
    have metas : met = met' := Library.ok_inj (view.hmeta.symm.trans queue.view.hmeta)
    subst metas
    have count : es.length = (m :: rest).length := by rw [← queue.view.len, view.len]
    cases es with
    | nil => simp at count
    | cons first tail =>
      have a := view.slots 0 (by simp)
      have b := queue.view.slots 0 (by simp)
      rw [a] at b
      simpa using b.symm
  obtain ⟨tail, rfl⟩ : ∃ tail, es = m :: tail := by
    cases es with
    | nil => simp at entry
    | cons first tail => exact ⟨tail, by simpa using entry⟩
  obtain ⟨taken, -, queued, -, -⟩ := List.forall₂_cons_left_iff.1 queue.sends
  obtain ⟨A, read⟩ := sendOf_source sim.config.cfg_ok
    (sendFactsOf c q.host.ports q.host.bootstrap taken.req) rfl (rep := taken.source) (ended := taken.ended) queued
  obtain ⟨parts, outbound⟩ := queued.outbound
  have asked : hd.requested.source = source ∧ hd.requested.destination = m.remote ∧
      hd.requested.initializing = initializing := by
    have call := request
    rw [outbound.entry] at call
    obtain ⟨len, -, sends⟩ := UdpEffect.send_of_outbound hd.len
    rw [sends] at call
    rw [← Library.ok_inj call]
    exact ⟨rfl, rfl, rfl⟩
  have from_ : SentFrom mem c s1 hd m := by
    rcases kind with ⟨plain, notBoot, resolves⟩ | ⟨init, own, boot, acquiring, -⟩
    · have checked : SourceChecked c (sendFactsOf c q.host.ports q.host.bootstrap taken.req) m taken.req := by
        have off := notBoot c.boot sim.boot.mode
        rcases read.verdict with h | h | h
        · exact h
        · rw [h.unspec, h.acquiring] at off; cases off
        · rw [h.unspec, h.acquiring] at off; cases off
      have itself : source = m.local := by
        rw [sim.config.source4, sim.config.source6, checked.resolved] at resolves
        exact (Library.ok_inj resolves).symm
      have held : toAddress m.local ∈ hostAddressesOf c := by
        rcases checked.source_ok with h | h
        · exact h.1
        · rw [checked.not_init] at h; cases h
      obtain ⟨b, answer, iff⟩ := own_spec (X := X) mem sim.config.cfg_ok sim.config.source4 sim.config.source6
        sim.config.addresses m.local
      exact { front := ⟨sock, rest, met, pay, by rw [chosen]; exact row, view⟩,
              source := asked.1.trans itself, destination := asked.2.1,
              admitted := Or.inl ⟨asked.2.2.trans plain, by rw [answer, iff.2 held], held⟩ }
    · have mode : c.boot = .Acquiring := Library.ok_inj (sim.boot.mode.symm.trans acquiring)
      exact { front := ⟨sock, rest, met, pay, by rw [chosen]; exact row, view⟩,
              source := asked.1.trans own, destination := asked.2.1,
              admitted := Or.inr ⟨asked.2.2.trans init, boot, mode⟩ }
  refine ⟨m, from_, fun later out fits => ?_⟩
  obtain ⟨g', view'⟩ := sim.rows
  obtain ⟨s', out', result⟩ := emit_sim_from_rows mem hRows sim ready view' later out fits facts configured
  obtain ⟨req, reported, packet, q', step, -⟩ := result.after
  have allowed := (Udp.Host.runStep_send_iff.1 step.step).step.1
  have down : UnitSend hd.requested out'.val packet := by
    have := step.down
    simpa [Udp.Host.Ev.down, downRel] using this
  exact ⟨s', out', req, reported, packet, q', result.returns, allowed,
    by rw [down.source, from_.source, toAddress_octets'], by rw [down.destination, from_.destination, toAddress_octets'],
    down.payload, step.sim⟩

#print axioms send_from_own_copy

end UdpLayerSim
