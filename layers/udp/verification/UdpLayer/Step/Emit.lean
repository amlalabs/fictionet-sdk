import UdpLayer.Lemmas.Sim.Answer
import UdpLayer.Lemmas.Sim.Emit
import UdpLayer.Lemmas.Sim.Prepare
import UdpLayer.Lemmas.Sim.HeldRefusal
import UdpLayer.Lemmas.Rfc.Copy
import UdpLayer.Lemmas.Memory
import UdpLayer.Effect.MetaOptions
import UdpLayer.Effect.First

/-! # Emit keeps `Sim`

`emit_sim`: `Layer.emit` writes the prepared datagram, pops its entry, logs one
`rfc/udp` `.send` event (adding one to `host.sent`), and keeps `Sim`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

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

/-- `Layer.emit` writes the prepared datagram, pops its entry, logs one
`rfc/udp` `.send` event (incrementing `host.sent`), and preserves `Sim`. -/
theorem emit_sim_from_rows
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s1 : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} {hd : fictionet_core.layer.Header Rd}
    (hs : Sim mem c s1 q ups n) (hready : Ready mem s1 n hd)
    {g : Nat → List Udp.Host.Taken}
    (rowView : RowsWithSends mem c s1 q ups n g)
    (now : U64) (out : Slice U8) (hout : out.length = hd.len.val)
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c) :
    ∃ s2 out', Returns (Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem s1 now out) (s2, out')
      (∃ request source packet q2,
        EmitStep mem facts q hd out' c s2 ups n
          (.send (sendFactsOf c q.host.ports q.host.bootstrap request) request source packet) q2 ∧
        ConsumedSend mem c s1 s2 q q2 ups n g request source false
          (fun old => if request.destination.isV4 then old else .None)) := by
  obtain ⟨hse, at', sock, met, pay, m, rest, addrR, initializing, hch, hatn, hsock, hv, hfam, hadd, hrq,
    -, hcase⟩ := hready
  have hs4 := hs.config.source4
  have hs6 := hs.config.source6
  have hz4 := hs.config.size4_max
  have hz6 := hs.config.size6_max
  have hsA := hs.config.addresses
  obtain ⟨o', back, hrowAt⟩ := hRows.law.agree s1.rows at'
  have hr' := hrowAt.row
  have hrm := hrowAt.row_mut
  rw [hsock, Result.ok.injEq] at hr'; subst hr'
  obtain ⟨q', hpop, hv'⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hv
  obtain ⟨t1, ht1, -⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by
    have := n.hBounds; scalar_tac))
  let wait := match m.remote with
    | .V4 _ => sock.wait_v6
    | .V6 _ => WaitV6.None
  obtain ⟨tpop, remaining, head, htpop, afterRows⟩ :=
    sim_tx_pop_from_rows mem hRows hs rowView hatn hsock hrm hv hv' t1 core.num.Usize.MAX
      s1.send_error s1.send_error_at (q.host.sent + 1) q.errors hs.errs
      (Nat.le_trans hs.sentBound (Nat.le_succ _)) hs.config.send_error wait
  have hsendOf := htpop.send
  have hsplit := htpop.split
  have hsim2 := htpop.sim
  generalize tpop.req = req at *
  generalize tpop.rep = rep at *
  generalize tpop.ended = ended at *
  generalize tpop.pre = pre at *
  generalize tpop.post = post at *
  dsimp only at hsendOf hsplit hsim2
  have hend : ended = false := by
    rcases hcase with ⟨-, h2, -⟩ | ⟨-, -, h3, -, -⟩
    · exact hsendOf.not_ended (h2 c.boot hs.boot.mode)
    · exact hsendOf.not_ended_of_boot h3
  subst hend
  have hfit : m.offset.val + m.len.val ≤ pay.length :=
    UdpRing.layout_bounds hv.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
  have hcase' : ResolvedSend c m addrR initializing ∨ InitSend c q.host req m addrR initializing := by
    rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact Or.inl { not_init := h1, not_boot := h2 c.boot hs.boot.mode,
                     resolved := by rw [← hs4, ← hs6]; exact h3 }
    · exact Or.inr { init := h1, source := h2, unspec := unspecOf_of_bootOf_eq h3,
                     permitted := bootstrap_of_bootsNow hs h4 h5 hsendOf _ }
  obtain ⟨A, sp, hsd⟩ :=
    sendable_ipSend (st := q.host) hz4 hz6 hs.config.cfg_ok hfam hadd hrq hsendOf hfit hcase'
  have hA := hsd.same_ip
  have hsp := hsd.src_port
  have hdlen_eq := hsd.len
  have hmk := hsd.sends
  obtain ⟨ob, hob⟩ := hsendOf.outbound
  have hent := hob.entry
  have hsp' := hob.src_port
  have hdp := hsendOf.dst_port
  have hdata := hsendOf.data
  dsimp only at hsp' hdp hdata
  have hsp_eq : ob.srcPort = sp := UScalar.eq_of_val_eq (by omega)
  rcases hsp_eq with rfl
  have hne : sock.tx.len ≠ 0#usize := by intro h; have := hv.len; rw [h] at this; simp at this
  have hst' : sock.tx.start.val < met.length := hv.start
  have hfr := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hv
  have h0 := hv.slots 0 (by simp)
  rw [Nat.add_zero, Nat.mod_eq_of_lt hst', List.getElem?_eq_getElem hst', Option.some.injEq] at h0
  have hmeq : met.val[sock.tx.start.val]'hst' = m := h0
  have hHv : HEADER.val = 8 := UdpLayerSend.header_val
  have hdatalen : ((pay.val.drop m.offset.val).take m.len.val).length = m.len.val := by
    have hfit' : m.offset.val + m.len.val ≤ pay.val.length := hfit
    simp only [List.length_take, List.length_drop]; omega
  have hdlen_m : hd.len.val = 8 + m.len.val := by
    rw [hdlen_eq, ← hdata, octs_length, octetsOf]; exact congrArg (8 + ·) hdatalen
  have hout' : out.length = 8 + m.len.val := by rw [hout, hdlen_m]
  obtain ⟨d, hd_ok, hdv⟩ := front_data_spec mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx met pay hv.hmeta hv.hpay
    hne hst' (by rw [hmeq]; exact hfit) (by rw [hmeq]; simp [UdpQueue.options_eq, UdpQueue.optionsOf, hent])
  rw [hmeq] at hdv
  have hdl : d.length = m.len.val := by show d.val.length = _; rw [hdv]; exact hdatalen
  have hAc : SameIp addrR m.remote ({ addrs := A } : Udp.SendCtx).checksumAddrs := by
    rw [checksumAddrs_eq]; exact hA
  obtain ⟨x, hx, hsame⟩ := udp_addresses_spec addrR m.remote _ hAc
  rw [checksumAddrs_eq] at hsame
  have hsmall : m.len.val + 8 ≤ Udp.maxLength := by
    obtain ⟨b2, hb2, hb2v⟩ := fits_family_ok m.remote m.len s1.size4_max s1.size6_max
    rw [hfam, Result.ok.injEq] at hb2; exact hb2v hb2.symm
  obtain ⟨bcs, hbcs⟩ := begin_copy_seal_rfc x A hsame ob.srcPort m.port hd.len d out (by omega) hout
      (by simp only [Udp.maxLength] at hsmall; omega)
  have hbegin := hbcs.begin_ok
  have hs2' := hbcs.tail_ok
  have hcopy := hbcs.copy_ok
  have hseal := hbcs.seal_ok
  have hout2_lay := hbcs.octets
  rw [hdv] at hout2_lay
  have hout2_eq : octs bcs.out2.val = Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩
      (Udp.transmittedChecksum (Udp.computedChecksum A
        (Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩ 0))) := by
    have hdgram : (⟨ob.srcPort.val, m.port.val, octs ((pay.val.drop m.offset.val).take m.len.val)⟩ :
        Udp.Datagram) = ⟨req.srcPort, req.dstPort, req.data⟩ := by
      rw [hsp', hdp]; exact congrArg (Udp.Datagram.mk _ _) hdata
    rw [hout2_lay, hdgram]
  obtain ⟨ipO, hallow, -, hdown⟩ := hmk (octs bcs.out2.val) hout2_eq
  set s2 : Udp X M P R AD :=
    { s1 with rows := back (some { sock with tx := q', wait_v6 := wait }), turn := t1, chosen := core.num.Usize.MAX }
  have hfirst : Udp.first mem
      ({ s1 with chosen := core.num.Usize.MAX } : Udp X M P R AD) at' = ok (some m) := by
    exact (first_effect mem _ _ _).mpr (.socket hsock hfr)
  obtain ⟨bt, hfb, hloc⟩ : ∃ bt, Udp.first_boots mem ({ s1 with chosen := core.num.Usize.MAX } : Udp X M P R AD) at' = ok bt ∧
      (if bt then ok m.local else resolved m.local s1.source4 s1.source6) = ok addrR := by
    rcases hcase with ⟨-, h2, h3⟩ | ⟨-, h2, h3, h4, h5⟩
    · refine ⟨false, ?_, by simpa using h3⟩
      refine first_boots_of mem hfirst ?_
      apply boots_false_of
      rw [← UdpLayerMemory.with_boot mem hs.boot.mode, unspecified_source_spec mem c.boot m _ hs.bootstrapMode, h2 c.boot hs.boot.mode]
    · refine ⟨true, ?_, by simp [h2]⟩
      refine first_boots_of mem hfirst ?_
      have hrow1 : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s1.rows i = ok o := fun i => by
        obtain ⟨o, _, hrowAt⟩ := hRows.law.agree s1.rows i; exact ⟨o, hrowAt.row⟩
      have capable : c.boot = .Acquiring := Result.ok_injective (hs.boot.1.symm.trans h4)
      obtain ⟨cb, hcb, hcbv⟩ := boots_spec mem .Acquiring
        ({ s1 with chosen := core.num.Usize.MAX } : Udp X M P R AD) (hs.bootstrapMode.trans capable) m n hs.count hrow1
      rw [← UdpLayerMemory.with_boot mem h4, hcb, hcbv.2 ⟨by simp [h3, acquiringOf], h5⟩]
  have hemit : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
      mem s1 now out = ok (s2, bcs.out2) := by
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
    have hlenout : Slice.len out = hd.len := UScalar.eq_of_val_eq (by rw [slice_len_val, hout])
    rw [hch]
    cases hremote : m.remote <;> cases haddr : addrR <;>
      simp only [hremote, haddr, UdpEffect.udp_addresses_v4, UdpEffect.udp_addresses_v6,
        UdpEffect.udp_addresses_v4_v6, UdpEffect.udp_addresses_v6_v4, bind_ok, Result.ok.injEq, Option.some.injEq] at hx <;>
      try contradiction
    all_goals simp [s2, lift, hfb, hloc, hrm, hfr, hadd, hlenout, hent, hx, hbegin, hd_ok, hs2', hcopy, hseal,
      UdpQueue.pop_front_eq_pop _ _ _ _ _ hne, hpop, ht1, hremote, haddr, wait]
  have hout2_len : bcs.out2.length = hd.len.val := by
    show bcs.out2.val.length = _
    rw [← octs_length, hout2_eq, Udp.layout_eq, List.length_append, Udp.length_headerBytes, hdlen_eq]
    rfl
  have waitFrame : wait = if req.destination.isV4 then sock.wait_v6 else .None := by
    rw [← hsendOf.destination]
    dsimp only [wait]
    cases m.remote <;> rfl
  exact ⟨_, bcs.out2,
      { returns := hemit,
        after := ⟨req, rep, ipO,
          { q with host := { q.host with sent := q.host.sent + 1 }, sending := pre ++ post },
                { length := hout2_len,
                  factual := by show sendFactsOf c q.host.ports q.host.bootstrap req = facts.sendFacts _ _ _; rw [hsendFacts],
                  step := (Udp.Host.runStep_send_iff.mpr { held := ⟨pre, post, hsplit, rfl⟩, step := ⟨hallow, rfl⟩, errors := rfl, ephemeral_binds := rfl }),
                  below := rfl,
                  above := rfl,
                  up := rfl,
                  down := .cons (hdown bcs.out2.val rfl) .nil,
                  sim := hsim2,
                  shrinks := by rw [hsplit]; simp },
          ⟨at', sock, { sock with tx := q', wait_v6 := wait }, remaining, pre, post,
            hatn, hsock, (hRows.law.write s1.rows at' sock back hrm _).rows, waitFrame, head, hsplit, rfl, afterRows⟩⟩ }⟩

theorem emit_sim
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s1 : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} {hd : fictionet_core.layer.Header Rd}
    (hs : Sim mem c s1 q ups n) (hready : Ready mem s1 n hd)
    (now : U64) (out : Slice U8) (hout : out.length = hd.len.val)
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c) :
    ∃ s2 out', Returns (Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem s1 now out) (s2, out')
      (∃ ev q2, EmitStep mem facts q hd out' c s2 ups n ev q2) := by
  obtain ⟨g, view⟩ := hs.rows
  obtain ⟨next, encoded, result⟩ :=
    emit_sim_from_rows mem hRows hs hready view now out hout facts hsendFacts
  obtain ⟨request, source, packet, after, emit, _⟩ := result.after
  exact ⟨next, encoded, result.returns, .send _ request source packet, after, emit⟩

end UdpLayerSim
