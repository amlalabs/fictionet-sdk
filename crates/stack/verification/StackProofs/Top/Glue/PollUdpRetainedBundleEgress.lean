import StackProofs.Top.Glue.PollUdpRetainedBundlePrepare
import UdpLayer.Step.Emit
import UdpLayer.Step.Unsent
import UdpLayer.Step.Deferred
import UdpLayer.Lemmas.Rfc.Copy
import LayerDeferred

/-! Native UDP `emit`, `unsent`, `deferred`, and the complete `MeetsRfc.prepare`
clause on `RetainedUdpBundleState` / `RetainedUdpBundleRel` over
`retainedUdpForm`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedEgress

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpLayer" mem =>
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal mem

private abbrev uRowsEg (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `Layer.emit` on a prepared `RetainedUdpBundleState`, emitting
`.retainedSend` over `retainedUdpForm`. -/
theorem RetainedUdpBundleState.emit {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsEg mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s1 : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {hd : fictionet_core.layer.Header Rd}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s1 l h q tagged)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (hReady : RetainedReady mem s1 n hd)
    (now : U64) (out : Slice U8) (hout : out.length = hd.len.val) :
    ∃ s2 out' es q' tagged',
      (UdpLayer mem).emit s1 now out = ok (s2, out') ∧
      out'.length = hd.len.val ∧
      RetainedUdpBundleState mem c₀ facts₀ n s2 (l ++ es) (h ++ [.down (.unit hd.requested out'.val)]) q' tagged' ∧
      q'.res.pending.length < q.res.pending.length ∧
      q'.live = q.live ∧
      Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q' ∧ ∀ e ∈ es, e.SizeFirst := by
  let c := cfgWithLive c₀ q.live
  let fLive := effectiveConfigFacts facts₀ c₀ q.live
  have hSf : fLive.sendFacts = sendFactsOf c := effectiveConfigFacts_sendFacts q.live hSendFacts
  obtain ⟨hse, at', sock, met, pay, m, rest, addrR, initializing, hch, hatn, hsock, hv, hfam, hadd, hrq,
    -, hcase⟩ := hReady.ready
  obtain ⟨o', back, acc⟩ := rows.law.agree s1.rows at'
  obtain rfl := Library.ok_inj (acc.row.symm.trans hsock)
  obtain ⟨qPop, hpop, hv'⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst hv
  obtain ⟨t1, ht1, _⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by have := n.hBounds; scalar_tac))
  have hne : sock.tx.len ≠ 0#usize := fun h0 => by have := hv.len; rw [h0] at this; simp at this
  have hfr := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hv
  have href := refuse_spec mem s1 at' sock back acc.row_mut qPop hpop
  obtain ⟨earlier, packet, later, m2, pay2, hSplit, hNoEarlier, hHR, hFront2, hSend2, hBnd2, bodyRef, _⟩ :=
    st.body.pop_at_row rows hatn hsock hne href none s1.send_error_at (q.res.udp.host.sent + 1) [] rfl
      (Nat.zero_le _)
  rw [hfr] at hFront2; obtain rfl := Option.some.inj (Library.ok_inj hFront2)
  obtain ⟨hEndF, A, sp, hsd⟩ :=
    prepared_sendable_ipSend st.body hReady hch hsock hv hfam hadd hrq hcase hSend2 hBnd2
  obtain ⟨ob, hEnt, hsp', _, _, _, _⟩ := hSend2.outbound
  have hsp_eq : ob.srcPort = sp := UScalar.eq_of_val_eq (by
    have := hsd.src_port; simp [committedReq, hSend2.reported] at this; omega)
  subst hsp_eq
  have hst' : sock.tx.start.val < met.length := hv.start
  have h0 := hv.slots 0 (by simp)
  rw [Nat.add_zero, Nat.mod_eq_of_lt hst', List.getElem?_eq_getElem hst', Option.some.injEq] at h0
  have hfit_pay : m.offset.val + m.len.val ≤ pay.length :=
    UdpRing.layout_bounds hv.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
  have hdata_pay : octs (octetsOf pay.val m) = packet.request.data := by
    obtain ⟨es0, met0, pay0, hTx0⟩ := (st.body.fifo at' sock hatn hsock).tx
    obtain ⟨rfl, _, rfl⟩ := view_det hv hTx0.view
    have hHead : pendingAtRow at' tagged = packet :: pendingAtRow at' later := by
      rw [hSplit]; simp only [pendingAtRow, List.filterMap_append, List.filterMap_cons, ↓reduceIte]
      change pendingAtRow at' earlier ++ packet :: pendingAtRow at' later = _; rw [hNoEarlier]; rfl
    rw [hHead] at hTx0
    cases hTx0.sends with | cons hs0 _ => exact hs0.data
  have hHv : HEADER.val = 8 := UdpLayerSend.header_val
  have hdatalen : ((pay.val.drop m.offset.val).take m.len.val).length = m.len.val := by
    have hfit' : m.offset.val + m.len.val ≤ pay.val.length := hfit_pay
    simp only [List.length_take, List.length_drop]; omega
  have hdlen_eq : hd.len.val = 8 + packet.request.data.length := by
    simpa [committedReq, hSend2.reported] using hsd.len
  have hdlen_m : hd.len.val = 8 + m.len.val := by
    rw [hdlen_eq, ← hdata_pay, octs_length, octetsOf]; exact congrArg (8 + ·) hdatalen
  obtain ⟨d, hd_ok, hdv⟩ := front_data_spec mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx met pay hv.hmeta hv.hpay
    hne hst' (by rw [h0]; exact hfit_pay) (by rw [h0]; simp [UdpQueue.options_eq, UdpQueue.optionsOf, hEnt])
  rw [h0] at hdv
  have hdl : d.length = m.len.val := by show d.val.length = _; rw [hdv]; exact hdatalen
  have hAc : SameIp addrR m.remote ({ addrs := A } : Udp.SendCtx).checksumAddrs := by
    rw [checksumAddrs_eq]; exact hsd.same_ip
  obtain ⟨x, hx, hsame⟩ := udp_addresses_spec addrR m.remote _ hAc
  rw [checksumAddrs_eq] at hsame
  have hsmall : m.len.val + 8 ≤ Udp.maxLength := by
    obtain ⟨b2, hb2, hb2v⟩ := fits_family_ok m.remote m.len s1.size4_max s1.size6_max
    rw [hfam, Result.ok.injEq] at hb2; exact hb2v hb2.symm
  obtain ⟨bcs, hbcs⟩ := begin_copy_seal_rfc x A hsame ob.srcPort m.port hd.len d out (by omega) hout
    (by simp only [Udp.maxLength] at hsmall; omega)
  have hout2_lay := hbcs.octets
  rw [hdv] at hout2_lay
  have hout2_eq : octs bcs.out2.val = Udp.layout ⟨packet.request.srcPort, packet.request.dstPort, packet.request.data⟩
      (Udp.transmittedChecksum (Udp.computedChecksum A
        (Udp.layout ⟨packet.request.srcPort, packet.request.dstPort, packet.request.data⟩ 0))) := by
    have hdgram : (⟨ob.srcPort.val, m.port.val, octs ((pay.val.drop m.offset.val).take m.len.val)⟩ :
        Udp.Datagram) = ⟨packet.request.srcPort, packet.request.dstPort, packet.request.data⟩ := by
      rw [hsp', hSend2.dst_port]; exact congrArg (Udp.Datagram.mk _ _) hdata_pay
    rw [hout2_lay]
    simp only [List.getElem_cons_zero]
    rw [hdgram]
  obtain ⟨ipO, hAllowComm, -, hDown⟩ := hsd.sends (octs bcs.out2.val) (by simpa [committedReq, hSend2.reported] using hout2_eq)
  have hAllow : RetainedSendAllowed (sendFactsOf c q.res.udp.host.ports q.res.udp.host.bootstrap packet.request)
      packet.taken (.sent ipO (some (toAddress m.local))) := by
    have sameFacts :
        sendFactsOf c q.res.udp.host.ports q.res.udp.host.bootstrap
          (committedReq packet.request packet.taken.source) =
        sendFactsOf c q.res.udp.host.ports q.res.udp.host.bootstrap packet.request := by
      rw [hSend2.reported]
      rfl
    unfold RetainedSendAllowed
    rw [hEndF]
    rw [sameFacts] at hAllowComm
    exact hAllowComm
  have hWaitNone : (match m.remote with | .V4 _ => sock.wait_v6 | .V6 _ => WaitV6.None) = WaitV6.None := by
    cases hrem : m.remote with
    | V6 _ => rfl
    | V4 _ =>
      have hv4 : packet.request.destination.isV4 = true := by rw [← hSend2.destination, hrem]; rfl
      have hIn : packet ∈ q.res.pending := by
        rw [← st.body.queueMap, hSplit, List.map_append, List.map_cons]
        exact List.mem_append_right _ List.mem_cons_self
      have hRdy : packet.resolution = .ready := ipv4SendsReady_of_retained_run st.run packet hIn hv4
      rw [hRdy] at hHR
      generalize hWait : sock.wait_v6 = wait at hHR ⊢
      cases hHR
      rfl
  let s2 : UdpState :=
    { s1 with rows := back (some { sock with tx := qPop, wait_v6 := .None }), turn := t1, chosen := core.num.Usize.MAX }
  have hfirst : Udp.first mem ({ s1 with chosen := core.num.Usize.MAX } : UdpState) at' = ok (some m) :=
    (first_effect mem _ _ _).mpr (.socket hsock hfr)
  obtain ⟨bt, hfb, hloc⟩ : ∃ bt, Udp.first_boots mem ({ s1 with chosen := core.num.Usize.MAX } : UdpState) at' = ok bt ∧
      (if bt then ok m.local else resolved m.local s1.source4 s1.source6) = ok addrR := by
    rcases hcase with ⟨-, h2, h3⟩ | ⟨-, h2, h3, h4, h5⟩
    · refine ⟨false, ?_, by simpa using h3⟩
      unfold Udp.first_boots; rw [hfirst]; simp only [bind_ok]
      apply boots_false_of
      rw [← UdpLayerMemory.with_boot mem st.body.boot.mode,
        unspecified_source_spec mem c.boot m _ st.body.bootstrapMode, h2 c.boot st.body.boot.mode]
    · refine ⟨true, ?_, by simp [h2]⟩
      unfold Udp.first_boots; rw [hfirst]; simp only [bind_ok]
      have hrow1 : ∀ i, ∃ o, (uRowsEg mem).row s1.rows i = ok o := fun i =>
        let ⟨o, _, acc1⟩ := rows.law.agree s1.rows i; ⟨o, acc1.row⟩
      have capable : c.boot = .Acquiring := Result.ok_injective (st.body.boot.mode.symm.trans h4)
      obtain ⟨cb, hcb, hcbv⟩ := boots_spec mem .Acquiring
        ({ s1 with chosen := core.num.Usize.MAX } : UdpState) (st.body.bootstrapMode.trans capable) m n st.body.count hrow1
      rw [← UdpLayerMemory.with_boot mem h4, hcb, hcbv.2 ⟨by simp [h3, acquiringOf], h5⟩]
  have hemit : (UdpLayer mem).emit s1 now out = ok (s2, bcs.out2) := by
    simp only [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit]
    have hlenout : Slice.len out = hd.len := UScalar.eq_of_val_eq (by rw [slice_len_val, hout])
    rw [hch]
    cases hremote : m.remote <;> cases haddr : addrR <;>
      simp only [hremote, haddr, udp_addresses, Result.ok.injEq, Option.some.injEq] at hx <;>
      try contradiction
    all_goals
      have hw : (match m.remote with | .V4 _ => sock.wait_v6 | .V6 _ => WaitV6.None) = .None := hWaitNone
      rw [hremote] at hw
      simp [s2, lift, hfb, hloc, acc.row_mut, hfr, hadd, hlenout, hEnt, hx, hbcs.begin_ok, hd_ok,
        hbcs.tail_ok, hbcs.copy_ok, hbcs.seal_ok, UdpQueue.pop_front_eq_pop _ _ _ _ _ hne, hpop, ht1,
        hremote, haddr, hw]
  have hout2_len : bcs.out2.length = hd.len.val := by
    show bcs.out2.val.length = _
    rw [← octs_length, hout2_eq, Udp.layout_eq, List.length_append, Udp.length_headerBytes, hdlen_eq]; rfl
  let tagged' := earlier ++ later
  let sf := sendFactsOf c q.res.udp.host.ports q.res.udp.host.bootstrap packet.request
  let ev : RetainedUdpEvent := .retainedSend sf packet.request (toAddress m.local) ipO
  let qRes' : Udp.Host.RunWithResolution :=
    { udp := { q.res.udp with
        host := { q.res.udp.host with sent := q.res.udp.host.sent + 1 }
        sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken
        errors := [] }
      pending := tagged'.map Prod.snd }
  let q' : RunWithConfig := { res := qRes', live := q.live }
  have hErrsNil : q.res.udp.errors = [] := by rw [st.body.errs, hse]
  have hNotFailed : packet.resolution.isFailed = false := by
    have hIn : packet ∈ q.res.pending := by
      rw [← st.body.queueMap, hSplit, List.map_append, List.map_cons]
      exact List.mem_append_right _ List.mem_cons_self
    exact st.slotSound hErrsNil packet hIn
  have hUdpEq : qRes'.udp = { q.res.udp with
      host := { q.res.udp.host with sent := q.res.udp.host.sent + 1 }
      sending := (earlier.map Prod.snd ++ later.map Prod.snd).map Udp.Host.PendingSend.taken } := by
    dsimp only [qRes', tagged']
    rw [List.map_append, ← hErrsNil]
  have hStep : RetainedUdpEvent.step facts₀ c₀ q ev q' :=
    ⟨rfl, st.body.agrees, rfl, (by rw [hSf]), earlier.map Prod.snd, packet, later.map Prod.snd,
      (by rw [← st.body.queueMap, hSplit, List.map_append, List.map_cons]),
      congrArg (fun source => (packet.request, source)) hSend2.reported,
      hEndF, hNotFailed, hAllow, (by simp [q', qRes', tagged']), hUdpEq⟩
  have hRun' := Rfc.Runs.snoc st.run hStep
  have hKept' : Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ [ev])
      (h ++ [.down (.unit hd.requested bcs.out2.val)]) :=
    kept_append_retained_events st.kept ⟨q', hRun'⟩ rfl rfl .nil
      (.cons ((udpReading_down_iff (.unit hd.requested bcs.out2.val) (.send ipO)).2 (hDown bcs.out2.val rfl)) .nil)
  have hS2Eq : s2 = { s1 with
      rows := back (some { sock with tx := qPop, wait_v6 := .None })
      send_error := none
      turn := t1
      chosen := core.num.Usize.MAX } := by
    simp only [s2, hse]
  have body2 : RetainedUdpNormalBody mem c s2 qRes'
      (ups (projectUdpHistory (h ++ [.down (.unit hd.requested bcs.out2.val)]))) n tagged' := by
    rw [hS2Eq]
    exact bodyRef.with_turn_chosen.with_ups fun hd' => by
      rw [projectUdpHistory_append, ups_append]
      change handlePort (ups (projectUdpHistory h) ++ []) _ = _
      rw [List.append_nil]
  have hSound' : qRes'.ReportSlotSound := fun _ p hp => by
    have hIn : p ∈ q.res.pending := by
      rw [← st.body.queueMap, hSplit, List.map_append, List.map_cons]
      rw [show qRes'.pending = earlier.map Prod.snd ++ later.map Prod.snd by simp [qRes', tagged']] at hp
      rcases List.mem_append.mp hp with hL | hR
      · exact List.mem_append_left _ hL
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)
    exact st.slotSound hErrsNil p hIn
  refine ⟨s2, bcs.out2, [ev], q', tagged', hemit, hout2_len,
    ⟨hRun', hKept', body2, hSound'⟩, ?_, rfl, RetainedUdpEvent.went_one hStep trivial⟩
  rw [← st.body.queueMap, hSplit]; simp [q', qRes', tagged']

/-- `Layer.unsent` on a prepared `RetainedUdpBundleState`, recording the IP
error and emitting `[.retainedSend, .takeError]` over `retainedUdpForm`. -/
theorem RetainedUdpBundleState.unsent {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsEg mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s1 : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {hd : fictionet_core.layer.Header Rd}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s1 l h q tagged)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (hReady : RetainedReady mem s1 n hd) (now : U64) (f : Nr) :
    ∃ s2 es q' tagged',
      (UdpLayer mem).unsent s1 now f = ok s2 ∧
      RetainedUdpBundleState mem c₀ facts₀ n s2 (l ++ es)
        (h ++ [.down (.request hd.requested), .unsent f]) q' tagged' ∧
      q'.res.pending.length < q.res.pending.length ∧
      q'.live = q.live ∧
      Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q' ∧ ∀ e ∈ es, e.SizeFirst := by
  let c := cfgWithLive c₀ q.live
  let fLive := effectiveConfigFacts facts₀ c₀ q.live
  have hSf : fLive.sendFacts = sendFactsOf c := effectiveConfigFacts_sendFacts q.live hSendFacts
  obtain ⟨hse, at', sock, met, pay, m, rest, addrR, initializing, hch, hatn, hsock, hv, hfam, hadd, hrq,
    -, hcase⟩ := hReady.ready
  obtain ⟨o', back, acc⟩ := rows.law.agree s1.rows at'
  obtain rfl := Library.ok_inj (acc.row.symm.trans hsock)
  obtain ⟨qPop, hpop, _⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst hv
  obtain ⟨t1, ht1, _⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by have := n.hBounds; scalar_tac))
  have hne : sock.tx.len ≠ 0#usize := fun h0 => by have := hv.len; rw [h0] at this; simp at this
  have hfr := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hv
  have href := refuse_spec mem s1 at' sock back acc.row_mut qPop hpop
  obtain ⟨earlier, packet, later, m2, pay2, hSplit, _, _, hFront2, hSend2, hBnd2, bodyRef, _⟩ :=
    st.body.pop_at_row rows hatn hsock hne href (some f) at' (q.res.udp.host.sent + 1)
      [ipSendRefusalOf f] rfl (by simp)
  rw [hfr] at hFront2; obtain rfl := Option.some.inj (Library.ok_inj hFront2)
  obtain ⟨hEndF, A, sp, hsd⟩ :=
    prepared_sendable_ipSend st.body hReady hch hsock hv hfam hadd hrq hcase hSend2 hBnd2
  let outBytes : Udp.Bytes := Udp.layout ⟨packet.request.srcPort, packet.request.dstPort, packet.request.data⟩
    (Udp.transmittedChecksum (Udp.computedChecksum A
      (Udp.layout ⟨packet.request.srcPort, packet.request.dstPort, packet.request.data⟩ 0)))
  obtain ⟨ipO, hAllowComm, hDownReq, -⟩ := hsd.sends outBytes (by simp [outBytes, committedReq, hSend2.reported])
  have hAllow : RetainedSendAllowed (sendFactsOf c q.res.udp.host.ports q.res.udp.host.bootstrap packet.request)
      packet.taken (.sent ipO (some (toAddress m.local))) := by
    have sameFacts :
        sendFactsOf c q.res.udp.host.ports q.res.udp.host.bootstrap
          (committedReq packet.request packet.taken.source) =
        sendFactsOf c q.res.udp.host.ports q.res.udp.host.bootstrap packet.request := by
      rw [hSend2.reported]
      rfl
    unfold RetainedSendAllowed
    rw [hEndF]
    rw [sameFacts] at hAllowComm
    exact hAllowComm
  let s2 : UdpState :=
    { s1 with
      rows := back (some { sock with tx := qPop, wait_v6 := .None })
      turn := t1
      chosen := core.num.Usize.MAX
      send_error := some f
      send_error_at := at' }
  have hrefC := refuse_spec mem ({ s1 with chosen := core.num.Usize.MAX } : UdpState) at' sock back acc.row_mut qPop hpop
  have hunsent : (UdpLayer mem).unsent s1 now f = ok s2 := by
    simp only [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent]
    rw [hch]; simp [s2, hrefC, ht1]
  let tagged' := earlier ++ later
  let sf := sendFactsOf c q.res.udp.host.ports q.res.udp.host.bootstrap packet.request
  let ev1 : RetainedUdpEvent := .retainedSend sf packet.request (toAddress m.local) ipO
  let ev2 : RetainedUdpEvent := .configured (.pull (.base (.ordinary (.takeError (ipSendRefusalOf f)))))
  let qMidRes : Udp.Host.RunWithResolution :=
    { udp := { q.res.udp with
        host := { q.res.udp.host with sent := q.res.udp.host.sent + 1 }
        sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken }
      pending := tagged'.map Prod.snd }
  let qRes' : Udp.Host.RunWithResolution :=
    { udp := { qMidRes.udp with errors := [ipSendRefusalOf f] }
      pending := tagged'.map Prod.snd }
  let qMid : RunWithConfig := { res := qMidRes, live := q.live }
  let q' : RunWithConfig := { res := qRes', live := q.live }
  have hErrsNil : q.res.udp.errors = [] := by rw [st.body.errs, hse]
  have hNotFailed : packet.resolution.isFailed = false := by
    have hIn : packet ∈ q.res.pending := by
      rw [← st.body.queueMap, hSplit, List.map_append, List.map_cons]
      exact List.mem_append_right _ List.mem_cons_self
    exact st.slotSound hErrsNil packet hIn
  have hStep1 : RetainedUdpEvent.step facts₀ c₀ q ev1 qMid :=
    ⟨rfl, st.body.agrees, rfl, (by rw [hSf]), earlier.map Prod.snd, packet, later.map Prod.snd,
      (by rw [← st.body.queueMap, hSplit, List.map_append, List.map_cons]),
      congrArg (fun source => (packet.request, source)) hSend2.reported,
      hEndF, hNotFailed, hAllow, (by simp [qMid, qMidRes, tagged']),
      (by simp [qMid, qMidRes, tagged'])⟩
  have takeError : Udp.Host.RunAtTakeError qMidRes.udp (ipSendRefusalOf f) qRes'.udp := by
    refine ⟨?_, rfl, rfl, ?_, rfl⟩
    · change q.res.udp.errors.length < q.res.udp.host.sent + 1
      rw [hErrsNil]
      simp
    · change [ipSendRefusalOf f] = q.res.udp.errors ++ _
      rw [hErrsNil]
      rfl
  have hStep2 : RetainedUdpEvent.step facts₀ c₀ qMid ev2 q' :=
    ⟨rfl, rfl, rfl, trivial, Udp.Host.runStep_takeError_iff.mpr takeError, rfl⟩
  have hRun' : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (l ++ [ev1, ev2]) q' := by
    simpa only [List.append_assoc, List.singleton_append] using Rfc.Runs.snoc (Rfc.Runs.snoc st.run hStep1) hStep2
  have hKept' : Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ [ev1, ev2])
      (h ++ [.down (.request hd.requested), .unsent f]) :=
    kept_append_retained_events st.kept ⟨q', hRun'⟩
      (by
        change [Sum.inl (belowOf (.never f))] =
          [Sum.inl (Udp.Host.udpReading.below (downs (h ++ [.down (.request hd.requested)])) (.never f))]
        rw [udpReading_below_eq])
      rfl .nil
      (.cons ((udpReading_down_iff (.request hd.requested) (.send ipO)).2 hDownReq) .nil)
  have body2 : RetainedUdpNormalBody mem c s2 qRes'
      (ups (projectUdpHistory (h ++ [.down (.request hd.requested), .unsent f]))) n tagged' :=
    bodyRef.with_turn_chosen.with_ups fun hd' => by
      rw [projectUdpHistory_append, ups_append]
      change handlePort (ups (projectUdpHistory h) ++ []) _ = _
      rw [List.append_nil]
  have hSound' : qRes'.ReportSlotSound := fun hEmp => by cases hEmp
  refine ⟨s2, [ev1, ev2], q', tagged', hunsent,
    ⟨hRun', hKept', body2, hSound'⟩, ?_, rfl,
    RetainedUdpEvent.went_append (RetainedUdpEvent.went_one hStep1 trivial) (RetainedUdpEvent.went_one hStep2 trivial)⟩
  rw [← st.body.queueMap, hSplit]; simp [q', qRes', tagged']

/-- `Layer.deferred` on `RetainedUdpBundleState`: marks the chosen socket
deferred at `now` and advances `turn`, logging zero RFC events. -/
theorem RetainedUdpBundleState.deferred {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsEg mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged) (now : U64) :
    ∃ s',
      (UdpLayer mem).deferred s now = ok s' ∧
      RetainedUdpBundleState mem c₀ facts₀ n s' l (h ++ [.deferred (callTime now)]) q tagged ∧
      DeferredMarks mem s now n s' := by
  let c := cfgWithLive c₀ q.live
  have hUpsSame : ∀ i, handlePort (ups (projectUdpHistory (h ++ [.deferred (callTime now)]))) i =
      handlePort (ups (projectUdpHistory h)) i := fun i => by
    rw [projectUdpHistory_append, ups_append]
    change handlePort (ups (projectUdpHistory h) ++ []) _ = _
    rw [List.append_nil]
  have hKept' : Kept (retainedUdpForm facts₀ c₀) udpPullReading l (h ++ [.deferred (callTime now)]) := by
    have allowed : (retainedUdpForm facts₀ c₀).Allowed (l ++ []) := by simpa only [List.append_nil] using st.kept.allowed
    simpa only [List.append_nil] using
      kept_append_retained_events (step := [.deferred (callTime now)]) (events := []) st.kept allowed rfl rfl .nil .nil
  have finish : ∀ (s' : UdpState),
      (UdpLayer mem).deferred s now = ok s' →
      s'.send_error = s.send_error → s'.send_error_at = s.send_error_at →
      RetainedUdpNormalBody mem c s' q.res (ups (projectUdpHistory h)) n tagged →
      DeferredMarks mem s now n s' →
      ∃ s'', (UdpLayer mem).deferred s now = ok s'' ∧
        RetainedUdpBundleState mem c₀ facts₀ n s'' l (h ++ [.deferred (callTime now)]) q tagged ∧
        DeferredMarks mem s now n s'' :=
    fun s' hDef hSe hSea b' hDm =>
      ⟨s', hDef, ⟨st.run, hKept', b'.with_ups hUpsSame, st.slotSound⟩, hDm⟩
  by_cases hcond : ((s.chosen < n) && (now < core.num.U64.MAX)) = true
  · have hlt : s.chosen.val < n.val := (Bool.and_eq_true _ _ |>.mp hcond).1 |> decide_eq_true_eq.mp
    obtain ⟨next, hnext, _⟩ := usize_succ s.chosen n hlt
    obtain ⟨o, back, acc⟩ := rows.law.agree s.rows s.chosen
    rcases o with _ | sock
    · have hback := rows.none_back s.rows s.chosen back acc.row_mut
      let s' : UdpState := { s with turn := if next < n then next else 0#usize, chosen := core.num.Usize.MAX, deferred_at := now }
      refine finish s' ?_ rfl rfl (by cases st.body; constructor <;> assumption)
        (fun _ _ => ⟨rfl, fun _ _ => rfl, fun sk h0 => by rw [acc.row] at h0; cases Library.ok_inj h0⟩)
      simp only [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred, Udp.deferred_chosen, st.body.count, bind_ok, hcond, ↓reduceIte, acc.row_mut, hnext]
      by_cases hnl : next < n <;> simp [s', hnl, hback]
    · let sock1 : Socket U P := { sock with deferred := true }
      have hwrit := rows.law.write s.rows s.chosen sock back acc.row_mut sock1
      have hSlots' := (udpSlotCount_row_mut (uRowsEg mem) rows (s1 := sock1) st.body.count acc.row acc.row_mut).trans st.body.slots
      let s' : UdpState :=
        { s with
          rows := back (some sock1)
          turn := if next < n then next else 0#usize
          chosen := core.num.Usize.MAX
          deferred_at := now }
      have b' : RetainedUdpNormalBody mem c s' q.res (ups (projectUdpHistory h)) n tagged :=
        { config := st.body.config, bootstrapMode := st.body.bootstrapMode, ephemeral := st.body.ephemeral,
          count := hwrit.count.trans st.body.count, slots := hSlots',
          ports := fun p => by
            rw [st.body.ports p]; constructor
            · rintro ⟨i, s0, hb, rfl⟩
              by_cases e : i = s.chosen
              · subst e; obtain rfl := Option.some.inj (Library.ok_inj (hb.row.symm.trans acc.row))
                exact ⟨s.chosen, sock1, ⟨hb.lt, by rw [hwrit.rows, ite_eq_left rfl], hb.bound⟩, rfl⟩
              · exact ⟨i, s0, ⟨hb.lt, by rw [hwrit.rows, ite_eq_right e]; exact hb.row, hb.bound⟩, rfl⟩
            · rintro ⟨i, sk, hb, rfl⟩
              have hri := hb.row; rw [hwrit.rows] at hri
              by_cases e : i = s.chosen
              · subst e; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hri; subst sk
                exact ⟨s.chosen, sock, ⟨hb.lt, acc.row, hb.bound⟩, rfl⟩
              · rw [ite_eq_right e] at hri; exact ⟨i, sk, ⟨hb.lt, hri, hb.bound⟩, rfl⟩
          nodup := st.body.nodup,
          apart := fun i j si sj hi hj hRi hRj hPi hPj hNe => by
            rw [hwrit.rows] at hRi hRj
            by_cases ei : i = s.chosen <;> by_cases ej : j = s.chosen
            · exact (hNe (ei.trans ej.symm)).elim
            · subst ei; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hRi; subst si
              rw [ite_eq_right ej] at hRj; exact st.body.apart s.chosen j sock sj hi hj acc.row hRj hPi hPj hNe
            · subst ej; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hRj; subst sj
              rw [ite_eq_right ei] at hRi; exact st.body.apart i s.chosen si sock hi hj hRi acc.row hPi hPj hNe
            · rw [ite_eq_right ei] at hRi; rw [ite_eq_right ej] at hRj
              exact st.body.apart i j si sj hi hj hRi hRj hPi hPj hNe
          heldPorts := st.body.heldPorts, errs := st.body.errs, sentBound := st.body.sentBound,
          perm := st.body.perm, far := st.body.far,
          boot := ⟨st.body.boot.mode, fun p => by
              rw [st.body.boot.ports p]; constructor
              · rintro ⟨i, s0, hb, rfl⟩
                by_cases e : i = s.chosen
                · subst e; obtain rfl := Option.some.inj (Library.ok_inj (hb.row.symm.trans acc.row))
                  exact ⟨s.chosen, sock1, ⟨hb.lt, by rw [hwrit.rows, ite_eq_left rfl], hb.bound, hb.acquiring, hb.boot⟩, rfl⟩
                · exact ⟨i, s0, ⟨hb.lt, by rw [hwrit.rows, ite_eq_right e]; exact hb.row, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩
              · rintro ⟨i, sk, hb, rfl⟩
                have hri := hb.row; rw [hwrit.rows] at hri
                by_cases e : i = s.chosen
                · subst e; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hri; subst sk
                  exact ⟨s.chosen, sock, ⟨hb.lt, acc.row, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩
                · rw [ite_eq_right e] at hri; exact ⟨i, sk, ⟨hb.lt, hri, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩,
            fun i sk hi hR hAcq => by
              rw [hwrit.rows] at hR
              by_cases e : i = s.chosen
              · subst e; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hR; subst sk
                have acquiring := st.body.boot.acquiring s.chosen sock hi acc.row hAcq
                exact ⟨acquiring.port_ne, acquiring.address, acquiring.remote⟩
              · rw [ite_eq_right e] at hR; exact st.body.boot.acquiring i sk hi hR hAcq⟩,
          agrees := st.body.agrees, queueMap := st.body.queueMap,
          heads := fun i sk hi hR hNe => by
            rw [hwrit.rows] at hR
            by_cases e : i = s.chosen
            · subst e; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hR; subst sk
              exact st.body.heads s.chosen sock hi acc.row hNe
            · rw [ite_eq_right e] at hR; exact st.body.heads i sk hi hR hNe
          emptyRow := fun i hi hN => by
            rw [hwrit.rows] at hN
            by_cases e : i = s.chosen
            · subst e; simp only [↓reduceIte, ok.injEq] at hN; cases hN
            · rw [ite_eq_right e] at hN; exact st.body.emptyRow i hi hN
          fifo := fun i sk hi hR => by
            rw [hwrit.rows] at hR
            by_cases e : i = s.chosen
            · subst e; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hR; subst sk
              have r0 := st.body.fifo s.chosen sock hi acc.row
              obtain ⟨esR, metR, payR, hRxR⟩ := r0.rx
              exact ⟨r0.handle, ⟨esR, metR, payR, ⟨hRxR.view, hRxR.cap, hRxR.datagrams, hRxR.unbound, hRxR.held⟩⟩, r0.tx⟩
            · rw [ite_eq_right e] at hR; exact st.body.fifo i sk hi hR
          tailsReady := st.body.tailsReady,
          tagPresent := fun e he => by
            obtain ⟨hi, sk, hR⟩ := st.body.tagPresent e he
            refine ⟨hi, ?_⟩
            by_cases hE : e.1 = s.chosen
            · exact ⟨sock1, by rw [hwrit.rows, ite_eq_left hE]⟩
            · exact ⟨sk, by rw [hwrit.rows, ite_eq_right hE]; exact hR⟩
          emptyReady := fun i sk hi hR h0 => by
            rw [hwrit.rows] at hR
            by_cases e : i = s.chosen
            · subst e; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hR; subst sk
              exact st.body.emptyReady s.chosen sock hi acc.row h0
            · rw [ite_eq_right e] at hR; exact st.body.emptyReady i sk hi hR h0 }
      refine finish s' ?_ rfl rfl b' (fun _ _ => ⟨rfl, fun i hi => by rw [hwrit.rows, ite_eq_right hi],
        fun sk h0 => by rw [acc.row] at h0; obtain rfl := Option.some.inj (Library.ok_inj h0); rw [hwrit.rows, ite_eq_left rfl]⟩)
      simp only [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred, Udp.deferred_chosen, st.body.count, bind_ok, hcond, ↓reduceIte, acc.row_mut, hnext]
      by_cases hnl : next < n <;> simp [s', sock1, hnl]
  · refine finish { s with chosen := core.num.Usize.MAX } ?_ rfl rfl st.body.with_chosen (fun hlt hnow => by
      exfalso; apply hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hlt, by simpa [core.num.U64.MAX, U64.max_eq, U64.rMax] using hnow⟩)
    simp only [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred, Udp.deferred_chosen, st.body.count, bind_ok, hcond, Bool.false_eq_true, ↓reduceIte]

end RetainedEgress

#print axioms RetainedUdpBundleState.emit
#print axioms RetainedUdpBundleState.unsent
#print axioms RetainedUdpBundleState.deferred

end StackGlue.Poll
