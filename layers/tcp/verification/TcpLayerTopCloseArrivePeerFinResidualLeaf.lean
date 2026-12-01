import TcpLayerTopCloseArrivePeerFinInputs
import TcpLayerTopCloseArriveLastSend
import TcpLayerTopCloseArriveClosingGoRest
import TcpLayerTopCloseArriveClosingGoReplies
import TcpLayerTopCloseArriveClosingGoTimers
import TcpLayerTopDataGeneralGoProcAlive
import TcpLayerTopDataGeneralGoAdvRtt
import TcpLayerTopDataGeneralGoAdvRow
import TcpLayerTopDataGeneralGoSameAck
import TcpLayerTopDataGeneralGoSameAckFieldsWalk
import TcpLayerTopDataGeneralGoSameAckFieldsCut
import TcpLayerTopDataGeneralGoAdvEcn
import TcpLayerTopDataGeneralGoAdvTailFields
import TcpLayerTopDataArriveQuietResidual
import TcpLayerTopDataGeneralGoProcAnswer
import TcpLayerTopHandshakeSynRecvGoCong
import TcpLayerTopOpenGoTail
import TcpLayerTopDataGeneralGoSameAckEntry
import TcpLayerTopCloseArrivePeerFinQueue
import TcpLayerTopCloseArrivePeerFinInOrderState
import TcpLayerTopCloseArrivePeerFinInOrderRecv
import TcpLayerTopDataGeneralGoAdvSackStep
import TcpLayerTopCloseArrivePeerFinResidualFinWait2
import TcpLayerTopCloseArrivePeerFinResidualCloseWaitDup
import TcpLayerTopCloseArrivePeerFinResidualEstBareAdv
import TcpLayerTopCloseArrivePeerFinResidualRtoEst
import TcpLayerTopCloseArrivePeerFinResidualEstBareNonAdv
import TcpLayerTopCloseArrivePeerFinResidualFinWait1
import TcpLayerTopCloseArrivePeerFinResidualLeafFields
import TcpLayerTopHandshakeSynRecvGoReact
import TcpLayerTopAdvReactionPinned
import TcpLayerTopDataArriveOtherGoKeptQuiet

/-! # TcpLayerTopCloseArrivePeerFinResidual: the drop-in assembly of PeerFinGoInputsResidual from the leaf residual -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopPhases
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (IdleClauses)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact
  (AdvReactionOk CrossingAckCompatible burstEs advRest go_slice_trace_open_compatible)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoReactInputs (no_further_reactions)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open gen_mono_proc una_lt_max_of_earliest)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArrivePeerFin
  (PeerFinGoStep PeerFinGoInputs open_data_state_ne open_data_state6 open_data_has_four_tuple
   open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopCloseArriveFinStep
  (StateSyncAt RcvFinAt TwExactAt TwEntered FinTaken
   finWait1_fin_closing finWait1_fin_timeWait activeClose_of_closeRequested)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords TcpTopInvPlus)
set_option autoImplicit false

namespace TcpLayerTopCloseArrivePeerFinResidual

section LeafResidual

/-- **The reaction step of a non-advancing bare in-order peer `<FIN>` on ESTABLISHED** (the field
`est_bare_nonAdv_leaf` had): `peerFin_nonAdv_reaction_step`, the tail keeping the ACK check's
state (`TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step`), our FIN unsent (`est_fin_none`). -/
theorem peerFin_est_bare_nonAdv_reaction :
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {ack : U64},
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s at_ c → c.state = .Established → c.recv.fin = false →
    TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    RowRecords (runsLaw laws) c inc →
    OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
    TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
    c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
    Received net bts (.accept arv.segment) →
    fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val → TcpSegmentRfc.Rep decoded.options arv.segment.options →
    SegRel sg arv.segment →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
    network inc.pair = some net → m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    arv.returnRoute = none →
    rxVerd c arv.segment = .accept →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
    c'.recv.fin = true →
    (TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
      TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg) →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
      (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
    seq.lift_seq c.send.una sg.ack = ok ack → ¬ c.send.una.val < ack.val →
    established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none)]) = true →
    let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none
    let rs := pinReaction c c2 c' ack sg c.now.val
    ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m :: burstEs c.now.val none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) none false) rs := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded ack hrel hR hRows hNB hDue hslot hest hfresh hnoKept hcs_nm hmatch0 hrec
    env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hrr hverd hrst hsyn
    hack hfin htaken hchecks hingress hact hgo hrun hlift hnadv hready
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hiu := peerFin_iss_lt_una_of_not_finWait1 hRows hslot env hopen
    (by rw [hest]; intro h; cases h)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htk, _⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step hRows hslot hmatch0 env (Or.inl hest) hfresh
      hnoKept hseg hrst hsyn hack hfin hverd
      (TcpLayerTopDataGeneralGo.segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep).2.1
      hchecks.1 hchecks.2 hgo hrun htaken
  have hfin_none : c.send.fin = .None := hRows.est_fin_none at_ c hslot hest
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hnow]; omega
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
      (by rw [hcs_nm]; simp)
  have hestL : established inc.agreed inc.proto = true := by
    have hss := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
    unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
  have hsmssCap : c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
        (entries inc.log ++ [Entry.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c)
          [] none) m]) := by
    simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
      hrb.smss_cap hestL hrr (arv.ce && ecnOn c) none none none []
  exact peerFin_nonAdv_reaction_step (optUrg := (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)) hR hcs_nm hmatch0 hrec env hopen hiu
    (fun h0 => by rw [hest] at h0; cases h0) hseg hsyn hack hfin hgo hlift hnadv htk.send htk.congestion hrep
    (TcpLayerTopCloseArriveClosingGo.runSack_arg c decoded sg arv.ce (by
      have h1 := TcpLayerArrive.has_ack sg.flags
      rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
      exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hack)))
    htime hsmssCap (fun _ => (peerFin_close_flags_of_fin_unsent hmatch0 hft (Or.inl hfin_none)).1)

#print axioms peerFin_est_bare_nonAdv_reaction

/-- **The reaction step of a bare in-order peer `<FIN>` on FIN-WAIT-2** (the field
`finWait2_bare_leaf` had): SND.UNA = SND.MAX (`finWait2_una_eq_max`), so the ACK does not advance
and the ACK check keeps the recovery state (no SACK entry), and the pinned reaction is the quiet
one (`peerFin_nonAdv_reaction_step`; a cut on the way into TIME-WAIT is the receive's,
`eventOk_cwndReduced_of_rx`). We closed first, so the receive leaves the log outside LAST-ACK. -/
theorem peerFin_finWait2_reaction :
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {ack : U64} {tv : U32},
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s at_ c → c.state = .FinWait2 → c.recv.fin = false →
    TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    RowRecords (runsLaw laws) c inc →
    OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
    TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
    c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
    Received net bts (.accept arv.segment) →
    fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val → TcpSegmentRfc.Rep decoded.options arv.segment.options →
    SegRel sg arv.segment →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
    network inc.pair = some net → m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    arv.returnRoute = none →
    rxVerd c arv.segment = .accept →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
    c'.recv.fin = true →
    (TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
      TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg) →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
      (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
    seq.lift_seq c.send.una sg.ack = ok ack → ack.val ≤ c.send.max.val →
    established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none)]) = true →
    let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none
    let rs : List (Entry Msg) :=
      TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val
        (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg))
    ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m :: burstEs c.now.val none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) none false) rs := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded ack tv hrel hR hRows hNB hDue hslot hfw2 hfresh hnoKept hcs_nm hmatch0 hrec
    env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hrr hverd hrst hsyn
    hack hfin htaken hchecks hingress hact hgo hrun hlift hack_le hready
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw2]
  have hft : HasFourTuple c.state := by rw [hfw2]; trivial
  have hiu := peerFin_iss_lt_una_of_not_finWait1 hRows hslot env hopen
    (by rw [hfw2]; intro h; cases h)
  obtain ⟨hum, -⟩ := TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot hcs_nm
    hmatch0 hfw2
  have hnadv : ¬ c.send.una.val < ack.val := by rw [hum]; omega
  have hle : ack.val ≤ c.send.una.val := Nat.not_lt.mp hnadv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htk, _⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step hRows hslot hmatch0 env (Or.inr (Or.inr hfw2)) hfresh
      hnoKept hseg hrst hsyn hack hfin hverd
      (TcpLayerTopDataGeneralGo.segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep).2.1
      hchecks.1 hchecks.2 hgo hrun htaken
  -- SND.UNA = SND.MAX: the ACK check takes no SACK entry, so the pinned reaction is the quiet one.
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
    have h1 := TcpLayerArrive.has_fin sg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
    exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hfin)
  have hnodup_cond : ¬ (sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
      c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
      c.last_rx_ack_window = sg.window) := by
    intro h; rw [hfin_u8] at h; exact Bool.noConfusion h.2.1
  obtain ⟨cg, c3, hframe, -, -, hnodup, hentry, _⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
      env.cold (Nat.le_trans env.iss_lo env.iss_le_una) (Nat.le_of_lt env.max_lim)
      (Or.inr (Or.inr (Or.inl hfw2))) hgo hlift hle
  have hc3 : c3.recovery = c.congestion.recovery := by
    have e := congrArg congestion.Congestion.recovery (hnodup (fun _ _ => hnodup_cond)).1
    exact e.trans hframe.2.2.1
  have hkept : c2.congestion.recovery = c.congestion.recovery := by
    rcases hentry with ⟨same, -⟩ | ⟨r3, -, pre, entered, -⟩
    · rw [same]; exact hc3
    · exfalso
      have hlt := entered.2.2.1
      rw [pre.1, pre.2.1, hum] at hlt
      exact Nat.lt_irrefl _ hlt
  have hnE : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack := fun hE =>
    ((peerFin_nonAdv_entered env hrec.2.1.fast_una_le hfin_u8 hgo hlift hle).1 hE).1 hkept
  have hq : pinReaction c c2 c' ack sg c.now.val =
      TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val
        (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) := by
    unfold pinReaction
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnE), ite_eq_right_of_eq_false _ _ (eq_false hnadv)]
  -- We closed first (our FIN called), so the receive leaves the log outside LAST-ACK.
  have hac : activeClose inc.agreed inc.proto = true := by
    have hfin_ne : c.send.fin ≠ .None := hmatch0.fin_in_closing (Or.inr (Or.inl hfw2))
    have hcl_any : List.any (entries inc.log) Entry.closeCall = true :=
      (hmatch0.fin_called_iff hft).mp hfin_ne
    obtain ⟨e, he, hcc⟩ := List.any_eq_true.mp hcl_any
    cases e with
    | user t u =>
      cases u with
      | close =>
        have hpf0 : (peerFinSeq inc.agreed inc.proto).isSome = false := by
          obtain ⟨_, _, _, _, _, hpf, -⟩ := hmatch0.rcv_sync hft (by rw [hfw2]; intro h; cases h)
          exact hpf.trans hfresh
        have hmem_p : Event.closeRequested t ∈ inc.proto := by
          show Event.closeRequested t ∈ proj (entries inc.log)
          unfold proj; rw [List.mem_filterMap]
          exact ⟨.user t .close, he, rfl⟩
        exact TcpLayerTopCloseArriveFinStep.activeClose_of_closeRequested inc.agreed inc.proto hmem_p
          (by cases h0 : peerFinSeq inc.agreed inc.proto <;> simp [h0] at hpf0 ⊢)
      | _ => simp [Entry.closeCall] at hcc
    | _ => simp [Entry.closeCall] at hcc
  have hla : lastAck inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process
      (arv.ce && ecnOn c) [] none)]) = false := by
    simp [lastAck, TcpLayerTopCloseArriveOpenFinRfc.activeClose_snoc_received_open, hac]
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hnow]; omega
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
      (by rw [hcs_nm]; simp)
  have hestL : established inc.agreed inc.proto = true := by
    have hss := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
    unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
  have hsmssCap : c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
        (entries inc.log ++ [Entry.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c)
          [] none) m]) := by
    simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
      hrb.smss_cap hestL hrr (arv.ce && ecnOn c) none none none []
  have hstep := peerFin_nonAdv_reaction_step (optUrg := (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)) hR hcs_nm hmatch0 hrec env hopen hiu
    (fun _ => hum) hseg hsyn hack hfin hgo hlift hnadv htk.send htk.congestion hrep
    (TcpLayerTopCloseArriveClosingGo.runSack_arg c decoded sg arv.ce (by
      have h1 := TcpLayerArrive.has_ack sg.flags
      rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
      exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hack)))
    htime hsmssCap (fun _ => hla)
  rw [hq] at hstep
  exact hstep

#print axioms peerFin_finWait2_reaction

/-- **We closed first**: a FIN-WAIT-1 or FIN-WAIT-2 row that has not taken the peer's FIN has
our CLOSE in its log before any peer FIN (`activeClose`), so a receive leaves the log outside
LAST-ACK (RFC 9293 section 3.10.4: LAST-ACK follows a CLOSE in CLOSE-WAIT). -/
theorem peerFin_lastAck_of_closed_first {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hst : c.state = .FinWait1 ∨ c.state = .FinWait2) (hfresh : c.recv.fin = false) :
    lastAck inc.agreed (inc.proto ++ [.received x]) = false := by
  have hft : HasFourTuple c.state := by rcases hst with h | h <;> rw [h] <;> trivial
  have hac : activeClose inc.agreed inc.proto = true := by
    have hfin_ne : c.send.fin ≠ .None :=
      hmatch0.fin_in_closing (hst.elim Or.inl (fun h => Or.inr (Or.inl h)))
    have hcl_any : List.any (entries inc.log) Entry.closeCall = true :=
      (hmatch0.fin_called_iff hft).mp hfin_ne
    obtain ⟨e, he, hcc⟩ := List.any_eq_true.mp hcl_any
    cases e with
    | user t u =>
      cases u with
      | close =>
        have hpf0 : (peerFinSeq inc.agreed inc.proto).isSome = false := by
          obtain ⟨_, _, _, _, _, hpf, -⟩ := hmatch0.rcv_sync hft
            (by rcases hst with h | h <;> rw [h] <;> intro h' <;> cases h')
          exact hpf.trans hfresh
        have hmem_p : Event.closeRequested t ∈ inc.proto := by
          show Event.closeRequested t ∈ proj (entries inc.log)
          unfold proj; rw [List.mem_filterMap]
          exact ⟨.user t .close, he, rfl⟩
        exact TcpLayerTopCloseArriveFinStep.activeClose_of_closeRequested inc.agreed inc.proto hmem_p
          (by cases h0 : peerFinSeq inc.agreed inc.proto <;> simp [h0] at hpf0 ⊢)
      | _ => simp [Entry.closeCall] at hcc
    | _ => simp [Entry.closeCall] at hcc
  simp [lastAck, TcpLayerTopCloseArriveOpenFinRfc.activeClose_snoc_received_open, hac]

#print axioms peerFin_lastAck_of_closed_first

/-- **`AdvReactionOk` of an ACK of our SYN on FIN-WAIT-1** (SND.UNA = ISS, a CLOSE in
SYN-RECEIVED left the row), for any CE mark, queue and urgent report, the receive tail keeping
the ACK check's congestion state. The ACK takes no SACK entry (`peerFin_fw1_iss_ack`), so the
burst carries the processed row's congestion record and `cwndReduced` exactly on a `handle_ece`
cut (`pin_facts`). The old log is not established, so the record is the first one
(`first_adv_reaction`, RFC 5681 section 3.1): SMSS is the send MSS (`Fw1SynCong`) within the cap
(`smss_le_smssCap_of_cap`); the ACK covers no text (the octets acknowledged end at our FIN at
ISS + 1, or SND.MAX is ISS + 1), so cwnd does not grow and stays within the initial window, one
SMSS after a lost SYN or SYN,ACK. A cut needs the window not yet reduced
(`cut_not_reduced_of_una_iss`); we closed first, so the log after the arrival is not LAST-ACK. -/
theorem peerFin_fw1_iss_adv_reaction {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64} {tv : U32} {ceHon : Bool} {q : List UInt32} {optUrg : Option Nat}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hfw1 : c.state = .FinWait1) (hui : c.send.una = c.send.iss) (hfresh : c.recv.fin = false)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hlo : c.send.una.val - c.send.max_window.val ≤ ack.val) (hack_le : ack.val ≤ c.send.max.val)
    (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (htailCong : c'.congestion = c2.congestion)
    (hest' : established inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process
      ceHon q (sampOf c sg.stamps ack tv))]) = true) :
    AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process ceHon q (sampOf c sg.stamps ack tv)) m
      (rttOf c sg.stamps ack tv) optUrg (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) := by
  have hft : HasFourTuple c.state := by rw [hfw1]; trivial
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw1]
  have hiss_max : c.send.iss.val < c.send.max.val := by
    have := congrArg UScalar.val hui
    omega
  have hnl : c.recv.next.val < 2 ^ 62 := by
    rw [← show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide]; exact env.next_lim
  obtain ⟨pos, hpos, -⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hnl)
  obtain ⟨hmax2, hmss2, -, hnf2, -, -, -, hcwnd⟩ :=
    peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env hfw1 hui hgo hlift hpos hlo hack_le hadv
  obtain ⟨hpc, hpr, -⟩ := (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
    (t := c.now.val)).2.1 hadv (fun hE => hnf2 hE.1)
  rw [hpc, hpr]
  -- the ACK covers no text: SND.MAX is ISS + 1, or our FIN sits at ISS + 1
  have huiv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hui
  have hnotext : ack.val ≤ c.send.iss.val + 1 ∨
      ∃ at' : U64, c.send.fin = .Sent at' ∧ at'.val ≤ c.send.iss.val + 1 := by
    have hlen := hmatch0.syn_unacked_no_text hft hui hfw1
    have hlenv : c.send_buffer.len.val = 0 := by rw [hlen]; rfl
    have hmb := hRows.send_max_le_buf at_ c hslot hft
    unfold textStart at hmb
    cases hf : c.send.fin with
    | Sent at' =>
      have h1 := (TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot hcs_nm hmatch0
        (Or.inr (Or.inr hfw1)) at' hf).2
      exact Or.inr ⟨at', rfl, by omega⟩
    | None => rw [hf] at hmb; left; simp only at hmb; omega
    | Queued => rw [hf] at hmb; left; simp only at hmb; omega
  have hcong := hrec.2.1.fw1_syn_cong (Or.inl hfw1) hui
  have hmssv : c'.congestion.mss.val = c.congestion.mss.val := by
    rw [htailCong]; exact congrArg UScalar.val hmss2
  have hcw : c'.congestion.cwnd.val ≤ c.congestion.cwnd.val := by
    rw [htailCong]; exact hcwnd hnotext
  have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
  obtain ⟨net', hnet', -, htr⟩ := (hR.1 _ hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
  rw [hnet] at hnet'
  obtain rfl := Option.some.inj hnet'
  have hnest : established inc.agreed inc.proto = false := by
    have hsa := (hmatch0.snd_sync hft hiss_max).2.2.2.1
    unfold established
    rw [hsa, hui]
    simp
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
  have hss : c.state ≠ .SynSent := by rw [hfw1]; intro h0; cases h0
  have hcap : c.congestion.mss.val ≤ smssCap (tcpLocalConfigOf config.receive_bytes key) net
      inc.agreed (entries inc.log) :=
    TcpLayerTopRowPath.RowPathCong.smss_le_smssCap_of_cap hmatch0 hrec.2.2.1 hrb.routes_empty hft
      (by rw [hfw1]; intro h0; cases h0) hss env.peer_syn
      (by rw [hcong.1.mss_eq]; exact (hmatch0.agreed_sync hft hss).1) config.receive_bytes key net hnet
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hnow]; omega
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc hmem
  let x := openRx c c.now.val bts arv .process ceHon q (sampOf c sg.stamps ack tv)
  have hsynx : x.seg.header.flags.syn = false := hsyn
  have hsyn' : x.seg.isSyn = false := by simpa [Segment.isSyn] using hsynx
  have tsAfter : tsOkNow inc.agreed (inc.proto ++ [.received x]) = tsOkNow inc.agreed inc.proto := by
    unfold tsOkNow handshakeSeen
    rw [TcpLayerTopCloseArriveTwRfc.peerSyn_snoc_tw (Or.inl hsyn'),
      TcpLayerTopCloseArriveTwRfc.peerSyns_snoc_tw (Or.inl hsyn')
        (TcpLayerTopCloseArriveClosingGo.crossingSynAck_false_of_no_syn _ _ hsynx),
      TcpLayerTopDataRfcRx.ourSyns_snoc_received]
  have hports := TcpLayerTopDataGeneralGo.connectionPortsOk_snoc_rx (x := x) hR hmatch0.in_names hmem
    ⟨hdst, hsrc⟩
  unfold ConnectionPortsOk at hports
  dsimp only at hports
  have hpost := (TcpLayerTopDataGeneralGoRttInputs.advancing_post_una (x := x) hmatch0 hft
    env.iss_lo env.iss_le_una env.una_le_max env.max_lim env.flight_le hseg.ack rfl hack hlift hadv
    hack_le).1
  have honce := TcpLayerTopDataGeneralGoRttInputs.honce_open (x := x) (m := m) hmatch0 hrec.1 hft htr
    env.ts_now tsAfter env.snd_una env.snd_nxt env.una_le_max (by have := env.flight_le; omega)
    hadv hack_le hpost htime hseg rfl
    (TcpLayerTopDataGeneralGoRttInputs.ts_offset_of_pair hRows hslot hft (hmatch0.pair_eq hft)
      hnet hdst hsrc)
    (fun y hy => hports y (by rw [List.filterMap_append]; exact List.mem_append_left _ hy) _
      (by
        rw [List.filterMap_append]
        exact List.mem_append_right _
          (List.mem_filterMap.mpr ⟨.received x, List.mem_singleton_self _, rfl⟩)))
    htv
  have hwit := (TcpLayerTopDataGeneralGoRttInputs.open_rtt_inputs hRows hslot hmatch0 env hseg hrst
    hsyn hack hnet hdst hsrc hgo hlift htv).2 bts ceHon q
  exact TcpLayerTopHandshakeSynRecvGoReact.first_adv_reaction config.receive_bytes key net htr hmatch0
    hnest hest' hseg rfl hsyn rfl hrr (by rw [hmssv]; exact hcap)
    (by rw [hmssv]; exact Nat.le_trans hcw hcong.1.iw_cap)
    (fun hl => by rw [hmssv]; exact Nat.le_trans hcw (hcong.2 (Or.inl hl)))
    (peerFin_lastAck_of_closed_first hmatch0 (Or.inl hfw1) hfresh) hrb.ecn_may_mark
    hwit honce
    (fun hc => TcpLayerTopReducedWindowCut.cut_not_reduced_of_una_iss hmatch0 hft rfl rfl rfl hui hc)

#print axioms peerFin_fw1_iss_adv_reaction

/-- **`AdvReactionOk` of the bare in-order peer `<FIN>` on FIN-WAIT-1 with our SYN unacknowledged**
(the field `finWait1_bare` had): the arrival acknowledges our SYN (`peerFin_adv_of_syn_unacked`),
the bare FIN's tail keeps the ACK check's congestion state (`FinTailKeep`), and the log after it
is established: `peerFin_fw1_iss_adv_reaction`. -/
theorem peerFin_finWait1_bare_adv_reaction :
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {ack : U64} {tv : U32},
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s at_ c → c.state = .FinWait1 → c.send.una = c.send.iss →
    c.recv.fin = false →
    TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    RowRecords (runsLaw laws) c inc →
    OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
    TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
    c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
    Received net bts (.accept arv.segment) →
    fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val → TcpSegmentRfc.Rep decoded.options arv.segment.options →
    SegRel sg arv.segment →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
    network inc.pair = some net → m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    arv.returnRoute = none →
    rxVerd c arv.segment = .accept →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
    c'.recv.fin = true →
    (TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
      TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg) →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
      (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
    seq.lift_seq c.send.una sg.ack = ok ack →
    c.send.una.val - c.send.max_window.val ≤ ack.val → ack.val ≤ c.send.max.val →
    conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
    established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
        (sampOf c sg.stamps ack tv))]) = true →
    s'.clock.val = (tcpHostForm config.receive_bytes key).clock l now →
    s'.owed = s.owed → s'.owed_start = s.owed_start → s'.owed_len = s.owed_len →
    s'.key = s.key → s'.turn = s.turn →
    s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending) →
    s'.advice_owed = s.advice_owed →
    s'.deferred_mask = s.deferred_mask → s'.deferred_at = s.deferred_at →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows →
    (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some c') →
    let samp := sampOf c sg.stamps ack tv
    let optRtt := rttOf c sg.stamps ack tv
    let optCong := pinCong c c2 c' ack
    let emitCwndRed := pinCwndRed c c2 ack sg
    let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
    AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
      x m optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded ack tv hrel hR hRows hNB hDue hslot hfw1 hui hfresh hnoKept hcs_nm hmatch0
    hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hrr hverd hrst hsyn
    hack hfin htaken hchecks hingress hact hgo hrun hlift hlo hack_le htv hready
    _ _ _ _ _ _ _ _ _ _ _ _ _
  have hft : HasFourTuple c.state := by rw [hfw1]; trivial
  have hiss_max := peerFin_iss_lt_max_of_ready hmatch0 env hft hready
  have hadv := peerFin_adv_of_syn_unacked hmatch0 env hft hiss_max hui hseg hack hgo hlift hready
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htk, _⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step hRows hslot hmatch0 env (Or.inr (Or.inl hfw1)) hfresh
      hnoKept hseg hrst hsyn hack hfin hverd
      (TcpLayerTopDataGeneralGo.segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep).2.1
      hchecks.1 hchecks.2 hgo hrun htaken
  exact peerFin_fw1_iss_adv_reaction hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hrst hsyn
    hack hnet hdst hsrc hrr hfw1 hui hfresh hgo hlift hlo hack_le hadv htv htk.congestion hready

#print axioms peerFin_finWait1_bare_adv_reaction

/-- **Drop-in discharge of `PeerFinGoInputsResidual`** from the minimal `PeerFinGoLeafResidual`. -/
theorem peerFinGoInputsResidual_of_leaf (leaf : PeerFinGoLeafResidual) :
    PeerFinGoInputsResidual where
  closeWait_dup := by
    intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
      bytes netR decoded ack tv hrel hR hRows hNB hDue hslot hcw hrfin hcs_nm hmatch0 hrec env offers hnow
      hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin
      hchecks hingress hact hgo hrun hlift hlo hhi htv hclk _ _ _ _ _ _ _ _ _ _ _ _
    have hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := fun h => by
      rw [hrr] at h; cases h
    -- Past the PAWS checks the segment is accepted or let through by the zero-window allowance.
    have hverd : rxVerd c arv.segment = .accept ∨ rxVerd c arv.segment = .outsideWindow := by
      cases h0 : rxVerd c arv.segment with
      | accept => exact Or.inl rfl
      | outsideWindow => exact Or.inr rfl
      | rejectSendAck => exact (hv1 h0).elim
      | dropMissingTs => exact (hv2 h0).elim
    have hclk_le : s.clock.val ≤ s'.clock.val := by
      rw [hclk, hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    have hpr_off := peerFin_hpr_off hRows hslot (by rw [hcw]; trivial) hrec
    -- `cong_sync`: the duplicate FIN's tail keeps the ACK check's state (`FinTailKeep`)
    have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hcw]
    have hiu := peerFin_iss_lt_una_of_not_finWait1 hRows hslot env hopen
      (by rw [hcw]; intro h; cases h)
    obtain ⟨hcw', -, -, -, -, htk, -⟩ := peerFin_closeWait_dup_step (bts := bts) hRows hslot hmatch0
      env offers hcw hrfin hseg hrst hsyn hack hfin hchecks.1 hchecks.2 hgo hrun
      (sampOf c sg.stamps ack tv)
    -- `ReactionStep`: advancing, the entry's loss reaction or nothing; not advancing, the SACK
    -- entry or the quiet reaction (`peerFin_reaction_step_pinned`); our FIN is unsent.
    have hft : HasFourTuple c.state := by rw [hcw]; trivial
    have hnsent := TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_not_sent hmatch0 hcw hrfin
    have hfin_un : c.send.fin = .None ∨ c.send.fin = .Queued := by
      cases hf : c.send.fin with
      | None => exact Or.inl rfl
      | Queued => exact Or.inr rfl
      | Sent at' => exact absurd hf (hnsent at')
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
      TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
        (by rw [hcs_nm]; simp)
    have hestL : established inc.agreed inc.proto = true := by
      have hss := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
      unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
    have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
      (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
    have hsmssCap : c.congestion.mss.val ≤
        smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
          (entries inc.log ++ [Entry.received (openRx c c.now.val bts arv .process
            (arv.ce && rxInWin c arv.segment && ecnOn c) [] (sampOf c sg.stamps ack tv)) m]) := by
      simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
        hrb.smss_cap hestL hrr (arv.ce && rxInWin c arv.segment && ecnOn c)
          (sampOf c sg.stamps ack tv) none none []
    -- `AdvReactionOk`: none on an ACK that does not advance (`pin_facts`), else
    -- `adv_reaction_ok_pinned_any` (our FIN is unsent, so the log is not LAST-ACK)
    have hs0 : (¬ c.send.una.val < ack.val ∧ pinCong c c2 c' ack = none ∧
        pinCwndRed c c2 ack sg = false) ∨
        AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
          (openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
            (sampOf c sg.stamps ack tv)) m (rttOf c sg.stamps ack tv) none (pinCong c c2 c' ack)
          (pinCwndRed c c2 ack sg) := by
      by_cases hadv : c.send.una.val < ack.val
      · exact Or.inr (TcpLayerTopAdvReactionPinned.adv_reaction_ok_pinned_any (m := m) hrel hR hRows
          hslot hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo htk.congestion
          htk.send hiu hlift hadv htv (fun _ => (peerFin_close_flags_of_fin_unsent hmatch0 hft hfin_un).1))
      · exact Or.inl ⟨hadv, (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
          (t := c.now.val)).2.2.2 hadv⟩
    have hs1 := peerFin_reaction_step_pinned (tv := tv)
      (ceHon := arv.ce && rxInWin c arv.segment && ecnOn c) (q := []) (optUrg := none) (m := m)
      hR hcs_nm hmatch0 hrec env hopen hiu (fun h0 => by rw [hcw] at h0; cases h0) hseg hsyn hack hfin
      hgo hlift hhi htk.send htk.congestion (by rw [hcw']; trivial) hrep
      (TcpLayerTopCloseArriveClosingGo.runSack_arg c decoded sg arv.ce (by
        have h1 := TcpLayerArrive.has_ack sg.flags
        rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
        exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hack)))
      (fun at' h0 => absurd h0 (hnsent at')) htime hsmssCap
      (fun _ _ => (peerFin_close_flags_of_fin_unsent hmatch0 hft hfin_un).1)
    exact peerFin_closeWait_dup_procRowOk hrel hR hRows hNB hDue hslot hcw hrfin hcs_nm hmatch0 hrec env
      offers hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin hchecks hact
      hgo hrun hlift htv hclk_le (by rw [hnow, hclk]) hpr_off
      ⟨hs0, hs1, peerFin_cong_sync_pinned (bts := bts) (m := m) (tv := tv)
        (ceHon := arv.ce && rxInWin c arv.segment && ecnOn c) hR hcs_nm hmatch0 hrec env hopen hiu
        hseg hsyn hack hfin hgo hlift htk (by rw [hcw']; trivial) none⟩
  est_bare_adv := by
    intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
      bytes netR decoded ack tv hrel hR hRows hNB hDue hslot hest hfresh hnoKept hcs_nm hmatch0 hrec
      env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hret hverd hrst hsyn
      hack hfin htaken hchecks hingress hact hgo hrun hlift hadv hack_le htv hready hclk
      _ _ _ _ _ _ _ _ _ _ _ _
    obtain ⟨-, hbytes, hdata, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take hdec hsg
      (by rw [← hbts]; exact hrecv) hrep
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnclA, hnliA, _⟩ :=
      TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step hRows hslot hmatch0 env (Or.inl hest) hfresh
        hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks.1 hchecks.2 hgo hrun htaken
    have hftA : HasFourTuple c'.state := by
      revert hnclA hnliA; cases c'.state <;> simp [HasFourTuple]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrqA, _, _⟩ :=
      TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_log hRows hslot hmatch0 env (Or.inl hest)
        hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks.1 hchecks.2 hgo hrun htaken
        (sampOf c sg.stamps ack tv) (Bool.or_eq_true_iff.mpr (Or.inl hready))
    have hclk_le : s.clock.val ≤ s'.clock.val := by
      rw [hclk, hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    have hpr_off := peerFin_hpr_off hRows hslot (by rw [hest]; trivial) hrec
    -- `cong_sync`: the bare FIN's tail keeps the ACK check's state (`FinTailKeep`)
    have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
    have hiu := peerFin_iss_lt_una_of_not_finWait1 hRows hslot env hopen
      (by rw [hest]; intro h; cases h)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htk, _, _, _, _, _, _, _, _, _, hncl, hnli, _⟩ :=
      TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step hRows hslot hmatch0 env (Or.inl hest) hfresh
        hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks.1 hchecks.2 hgo hrun htaken
    have hft' : HasFourTuple c'.state := by
      revert hncl hnli; cases c'.state <;> simp [HasFourTuple]
    -- `ReactionStep`: empty without a SACK entry, the entry's loss reaction with one
    have hfin_none : c.send.fin = .None := hRows.est_fin_none at_ c hslot hest
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
      TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
        (by rw [hcs_nm]; simp)
    have hft : HasFourTuple c.state := by rw [hest]; trivial
    have hestL : established inc.agreed inc.proto = true := by
      have hss := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
      unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
    have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
      (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
    have hsmssCap : c.congestion.mss.val ≤
        smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
          (entries inc.log ++ [Entry.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c)
            [] (sampOf c sg.stamps ack tv)) m]) := by
      simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
        hrb.smss_cap hestL hret (arv.ce && ecnOn c) (sampOf c sg.stamps ack tv) none none []
    have hs0 := TcpLayerTopAdvReactionPinned.adv_reaction_ok_pinned_any (m := m) (bts := bts)
      (optUrg := (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg))
      (ceHon := arv.ce && ecnOn c) (q := []) hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg
      hrst hsyn hack hnet hdst hsrc hret hgo htk.congestion htk.send hiu hlift hadv htv
      (fun _ => (peerFin_close_flags_of_fin_unsent hmatch0 hft (Or.inl hfin_none)).1)
    have hs1 := peerFin_est_bare_adv_reaction_step (optRtt := rttOf c sg.stamps ack tv) (q := [])
      (optUrg := (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)) hR hcs_nm
      hmatch0 hrec env (open_data_state6 hopen) hiu hseg hsyn hack hgo hlift hadv hack_le htk.send htk.congestion hft' hrep
      (TcpLayerTopCloseArriveClosingGo.runSack_arg c decoded sg arv.ce (by
        have h1 := TcpLayerArrive.has_ack sg.flags
        rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
        exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hack)))
      (fun at' h => by rw [hfin_none] at h; cases h) htime hsmssCap
    obtain ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5⟩ :=
      peerFin_est_bare_adv_procRowOk hrel hR hRows hNB hDue hslot hest hfresh hnoKept hcs_nm
        hmatch0 hrec env offers hnow hrecv hseg hdisc hnet hloc hdst hsrc (fun h => by rw [hret] at h; cases h)
        hverd hrst hsyn hack hfin
        hbytes hdata htaken hchecks hact hgo hrun hlift hadv hack_le htv hready hclk_le (by rw [hnow, hclk]) hpr_off
        ⟨hs0, hs1, peerFin_cong_sync_pinned (bts := bts) (m := m) (tv := tv)
          (ceHon := arv.ce && ecnOn c) hR hcs_nm hmatch0 hrec env hopen hiu
          hseg hsyn hack hfin hgo hlift htk hft' _⟩
    exact ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5, hrqA,
      TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_urgent (bts := bts) hRows hslot hmatch0 env
        (Or.inl hest) hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks.1 hchecks.2 hgo hrun
        htaken _ _ _, hftA⟩
  est_bare_same_ack := by
    intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
      bytes netR decoded hrel hR hRows hNB hDue hslot hest hfresh hnoKept hcs_nm hmatch0 hrec
      env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hrr hverd hrst hsyn
      hack hfin htaken hchecks hingress hact hgo hrun hlift hready hclk
      _ _ _ _ _ _ _ _ _ _ _ _
    obtain ⟨-, hbytes, hdata, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take hdec hsg
      (by rw [← hbts]; exact hrecv) hrep
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnclA, hnliA, _⟩ :=
      TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step hRows hslot hmatch0 env (Or.inl hest) hfresh
        hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks.1 hchecks.2 hgo hrun htaken
    have hftA : HasFourTuple c'.state := by
      revert hnclA hnliA; cases c'.state <;> simp [HasFourTuple]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrqA, _, _⟩ :=
      TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_log hRows hslot hmatch0 env (Or.inl hest)
        hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks.1 hchecks.2 hgo hrun htaken
        none (Bool.or_eq_true_iff.mpr (Or.inl hready))
    have hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := fun h => by
      rw [hrr] at h; cases h
    have hclk_le : s.clock.val ≤ s'.clock.val := by
      rw [hclk, hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    have hpr_off := peerFin_hpr_off hRows hslot (by rw [hest]; trivial) hrec
    have hsub := peerFin_est_bare_nonAdv_reaction (s' := s') hrel hR hRows hNB hDue hslot hest
      hfresh hnoKept hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet
      hloc hdst hsrc hrr hverd hrst hsyn hack hfin htaken hchecks hingress hact hgo hrun
      hlift (Nat.lt_irrefl _) hready
    obtain ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5⟩ :=
      peerFin_est_bare_nonAdv_procRowOk hrel hR hRows hNB hDue hslot hest hfresh hnoKept hcs_nm
        hmatch0 hrec env offers hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin
        hbytes hdata htaken hchecks hact hgo hrun hlift (Nat.lt_irrefl _) hready hclk_le (by rw [hnow, hclk]) hpr_off hsub
    exact ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5, hrqA,
      TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_urgent (bts := bts) hRows hslot hmatch0 env
        (Or.inl hest) hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks.1 hchecks.2 hgo hrun
        htaken _ _ _, hftA⟩
  bare_in_order_fw := by
    intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
      bytes netR decoded ack tv hrel hR hRows hNB hDue hslot hst3 hest_old hfresh hnoKept
      hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hrr
      hverd hrst hsyn hack hfin htaken hchecks hingress hact hgo hrun hlift hlo hack_le htv
      hready hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
    obtain ⟨-, hbytes, hdata, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take hdec hsg
      (by rw [← hbts]; exact hrecv) hrep
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnclA, hnliA, _⟩ :=
      TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step hRows hslot hmatch0 env hst3 hfresh
        hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks.1 hchecks.2 hgo hrun htaken
    have hftA : HasFourTuple c'.state := by
      revert hnclA hnliA; cases c'.state <;> simp [HasFourTuple]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrqA, _, _⟩ :=
      TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_log hRows hslot hmatch0 env hst3
        hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks.1 hchecks.2 hgo hrun htaken
        (sampOf c sg.stamps ack tv) hready
    have hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := fun h => by
      rw [hrr] at h; cases h
    have hclk_le : s.clock.val ≤ s'.clock.val := by
      rw [hclk, hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rcases hst3 with hest | hfw1 | hfw2
    · have hnadv : ¬ c.send.una.val < ack.val := by have := hest_old hest; omega
      have hs0 : sampOf c sg.stamps ack tv = none := by unfold sampOf; simp [hnadv]
      have hr0 : rttOf c sg.stamps ack tv = none := by unfold rttOf; simp [hnadv]
      -- ESTABLISHED is past our SYN: the log is established after the receive
      have hreadyE := TcpLayerTopCloseArrivePeerFinInputs.peerFin_est_after_of_una_ne
        (x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] (sampOf c sg.stamps ack tv))
        hmatch0 env (by rw [hest]; trivial) hsyn
        (TcpLayerTopCloseArrivePeerFinInputs.peerFin_una_ne_iss_of_not_finWait1 hRows hslot
          (by rw [hest]; trivial) (by rw [hest]; intro h0; cases h0))
      rw [hs0] at hreadyE hrqA
      rw [hs0, hr0]
      have hpr_off := peerFin_hpr_off hRows hslot (by rw [hest]; trivial) hrec
      have hsub := peerFin_est_bare_nonAdv_reaction (s' := s') hrel hR hRows hNB hDue hslot hest
        hfresh hnoKept hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc
        hnet hloc hdst hsrc hrr hverd hrst hsyn hack hfin htaken hchecks hingress hact hgo
        hrun hlift hnadv hreadyE
      obtain ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5⟩ :=
        peerFin_est_bare_nonAdv_procRowOk hrel hR hRows hNB hDue hslot hest hfresh hnoKept
          hcs_nm hmatch0 hrec env offers hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin
          hbytes hdata htaken hchecks hact hgo hrun hlift hnadv hreadyE hclk_le (by rw [hnow, hclk]) hpr_off hsub
      exact ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5, hrqA,
        TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_urgent (bts := bts) hRows hslot hmatch0 env
          (Or.inl hest) hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks.1 hchecks.2 hgo hrun
          htaken _ _ _, hftA⟩
    · by_cases hui : c.send.una = c.send.iss
      · have hft : HasFourTuple c.state := by rw [hfw1]; trivial
        have hiss_max : c.send.iss.val < c.send.max.val :=
          TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot (Or.inr (Or.inl hfw1))
            (by rw [hcs_nm]; simp) hmatch0
        have hpr_off := peerFin_hpr_off hRows hslot (by rw [hfw1]; trivial) hrec
        by_cases hadv : c.send.una.val < ack.val
        swap
        · -- FIN-WAIT-1 entered by a CLOSE in SYN-RECEIVED, an ACK of nothing new: the log stays
          -- unestablished and the FIN is taken on the peer's SYN and our FIN (`receiveArrival`);
          -- the reaction is empty (`peerFin_finWait1_procRowOk`)
          obtain ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5⟩ :=
            peerFin_finWait1_procRowOk hrel hR hRows hNB hDue hslot hfw1 hfresh hnoKept hcs_nm
              hmatch0 hrec env offers hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin
              hbytes hdata htaken hchecks hact hgo hrun hlift htv hready hclk_le (by rw [hnow, hclk]) hpr_off
              ⟨Or.inl ⟨hadv, (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
                (t := c.now.val)).2.2.2 hadv⟩,
               fun hq => absurd ⟨hui, hadv⟩ hq,
               fun hiu => by rw [hui] at hiu; exact absurd hiu (Nat.lt_irrefl _)⟩
          exact ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5, hrqA,
            TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_urgent (bts := bts) hRows hslot hmatch0 env
              (Or.inr (Or.inl hfw1)) hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks.1 hchecks.2 hgo hrun
              htaken _ _ _, hftA⟩
        have hE := peerFin_est_after_of_syn_adv (bts := bts) (ceHon := arv.ce && ecnOn c) (q := [])
          (samp := sampOf c sg.stamps ack tv) hmatch0 env hft hiss_max hui hseg hsyn hack hgo hlift hadv
        have h0 := peerFin_finWait1_bare_adv_reaction hrel hR hRows hNB hDue hslot hfw1 hui hfresh hnoKept
          hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst
          hsrc hrr hverd hrst hsyn hack hfin htaken hchecks hingress hact hgo hrun hlift hlo
          hack_le htv hE hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
        -- The arrival acknowledges our SYN (`peerFin_adv_of_syn_unacked`), and that ACK takes no
        -- SACK entry (`peerFin_fw1_iss_ack`): the reaction list is empty.
        obtain ⟨pos, hpos, -⟩ := TcpLayerAcceptable.ok_of_spec
          (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq (by
            have := env.next_lim; have : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
            omega))
        obtain ⟨-, -, -, hnf2, -, -⟩ :=
          peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env hfw1 hui hgo hlift hpos hlo hack_le hadv
        have hpr : pinReaction c c2 c' ack sg c.now.val = [] :=
          ((pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
            (t := c.now.val)).2.1 hadv (fun hE => hnf2 hE.1)).2.2
        obtain ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5⟩ :=
          peerFin_finWait1_procRowOk hrel hR hRows hNB hDue hslot hfw1 hfresh hnoKept hcs_nm
            hmatch0 hrec env offers hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin
            hbytes hdata htaken hchecks hact hgo hrun hlift htv hready hclk_le (by rw [hnow, hclk]) hpr_off
            ⟨Or.inr h0, fun _ => by rw [hpr]; exact TcpLayerTopDataGeneralGoReact.reactionStep_nil _ _ _ _ _ _,
              fun hiu => by rw [hui] at hiu; exact absurd hiu (Nat.lt_irrefl _)⟩
        exact ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5, hrqA,
          TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_urgent (bts := bts) hRows hslot hmatch0 env
            (Or.inr (Or.inl hfw1)) hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks.1 hchecks.2 hgo hrun
            htaken _ _ _, hftA⟩
      · have hiu : c.send.iss.val < c.send.una.val := by
          have := env.iss_le_una
          have hne : c.send.una.val ≠ c.send.iss.val := fun e => hui (UScalar.eq_of_val_eq e)
          omega
        have hpr_off := peerFin_hpr_off hRows hslot (by rw [hfw1]; trivial) hrec
        -- `cong_sync`: the bare FIN's tail keeps the ACK check's state (`FinTailKeep`)
        have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw1]
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htk, _, _, _, _, _, _, _, _, _, hncl, hnli, _⟩ :=
          TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step hRows hslot hmatch0 env (Or.inr (Or.inl hfw1)) hfresh
            hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks.1 hchecks.2 hgo hrun htaken
        have hft' : HasFourTuple c'.state := by
          revert hncl hnli; cases c'.state <;> simp [HasFourTuple]
        -- `ReactionStep` (`peerFin_reaction_step_pinned`): our FIN, if sent, is the last octet
        -- (`close_fin_flight`); on a cut the row enters CLOSING or TIME-WAIT, not LAST-ACK
        -- (`TcpLayerTopCloseArrivePeerFinInOrder.peerFin_finWait1_in_order_state_sync`).
        have hft : HasFourTuple c.state := by rw [hfw1]; trivial
        have hfin_flight := TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot hcs_nm
          hmatch0 (Or.inr (Or.inr hfw1))
        have hiss_max : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hiu env.una_le_max
        obtain ⟨hcl, hssync, -⟩ :=
          TcpLayerTopCloseArrivePeerFinInOrder.peerFin_finWait1_in_order_state_sync hRows hslot
            hmatch0 env hfw1 hiss_max hfin_flight hfresh hnoKept hseg hrst hsyn hack hfin hverd
            hbytes hchecks.1 hchecks.2 hgo hrun htaken (sampOf c sg.stamps ack tv) hready
        have hla : lastAck inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process
            (arv.ce && ecnOn c) [] (sampOf c sg.stamps ack tv))]) = false := by
          have h3 := hssync.2.2.1
          rcases hcl with h | h <;> rw [h] at h3 <;> exact h3
        have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
          intro ev hev te hte
          have h1 := hrel.clock_inv.host_time_le ev hev te hte
          have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
            rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
          rw [hnow]; omega
        have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
          TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
            (by rw [hcs_nm]; simp)
        have hestL : established inc.agreed inc.proto = true := by
          have hss := hmatch0.snd_sync hft hiss_max
          unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
        have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
          (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet
          hsyn
        have hsmssCap : c.congestion.mss.val ≤
            smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
              (entries inc.log ++ [Entry.received (openRx c c.now.val bts arv .process
                (arv.ce && ecnOn c) [] (sampOf c sg.stamps ack tv)) m]) := by
          simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
            hrb.smss_cap hestL hrr (arv.ce && ecnOn c) (sampOf c sg.stamps ack tv) none none []
        have h1 := peerFin_reaction_step_pinned (tv := tv) (ceHon := arv.ce && ecnOn c) (q := [])
          (optUrg := (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)) (m := m) hR hcs_nm hmatch0 hrec env hopen hiu
          (fun h0 => by rw [hfw1] at h0; cases h0) hseg hsyn hack hfin hgo hlift hack_le htk.send htk.congestion hft' hrep
          (TcpLayerTopCloseArriveClosingGo.runSack_arg c decoded sg arv.ce (by
            have h1 := TcpLayerArrive.has_ack sg.flags
            rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
            exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hack)))
          (fun at' h0 => (hfin_flight at' h0).2) htime hsmssCap
          (fun _ _ => hla)
        -- `AdvReactionOk`: none on an ACK that does not advance (`pin_facts`), else
        -- `adv_reaction_ok_pinned_any` (we closed first, so the log is not LAST-ACK)
        have h0 : (¬ c.send.una.val < ack.val ∧ pinCong c c2 c' ack = none ∧
            pinCwndRed c c2 ack sg = false) ∨
            AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
              (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] (sampOf c sg.stamps ack tv)) m
              (rttOf c sg.stamps ack tv) (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) := by
          by_cases hadv : c.send.una.val < ack.val
          · exact Or.inr (TcpLayerTopAdvReactionPinned.adv_reaction_ok_pinned_any (m := m) hrel hR
              hRows hslot hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo
              htk.congestion htk.send hiu hlift hadv htv (fun _ => hla))
          · exact Or.inl ⟨hadv, (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
              (t := c.now.val)).2.2.2 hadv⟩
        obtain ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5⟩ :=
          peerFin_finWait1_procRowOk hrel hR hRows hNB hDue hslot hfw1 hfresh hnoKept hcs_nm
            hmatch0 hrec env offers hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin
            hbytes hdata htaken hchecks hact hgo hrun hlift htv hready hclk_le (by rw [hnow, hclk]) hpr_off
            ⟨h0, fun _ => h1, fun _ => peerFin_cong_sync_pinned (bts := bts) (m := m) (tv := tv)
              (ceHon := arv.ce && ecnOn c) hR hcs_nm hmatch0 hrec env hopen hiu
              hseg hsyn hack hfin hgo hlift htk hft' _⟩
        exact ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5, hrqA,
          TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_urgent (bts := bts) hRows hslot hmatch0 env
            (Or.inr (Or.inl hfw1)) hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks.1 hchecks.2 hgo hrun
            htaken _ _ _, hftA⟩
    · obtain ⟨hum, -, -, -, -⟩ := TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot hcs_nm hmatch0 hfw2
      have hnadv : ¬ c.send.una.val < ack.val := by rw [hum]; omega
      have hs0 : sampOf c sg.stamps ack tv = none := by unfold sampOf; simp [hnadv]
      have hreadyE : established inc.agreed
          (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
            (sampOf c sg.stamps ack tv))]) = true :=
        TcpLayerTopCloseArrivePeerFinInputs.peerFin_est_after_of_una_ne hmatch0 env
          (by rw [hfw2]; trivial) hsyn
          (TcpLayerTopCloseArrivePeerFinInputs.peerFin_una_ne_iss_of_not_finWait1 hRows hslot
            (by rw [hfw2]; trivial) (by rw [hfw2]; intro h0; cases h0))
      have hready0 : established inc.agreed
          (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none)]) = true := by
        rwa [hs0] at hreadyE
      have hpr_off := peerFin_hpr_off hRows hslot (by rw [hfw2]; trivial) hrec
      have hsub := peerFin_finWait2_reaction (s' := s') (tv := tv) hrel hR hRows hNB hDue hslot
        hfw2 hfresh hnoKept hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc
        hnc hnet hloc hdst hsrc hrr hverd hrst hsyn hack hfin htaken hchecks hingress hact
        hgo hrun hlift hack_le hready0
      obtain ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5⟩ :=
        peerFin_finWait2_procRowOk hrel hR hRows hNB hslot hfw2 hfresh hnoKept hcs_nm
          hmatch0 hrec env offers hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin
          hbytes hdata htaken hchecks hact hgo hrun hlift hack_le hreadyE hclk_le hpr_off hsub
      exact ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5, hrqA,
        TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_urgent (bts := bts) hRows hslot hmatch0 env
          (Or.inr (Or.inr hfw2)) hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks.1 hchecks.2 hgo hrun
          htaken _ _ _, hftA⟩
  other_fin := by
    intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
      bytes netR decoded ack tv hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env offers hnow
      hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin
      hchecks hingress hact hgo hrun hlift hlo hhi htv hcw hbare hunt hkj hkept hclk howed hstart hlen hkey
      hturn hrepo hadvo hdm hda hcnt hother hat
    have hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := fun h => by
      rw [hrr] at h; cases h
    obtain ⟨ce, hce, hce_back, hok⟩ :=
      leaf.other_fin hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env offers hnow hrecv hdec
        hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin
        hchecks hingress hact hgo hrun hlift hlo hhi htv hcw hbare hunt hkj hkept hclk howed hstart hlen
        hkey hturn hrepo hadvo hdm hda hcnt hother hat
    -- The row has not taken the peer's FIN and takes text: ESTABLISHED (`est_recv_fin`),
    -- FIN-WAIT-1 (`RowReads.recv_fin_state`), FIN-WAIT-2 (`TcpLayerTopDataGeneralGoTakesText.finWait2_recv_fin`);
    -- CLOSE-WAIT has taken it (`RowReads.recv_fin_state`), which `hcw` excludes.
    have hpre : c.recv.fin = false ∧
        (c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) := by
      cases hs : c.state with
      | Established => exact ⟨hRows.est_recv_fin at_ c hslot hs, Or.inl rfl⟩
      | FinWait1 => exact ⟨hrec.2.1.recv_fin_state.2 hs, Or.inr (Or.inl rfl)⟩
      | FinWait2 => exact ⟨TcpLayerTopDataGeneralGoTakesText.finWait2_recv_fin hmatch0 hs, Or.inr (Or.inr rfl)⟩
      | CloseWait => exact (hcw ⟨hs, hrec.2.1.recv_fin_state.1 hs⟩).elim
      | _ => exact absurd hst (by rw [hs]; simp [IsOpenDataState])
    have hfl : arv.segment.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
    have hr' : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
    have hsyn' : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
    have hack' : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
    -- The processed row keeps a four-tuple: past the ACK check (`ack_go_facts`: the row stays
    -- ESTABLISHED / FIN-WAIT-1 / FIN-WAIT-2) the receive tail (`openTailOut`, with or without a
    -- FIN held beyond RCV.NXT) leaves the text stage's row in a state of `OpenTailState`, and
    -- the final row keeps that state.
    have hft0 := open_data_has_four_tuple hst
    have hwf := hRows.slot_wf at_ c hslot
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle, -, -, hedge, -, -, -, -, -, -,
      -, -, -, -, -, hroom, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft0
    have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
    have hnot := TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hmatch0.early_above_next hft0)
    have hbytes := (TcpLayerTopDataGeneralGo.segRel_of_take hdec hsg
      (by rw [← hbts]; exact hrecv) hrep).2.1
    obtain ⟨-, h2recv, -, -, -, -, -, -, h2st⟩ := TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws)
      (runsLaw laws) env hgo
    have h2st' : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
      rcases h2st with e | ⟨-, e⟩ | ⟨e, -⟩
      · rw [e]; exact hpre.2
      · exact Or.inr (Or.inr e)
      · rcases hpre.2 with e' | e' | e' <;> rw [e'] at e <;> cases e
    have hverdG := TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key env hrst hsyn hack
      ⟨hv1, hv2⟩ hact
    have hout := TcpLayerTopOpenGoTail.openTailOut (bufLaw laws) (runsLaw laws) env hwf.1
      hwf.2.2.2.2.2.2.2.1 hroom hle hedge' hnot hseg hrst hsyn hack hverdG hpre.1 hbytes hgo
      hrun h2st'
    -- The decision's queue (`peerFin_other_queue`): no FIN kept, let through at a zero window,
    -- or a FIN kept beyond RCV.NXT, with the log's queue history (`queue_history_of_reads`).
    have hrq : ReceiveQueueOk inc.agreed inc.proto (openRx c c.now.val bts arv .process
        (ce && ecnOn c)
        (TcpLayerTopDataRunsMem.boardSeqs
          (TcpLayerSackInv.boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) (sampOf c sg.stamps ack tv)) :=
      TcpLayerTopCloseArrivePeerFinQueue.peerFin_other_queue (c2 := c2) (c' := c') env hmatch0
        (TcpLayerTopCloseArrivePeerFinQueue.queue_history_of_reads hR hmatch0.in_names hcs_nm)
        hpre.1 hpre.2 hwf.1 hwf.2.2.2.2.2.2.2.1 hroom hle hedge' hseg hrst hsyn hack hfin hverdG
        hbytes hgo hrun h2st' rfl rfl rfl rfl rfl rfl
    have htkT : TcpLayerTopRowRecovery.TailKeep c2 c' :=
      (TcpLayerTopOpenGoTail.open_tail_facts (bufLaw laws) (runsLaw laws) env hgo h2st' hout).1
    have hfour' : HasFourTuple c'.state := by
      obtain ⟨c3, c4, c5, c6, a1, a2, a3, a4, a5, -, -, h56, -, -, -, hfinal⟩ := hout
      have h5st : c5.state = c2.state := by
        obtain ⟨h5eq, -⟩ := TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (iR := _)
          (iM := _) (eR := _) (eM := _) (c2 := c2) (isAcc := rxInWin c arv.segment)
          (by rw [h2recv]; exact env.next_lim) a1 a2 a3 a4 a5
        rw [h5eq]
      have h6 : HasFourTuple c6.state := by
        rcases h56 with e | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e, -⟩ | ⟨-, e⟩
        · rw [e, h5st]
          rcases h2st' with e2 | e2 | e2 <;> rw [e2] <;> trivial
        all_goals rw [e]; trivial
      rcases hfinal with ⟨-, u, -, e⟩ | ⟨-, e⟩ <;> rw [e] <;> exact h6
    -- `ReactionStep`. Past our SYN: `peerFin_est_bare_adv_reaction_step` on an advancing ACK,
    -- `peerFin_nonAdv_reaction_step` on one that does not advance, the tail keeping the ACK
    -- check's send and congestion state (`htkT`). At SND.UNA = ISS (FIN-WAIT-1 only): the ACK
    -- of our SYN takes no SACK entry (`peerFin_fw1_iss_ack`), and an ACK of nothing keeps the
    -- congestion and ECN state (`fw1_iss_dup_cong`: `handle_ece` returns while SND.UNA = ISS,
    -- RFC 3168 section 6.1.1), so the reaction list is empty either way.
    have hft : HasFourTuple c.state := open_data_has_four_tuple hst
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
      TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
        (by rw [hcs_nm]; simp)
    have hsackArg := TcpLayerTopCloseArriveClosingGo.runSack_arg c decoded sg arv.ce (by
      have h1 := TcpLayerArrive.has_ack sg.flags
      rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
      exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hack))
    have hstep : ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c)
          (TcpLayerTopDataRunsMem.boardSeqs
            (TcpLayerSackInv.boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
            (keptPeerFin c').toList) (sampOf c sg.stamps ack tv)) m ::
          burstEs c.now.val (rttOf c sg.stamps ack tv) (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
            (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg))
        (pinReaction c c2 c' ack sg c.now.val) := by
      by_cases hui : c.send.una = c.send.iss
      · have hfw1 : c.state = .FinWait1 := by
          by_contra hne
          have h0 := peerFin_iss_lt_una_of_not_finWait1 hRows hslot env hst hne
          rw [hui] at h0; exact absurd h0 (Nat.lt_irrefl _)
        by_cases hadv : c.send.una.val < ack.val
        · have hnl : c.recv.next.val < 2 ^ 62 := by
            rw [← show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide]; exact env.next_lim
          obtain ⟨pos, hpos, -⟩ := TcpLayerAcceptable.ok_of_spec
            (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hnl)
          obtain ⟨-, -, -, hnf2, -, -⟩ :=
            peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env hfw1 hui hgo hlift hpos hlo hhi hadv
          rw [((pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
            (t := c.now.val)).2.1 hadv (fun hE => hnf2 hE.1)).2.2]
          exact TcpLayerTopDataGeneralGoReact.reactionStep_nil _ _ _ _ _ _
        · have hcong := (hrec.2.1.fw1_syn_cong (Or.inl hfw1) hui).1
          have hmax2 := TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_max_le hRows hslot hmatch0 hfw1 hui
          obtain ⟨-, -, -, -, -, -, -, hkc, hke⟩ := TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_dup_cong
            (runsLaw laws) hgo (Or.inl hfw1) hui env.sacked env.cong env.max_lim env.una_le_max hmax2
            hlift hlo (Nat.le_of_not_lt hadv)
          have hnE : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack := fun hE => by
            have h0 := hE.1
            rw [hkc] at h0
            exact hcong.not_fast h0
          have hru : c'.ecn.reduced_until = c.ecn.reduced_until := by
            rw [TcpLayerTopOpenGoTail.open_tail_ecn (bufLaw laws) (runsLaw laws) env hgo hout, hke]
          have hcc : c'.congestion = c.congestion := htkT.cong.trans hkc
          have hpr : pinReaction c c2 c' ack sg c.now.val = [] := by
            unfold pinReaction
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnE), ite_eq_right_of_eq_false _ _ (eq_false hadv)]
            unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
            exact ite_eq_left_of_eq_true _ _ (eq_true ⟨by rw [hcc], by rw [hcc], hru⟩)
          rw [hpr]
          exact TcpLayerTopDataGeneralGoReact.reactionStep_nil _ _ _ _ _ _
      · have hiu : c.send.iss.val < c.send.una.val := by
          have := env.iss_le_una
          have hne : c.send.una.val ≠ c.send.iss.val := fun e => hui (UScalar.eq_of_val_eq e)
          omega
        have hestL : established inc.agreed inc.proto = true := by
          have hss := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
          unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
        have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now)
          (bts := bts) (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hst) hcs_nm
          hmatch0 hrec hnet hsyn
        have hsmssCap : ∀ samp : Option UInt32, c.congestion.mss.val ≤
            smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
              (entries inc.log ++ [Entry.received (openRx c c.now.val bts arv .process
                (ce && ecnOn c)
                (TcpLayerTopDataRunsMem.boardSeqs
                  (TcpLayerSackInv.boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
                  (keptPeerFin c').toList) samp) m]) := fun samp => by
          simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
            hrb.smss_cap hestL hrr (ce && ecnOn c) samp none none
              (TcpLayerTopDataRunsMem.boardSeqs
                (TcpLayerSackInv.boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
                (keptPeerFin c').toList)
        by_cases hadv : c.send.una.val < ack.val
        · have hourFin : ∀ at' : U64, c.send.fin = .Sent at' → at'.val + 1 = c.send.max.val := by
            intro at' h0
            rcases hpre.2 with e | e | e
            · rw [hRows.est_fin_none at_ c hslot e] at h0; cases h0
            · exact (TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot hcs_nm hmatch0
                (Or.inr (Or.inr e)) at' h0).2
            · obtain ⟨hum, -, -, -, -⟩ := TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR
                hRows hslot hcs_nm hmatch0 e
              rw [hum] at hadv; omega
          exact peerFin_est_bare_adv_reaction_step hR hcs_nm hmatch0 hrec env (open_data_state6 hst) hiu hseg hsyn hack
            hgo hlift hadv hhi htkT.send htkT.cong hfour' hrep hsackArg hourFin htime (hsmssCap _)
        · have hrn : rttOf c sg.stamps ack tv = none := by simp [rttOf, hadv]
          obtain ⟨hpc, hpr⟩ :=
            (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)).2.2.2 hadv
          rw [hrn, hpc, hpr]
          refine peerFin_nonAdv_reaction_step hR hcs_nm hmatch0 hrec env hst hiu
            (fun e => (TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot hcs_nm
              hmatch0 e).1)
            hseg hsyn hack hfin hgo hlift hadv htkT.send htkT.cong hrep hsackArg htime (hsmssCap _)
            (fun _ => ?_)
          rcases hpre.2 with e | e | e
          · exact (peerFin_close_flags_of_fin_unsent hmatch0 hft
              (Or.inl (hRows.est_fin_none at_ c hslot e))).1
          · exact peerFin_lastAck_of_closed_first hmatch0 (Or.inl e) hpre.1
          · exact peerFin_lastAck_of_closed_first hmatch0 (Or.inr e) hpre.1
    -- `AdvReactionOk`. An ACK that does not advance carries no record, no cut and no sample
    -- (`pin_facts`, `peerFin_nonAdv_advReactionOk`, the urgent report unread:
    -- `advReactionOk_urg_of_noCong`). Past our SYN, `adv_reaction_ok_pinned_any` with the tail
    -- keeping the ACK check's send and congestion state (`htkT`); at SND.UNA = ISS (FIN-WAIT-1
    -- only) the ACK of our SYN, which establishes the log: `peerFin_fw1_iss_adv_reaction`.
    have hreact : AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
        (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c)
          (TcpLayerTopDataRunsMem.boardSeqs
            (TcpLayerSackInv.boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
            (keptPeerFin c').toList) (sampOf c sg.stamps ack tv)) m
        (rttOf c sg.stamps ack tv) (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
        (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) := by
      by_cases hadv : c.send.una.val < ack.val
      · by_cases hui : c.send.una = c.send.iss
        · have hfw1 : c.state = .FinWait1 := by
            by_contra hne
            have h0 := peerFin_iss_lt_una_of_not_finWait1 hRows hslot env hst hne
            rw [hui] at h0; exact absurd h0 (Nat.lt_irrefl _)
          have hsyn' : arv.segment.isSyn = false := by simpa [Segment.isSyn] using hsyn
          have hsA := (TcpLayerTopDataGeneralGoRttInputs.advancing_post_una
            (x := openRx c c.now.val bts arv .process (ce && ecnOn c)
              (TcpLayerTopDataRunsMem.boardSeqs
                (TcpLayerSackInv.boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
                (keptPeerFin c').toList) (sampOf c sg.stamps ack tv))
            hmatch0 hft env.iss_lo env.iss_le_una env.una_le_max env.max_lim env.flight_le hseg.ack
            rfl hack hlift hadv hhi).2.2 hui
          have hest' : established inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv
              .process (ce && ecnOn c)
              (TcpLayerTopDataRunsMem.boardSeqs
                (TcpLayerSackInv.boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
                (keptPeerFin c').toList) (sampOf c sg.stamps ack tv))]) = true := by
            unfold established
            rw [TcpLayerTopCloseArriveTwRfc.peerSyn_snoc_tw (Or.inl hsyn'), env.peer_syn, hsA]
            rfl
          exact peerFin_fw1_iss_adv_reaction hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hrst
            hsyn hack hnet hdst hsrc hrr hfw1 hui hpre.1 hgo hlift hlo hhi hadv htv htkT.cong hest'
        · have hiu : c.send.iss.val < c.send.una.val := by
            have := env.iss_le_una
            have hne : c.send.una.val ≠ c.send.iss.val := fun e => hui (UScalar.eq_of_val_eq e)
            omega
          refine TcpLayerTopAdvReactionPinned.adv_reaction_ok_pinned_any hrel hR hRows hslot hcs_nm
            hmatch0 hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo htkT.cong htkT.send hiu
            hlift hadv htv (fun _ => ?_)
          rcases hpre.2 with e | e | e
          · exact (peerFin_close_flags_of_fin_unsent hmatch0 hft
              (Or.inl (hRows.est_fin_none at_ c hslot e))).1
          · exact peerFin_lastAck_of_closed_first hmatch0 (Or.inl e) hpre.1
          · exact peerFin_lastAck_of_closed_first hmatch0 (Or.inr e) hpre.1
      · have hrn : rttOf c sg.stamps ack tv = none := by simp [rttOf, hadv]
        have hsn : sampOf c sg.stamps ack tv = none := by unfold sampOf; simp [hadv]
        obtain ⟨hpc, hpr⟩ :=
          (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)).2.2.2 hadv
        rw [hrn, hsn, hpc, hpr]
        have hst6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
            c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
          rcases hpre.2 with e | e | e
          · exact Or.inl e
          · exact Or.inr (Or.inl e)
          · exact Or.inr (Or.inr (Or.inl e))
        have hiss_max := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot hst6
          (by rw [hcs_nm]; simp) hmatch0
        exact TcpLayerTopDataArriveOtherGoKeptQuiet.advReactionOk_urg_of_noCong _
          (peerFin_nonAdv_advReactionOk (bts := bts) (m := m) hmatch0 env hft hiss_max hseg hack hgo
            hlift hadv)
    -- RCV.NXT of the processed row is below `seq.LIMIT` (`ProcRowOk.slot_wf`).
    have hbound : c'.recv.next.val < seq.LIMIT.val := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hne', -, -, hedge', -⟩ :=
        hok.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hfour'
      omega
    have hcap : c.recv_buffer.len.val ≤ Usize.max / 2 := by
      have hrw := (hRows.slot_wf at_ c hslot).1
      have := hrw.1
      have := hrw.2.1
      omega
    obtain ⟨-, -, -, hreports⟩ := TcpLayerTopCloseArrivePeerFinGoRow.peerFin_go_host
      (bufLaw laws) (runsLaw laws) env hst hr' hchecks.1 hchecks.2 hsyn' hack' hgo hrun hbound
    obtain ⟨hnone, hsome, hrem⟩ := hreports hcap hpre.1 hpre.2
    -- The converse urgent clause, against the log (`go_urgent_report_log`): the run's report
    -- whenever the log after the receive is established and an urgent offset is past the
    -- octets received. The reactions are the pinned list's, each at `now` (`pin_facts`).
    have hnss : c.state ≠ .SynSent := by
      rcases hpre.2 with e | e | e <;> rw [e] <;> intro h0 <;> cases h0
    have hsync0 : phase inc.agreed inc.proto = .synchronized := by
      rw [hmatch0.phase_eq]
      rcases hpre.2 with e | e | e <;> simp [rowPhase, e]
    have hph : phase inc.agreed inc.proto ≠ .synSent := by
      rw [hsync0]; intro h0; cases h0
    -- The log after the receive is synchronized (ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 before
    -- the receive; RFC 9293 3.10.7.4 processes URG in each, also before our SYN is acked).
    let xq : Rx := openRx c c.now.val bts arv .process (ce && ecnOn c)
      (TcpLayerTopDataRunsMem.boardSeqs
        (TcpLayerSackInv.boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
        (keptPeerFin c').toList) (sampOf c sg.stamps ack tv)
    have hsyncA : phase inc.agreed (inc.proto ++ [.received xq]) = .synchronized :=
      TcpLayerTopCloseArriveClosingGoMatch.phase_snoc_synchronized _ _ xq hsyn hsync0
    have hurgL := TcpLayerTopDataGeneralGo.go_urgent_report_log (bufLaw laws) (runsLaw laws)
      (c6 := c') (x := xq) hmatch0 (open_data_has_four_tuple hst) hnss hph hpre.1 hseg hsyncA rfl
      hrem
    exact ⟨ce, _, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg, _, _, _, hce, hce_back, hrq,
      hurgL.1,
      hurgL.2,
      hreact,
      fun e he => ((pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
        (t := c.now.val)).1 e he).1,
      hstep,
      fun h0 => ⟨congrArg conn.Reports.pending (hnone h0),
        by unfold rowPendingReports; rw [hnone h0]⟩,
      hsome, hfour', hok,
      peerFin_other_rtoEst (bts := bts) (m := m) (ceHon := ce && ecnOn c)
        (optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
        (optCong := pinCong c c2 c' ack) (emitCwndRed := pinCwndRed c c2 ack sg)
        hR hRows hNB hslot hcs_nm hmatch0 hrec env hpre.2 hseg hsyn hack hfin hgo hlift hlo hhi htv
        htkT ((pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
          (t := c.now.val)).1)⟩

/-- Drop-in `PeerFinGoPlusStep` from `PeerFinGoLeafResidual`. -/
theorem peerFinGoPlusStep_of_leaf (leaf : PeerFinGoLeafResidual)
    (untaken : TcpLayerTopCloseArrivePeerFinInputs.PeerFinUntakenStep)
    (keptJoin : TcpLayerTopCloseArrivePeerFinInputs.PeerFinKeptJoinStep) : PeerFinGoPlusStep :=
  peerFinGoPlusStep_of_inputsResidual (peerFinGoInputsResidual_of_leaf leaf) untaken keptJoin

/-- Drop-in quiet peer-`<FIN>` arrival over `TcpTopInvPlus` from `PeerFinGoLeafResidual`. -/
theorem peerFin_arrival_quiet_plus_of_leaf {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (relPlus : TcpTopInvPlus mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row true)
    (openRow : IsOpenDataState row.state)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (leaf : PeerFinGoLeafResidual)
    (untaken : TcpLayerTopCloseArrivePeerFinInputs.PeerFinUntakenStep)
    (keptJoin : TcpLayerTopCloseArrivePeerFinInputs.PeerFinKeptJoinStep) :
    ArriveObl mem laws config key s l h now b :=
  peerFin_arrival_quiet_plus now b relPlus selected openRow quiet (peerFinGoPlusStep_of_leaf leaf untaken keptJoin)

/-- Drop-in full peer-`<FIN>` arrival over `TcpTopInvPlus` from `PeerFinGoLeafResidual`. -/
theorem peerFin_arrival_plus_of_leaf {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (relPlus : TcpTopInvPlus mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row true)
    (openRow : IsOpenDataState row.state)
    (leaf : PeerFinGoLeafResidual)
    (untaken : TcpLayerTopCloseArrivePeerFinInputs.PeerFinUntakenStep)
    (keptJoin : TcpLayerTopCloseArrivePeerFinInputs.PeerFinKeptJoinStep)
    (onDue : row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR →
      ArriveObl mem laws config key s l h now b) :
    ArriveObl mem laws config key s l h now b :=
  peerFin_arrival_plus now b relPlus selected openRow (peerFinGoPlusStep_of_leaf leaf untaken keptJoin) onDue

end LeafResidual

#print axioms peerFinGoInputsResidual_of_leaf

#print axioms peerFinGoPlusStep_of_leaf

#print axioms peerFin_arrival_quiet_plus_of_leaf

#print axioms peerFin_arrival_plus_of_leaf

end TcpLayerTopCloseArrivePeerFinResidual
