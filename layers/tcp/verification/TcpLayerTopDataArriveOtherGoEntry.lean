import TcpLayerTopDataArriveQuietResidual
import TcpLayerTopCloseArriveClosingGoEntry
import TcpLayerTopCloseArrivePeerFinResidualCongSync

/-! # The ESTABLISHED advancing ACK that takes the SACK entry (`TcpLayerTopDataArriveOtherGoEntry`)

RFC 6675 section 5, RFC 6582 section 3.2: an advancing ACK that enters SACK loss recovery
(`advEntered`: from outside fast recovery, or after a full ACK in it), with or without an
ECN-Echo, any URG, on an ESTABLISHED row whose text stops before a retained FIN's run or is
absent (`TailGeometry`). The receive's burst carries the congestion record of the values the ACK
left before the entry (`exitCong`), no `cwndReduced`, and the reaction list is the entry's loss
reaction (`entryReaction`, with `cwndReduced` when the window was reduced, `pinEntryRed`): the
pieces the CLOSE-WAIT / CLOSING / LAST-ACK rows use (`TcpLayerTopCloseArriveClosingGoEntry`).

* `est_entry_reaction_ok`: `AdvReactionOk` of the pre-entry record (`entry_reaction_of`).
* `otherGoEstAdvEntryStep_holds`: the arm `EstAdvEntrySlice` of `other_go`, through
  `est_adv_procOut_gen` with `ReactionStep` from `peerFin_est_bare_adv_reaction_step`,
  `cong_sync` from `peerFin_est_bare_adv_cong_sync_any`, `ecn_sync` from
  `peerFin_entry_ecn_sync`, and `cubic_sync` vacuous: the entry ends the CUBIC epoch
  (`peerFin_adv_entry_epoch`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopPhases
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep reactCall)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs tailEs advRest)
open TcpLayerTopDataGeneralGoAdvCong (headEs)
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered entryReaction)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf open_rtt_inputs)
open TcpLayerTopDataProcBurst (optEntry optCwnd)
open TcpLayerTopRowsInvPlus (RowRecords)
open TcpLayerTopDataArriveQuietInputs
open TcpLayerTopDataArriveQuietResidual
open TcpLayerTopCloseArrivePeerFinResidual (exitCong pinEntryRed)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveOtherGoEntry

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **`AdvReactionOk` of the pre-entry record on an ESTABLISHED row** (`entry_reaction_of`), for
every queue and urgent report of the arrival. -/
theorem est_entry_reaction_ok
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (htailSend : c'.send = c2.send) (htailFour : HasFourTuple c'.state)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hent : advEntered c c2 ack) :
    ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv))
        m (rttOf c sg.stamps ack tv) optUrg (exitCong c2) false := by
  intro q optUrg
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hiu : c.send.iss.val < c.send.una.val := by
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra hge
    have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases hne heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established
    rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hack_le : ack.val ≤ c.send.max.val := by
    obtain ⟨ack', hlift', _, hle'⟩ := open_go_ack_lift env hgo
    rw [hlift] at hlift'
    obtain rfl := TcpLayerArrive.ok_inj hlift'
    exact hle'
  have hunaq := est_adv_post_una (bts := bts) (m := m) (ce := ce) (tv := tv) hR hRows hslot
    hcs_nm hmatch0 env hseg hrst hsyn hack hgo hrun hest hrfin htailSend htailFour hfin hverd hbytes
    hlift hadv q
  have hnew : acksNew inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)) = true := by
    unfold acksNew
    rw [env.snd_una, hunaq, ← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := env.flight_le; omega),
      Bool.and_eq_true, decide_eq_true_eq]
    have := env.flight_le
    constructor <;> omega
  obtain ⟨_, hrtt⟩ := open_rtt_inputs (config := config) (key := key)
    hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  have hrb := open_go_records_bundle (now := c.now) (bts := bts) (arv := arv) (m := m) (sg := sg)
    hrel hR hRows hslot (Or.inl (by simp [IsOpenDataState, hest])) hcs_nm hmatch0 hrec hnet hsyn
  exact TcpLayerTopCloseArriveClosingGoEntry.entry_reaction_of hmatch0 env hft
    (by rw [hest]; intro h0; cases h0) (by rw [hest]; intro h0; cases h0)
    (by rw [hest]; intro h0; cases h0) hiu hadv hack_le hgo hlift hent
    (est_adv_saved_loss_flight hR hcs_nm hmatch0 hft hestL) hunaq hnew
    (hrb.smss_cap hestL hrr (ce && ecnOn c) (sampOf c sg.stamps ack tv)
      (rttOf c sg.stamps ack tv) optUrg q)
    (fun r hr => hrtt bts (ce && ecnOn c) q r hr)
    (est_adv_honce hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack hdst hsrc
      hgo hrun hest hrfin htailSend htailFour hfin hverd hbytes hlift hadv htv q)

#print axioms est_entry_reaction_ok

/-- **The ESTABLISHED advancing ACK that takes the SACK entry** (`EstAdvEntrySlice`):
`est_adv_procOut_gen` with the pre-entry record (`exitCong`), no `cwndReduced` in the burst and
the entry's loss reaction (`entryReaction`). -/
theorem otherGoEstAdvEntryStep_holds : OtherGoEstAdvEntryStep := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce ack hcase
    hrel hR hRows hNB hDue hslot hopen hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun
    hlift hsack hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨hest, hverd, geom, hadv, hent⟩ := hcase
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hst6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := Or.inl hest
  have hrfin : c.recv.fin = false := hRows.est_recv_fin at_ c hslot hest
  have hfinN : c.send.fin = .None := hRows.est_fin_none at_ c hslot hest
  have hiu : c.send.iss.val < c.send.una.val := by
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra hge
    have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases hne heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  obtain ⟨net0, -, -, het0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
    (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hseg, hbytes, _, _⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hs_le : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hrel.clock_inv.clock_eq]
    exact TcpLayerTopDataKept.latest_le_clock l now
  have hc_le : c.now.val ≤ s'.clock.val := by rw [hnow, hclk]
  have hret_imp : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    rw [hrr]; intro h0; cases h0
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle, -, -, hedge, -, -, -, -, -, -,
    -, -, -, -, -, hroom, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  -- the receive tail keeps the ACK check's send side, congestion, RTT and ECN steps
  obtain ⟨hrt', -, -, -, tSend, -, tState, tRtt, -, -, -, -, -, -, -, tAgr, tCold, tView, -,
      tState2, -, -, -, tWin, tLast⟩ :=
    TcpLayerTopDataGeneralGoAdvTail.go_tail_keep (bufLaw laws) (runsLaw laws) env hmatch0 hwf.1
      hwf.2.2.2.2.2.2.2.1 hroom hle hedge' hseg hrst hsyn hack hgo hrun (Or.inl hest)
      (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin geom hfin hverd
      hbytes
  simp only [TcpLayerTopDataGeneralGoHost.ackView, Prod.mk.injEq] at tView
  have tCong : c'.congestion = c2.congestion := tView.2.2.2.2.1
  have tCc : c'.cc = c2.cc := tView.2.2.2.2.2.1
  have tEnds : c'.ends = c2.ends := tView.2.2.2.2.2.2.1
  have tFour : HasFourTuple c'.state := by rw [tState, hest]; trivial
  obtain ⟨-, tEcn, -⟩ := TcpLayerTopDataGeneralGoSameAckFields.go_slice_ecn_tail (bufLaw laws)
    (runsLaw laws) env hmatch0 hwf.1 hwf.2.2.2.2.2.2.2.1 hroom hle hedge' hseg hrst hsyn hack hgo
    hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin
    geom hfin hverd hbytes
  have hreact := est_entry_reaction_ok (bts := bts) (m := m) (tv := tv) hrel hR hRows hslot
    hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo hrun hest hrfin
    tSend tFour hfin hverd hbytes hlift hadv htv hent
  have hack_le : ack.val ≤ c.send.max.val := by
    obtain ⟨ack', hlift', _, hle'⟩ := open_go_ack_lift env hgo
    rw [hlift] at hlift'
    obtain rfl := TcpLayerArrive.ok_inj hlift'
    exact hle'
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established
    rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc hmem
  have hrb := open_go_records_bundle (now := c.now) (bts := bts) (arv := arv) (m := m) (sg := sg)
    hrel hR hRows hslot (Or.inl (by simp [IsOpenDataState, hest])) hcs_nm hmatch0 hrec hnet hsyn
  have hsaved := est_adv_saved_loss_flight hR hcs_nm hmatch0 hft hestL
  let rs := entryReaction c' c.now.val (pinEntryRed c c2 sg)
  have hpinR := TcpLayerTopCloseArrivePeerFinResidual.pinned_reactions (c := c) (c2 := c2)
    (c' := c') (ack := ack) (t := c.now.val) (red := pinEntryRed c c2 sg) (rs := rs)
    (fun hn => absurd hent hn) (fun _ => rfl)
  obtain ⟨hcg, hcr, hpr⟩ := (TcpLayerTopCloseArrivePeerFinResidual.pin_facts (c := c) (c2 := c2)
    (c' := c') (ack := ack) (sg := sg) (t := c.now.val)).2.2.1 hent
  -- `ReactionStep`: the pinned witnesses on the SACK entry
  have hstep : ∀ q (optUrg : Option Nat),
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q
            (sampOf c sg.stamps ack tv)) m ::
          burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg (exitCong c2) false)
        rs := by
    intro q optUrg
    have hsmssCap : c.congestion.mss.val ≤
        smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
          (entries inc.log ++ [Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q
            (sampOf c sg.stamps ack tv)) m]) := by
      simpa [headEs, optEntry] using
        hrb.smss_cap hestL hrr (ce && ecnOn c) (sampOf c sg.stamps ack tv) none none q
    have h0 := TcpLayerTopCloseArrivePeerFinResidual.peerFin_est_bare_adv_reaction_step
      (optRtt := rttOf c sg.stamps ack tv) (q := q) (optUrg := optUrg) hR hcs_nm hmatch0 hrec env
      hst6 hiu hseg hsyn hack hgo hlift hadv hack_le tSend tCong tFour hrep hsack
      (fun at' h0 => by rw [hfinN] at h0; cases h0) htime hsmssCap
    rw [hcg hadv, hcr, hpr] at h0
    exact h0
  subst hbts
  obtain ⟨c5, c6, hout, _⟩ := est_adv_procOut_gen (s' := s')
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg rfl hrep hdisc
    hce hce_back hnet hloc hdst hsrc hret_imp hingress hrst hsyn hack hfin hest hrfin
    geom (fun _ => het0.2.2.2.2.1) hverd hgo hrun hlift hadv htv hs_le hc_le
    (exitCong c2) false rs hreact (fun e he => (hpinR e he).1) (fun e he => (hpinR e he).2) hstep
    (fun q optUrg huna' _ hrto => by
      refine ⟨?_, ?_, ?_⟩
      · -- `cong_sync`
        exact (TcpLayerTopCloseArrivePeerFinResidual.peerFin_est_bare_adv_cong_sync_any
          (m := m) (t := c.now.val) (optRtt := rttOf c sg.stamps ack tv)
          (reduced := pinEntryRed c c2 sg) (bts := tcpOcts bytes.val) (ceHon := ce && ecnOn c)
          (samp := sampOf c sg.stamps ack tv) (q := q) (optUrg := optUrg)
          hR hcs_nm hmatch0 hrec env hst6 hiu hseg hsyn hack hgo hlift hadv tSend tCong tCold
          tAgr tEnds tWin tLast tFour).2 hent
      · -- `ecn_sync`
        have heq : burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg (exitCong c2) false ++ rs =
            (headEs c.now.val (rttOf c sg.stamps ack tv) optUrg ++
              optEntry (exitCong c2) (Entry.congestion c.now.val)) ++
            (Entry.lossDetected c.now.val (UInt32.ofNat c'.send.una.val) ::
              Entry.congestion c.now.val ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
                c'.congestion.mss.val⟩ ::
              optCwnd (pinEntryRed c c2 sg) c.now.val) := by
          rw [TcpLayerTopCloseArrivePeerFinResidual.burstEs_exit_eq]
          rfl
        rw [heq] at hrto ⊢
        dsimp only [Fld.holds] at hrto
        have hrto' := (hrto tFour).1
        rw [TcpLayerTopDataGeneralGoLog.procInc_entries] at hrto'
        exact TcpLayerTopCloseArrivePeerFinResidual.peerFin_entry_ecn_sync
          (ce := ce) (t := c.now.val) (optRtt := rttOf c sg.stamps ack tv) (optUrg := optUrg)
          (hfiniss := hrec.2.1.fin_past_iss)
          (hfinmax := fun at' h0 => by rw [hfinN] at h0; cases h0)
          env hmatch0 hst6 hseg hsyn hgo (by rw [tState2, hest]; intro h0; cases h0) tAgr tSend
          tRtt tEcn (fun _ => hrt') (Or.inl hiu) rfl rfl rfl hlift hadv huna' hrb.ecn_off_quiet hrto' hent
          (by rw [tState, hest]; intro h0; cases h0) hsaved
      · -- `cubic_sync`: the entry ends the CUBIC epoch
        dsimp only [Fld.holds, rowCubicSync]
        intro _ _ hon
        have hep := TcpLayerTopCloseArrivePeerFinResidual.peerFin_adv_entry_epoch hR hcs_nm hmatch0
          env hst6 hiu hgo hlift hadv hent
        rw [tCc, hep] at hon
        cases hon)
  exact ⟨ce && ecnOn c, _, _, _, _, _, hout⟩

#print axioms otherGoEstAdvEntryStep_holds

end TcpLayerTopDataArriveOtherGoEntry
