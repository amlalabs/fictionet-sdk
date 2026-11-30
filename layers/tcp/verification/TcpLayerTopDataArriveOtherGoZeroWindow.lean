import TcpLayerTopDataArriveOtherGoSackEntry

/-! # ESTABLISHED arrivals of the zero-window allowance (`TcpLayerTopDataArriveOtherGoZeroWindow`)

RFC 9293 section 3.10.7.4, first check: "If the RCV.WND is zero, no segments will be acceptable,
but special allowance should be made to accept valid ACKs, URGs, and RSTs." On an ESTABLISHED row
the receive verdict `.outsideWindow` is that allowance (`ActionOk` forces RCV.WND = 0 and SEG.SEQ
at RCV.NXT or RCV.NXT + 1, `outsideWindow_zeroWindow_of_actionOk`). The run ignores the CE mark
outside the window (RFC 3168 section 6.1.5; `aogw_ce_untaken`), so it is the run with
`ce = false`, skips `note_timestamp`, takes no text and leaves an ACK owed
(`TcpLayerTopDataGeneralGo.go_slice_recv_tail`). A zero window holds no retained FIN. The
accepted producers take both verdicts (`AcceptOrZeroWindow`); `otherGoEstZeroWindowStep_holds`
proves `TcpLayerTopDataArriveQuietResidual.OtherGoEstZeroWindowStep` by ACK class.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopPhases
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut segRel_of_take)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep reactCall)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopDataGeneralGoSameAckReact (quietEntry_react urgent_quiet_entries quietReaction_quiet)
open TcpLayerTopDataProcBurst (optEntry)
open TcpLayerTopRowsInvPlus (RowRecords)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (boardSeqs)
open TcpLayerTopDataArriveQuietInputs
open TcpLayerTopDataArriveQuietResidual

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveOtherGoZeroWindow

/-- The run of an arrival outside the receive window is the run with `ce = false`
(`aogw_ce_untaken`): the receive test does not accept it. -/
theorem run_ce_false {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs) {sg : arrive.Seg} {seg : Segment} (hseg : SegRel sg seg)
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ce : Bool} {reply : arrive.Reply} {c' : conn.Conn B E}
    (hrst : seg.header.flags.rst = false) (hsyn : seg.header.flags.syn = false)
    (hack : seg.header.flags.ack = true)
    (hverd : AcceptOrZeroWindow c seg false) (hout : rxInWin c seg = false)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len false =
      ok (reply, c') := by
  obtain ⟨hm', hpass, hAcc⟩ := TcpLayerTopDataGeneralGo.go_checks_any lwB lwE env hseg hrst hsyn hverd
  have hfl : seg.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  obtain ⟨L, W, isAcc, -, -, -, -, hL, hW, hacc, -⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail_shape iR iM eR eM c sg bytes sack sack_len ce
      reply c' c2 hrun hr' hm' hpass hsyn' hack' hgo
  have hA : isAcc = false := (hAcc L W isAcc hL hW hacc).trans hout
  subst hA
  rw [← TcpLayerTopDataGeneralGo.aogw_ce_untaken iR iM eR eM c sg bytes sack sack_len ce hL
    hW hacc]
  exact hrun

#print axioms run_ce_false

/-- **The ESTABLISHED zero-window arm of `other_go`** (`EstZeroWindowSlice`): the zero-window
facts from `ActionOk`, the run with `ce = false`, then the accepted producers by ACK class with
the verdict `AcceptOrZeroWindow` and the CE mark not honored. -/
theorem otherGoEstZeroWindowStep_holds : OtherGoEstZeroWindowStep := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce ack hcase
    hrel hR hRows hNB hDue hslot hopen hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun
    hlift hsack hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨hest, hout, harm⟩ := hcase
  have hrfin : c.recv.fin = false := hRows.est_recv_fin at_ c hslot hest
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  obtain ⟨hseg, hbytes, _, _⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  obtain ⟨hw0, hseqz⟩ := outsideWindow_zeroWindow_of_actionOk (config := config) (key := key)
    env c.now.val bts arv false [] none (hact false [] none) hout hrst hsyn hack
  have hverd : AcceptOrZeroWindow c arv.segment false := Or.inr ⟨hout, rfl, hw0, hseqz⟩
  have hrun' := run_ce_false env hseg hrst hsyn hack hverd (rxInWin_of_outside hout) hgo hrun
  have hceF : false = true → arv.ce = true := fun h0 => by cases h0
  have hceB : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → false = true :=
    fun _ hv => by rw [hout] at hv; cases hv
  -- A zero window holds no retained FIN.
  have hnoKept : ¬ TcpLayerArrive.KeptFin c := by
    have hw := hw0
    unfold rxRcvWnd at hw
    change ¬ (c.recv.next.val ≤ c.recv_cold.early_fin.val ∧ c.recv_cold.early_fin.val < c.recv.edge.val)
    omega
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  have hs_le : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hrel.clock_inv.clock_eq]
    exact TcpLayerTopDataKept.latest_le_clock l now
  have hc_le : c.now.val ≤ s'.clock.val := by rw [hnow, hclk]
  have hret_imp : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    rw [hrr]; intro h0; cases h0
  have geom : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg :=
    Or.inl hnoKept
  have history := TcpLayerTopDataGeneralGo.noKeptHistory
    (tcpLocalConfigOf config.receive_bytes key) hnoKept (a := inc.agreed) (p := inc.proto)
  rcases harm with ⟨hadv, hno_ent, hncut⟩ | ⟨hak, hthird | ⟨hnt, hrecKept, hncut⟩ | ⟨hnt, hentered⟩⟩ |
      ⟨hold, hrecKept, hncut⟩
  · -- An advancing ACK that enters no fast recovery, no ECN-Echo cut.
    have hreact : ∀ q (optUrg : Option Nat),
        AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
          (openRx c c.now.val (tcpOcts bytes.val) arv .process (false && ecnOn c) q
            (sampOf c sg.stamps ack tv))
          m (rttOf c sg.stamps ack tv) optUrg
          (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
          false := by
      by_cases hfast : c.congestion.recovery = .Fast
      · obtain ⟨tailCong, tailSend, tailFour⟩ := tail_ack_keep_of_geometry hRows hslot hmatch0 env
          hseg hrst hsyn hack hgo hrun' hest hrfin geom hfin hverd hbytes
        exact est_adv_fast_reaction_ok hrel hR hRows hslot hcs_nm hmatch0 hrec
          env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo hrun' hest hrfin tailCong tailSend
          tailFour hfin hverd hbytes hlift hadv htv hfast hno_ent
      obtain ⟨tailCong, tailSend, tailFour⟩ := tail_ack_keep_of_geometry hRows hslot hmatch0 env
        hseg hrst hsyn hack hgo hrun' hest hrfin geom hfin hverd hbytes
      exact est_adv_cc_reaction_ok hrel hR hRows hslot hcs_nm hmatch0 hrec
        env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo hrun' hest hrfin tailCong tailSend
        tailFour hfin hverd hbytes hlift hadv htv hfast hno_ent hncut
    subst hbts
    obtain ⟨c5, c6, hout', _⟩ := est_adv_procOut_no_cut (s' := s')
      hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg rfl hrep hdisc
      hceF hceB hnet hloc hdst hsrc hret_imp hingress hrst hsyn hack hfin hest hrfin
      geom history hverd hgo hrun' hlift hadv htv hno_ent hncut hs_le hc_le hreact
    exact ⟨false && ecnOn c, _, _, _, _, _, hout'⟩
  · -- The third duplicate ACK.
    subst hbts
    obtain ⟨u, _, hout', _⟩ := est_same_ack_third_procOut_from_row (s' := s')
      hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
      hceF hceB hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack hfin
      (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
      hrfin geom history hverd hak hgo hrun' hthird hs_le hc_le
    exact ⟨false && ecnOn c, _, none, _, _, u, hout'⟩
  · -- SEG.ACK = SND.UNA, not the third duplicate ACK, recovery kept, no ECN-Echo cut.
    obtain ⟨hnoadv, guard⟩ := quiet_slice_noadv_guard env hseg hlift (Or.inr ⟨hak, hnt⟩)
    have hackEq : ack = c.send.una := by
      obtain ⟨lifted, run, _, exactAck⟩ :=
        TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
      rw [hlift] at run
      exact (TcpLayerArrive.ok_inj run).trans (exactAck.mp hak)
    have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, sameRound⟩ :=
      TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
        (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
        (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim
        env.cong env.cold (Nat.le_trans env.iss_lo env.iss_le_una)
        (Nat.le_of_lt env.max_lim) (Or.inl hest) hgo hlift
        (Nat.le_of_eq (congrArg UScalar.val hackEq))
    have hsent := sameRound hackEq hrecKept (hmatch0.repair_sack_sync hft)
    subst hbts
    obtain ⟨u, _, hout', _⟩ := est_same_ack_quiet_no_eceCut_procOut (s' := s')
      hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
      hceF hceB hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack hfin
      (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin geom
      history hverd hnoadv hgo hrun' guard hrecKept hsent hncut hs_le hc_le
      (fun u _ =>
        same_ack_retrans_sync_any hR hRows hslot hcs_nm hmatch0 env hseg hrst hsyn hack hgo
          hrun' (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
          hrfin geom hfin hverd hbytes hnoadv rfl rfl rfl
          (fun e he => quietEntry_react (urgent_quiet_entries _ u _
            (quietReaction_quiet c c' c.now.val (decide (eceCut c sg))) e he)))
    exact ⟨false && ecnOn c, _, none, _, _, u, hout'⟩
  · -- SEG.ACK = SND.UNA, not the third duplicate ACK, the recovery state changed: SACK entry.
    obtain ⟨net0, -, -, het0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
      (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _))
    subst hbts
    obtain ⟨u, _, hout', _⟩ := TcpLayerTopDataArriveOtherGoSackEntry.est_same_ack_sack_entry_procOut
      (s' := s')
      hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
      hceF hceB hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack hfin (Or.inl hest)
      (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
      hrfin geom (fun _ => het0.2.2.2.2.1) hverd hak hgo hrun' hsack hnt hentered hs_le hc_le
    exact ⟨false && ecnOn c, _, none, _, _, u, hout'⟩
  · -- An ACK below SND.UNA, recovery state kept, no ECN-Echo cut: the round reads as
    -- `same_ack_congestion`'s old-ACK conjunct.
    obtain ⟨hnoadv, guard⟩ := quiet_slice_noadv_guard env hseg hlift (Or.inl hold)
    have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, oldRound, -⟩ :=
      TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
        (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
        (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim
        env.cong env.cold (Nat.le_trans env.iss_lo env.iss_le_una)
        (Nat.le_of_lt env.max_lim) (Or.inl hest) hgo hlift (Nat.le_of_lt hold)
    subst hbts
    obtain ⟨u, _, hout', _⟩ := est_same_ack_quiet_no_eceCut_procOut (s' := s')
      hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
      hceF hceB hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack hfin
      (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin geom
      history hverd hnoadv hgo hrun' guard hrecKept (oldRound hold) hncut hs_le hc_le
      (fun u _ =>
        same_ack_retrans_sync_any hR hRows hslot hcs_nm hmatch0 env hseg hrst hsyn hack hgo
          hrun' (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
          hrfin geom hfin hverd hbytes hnoadv rfl rfl rfl
          (fun e he => quietEntry_react (urgent_quiet_entries _ u _
            (quietReaction_quiet c c' c.now.val (decide (eceCut c sg))) e he)))
    exact ⟨false && ecnOn c, _, none, _, _, u, hout'⟩

#print axioms otherGoEstZeroWindowStep_holds

end TcpLayerTopDataArriveOtherGoZeroWindow
