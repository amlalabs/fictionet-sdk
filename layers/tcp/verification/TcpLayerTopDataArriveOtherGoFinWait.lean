import TcpLayerTopDataArriveQuietResidual
import TcpLayerTopDataGeneralGoReactCongSameAckCongestion
import TcpLayerTopDataArriveOtherGoSackEntry
import TcpLayerTopReducedWindowCut
import TcpLayerTopCloseArriveClosingGoClasses
import TcpLayerTopDataArriveOtherGoZeroWindow

/-! # FIN-WAIT-1 and FIN-WAIT-2 ACKs of nothing new (`TcpLayerTopDataArriveOtherGoFinWait`)

RFC 9293 section 3.10.7.4, FIN-WAIT-1 STATE and FIN-WAIT-2 STATE: "In addition to the
processing for the ESTABLISHED state", FIN-WAIT-1 enters FIN-WAIT-2 when the ACK acknowledges our
FIN. An ACK that does not pass SND.UNA acknowledges nothing new, so it leaves our FIN as it is and
the row keeps its state (`TcpLayerTopDataGeneralGoTakesText.textAckKept_of_not_advancing`); the
segment's text is then processed as in ESTABLISHED (RFC 9293 section 3.10.7.4, seventh check).

`otherGoFinWaitSameStep_holds` proves `TcpLayerTopDataArriveQuietResidual.OtherGoFinWaitSameStep`
from the ESTABLISHED producers, which take every state that takes text (`TakesText`):
- a duplicate ACK at SND.UNA (RFC 5681 section 3.2): `est_same_ack_third_procOut_from_row`;
- an old ACK, or a non-duplicate ACK at SND.UNA, whose ACK check keeps the recovery state, without
  an ECN-Echo cut: `est_same_ack_quiet_no_eceCut_procOut`, the round's send count read by
  `same_ack_congestion` (`SackRoundRead`);
- a SACK entry at SND.UNA (RFC 6675 section 5):
  `TcpLayerTopDataArriveOtherGoSackEntry.est_same_ack_sack_entry_procOut`.
The peer's FIN is not taken on either row (`takesText_recv_fin`).

`otherGoFinWait1AdvStep_holds` proves `OtherGoFinWait1AdvStep`: a FIN-WAIT-1 advancing ACK keeps
the state or, when it covers our FIN, moves the row to FIN-WAIT-2 (`AdvKept`, `ackedState`), so
the ESTABLISHED advancing producer
`est_adv_procOut_no_cut` applies, with the reaction from `adv_open_reaction_ok_any` (or
`adv_fast_reaction_ok_any` in fast recovery).

`fastCut_vacuous`: a slice of `other_go` whose row is in fast recovery and whose segment would cut
for ECN-Echo is empty (`TcpLayerTopReducedWindowCut.not_eceCut_of_fast`; RFC 3168 section 6.1.2,
at most one reduction per window of data).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopPhases
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut segRel_of_take)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopDataGeneralGoSameAckReact
  (quietEntry_react urgent_quiet_entries quietReaction_quiet)
open TcpLayerTopRowsInvPlus (RowRecords)
open TcpLayerTopDataArriveQuietInputs
open TcpLayerTopDataArriveQuietResidual
  (OtherGoKeptStepOf OtherGoFinWaitSameStep FinWaitSameSlice same_ack_retrans_sync_any quiet_slice_noadv_guard
   est_same_ack_quiet_no_eceCut_procOut est_same_ack_third_procOut_from_row)
open TcpLayerTopDataGeneralGoTakesText
  (TakesText TextAckKept AdvKept takesText_recv_fin textAckKept_of_not_advancing)
open TcpLayerTopDataArriveQuietResidual
  (FinWait1AdvSlice OtherGoFinWait1AdvStep est_adv_procOut_no_cut tail_ack_keep_of_geometry)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)

set_option autoImplicit false

namespace TcpLayerTopDataArriveOtherGoFinWait

/-- **The FIN-WAIT-1 / FIN-WAIT-2 arm of `other_go` at an ACK of nothing new**
(`FinWaitSameSlice`): the row takes text and keeps its state (`TextAckKept` from
`textAckKept_of_not_advancing`), the peer's FIN is not taken (`takesText_recv_fin`), the history
of a retained FIN from `HostReads`; then the duplicate-ACK producer or the quiet producer. -/
theorem otherGoFinWaitSameStep_holds : OtherGoFinWaitSameStep := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce ack hcase
    hrel hR hRows hNB hDue hslot hopen hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun
    hlift hsack hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨hst, hverd, geom, hiu, hna, harm⟩ := hcase
  have hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce := Or.inl hverd
  have hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true :=
    fun h _ => hce_back h
  have ht : TakesText c.state := by
    rcases hst with h0 | h0
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr h0)
  have hft : HasFourTuple c.state := ht.hasFourTuple
  have hrfin : c.recv.fin = false :=
    takesText_recv_fin hRows hslot hmatch0 hrec.2.1.recv_fin_state ht
  have hkf1 : TextAckKept c sg :=
    textAckKept_of_not_advancing hR hRows hslot hcs_nm hmatch0 hiu (fun a ha => by
      rw [hlift] at ha
      obtain rfl := TcpLayerArrive.ok_inj ha
      exact hna)
  obtain ⟨net0, -, -, het0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
    (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _))
  have hs_le : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hrel.clock_inv.clock_eq]
    exact TcpLayerTopDataKept.latest_le_clock l now
  have hc_le : c.now.val ≤ s'.clock.val := by rw [hnow, hclk]
  have hret_imp : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    rw [hrr]; intro h0; cases h0
  obtain ⟨hseg, hbytes, _, _⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  rcases harm with ⟨hak, hthird⟩ | ⟨whichAck, hrecKept, hncut⟩ | ⟨hak, hnt, hentered⟩
  · -- a duplicate ACK at SND.UNA, with or without URG
    subst hbts
    obtain ⟨u, _, hout, _⟩ := est_same_ack_third_procOut_from_row (s' := s')
      hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
      hce hce_back hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack hfin ht hkf1
      hrfin geom (fun _ => het0.2.2.2.2.1) hverd hak hgo hrun hthird hs_le hc_le
    exact ⟨ce && ecnOn c, _, none, _, _, u, hout⟩
  · -- an old ACK, or a non-duplicate ACK at SND.UNA: the recovery state kept, no cut
    obtain ⟨hnoadv, guard⟩ := quiet_slice_noadv_guard env hseg hlift whichAck
    have hsent : TcpLayerTopDataGeneralGoReactCong.SackRoundRead c c2 := by
      have hlim : c.send.una.val < seq.LIMIT.val :=
        Nat.lt_of_le_of_lt env.una_le_max env.max_lim
      have hopen6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
          c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
        rcases hst with h0 | h0
        · exact Or.inr (Or.inl h0)
        · exact Or.inr (Or.inr (Or.inl h0))
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, oldRound, sameRound⟩ :=
        TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
          (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
          (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim
          env.cong env.cold (Nat.le_trans env.iss_lo env.iss_le_una)
          (Nat.le_of_lt env.max_lim) hopen6 hgo hlift (Nat.le_of_not_lt hna)
      by_cases hold : ack.val < c.send.una.val
      · exact oldRound hold
      · have hackEq : ack = c.send.una := UScalar.eq_of_val_eq (by omega)
        exact sameRound hackEq hrecKept (hmatch0.repair_sack_sync hft)
    subst hbts
    obtain ⟨u, _, hout, _⟩ := est_same_ack_quiet_no_eceCut_procOut (s' := s')
      hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
      hce hce_back hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack hfin
      ht hkf1 hrfin geom (fun _ => het0.2.2.2.2.1) hverd hnoadv hgo hrun guard hrecKept hsent
      hncut hs_le hc_le
      (fun u _ =>
        same_ack_retrans_sync_any hR hRows hslot hcs_nm hmatch0 env hseg hrst hsyn hack hgo
          hrun ht hkf1 hrfin geom hfin hverd hbytes hnoadv rfl rfl rfl
          (fun e he => quietEntry_react (urgent_quiet_entries _ u _
            (quietReaction_quiet c c' c.now.val (decide (eceCut c sg))) e he)))
    exact ⟨ce && ecnOn c, _, none, _, _, u, hout⟩
  · -- a SACK entry at SND.UNA (RFC 6675 section 5)
    subst hbts
    obtain ⟨u, _, hout, _⟩ :=
      TcpLayerTopDataArriveOtherGoSackEntry.est_same_ack_sack_entry_procOut (s' := s')
        hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
        hce hce_back hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack hfin ht hkf1
        hrfin geom (fun _ => het0.2.2.2.2.1) hverd hak hgo hrun hsack hnt hentered hs_le hc_le
    exact ⟨ce && ecnOn c, _, none, _, _, u, hout⟩

#print axioms otherGoFinWaitSameStep_holds

/-- **The FIN-WAIT-1 advancing arm of `other_go`** (`FinWait1AdvSlice`): the ACK passes SND.UNA
and stops short of our FIN, so the row keeps FIN-WAIT-1 (`AdvKept`); the peer's FIN is not taken
(`takesText_recv_fin`), the history of a retained FIN from `HostReads`; then the ESTABLISHED
advancing producer. -/
theorem otherGoFinWait1AdvStep_holds : OtherGoFinWait1AdvStep := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce ack hcase
    hrel hR hRows hNB hDue hslot hopen hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun
    hlift hsack hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨hfw1, hverdCase, hiu, hadv, hno_ent, hncut⟩ := hcase
  have ht : TakesText c.state := Or.inr (Or.inl hfw1)
  have hrfin : c.recv.fin = false :=
    takesText_recv_fin hRows hslot hmatch0 hrec.2.1.recv_fin_state ht
  have hk : AdvKept c sg := by
    refine ⟨Or.inr hfw1, fun _ => ⟨hiu, fun a ha => ⟨fun _ hna => ?_, fun h2 => ?_⟩⟩⟩
    · rw [hlift] at ha
      obtain rfl := TcpLayerArrive.ok_inj ha
      exact absurd hadv hna
    · rw [hfw1] at h2; cases h2
  obtain ⟨net0, -, -, het0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
    (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _))
  have hs_le : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hrel.clock_inv.clock_eq]
    exact TcpLayerTopDataKept.latest_le_clock l now
  have hc_le : c.now.val ≤ s'.clock.val := by rw [hnow, hclk]
  have hret_imp : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    rw [hrr]; intro h0; cases h0
  obtain ⟨hseg, hbytes, _, _⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  -- The run, CE mark and verdict the accepted producers take: outside the window, the run with
  -- `ce = false` (`run_ce_false`; a zero window holds no retained FIN).
  obtain ⟨ce0, hrun0, hce0, hceB0, hverd, geom⟩ : ∃ ce0 : Bool,
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce0 =
          ok (arrive.Reply.None, c') ∧
      (ce0 = true → arv.ce = true) ∧
      (arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce0 = true) ∧
      TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce0 ∧
      TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg := by
    rcases hverdCase with ⟨hacc, geom⟩ | hout
    · exact ⟨ce, hrun, hce, fun h0 _ => hce_back h0, Or.inl hacc, geom⟩
    · obtain ⟨hw0, hseqz⟩ :=
        TcpLayerTopDataArriveQuietResidual.outsideWindow_zeroWindow_of_actionOk (config := config) (key := key)
        env c.now.val bts arv false [] none (hact false [] none) hout hrst hsyn hack
      have hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment false :=
        Or.inr ⟨hout, rfl, hw0, hseqz⟩
      have hnoKept : ¬ TcpLayerArrive.KeptFin c := by
        have hw := hw0
        unfold TcpLayerTopDataGeneralRx.rxRcvWnd at hw
        change ¬ (c.recv.next.val ≤ c.recv_cold.early_fin.val ∧
          c.recv_cold.early_fin.val < c.recv.edge.val)
        omega
      exact ⟨false, TcpLayerTopDataArriveOtherGoZeroWindow.run_ce_false env hseg hrst hsyn hack
          hverd (TcpLayerTopDataGeneralRx.rxInWin_of_outside hout) hgo hrun,
        (fun h0 => by cases h0), (fun _ hv => by rw [hout] at hv; cases hv), hverd, Or.inl hnoKept⟩
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  have hreact : ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce0 && ecnOn c) q (sampOf c sg.stamps ack tv))
        m (rttOf c sg.stamps ack tv) optUrg
        (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
        false := by
    subst hbts
    obtain ⟨tailCong, tailSend, -⟩ := tail_ack_keep_of_geometry hRows hslot hmatch0 env
      hseg hrst hsyn hack hgo hrun0 hk hrfin geom hfin hverd hbytes
    intro q optUrg
    by_cases hfast : c.congestion.recovery = .Fast
    · exact TcpLayerTopCloseArriveClosingGoClasses.adv_fast_reaction_ok_any hrel hR hRows hslot
        hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo tailCong tailSend hiu
        hlift hadv htv hfast hno_ent
    exact TcpLayerTopCloseArriveClosingGoClasses.adv_open_reaction_ok_any optUrg hrel hR hRows hslot
      hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo tailCong tailSend hiu
      hlift hadv htv hfast hno_ent hncut
  obtain ⟨c5, c6, hout, _⟩ := est_adv_procOut_no_cut (s' := s')
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts hrep hdisc
    hce0 hceB0 hnet hloc hdst hsrc hret_imp hingress hrst hsyn hack hfin hk hrfin
    geom (fun _ => het0.2.2.2.2.1) hverd hgo hrun0 hlift hadv htv hno_ent hncut hs_le hc_le
    hreact
  exact ⟨ce0 && ecnOn c, _, _, _, _, _, hout⟩

#print axioms otherGoFinWait1AdvStep_holds

/-- **The empty fast-recovery ECN-Echo cut slices of `other_go`**: an ECN-Echo on a row in fast
recovery is no cut (`TcpLayerTopReducedWindowCut.not_eceCut_of_fast`), so a slice that implies
both holds on no step. -/
theorem fastCut_vacuous
    {slice : (M Bf Rn Rw Ow : Type) → (mem : memory.Memory M Bf Rn Rw Ow) → TcpStorageLaws mem →
      conn.Conn Bf Rn → conn.Conn Bf Rn → conn.Conn Bf Rn → Arrival → arrive.Seg → U64 → Prop}
    (hvac : ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
      {laws : TcpStorageLaws mem} {c c2 c' : conn.Conn Bf Rn} {arv : Arrival} {sg : arrive.Seg}
      {ack : U64}, slice M Bf Rn Rw Ow mem laws c c2 c' arv sg ack →
        c.congestion.recovery = .Fast ∧ eceCut c sg) :
    OtherGoKeptStepOf slice := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce ack hs _hrel _hR _hRows _hNB _hDue _hslot hopen _hcs_nm
    _hmatch0 hrec
  obtain ⟨hf, hcut⟩ := hvac hs
  exact (TcpLayerTopReducedWindowCut.not_eceCut_of_fast hrec.2.1
    (TcpLayerTopCloseArrivePeerFin.open_data_has_four_tuple hopen) hf hcut).elim

#print axioms fastCut_vacuous

end TcpLayerTopDataArriveOtherGoFinWait
