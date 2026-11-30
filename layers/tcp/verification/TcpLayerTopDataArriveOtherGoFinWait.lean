import TcpLayerTopDataArriveQuietResidual
import TcpLayerTopDataGeneralGoReactCongSameAckCongestion
import TcpLayerTopDataArriveOtherGoSackEntry
import TcpLayerTopReducedWindowCut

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
  (TakesText TextAckKept takesText_recv_fin textAckKept_of_not_advancing)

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
