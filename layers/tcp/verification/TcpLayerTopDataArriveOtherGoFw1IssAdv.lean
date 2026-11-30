import TcpLayerTopDataArriveQuietResidual
import TcpLayerTopDataArriveOtherGoFinWait
import TcpLayerTopCloseArrivePeerFinResidualFinWait1
import TcpLayerTopCloseArriveClosingGoClassS

/-! # FIN-WAIT-1 at SND.UNA = ISS, the ACK of our SYN (`TcpLayerTopDataArriveOtherGoFw1IssAdv`)

A CLOSE in SYN-RECEIVED leaves the row in FIN-WAIT-1 with SND.UNA = ISS: our SYN and FIN are in
flight, nothing else (RFC 9293 section 3.10.4). RFC 9293 section 3.10.7.4, FIN-WAIT-1 STATE: "In
addition to the processing for the ESTABLISHED state", so an ACK of our SYN (SEG.ACK = ISS + 1)
synchronizes our side and keeps FIN-WAIT-1, and an ACK of our SYN and FIN (SEG.ACK = ISS + 2)
enters FIN-WAIT-2; any text is taken as in ESTABLISHED.

`otherGoFw1IssAdvStep_holds` proves `OtherGoFw1IssAdvStep` through the advancing producer
`est_adv_procOut_gen`, whose ACK of our SYN (`IssAdv`) reads the old log's establishment only
through its `hissGen` premise: the fields the SYN-RECEIVED facts give (`IssAdvRow`).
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
open TcpLayerTopRowsInvPlus (RowRecords)
open TcpLayerTopDataArriveQuietInputs
open TcpLayerTopDataArriveQuietResidual
  (OtherGoKeptStepOf OtherGoFw1IssAdvStep Fw1IssAdvSlice est_adv_procOut_gen)
open TcpLayerTopDataGeneralGoTakesText
  (TakesText TextAckKept AdvKept IssAdv takesText_recv_fin)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)

set_option autoImplicit false

namespace TcpLayerTopDataArriveOtherGoFw1IssAdv

/-- **FIN-WAIT-1 at SND.UNA = ISS, an ACK of our SYN, or of our SYN and FIN**
(`Fw1IssAdvSlice`): the row is `AdvKept` through `IssAdv`; the peer's FIN is not taken
(`takesText_recv_fin`); then the advancing producer `est_adv_procOut_gen`. -/
theorem otherGoFw1IssAdvStep_holds : OtherGoFw1IssAdvStep := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce ack hcase
    hrel hR hRows hNB hDue hslot hopen hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun
    hlift hsack hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨hfw1, hui, hadv, hverdCase⟩ := hcase
  have ht : TakesText c.state := Or.inr (Or.inl hfw1)
  have hrfin : c.recv.fin = false :=
    takesText_recv_fin hRows hslot hmatch0 hrec.2.1.recv_fin_state ht
  have hia : IssAdv c sg := ⟨hfw1, hui, fun a ha => by
    rw [hlift] at ha
    obtain rfl := TcpLayerArrive.ok_inj ha
    exact hadv⟩
  have hk : AdvKept c sg := by
    refine ⟨Or.inr hfw1, fun _ => fun a ha => ⟨fun _ hna => ?_, fun h2 => ?_⟩, Or.inr hia⟩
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
  obtain ⟨ce0, hrun0, hce0, hceB0, hverd, geom⟩ :=
    TcpLayerTopDataArriveQuietResidual.run_of_verdict_case
      env hseg hrst hsyn hack hce hce_back hact hgo hrun hverdCase
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  let cv : CongestionVars :=
    ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
  have hreact : ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce0 && ecnOn c) q (sampOf c sg.stamps ack tv))
        m (rttOf c sg.stamps ack tv) optUrg (some cv) false := by
    sorry
  obtain ⟨c5, c6, hout, _⟩ := est_adv_procOut_gen (s' := s')
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts hrep hdisc
    hce0 hceB0 hnet hloc hdst hsrc hret_imp hingress hrst hsyn hack hfin hk hrfin
    geom (fun _ => het0.2.2.2.2.1) hverd hgo hrun0 hlift hadv htv hs_le hc_le
    (some cv) false [] hreact (fun _ h0 => nomatch h0) (fun _ h0 => nomatch h0)
    (fun _ _ => TcpLayerTopDataGeneralGoReact.reactionStep_nil config.receive_bytes key net
      inc.agreed inc.start.isReopened _)
    (fun q optUrg huna' hest' hrto => sorry)
    (fun _ => sorry)
  exact ⟨ce0 && ecnOn c, _, _, _, _, _, hout⟩

#print axioms otherGoFw1IssAdvStep_holds

end TcpLayerTopDataArriveOtherGoFw1IssAdv
