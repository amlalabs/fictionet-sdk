import TcpLayerTopCloseArriveClosingGoClasses

/-! # The CLOSE-WAIT arm of `other_go` by ACK class (`TcpLayerTopDataArriveOtherGoCloseWait`)

RFC 9293 section 3.10.7.4. A CLOSE-WAIT row has taken the peer's FIN
(`TcpLayerTopRowReads.RowReads.recv_fin_state`), so the segment's text is ignored (seventh check,
CLOSE-WAIT STATE: "This should not occur, since a FIN has been received from the remote side.
Ignore the segment text."), and our FIN is not sent. `otherGoCloseWaitStep_holds` proves
`TcpLayerTopDataArriveQuietResidual.OtherGoCloseWaitStep`: the premises of
`DataQuietGoLeafResidual.other_go` make the `Ctx` of
`TcpLayerTopCloseArriveClosingGoClasses` (no crossing SYN,ACK on a synchronized row, the run's
TSval), the slice `CloseWaitClassSlice` picks the ACK class (A, E, F, E3 at the third duplicate
ACK, B advancing), the class gives `Out` with the retransmission timer of the processed row
`close_go_retransmit_armed_cw`, and `procOut_of_out` gives `ProcOut`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralClassify
open TcpLayerTopDataArriveQuietResidual (OtherGoCloseWaitStep CloseWaitClassSlice)
open TcpLayerTopCloseArriveClosingGoClasses

set_option autoImplicit false

namespace TcpLayerTopDataArriveOtherGoCloseWait

/-- **The CLOSE-WAIT arm of `other_go` for the ACK classes proved on CLOSE-WAIT.** -/
theorem otherGoCloseWaitStep_holds : OtherGoCloseWaitStep := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce ack hcase
    hrel hR hRows hNB hDue hslot hopen hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts _ hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack _ hingress hact hgo hrun
    hlift hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨hcw, hcls⟩ := hcase
  -- CLOSE-WAIT: SND.UNA ≠ ISS (`RowsInv.syn_una_iss_sync`), so ISS < SND.UNA.
  have hiu : c.send.iss.val < c.send.una.val := by
    have hne := TcpLayerTopCloseArrivePeerFinInputs.peerFin_una_ne_iss_of_not_finWait1 hRows hslot
      hopen (by rw [hcw]; intro h; cases h)
    have hle := env.iss_le_una
    have hne' : c.send.una.val ≠ c.send.iss.val := fun h => hne (UScalar.eq_of_val_eq h)
    omega
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  have H : Ctx mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg bytes
      netR decoded sack sack_len ce ack tv :=
    ⟨hrel, hR, hRows, hNB, hDue, hslot, Or.inl hcw, hcs_nm, hmatch0, hrec, env, hnow, hrecv, hdec,
      hsg, hbts, hrep, hdisc,
      (fun x _ => crossingSynAck_false_of_synchronized inc.agreed inc.proto x env.phase), hce,
      hce_back, hnet, hloc, hdst, hsrc, hrr, hv1, hv2, hrst, hsyn, hack, hingress, hact, hgo, hrun,
      hclk, howed, hstart, hlen, hkey, hturn, hrepo, hadvo, hdm, hda, hcnt, hother, hat, hlift, htv⟩
  have hretx := close_go_retransmit_armed_cw H hcw
  rcases hcls with ⟨hnf, hnf2, hncut, hgrow⟩ | ⟨hnf, hent, hak, htext, hnofin, hflight, hguard⟩ |
    ⟨hf, hadv, hno_ent, hncut⟩
  · rcases Nat.lt_trichotomy c.send.una.val ack.val with hlt | heq | hgt
    · obtain ⟨_, _, _, _, hout⟩ := classA_out H ⟨hiu, hnf, hnf2, hncut, hlt⟩ hretx
        (fun hcub hca hup => by
          rcases hgrow with hn | hreno | hss | hno
          · exact absurd hlt hn
          · rw [hreno] at hcub; cases hcub
          · exact absurd hss (Nat.not_le.mpr hca)
          · exact absurd hno (Nat.not_le.mpr hup))
      exact procOut_of_out H hout
    · obtain ⟨_, _, _, _, hout⟩ := classE_out H ⟨hiu, hnf, hnf2, hncut, heq.symm⟩ hretx
      exact procOut_of_out H hout
    · obtain ⟨_, _, _, _, hout⟩ := classF_out H ⟨hiu, hnf, hnf2, hncut, hgt⟩ hretx
      exact procOut_of_out H hout
  · obtain ⟨_, _, _, _, hout⟩ := classE3_third_out H
      ⟨hiu, hnf, hent, by rw [hak]; exact Nat.lt_irrefl _⟩ ⟨hak, htext, hnofin, hflight, hguard⟩
      hretx
    exact procOut_of_out H hout
  · obtain ⟨_, _, _, _, hout⟩ := classB_adv_out H hiu hretx hf hadv hno_ent hncut
    exact procOut_of_out H hout

#print axioms otherGoCloseWaitStep_holds

end TcpLayerTopDataArriveOtherGoCloseWait
