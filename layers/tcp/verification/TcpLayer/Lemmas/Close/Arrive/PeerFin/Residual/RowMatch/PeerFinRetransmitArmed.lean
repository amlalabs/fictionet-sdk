import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.SlotRows
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Due.Keep.TakeGeneralRetake
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk.HandleEceHoldClock
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk.SameAckEcnWalk
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (IdleClauses)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (CrossingAckCompatible)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open una_lt_max_of_earliest)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArrivePeerFin (PeerFinGoStep open_data_state_ne open_data_state6
  open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords deviceMtu TcpTopInvPlus)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Infrastructure

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **The retransmission timer of the processed open-data row with data outstanding**
(`unacked_retransmit_armed`, RFC 6298 section 5.1: while data is outstanding the timer runs),
outside TIME-WAIT. On an ACK of new data short of SND.MAX the ACK check leaves the timer armed
(`AckRtoArmed`, RFC 6298 section 5.3), which the host clock reads through the old row's
`EcnHoldClock` (`ack_rto_armed_at_host`). On an ACK of nothing new SND.UNA and SND.MAX are the
old row's, whose `DueInv` clause gives a running timer, the clock past the RTO or a queued FIN;
the ACK check keeps the timer or arms it at now plus the RTO (`handle_ece`, RFC 3168 section
6.1.2), keeps the estimator and the FIN, and never clears the timer hold (`same_ack_ecn_walk`,
`same_ack_handle_ece`, `duplicate_ecn`). The receive tail keeps the timer, the estimator, the
hold and the send record, and raises `owes`. -/
theorem peerFin_retransmit_armed {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c) (hst : IsOpenDataState c.state)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (hHoldClock : EcnHoldClock c s.clock)
    (hclk : s.clock.val ≤ s'.clock.val) (hnow_le : c.now.val ≤ s'.clock.val)
    (howes' : c'.owes = true)
    (hecn_hold : c'.state ≠ .TimeWait → c'.ecn.timer_hold = c2.ecn.timer_hold)
    (hrt_eq : c'.state ≠ .TimeWait → c'.timers.retransmit = c2.timers.retransmit) :
    c'.state ≠ .TimeWait → c'.send.una.val < c'.send.max.val →
      c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock := by
  intro hntw hlt
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hncl : c.state ≠ .Closed := (open_data_state_ne hst).1
  have hntw0 : c.state ≠ .TimeWait := (open_data_state_ne hst).2.1
  have hnl : c.state ≠ .Listen := (open_data_state_ne hst).2.2.1
  have hcl : c.state ≠ .Closing := fun h => by simp [IsOpenDataState, h] at hst
  have hla : c.state ≠ .LastAck := fun h => by simp [IsOpenDataState, h] at hst
  have hact : ActiveRowInc deviceMtu mem laws s cs l at_ c inc :=
    ⟨hslot, hncl, by rw [hcs_nm]; simp, hmatch0⟩
  have o_rhi : c.rtt.rto.val ≤ 60000 :=
    ((hRows.connected hslot hft)).rto_max
  have hfl' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have huna_lim := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨ack, step', c2', hstep', hlift', hout, hin2, harmed, -, -, -, -, hsame, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (Nat.lt_of_le_of_lt env.iss_le_una huna_lim)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim) huna_lim env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl'
  rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    hrangeInside.window_range
  have inRangeFacts := hin2 hrangeInside
  have a_una := inRangeFacts.una_after
  have a_max := inRangeFacts.max_kept
  have a_now := inRangeFacts.clock_kept
  have hfa := inRangeFacts.fin_transition
  have hst2 := (open_data_ack_go_fields hst (slotWf_of_rowsInv hRows hslot)
    (hRows.cold_mask_sound _ _ hslot) hlift' hgo).state_after
  have hc2_ne : c2.state ≠ .Closed ∧ c2.state ≠ .TimeWait := by
    rcases TcpLayerTopDataArriveDueKeep.open_cases hst with h0 | h0 | h0 | h0 <;> rw [h0] at hst2
    · simp [hst2]
    · have finWait (acked : Prop) [Decidable acked] :
          (if acked then conn.State.FinWait2 else conn.State.FinWait1) ≠ .Closed ∧
          (if acked then conn.State.FinWait2 else conn.State.FinWait1) ≠ .TimeWait := by
        by_cases h : acked <;> simp [h]
      rw [hst2]
      exact finWait _
    · simp [hst2]
    · simp [hst2]
  have k_send : c'.send = c2.send := htk.send
  have k_rtt : c'.rtt = c2.rtt := htk.rtt
  have k_rt : c'.timers.retransmit = c2.timers.retransmit := hrt_eq hntw
  have k_hold : c'.ecn.timer_hold = c2.ecn.timer_hold := hecn_hold hntw
  have hready' : RowReadyOrDeferred c' := Or.inl howes'
  by_cases hadv : c.send.una.val < ack.val
  · -- An ACK of new data short of SND.MAX: the timer is armed.
    have hu2 : c2.send.una = ack := by rw [a_una]; simp [hadv]
    have hackmax : ack.val < c.send.max.val := by
      have e1 : c'.send.una = ack := by rw [k_send]; exact hu2
      have e2 : c'.send.max = c.send.max := by rw [k_send]; exact a_max
      rw [e1, e2] at hlt
      exact hlt
    rcases TcpLayerTopDataGeneralGo.ack_rto_armed_at_host (harmed hadv hackmax hc2_ne.1 hc2_ne.2)
        hHoldClock hft hntw0 o_rhi hclk hnow_le (by rw [a_now]; exact hnow_le) with fin | prog
    · exact Or.inl (by rw [k_rt]; exact fin)
    · exact Or.inr (prog.of_frame (by rw [k_rtt]) (fun h => by rw [k_hold]; exact h)
        (Nat.le_refl _))
  · -- An ACK of nothing new: the data was outstanding on the old row.
    have hle : ack.val ≤ c.send.una.val := Nat.le_of_not_lt hadv
    have e_una : c'.send.una = c.send.una := by rw [k_send, a_una]; simp [hadv]
    have e_max : c'.send.max = c.send.max := by rw [k_send]; exact a_max
    have hlt0 : c.send.una.val < c.send.max.val := by
      rw [← e_una, ← e_max]
      exact hlt
    -- SND.UNA does not move, so the FIN is kept in every state
    have hfin2 : c2.send.fin = c.send.fin := by
      refine bool_cases (b := match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false) (fun h => (hfa.1 h).2.2.2.2.1) (fun h => ?_)
      by_cases hfw1 : c.state = .FinWait1
      · exact ((hfa.2 h).1 hfw1).2.2.2.2.2.1
      · exact ((hfa.2 h).2.2.2 hfw1 hcl hla).2.2.2.2.1
    -- the estimator kept, the timer kept or armed at now plus the RTO
    have hkr : c2.rtt = c.rtt ∧ (c2.timers.retransmit = c.timers.retransmit ∨
        c2.timers.retransmit =
          core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)) := by
      by_cases hfw1 : c.state = .FinWait1
      · obtain ⟨step3, c3, r, hrun3, -, -, -, -, -, -, -, -, -, -, r_same, -, -, -, -, r_after⟩ :=
          TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _
            (bufLaw laws) (runsLaw laws) c sg sack sackLen ack hlift' hrangeInside env.state env.cold
            env.send_buf env.flight.planning env.sacked env.iss_lo (Nat.lt_of_le_of_lt env.iss_le_una huna_lim)
            env.iss_le_una env.una_le_max (le_of_lt env.max_lim) huna_lim env.next_lim
            env.send_shift env.cong env.rtt_valid env.rtt_bounded hfl'
        rw [hgo] at hrun3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
        obtain ⟨hrtt, -, -, ⟨hrt, -⟩, -⟩ := r_same hadv
        have hcr : c2.rtt = r.rtt ∧ c2.timers.retransmit = r.timers.retransmit := by
          refine bool_cases (b := match c.send.fin with
            | .Sent at' =>
              decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
            | _ => false) (fun h => by rw [(r_after.1 h).2]; exact ⟨rfl, rfl⟩) (fun h => ?_)
          obtain ⟨-, hfw_off, hfw_on⟩ := r_after.2.1 h hfw1
          cases hri : r.idle with
          | Off => rw [hfw_off hri]; unfold TcpEffect.armedFinWait2; split <;> exact ⟨rfl, rfl⟩
          | On =>
            obtain ⟨idl, w, e, -, -⟩ := hfw_on hri
            rw [e]; unfold TcpEffect.armedFinWait2; split <;> exact ⟨rfl, rfl⟩
        exact ⟨hcr.1.trans hrtt, by rw [hcr.2]; exact hrt⟩
      · obtain ⟨hrtt, -, -, ⟨hrt, -⟩, -⟩ := hsame hfw1 hcl hla hrangeInside hadv
        exact ⟨hrtt, hrt⟩
    -- the timer hold is never cleared
    have hkeep : c.ecn.timer_hold = true → c2.ecn.timer_hold = true := by
      intro hh
      obtain ⟨s1, s2, s3, ece, newSack, e1ecn, e1tim, e1cong, e1una, e1max, e1fin, e1now, e1rtt, ⟨-, e1iss⟩,
          hecev, hcall, hskip, hframe, -, -, -, -, -, hdup0, hnodup0, hk30, -⟩ :=
        TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_walk (runsLaw laws) env.sacked
          huna_lim env.cong env.state hgo hlift' hle
      have hk3 := (hk30.imp_left (Or.imp_left And.left)).resolve_right (fun h => hc2_ne.2 h.2)
      have fmss := hframe.mss_kept
      obtain ⟨-, -, -, c24, -, -⟩ :=
        TcpLayerTopDataGeneralGoSameAckFields.same_ack_handle_ece (sg := sg) e1ecn e1tim e1cong
          e1una e1max e1fin e1now e1rtt e1iss hecev hcall hskip
      have hmss2 : s2.congestion.mss.val ≤ 65535 := by rw [fmss]; exact env.cong.1
      have h32 : s3.ecn.timer_hold = s2.ecn.timer_hold := by
        by_cases hB : ack = c.send.una ∧ sg.text = 0#usize ∧
            ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
            c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val
        · exact (TcpLayerTopDataGeneralGoSameAckFields.duplicate_ecn hmss2 (hdup0 hB.1 hB.2)).2.1
        · have e3 := hnodup0 (fun hA hc => hB ⟨hA, hc⟩)
          rw [e3]
      have hc3 : c2.ecn.timer_hold = s3.ecn.timer_hold := by
        rcases hk3 with k | k
        · rw [k.1]
        · rw [k.1]
          unfold TcpLayerArrive.sackEntryEcn
          split <;> rfl
      rw [hc3, h32]
      exact c24 hh
    have e_rtt : c'.rtt = c.rtt := k_rtt.trans hkr.1
    have e_fin : c'.send.fin = c.send.fin := by rw [k_send]; exact hfin2
    have e_hold : c.ecn.timer_hold = true → c'.ecn.timer_hold = true := fun h => by
      rw [k_hold]; exact hkeep h
    rcases hkr.2 with hk | hk
    · rcases hDue.unacked_retransmit_armed at_ c inc hact hlt0 with h | h | h
      · exact Or.inl (by rw [k_rt, hk]; exact h)
      · exact Or.inr (h.of_frame (by rw [e_rtt]) e_hold hclk)
      · exact absurd h hnl
    · rcases TcpLayerTopDataGeneralGo.rto_deadline_armed c with h | h
      · exact Or.inl (by rw [k_rt, hk]; exact h)
      · exact Or.inr (Or.inl (by rw [e_rtt]; omega))

end Infrastructure
end TcpLayerTopCloseArrivePeerFinResidual
