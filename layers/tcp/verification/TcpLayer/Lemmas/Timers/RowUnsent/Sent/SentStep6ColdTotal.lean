import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdTimerEnd
import TcpLayer.Lemmas.Timers.RowUnsent.Sent.SentStep3Total

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersRowUnsent

section Section4A_SentTotal

theorem sent_step6_cold_total {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) (b : output.Built)
    (now end1 i49 : U64) (self5 : conn.Conn Bf Rn)
    (hcm5 : ColdMaskSound self5)
    (hs5_ft : HasFourTuple self5.incarnation.state)
    (hs5_iss : self5.incarnation.send.iss = row.incarnation.send.iss)
    (hs5_una : self5.incarnation.send.una = row.incarnation.send.una)
    (hs5_id : self5.incarnation.idle = row.incarnation.idle)
    (hs5_ag : self5.incarnation.agreed = row.incarnation.agreed)
    (hs5_mss : self5.incarnation.congestion.mss = row.incarnation.congestion.mss) :
    ∃ self6, (if ((self5.incarnation.cold_mask &&&
      ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) != 0#u8) = true then
      output.Conn.sent_cold mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { self5 with incarnation := { self5.incarnation with
          send_cold := { self5.incarnation.send_cold with largest_flight_segment := i49 } } }
        b.plan row.incarnation.send.max end1 now
    else ok { self5 with incarnation := { self5.incarnation with
      send_cold := { self5.incarnation.send_cold with largest_flight_segment := i49 } } }) = ok self6 ∧
    HasFourTuple self6.incarnation.state ∧
    self6.incarnation.send.iss = row.incarnation.send.iss ∧
    self6.incarnation.send.una = row.incarnation.send.una ∧
    self6.incarnation.idle = row.incarnation.idle ∧
    self6.incarnation.agreed = row.incarnation.agreed ∧
    self6.incarnation.congestion.mss = row.incarnation.congestion.mss := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  set pre6 : conn.Conn Bf Rn := { self5 with incarnation := { self5.incarnation with
    send_cold := { self5.incarnation.send_cold with largest_flight_segment := i49 } } }
  have hcm_pre6 : ColdMaskSound pre6 := coldMaskSound_of hcm5 rfl
    (by unfold coldTx; rfl) (fun h => by unfold coldRx at h ⊢; exact h)
  by_cases hmask_nz : ((self5.incarnation.cold_mask &&&
      ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) != 0#u8) = true
  · obtain ⟨self6, hsc6, _, hsc_st, _, _, _, hsc_snd, _, hsc_cg, _, hsc_ag, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      TcpLayerTopTimersEmitSent.sent_cold_spec bR bM eR eM pre6 b.plan row.incarnation.send.max end1 now hcm_pre6
    dsimp only [bR, bM, eR, eM] at hsc6
    simp only [hmask_nz, ↓reduceIte, hsc6]
    refine ⟨self6, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsc_st]; exact hs5_ft
    · rw [hsc_snd]; exact hs5_iss
    · rw [hsc_snd]; exact hs5_una
    · exact (sent_cold_preserves_idle bR bM eR eM hsc6).trans hs5_id
    · rw [hsc_ag]; exact hs5_ag
    · rw [hsc_cg]; exact hs5_mss
  · simp only [hmask_nz, Bool.false_eq_true, ↓reduceIte]
    exact ⟨pre6, rfl, hs5_ft, hs5_iss, hs5_una, hs5_id, hs5_ag, hs5_mss⟩

theorem sent_step5_total {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (row : conn.Conn Bf Rn) (b : output.Built) (syn_fin : U8)
    (idle : Bool) (i1_s5 i2_s5 : U64) (self4 : conn.Conn Bf Rn)
    (hrsh : row.agreed.receive_shift.val ≤ 14)
    (hnxt_lt : row.recv.next.val < seq.LIMIT.val - 1)
    (h4_rest :
      HasFourTuple self4.incarnation.state ∧
      self4.incarnation.send.iss = row.incarnation.send.iss ∧
      self4.incarnation.send.una = row.incarnation.send.una ∧
      self4.incarnation.send.next = row.incarnation.send.next ∧
      self4.incarnation.send.max = row.incarnation.send.max ∧
      self4.incarnation.send.window = row.incarnation.send.window ∧
      self4.incarnation.agreed = row.incarnation.agreed ∧
      self4.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
      self4.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
      self4.incarnation.rtt = row.incarnation.rtt ∧
      self4.incarnation.recv = row.incarnation.recv ∧
      self4.incarnation.cold_mask = row.incarnation.cold_mask ∧
      self4.settings = row.settings ∧
      self4.incarnation.idle = row.incarnation.idle ∧
      self4.incarnation.last_send = row.incarnation.last_send ∧
      self4.incarnation.timers = row.incarnation.timers ∧
      self4.incarnation.retrans = row.incarnation.retrans ∧
      self4.incarnation.ecn = row.incarnation.ecn ∧
      self4.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
      self4.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
      self4.incarnation.recv_cold = row.incarnation.recv_cold ∧
      self4.send_buffer = row.send_buffer ∧
      self4.recv_buffer = row.recv_buffer ∧
      self4.early = row.early ∧
      self4.sacked = row.sacked ∧
      self4.now = row.now ∧
      ColdMaskSound self4) :
  ∃ self5 tc1, (do
    let i3 ← lift (b.plan.flags &&& arrive.ACK)
    if i3 != 0#u8 then do
      let (i4, timer_changed1) ← if self4.incarnation.timers.ack != seq.FAR
        then ok (seq.FAR, true) else ok (self4.incarnation.timers.ack, idle)
      let i5 ← lift (syn_fin &&& arrive.SYN)
      let c ← if i5 != 0#u8 then
          arrive.Conn.offered_syn
            mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst { self4 with
            incarnation := { self4.incarnation with
              ack_owed := false,
              last_ack_sent := self4.incarnation.recv.next,
              timers := { self4.incarnation.timers with ack := i4 },
              send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
              recv := { self4.incarnation.recv with unacknowledged := 0#u8 },
              send_cold := { self4.incarnation.send_cold with first_syn_ack := conn.FirstSynAck.Gone } } } b.window
        else
          arrive.Conn.offered
            mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst { self4 with
            incarnation := { self4.incarnation with
              ack_owed := false,
              last_ack_sent := self4.incarnation.recv.next,
              timers := { self4.incarnation.timers with ack := i4 },
              send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
              recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } } b.window
      ok (c, timer_changed1)
    else ok ({ self4 with
        incarnation := { self4.incarnation with
          send := { self4.incarnation.send with next := i1_s5, max := i2_s5 } } }, idle)) = ok (self5, tc1) ∧
    HasFourTuple self5.incarnation.state ∧
    self5.incarnation.send.iss = row.incarnation.send.iss ∧
    self5.incarnation.send.una = row.incarnation.send.una ∧
    self5.incarnation.send.window = row.incarnation.send.window ∧
    self5.incarnation.agreed = row.incarnation.agreed ∧
    self5.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
    self5.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
    self5.incarnation.rtt = row.incarnation.rtt ∧
    self5.incarnation.cold_mask = row.incarnation.cold_mask ∧
    self5.settings = row.settings ∧
    self5.incarnation.idle = row.incarnation.idle ∧
    self5.incarnation.last_send = row.incarnation.last_send ∧
    self5.incarnation.retrans = row.incarnation.retrans ∧
    self5.incarnation.ecn = row.incarnation.ecn ∧
    self5.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
    self5.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
    self5.incarnation.recv_cold = row.incarnation.recv_cold ∧
    self5.send_buffer = row.send_buffer ∧
    self5.early = row.early ∧
    self5.sacked = row.sacked ∧
    self5.now = row.now ∧
    ColdMaskSound self5 := by
  rcases h4_rest with ⟨hs4_ft, hs4_iss, hs4_una, _hs4_nxt, _hs4_max, hs4_wnd, hs4_ag, hs4_mss,
    hs4_rec, hs4_rtt, hs4_rcv, hs4_cm, hs4_set, hs4_id, hs4_ls, _hs4_tm, hs4_rt, hs4_ecn,
    hs4_ua, hs4_pl, hs4_rc, hs4_sb, hs4_rb, hs4_ea, hs4_sk, hs4_now, hcm4⟩
  simp only [lift, bind_ok]
  by_cases hack : ((b.plan.flags &&& arrive.ACK) != 0#u8) = true
  · simp only [hack, ↓reduceIte]
    have htm_ok : ∃ i4 tc1, (if self4.incarnation.timers.ack != seq.FAR
        then ok (seq.FAR, true) else ok (self4.incarnation.timers.ack, idle)) = ok (i4, tc1) := by
      split <;> exact ⟨_, _, rfl⟩
    obtain ⟨i4, tc1, htm_ok⟩ := htm_ok
    simp only [htm_ok, bind_ok, uncurry_apply_pair]
    set base5 : conn.Conn Bf Rn := { self4 with
      incarnation := { self4.incarnation with
        ack_owed := false,
        last_ack_sent := self4.incarnation.recv.next,
        timers := { self4.incarnation.timers with ack := i4 },
        send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
        recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } }
    have hcm_b5 : ColdMaskSound base5 := coldMaskSound_of hcm4 rfl
      (by unfold coldTx; simp [base5])
      (fun h => by unfold coldRx at h ⊢; exact h)
    by_cases hsyn_f : ((syn_fin &&& arrive.SYN) != 0#u8) = true
    · obtain ⟨edge', hoff, hcm_e⟩ := sent_step5_offered_syn_total (mem := mem) row b
        i1_s5 i2_s5 i4 self4 hnxt_lt hs4_rcv hcm_b5
      dsimp only [base5]
      simp only [hsyn_f, ↓reduceIte, hoff, bind_ok]
      exact ⟨_, tc1, rfl, hs4_ft, hs4_iss, hs4_una, hs4_wnd, hs4_ag, hs4_mss, hs4_rec, hs4_rtt,
        hs4_cm, hs4_set, hs4_id, hs4_ls, hs4_rt, hs4_ecn, hs4_ua, hs4_pl, hs4_rc, hs4_sb,
        hs4_ea, hs4_sk, hs4_now, hcm_e⟩
    · obtain ⟨edge', hoff, hcm_e⟩ := sent_step5_offered_total (mem := mem) row b i1_s5 i2_s5 i4 self4
        hrsh hnxt_lt hs4_ag hs4_rcv hcm_b5
      dsimp only [base5]
      simp only [hsyn_f, Bool.false_eq_true, ↓reduceIte, hoff, bind_ok]
      exact ⟨_, tc1, rfl, hs4_ft, hs4_iss, hs4_una, hs4_wnd, hs4_ag, hs4_mss, hs4_rec, hs4_rtt,
        hs4_cm, hs4_set, hs4_id, hs4_ls, hs4_rt, hs4_ecn, hs4_ua, hs4_pl, hs4_rc, hs4_sb,
        hs4_ea, hs4_sk, hs4_now, hcm_e⟩
  · simp only [hack, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, idle, rfl, hs4_ft, hs4_iss, hs4_una, hs4_wnd, hs4_ag, hs4_mss, hs4_rec, hs4_rtt,
      hs4_cm, hs4_set, hs4_id, hs4_ls, hs4_rt, hs4_ecn, hs4_ua, hs4_pl, hs4_rc, hs4_sb, hs4_ea,
      hs4_sk, hs4_now, coldMaskSound_of hcm4 rfl (by unfold coldTx; simp [hs4_wnd]) (fun h => by unfold coldRx at h ⊢; exact h)⟩

end Section4A_SentTotal
end TcpLayerTopTimersRowUnsent
