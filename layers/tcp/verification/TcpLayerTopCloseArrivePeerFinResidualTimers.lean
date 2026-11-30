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
import TcpLayerTopDataGeneralGoAdvSackStep
import TcpLayerTopCloseArrivePeerFinResidualSlotRows
import TcpLayerTopDataGeneralGoHostRto

/-! # TcpLayerTopCloseArrivePeerFinResidual: the timer and clock clauses (NotBeforeInv, ColdMaskSound, slot_wf timers) after the ACK stage -/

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

section Infrastructure
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem floor_of_deadline {B E : Type} (x : conn.Conn B E) (now rt : U64)
    (lo : 1000 ≤ x.rtt.rto.val)
    (h : (core.num.U64.saturating_add now (TcpLayerTopCloseSpec.connRtoU64 x)).val ≤ rt.val) :
    min (now.val + max 1000 x.rtt.rto.val) seq.FAR.val ≤ rt.val := by
  rw [core.num.U64.saturating_add_val_eq, TcpLayerTopDataGeneralGo.connRtoU64_val_far] at h
  have far : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]
  have uintMax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    simp [U64.max, U64.numBits]
  rw [uintMax, far] at h
  rw [far, max_eq_right lo]
  omega

/-- Common timer/clock/idle/reopen readback directly from `arrive_ack_with` (`c2`) on any
open-data state (`Established`, `FinWait1`, `FinWait2`, `CloseWait`). -/
theorem peerFin_ack_stage_timers {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c) (hst : IsOpenDataState c.state)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hfw2_um : c.state = .FinWait2 → c.send.una = c.send.max)
    (hcw_fin : c.state = .CloseWait → ∀ at', c.send.fin ≠ .Sent at')
    (hclk : s.clock.val ≤ s'.clock.val) :
    ColdMaskSound c2 ∧
    c2.now = c.now ∧ c2.idle = c.idle ∧
    c2.keep_alive_ms = c.keep_alive_ms ∧ c2.user_timeout_ms = c.user_timeout_ms ∧
    c2.keep_alive_owed = c.keep_alive_owed ∧
    c2.keep_alive_from = c.keep_alive_from ∧ c2.last_heard = c.last_heard ∧
    c2.probes_unanswered = c.probes_unanswered ∧
    (c2.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c.now.val ∧
        min (t_arm + max 1000 c2.rtt.rto.val) seq.FAR.val ≤ c2.timers.retransmit.val) ∧
    (c2.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c2.timers.persist.val) ∧
    PersistWake s'.clock c2 ∧
    c2.timers.time_wait = seq.FAR ∧ c2.incarnation.tw_at_far = false ∧
    c2.timers.ack = c.timers.ack ∧
    (c2.timers.wake.val = min c2.timers.retransmit.val
      (min c2.timers.ack.val (min c2.timers.time_wait.val
        (min c2.timers.persist.val c2.timers.idle.val))) ∨
     c2.timers = c.timers) ∧
    (c.idle = .Off → c2.timers.idle = seq.FAR ∧ c2.keep_alive_at = seq.FAR ∧
      c2.user_timeout_at = seq.FAR) ∧
    1000 ≤ c2.rtt.rto.val ∧ c2.rtt.rto.val ≤ 60000 ∧
    c2.retrans.una_since.val ≤ c.now.val ∧ c2.outstanding_since.val ≤ c.now.val ∧
    (c2.retrans.probe_since = seq.FAR ∨ c2.retrans.probe_since.val ≤ c.now.val) ∧
    c2.reopen.from_tw = false ∧
    c2.send.iss.val ≤ c2.send.una.val := by
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hncl : c.state ≠ .Closed := (open_data_state_ne hst).1
  have hntw : c.state ≠ .TimeWait := (open_data_state_ne hst).2.1
  have hnsr : c.state ≠ .SynReceived := (open_data_state_ne hst).2.2.2.1
  have hact : ActiveRowInc mem laws s cs l at_ c inc :=
    ⟨hslot, hncl, by rw [hcs_nm]; simp, hmatch0⟩
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_rlo, o_rhi, -, o_us,
    o_os, -, -, -, -, -, o_ps, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, -, hpers_tot, hAck_tot, hTw_tot, -, hsame_tot,
      -, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (hout (by omega)).1
  obtain ⟨hcms2, -, -, -, -, -, -, -, -, hiss2, huna2, -, hnxt2, -, -, hnow2, -, hagr2,
    -, -, -, hidle2, -, -, -, -, -, -, hpr2, -, -, hkam2, hutm2, hlh2, hkaf2, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfa_tot⟩ := hin2 hrange
  obtain ⟨old_tw, old_far⟩ := hNB.time_wait_only at_ c hslot hntw
  -- Handle `FinWait2` directly via `arrive_ack_with_sync_total_detail_spec` (`¬ c.send.una < ack`!).
  by_cases hfw2 : c.state = .FinWait2
  · have hns1 : c.state ≠ .FinWait1 := by rw [hfw2]; intro h; cases h
    have hns2 : c.state ≠ .Closing := by rw [hfw2]; intro h; cases h
    have hns3 : c.state ≠ .LastAck := by rw [hfw2]; intro h; cases h
    have hum := hfw2_um hfw2
    have hnadv : ¬ c.send.una.val < ack.val := by rw [hum]; omega
    obtain ⟨hrtt2, hreop2, -, ⟨hrt_or, -⟩, hus2, hps2, hos2, hoff2, -⟩ :=
      hsame_tot hns1 hns2 hns3 hrange hnadv
    have hkao2 : c2.keep_alive_owed = c.keep_alive_owed := by
      refine bool_cases (b := match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false) (fun h => (hfa_tot.1 h).2.2.2.2.2.2)
        (fun h => ((hfa_tot.2 h).2.2.2 hns1 hns2 hns3).2.2.2.2.2.2)
    have hack2 : c2.timers.ack = c.timers.ack := hAck_tot hns2 hns3
    obtain ⟨htw2, htwf2, hwake2⟩ := hTw_tot hns2 hns3
    have hus2_le : c2.retrans.una_since.val ≤ c.now.val := by
      rcases hus2 with h | h
      · rw [h]; exact o_us
      · rw [h]
    have hos2_le : c2.outstanding_since.val ≤ c.now.val := by
      rcases hos2 with h | h
      · rw [h]; exact o_os
      · rw [h]
    have hps2_le : c2.retrans.probe_since = seq.FAR ∨ c2.retrans.probe_since.val ≤ c.now.val := by
      rcases hps2 with h | h
      · rw [h]; exact o_ps
      · exact Or.inl h
    refine ⟨hcms2, hnow2, hidle2, hkam2, hutm2, hkao2, hkaf2, hlh2, hpr2,
      ?rtoFw2, ?persFw2, ?persWFw2, htw2.trans old_tw, htwf2.trans old_far, hack2, hwake2,
      ?idleOffFw2, by rw [hrtt2]; exact o_rlo, by rw [hrtt2]; exact o_rhi,
      hus2_le, hos2_le, hps2_le,
      ?fromTwFw2, by rw [hiss2, huna2]; simp [hnadv]; exact env.iss_le_una⟩
    case rtoFw2 =>
      intro finite
      rw [hrtt2]
      rcases hrt_or with same | armed
      · rw [same] at finite ⊢; exact hNB.rto_floor at_ c inc hact finite
      · rw [armed]; exact ⟨c.now.val, le_rfl, floor_of_deadline c c.now _ o_rlo (le_of_eq rfl)⟩
    case persFw2 =>
      intro finite
      rcases hpers_tot with hpers2 | hpers2
      · rw [hpers2] at finite ⊢
        exact hNB.persist_floor at_ c inc hact finite
      · exact absurd hpers2 finite
    case persWFw2 =>
      intro finite
      rcases hpers_tot with hpers2 | hpers2
      · have oldFinite : c.timers.persist ≠ seq.FAR := by rw [hpers2] at finite; exact finite
        rcases hNB.persist_at_una at_ c inc hact oldFinite with eq | ⟨stamps, bound⟩
        · left; rw [hnxt2, huna2]; simp only [hnadv, ↓reduceIte]; exact eq
        · right; exact ⟨by rw [hagr2]; exact stamps, by rw [hpers2]; exact bound.trans (Nat.add_le_add_right hclk 1)⟩
      · exact absurd hpers2 finite
    case idleOffFw2 =>
      intro hoff0
      obtain ⟨d_min, -, d_off, -⟩ := hNB.idle_deadlines_exact at_ c hslot
      obtain ⟨f_ka, f_ut, -⟩ := d_off hoff0
      have cFar : c.timers.idle = seq.FAR := by
        apply UScalar.eq_of_val_eq; rw [d_min, f_ka, f_ut, Nat.min_self]
      obtain ⟨w1, w2, w3⟩ := hoff2 hoff0
      exact ⟨w1.trans cFar, w2.trans f_ka, w3.trans f_ut⟩
    case fromTwFw2 =>
      rw [hreop2]
      cases hft0 : c.reopen.from_tw
      · rfl
      · exact absurd (hRows.reopen_saved_sync at_ c inc hact hft0).1 hnsr
  obtain ⟨step3, c3, r, hrun3, _, r_now, -, -, -, -, r_kao, r_ack, r_pers, r_tw, r_same, -, r_obs,
      r_held, r_adv, r_after⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen ack hlift hrange env.state env.cold
      env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hrun3
  obtain ⟨hs3, hs4⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
  subst hs3 hs4
  have hcase : c2 = r ∨
      (c.state = .FinWait1 ∧
        ((c.idle = .Off ∧ c2 = { r with incarnation.state := .FinWait2, changed := true }) ∨
         (c.idle = .On ∧ ∃ idl w : U64,
           let r2 := { r with incarnation.state := .FinWait2, changed := true }
           c2 = { r2 with
             incarnation.timers := { r.timers with idle := idl, wake := w },
             incarnation.keep_alive_at := TcpLayerTopCloseArriveSpec.keepAliveVal r2,
             incarnation.user_timeout_at := TcpLayerTopCloseArriveSpec.userTimeoutVal r2 } ∧
           idl.val = min (TcpLayerTopCloseArriveSpec.keepAliveVal r2).val
             (TcpLayerTopCloseArriveSpec.userTimeoutVal r2).val ∧
           w.val = min r.timers.retransmit.val
             (min r.timers.ack.val (min r.timers.time_wait.val (min r.timers.persist.val idl.val)))))) := by
    refine bool_cases (b := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) (fun h => Or.inl (r_after.1 h).2) (fun h => ?_)
    rcases (open_data_state6 hst) with h0 | h0 | h0 | h0 | h0 | h0
    · exfalso
      have hfn := hRows.est_fin_none at_ c hslot h0
      rw [hfn] at h; cases h
    · right
      refine ⟨h0, ?_⟩
      obtain ⟨-, hfw_off, hfw_on⟩ := r_after.2.1 h h0
      have hr_idle : r.idle = c.idle := by
        cases hri : r.idle with
        | Off =>
          have e := hfw_off hri
          have : c2.idle = .Off := by rw [e]; exact hri
          rw [hidle2] at this; exact this.symm
        | On =>
          obtain ⟨_, _, e, _, _⟩ := hfw_on hri
          have : c2.idle = .On := by rw [e]; exact hri
          rw [hidle2] at this; exact this.symm
      cases hid : c.idle with
      | Off => exact Or.inl ⟨rfl, hfw_off (hr_idle.trans hid)⟩
      | On =>
        obtain ⟨idl, w, hc2eq, hidlv, hwv⟩ := hfw_on (hr_idle.trans hid)
        exact Or.inr ⟨rfl, idl, w, hc2eq, hidlv, hwv⟩
    · exact absurd h0 hfw2
    · exfalso
      cases hsf : c.send.fin with
      | None | Queued => rw [hsf] at h; cases h
      | Sent at' => exact hcw_fin h0 at' hsf
    · simp [IsOpenDataState, h0] at hst
    · simp [IsOpenDataState, h0] at hst
  have hcr : c2.rtt = r.rtt ∧ c2.retrans = r.retrans ∧ c2.outstanding_since = r.outstanding_since ∧
      c2.reopen = r.reopen ∧ c2.keep_alive_owed = r.keep_alive_owed ∧
      c2.timers.retransmit = r.timers.retransmit ∧ c2.timers.persist = r.timers.persist ∧
      c2.timers.time_wait = r.timers.time_wait ∧ c2.timers.ack = r.timers.ack ∧
      c2.incarnation.tw_at_far = r.incarnation.tw_at_far ∧ c2.probes_unanswered = r.probes_unanswered := by
    rcases hcase with h | ⟨_, ⟨_, h⟩ | ⟨_, _, _, h, _, _⟩⟩ <;> rw [h] <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have rRange : 1000 ≤ r.rtt.rto.val ∧ r.rtt.rto.val ≤ 60000 := by
    by_cases hadv : c.send.una.val < ack.val
    · by_cases hsa : c.send.iss.val < c.send.una.val
      · exact TcpLayerTopDataGeneralGoHost.rto_range_of_ack_observation (sg := sg)
          (r_obs hsa hadv).2 (hNB.rtt_min_floor at_ c hslot).2 o_rlo o_rhi
      · have heq : c.send.una = c.send.iss :=
          UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
        obtain ⟨step5, c5, hrun5, syn⟩ :=
          TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_syn_observation_spec _ _ _ _
            (bufLaw laws) (runsLaw laws) c sg sack sackLen ack hlift hrange env.state env.cold
            env.send_buf env.sacked env.iss_lo
            (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
            env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
            (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
            env.cong env.rtt_valid env.rtt_bounded hflight
        rw [hgo] at hrun5
        obtain ⟨-, hc5⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun5)
        obtain ⟨x, _, cfg, began, obs, -⟩ := syn heq hadv
        obtain ⟨lo, hi⟩ := TcpLayerTopCloseArriveUnaSpec.begin_data_rto_range began o_rlo o_rhi
        rw [← hcr.1, hc5]
        exact TcpLayerTopDataGeneralGoHost.rto_range_of_ack_observation (sg := sg) (row := c5) obs
          (cfg.trans (hNB.rtt_min_floor at_ c hslot).2) lo hi
    · rw [(r_same hadv).1]; exact ⟨o_rlo, o_rhi⟩
  have rClocks : r.retrans.una_since.val ≤ c.now.val ∧ r.outstanding_since.val ≤ c.now.val ∧
      (r.retrans.probe_since = seq.FAR ∨ r.retrans.probe_since.val ≤ c.now.val) := by
    by_cases hadv : c.send.una.val < ack.val
    · obtain ⟨⟨us, ps, os, -, -, -⟩, -, -, -⟩ := r_adv hadv
      refine ⟨?_, ?_, ?_⟩
      · rcases us with h | h
        · rw [h]; exact o_us
        · rw [h]
      · rcases os with h | h
        · change r.incarnation.outstanding_since.val ≤ c.now.val; rw [h]; exact o_os
        · change r.incarnation.outstanding_since.val ≤ c.now.val; rw [h]
      · rcases ps with h | h
        · rw [h]; exact o_ps
        · exact Or.inl h
    · obtain ⟨-, -, -, -, us, ps, os, -, -⟩ := r_same hadv
      refine ⟨?_, ?_, ?_⟩
      · rcases us with h | h
        · rw [h]; exact o_us
        · rw [h]
      · rcases os with h | h
        · rw [h]; exact o_os
        · rw [h]
      · rcases ps with h | h
        · rw [h]; exact o_ps
        · exact Or.inl h
  refine ⟨hcms2, hnow2, hidle2, hkam2, hutm2, hcr.2.2.2.2.1.trans r_kao, hkaf2, hlh2, hpr2,
    ?rto, ?persF, ?persW, hcr.2.2.2.2.2.2.2.1.trans (r_tw.1.trans old_tw),
    hcr.2.2.2.2.2.2.2.2.2.1.trans (r_tw.2.1.trans old_far),
    hcr.2.2.2.2.2.2.2.2.1.trans r_ack, ?wake, ?idleOff,
    by rw [hcr.1]; exact rRange.1, by rw [hcr.1]; exact rRange.2,
    by rw [hcr.2.1]; exact rClocks.1, by rw [hcr.2.2.1]; exact rClocks.2.1,
    by rw [hcr.2.1]; exact rClocks.2.2, ?fromTw,
    by rw [hiss2, huna2]; have := env.iss_le_una; split <;> omega⟩
  case rto =>
    intro finite
    rw [hcr.2.2.2.2.2.1] at finite ⊢
    rw [hcr.1]
    by_cases hadv : c.send.una.val < ack.val
    · obtain ⟨⟨-, -, -, rt, -, -⟩, -, -, -⟩ := r_adv hadv
      have deadline : (core.num.U64.saturating_add c.now
          (TcpLayerTopCloseSpec.connRtoU64 r)).val ≤ r.timers.retransmit.val := by
        rcases rt with far | running | ⟨full, noEcho, hold, _⟩
        · exact absurd far finite
        · exact running
        · have := r_held hadv full (Or.inl ⟨noEcho, hold⟩)
          rw [r_now] at this; exact this
      exact ⟨c.now.val, le_rfl, floor_of_deadline r c.now _ rRange.1 deadline⟩
    · obtain ⟨hrtt, -, -, ⟨hrt_or, -⟩, -⟩ := r_same hadv
      rw [hrtt]
      rcases hrt_or with same | armed
      · rw [same] at finite ⊢
        exact hNB.rto_floor at_ c inc hact finite
      · rw [armed]
        exact ⟨c.now.val, le_rfl, floor_of_deadline c c.now _ o_rlo (le_of_eq rfl)⟩
  case persF =>
    intro finite
    rw [hcr.2.2.2.2.2.2.1, r_pers] at finite ⊢
    exact hNB.persist_floor at_ c inc hact finite
  case persW =>
    intro finite
    have oldFinite : c.timers.persist ≠ seq.FAR := by
      rw [hcr.2.2.2.2.2.2.1, r_pers] at finite; exact finite
    rcases hNB.persist_at_una at_ c inc hact oldFinite with eq | ⟨stamps, bound⟩
    · left
      rw [hnxt2, huna2]
      by_cases hadv : c.send.una.val < ack.val
      · have hlt : c.send.next < ack := by
          change c.send.next.val < ack.val; rw [eq]; exact hadv
        simp only [hadv, ↓reduceIte, hlt]
      · simp only [hadv, ↓reduceIte]; exact eq
    · right
      refine ⟨by rw [hagr2]; exact stamps, ?_⟩
      rw [hcr.2.2.2.2.2.2.1, r_pers]
      exact bound.trans (Nat.add_le_add_right hclk 1)
  case wake =>
    rcases hcase with h | ⟨_, ⟨_, h⟩ | ⟨_, idl, w, h, _, hwv⟩⟩
    · rw [h]; exact r_tw.2.2
    · rw [h]; exact r_tw.2.2
    · left; rw [h]; exact hwv
  case idleOff =>
    intro hoff0
    obtain ⟨d_min, -, d_off, -⟩ := hNB.idle_deadlines_exact at_ c hslot
    obtain ⟨f_ka, f_ut, -⟩ := d_off hoff0
    have rOff : r.timers.idle = c.timers.idle ∧ r.keep_alive_at = c.keep_alive_at ∧
        r.user_timeout_at = c.user_timeout_at := by
      by_cases hadv : c.send.una.val < ack.val
      · exact (r_adv hadv).2.1 hoff0
      · exact (r_same hadv).2.2.2.2.2.2.2.1 hoff0
    have cFar : c.timers.idle = seq.FAR := by
      apply UScalar.eq_of_val_eq; rw [d_min, f_ka, f_ut, Nat.min_self]
    rcases hcase with h | ⟨_, ⟨_, h⟩ | ⟨hon0, _⟩⟩
    · rw [h]; exact ⟨rOff.1.trans cFar, rOff.2.1.trans f_ka, rOff.2.2.trans f_ut⟩
    · rw [h]; exact ⟨rOff.1.trans cFar, rOff.2.1.trans f_ka, rOff.2.2.trans f_ut⟩
    · rw [hoff0] at hon0; cases hon0
  case fromTw =>
    rw [hcr.2.2.2.1]
    by_cases hadv : c.send.una.val < ack.val
    · exact (r_adv hadv).2.2.1
    · rw [(r_same hadv).2.1]
      cases hft0 : c.reopen.from_tw
      · rfl
      · exact absurd (hRows.reopen_saved_sync at_ c inc hact hft0).1 hnsr

/-- Unified timer, clock, `ColdMaskSound`, and `from_tw_clear` bundle for a `CloseWait`
duplicate `<FIN>` (`c.state = .CloseWait`, `c.recv.fin = true`, `rxVerd = .accept`). -/
theorem peerFin_closeWait_dup_timers {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hcw : c.state = .CloseWait) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (hclk : s.clock.val ≤ s'.clock.val) :
    ColdMaskSound c' ∧
    c'.timers.retransmit = c2.timers.retransmit ∧
    c'.timers.ack = c.timers.ack ∧
    c'.timers.persist = c2.timers.persist ∧
    c'.timers.time_wait = seq.FAR ∧ c'.incarnation.tw_at_far = false ∧
    (c'.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧
        min (t_arm + max 1000 c'.rtt.rto.val) seq.FAR.val ≤ c'.timers.retransmit.val) ∧
    (c'.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c'.timers.persist.val) ∧
    PersistWake s'.clock c' ∧
    (c'.user_timeout_at ≠ seq.FAR →
      c'.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c'.state ∧
      (c'.send.una.val < c'.send.max.val ∨
        (c'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c'.probes_unanswered.val))) ∧
    (c'.timers.idle ≠ seq.FAR →
      IdleEligibleOrUserTimeoutActive c' ∧
      ∃ t_arm, t_arm ≤ c'.now.val ∧ t_arm < c'.timers.idle.val) ∧
    (c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val ∧
      (c'.keep_alive_ms = seq.FAR → c'.keep_alive_owed = conn.KeepAlive.No) ∧
      (c'.idle = conn.Idle.Off →
        c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
        c'.keep_alive_owed = conn.KeepAlive.No) ∧
      (c'.idle = conn.Idle.On →
        c'.keep_alive_at.val = keepAliveDeadline c' ∧
        c'.user_timeout_at.val = userTimeoutDeadline c')) ∧
    c'.timers.wake.val = min c'.timers.retransmit.val
      (min c'.timers.ack.val (min c'.timers.time_wait.val
        (min c'.timers.persist.val c'.timers.idle.val))) ∧
    c'.reopen.from_tw = false ∧
    (c'.keep_alive_ms = seq.FAR ∨ (1 ≤ c'.keep_alive_ms.val ∧ c'.keep_alive_ms.val ≤ seq.FAR.val / 4)) ∧
    (c'.user_timeout_ms = seq.FAR ∨ (1 ≤ c'.user_timeout_ms.val ∧ c'.user_timeout_ms.val ≤ seq.FAR.val / 4)) ∧
    (c'.idle = conn.Idle.Off ↔ (c'.keep_alive_ms = seq.FAR ∧ c'.user_timeout_ms = seq.FAR)) ∧
    1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 ∧
    c'.keep_alive_from.val ≤ c'.now.val ∧ c'.retrans.una_since.val ≤ c'.now.val ∧
    c'.outstanding_since.val ≤ c'.now.val ∧ c'.last_heard.val ≤ c'.now.val ∧
    (c'.retrans.probe_since = seq.FAR ∨ c'.retrans.probe_since.val ≤ c'.now.val) ∧
    c'.idle = c.idle ∧
    c'.ack_delay_ms = c2.ack_delay_ms ∧ c'.challenge = c2.challenge ∧
    c'.tx_base_sum = c2.tx_base_sum ∧ c'.tx_max_len = c2.tx_max_len ∧
    c'.nagle = c.nagle ∧ c'.opened = c.opened ∧ c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧
    c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
    (c'.idle = .On → c'.probes_unanswered = 0#u8 ∧ c'.last_heard = c.now ∧ c'.keep_alive_from = c.now) ∧
    c'.outstanding_since = c2.outstanding_since ∧ c'.probe_answered = c2.probe_answered := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hcw]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
    have h1 := TcpLayerArrive.has_fin sg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
    exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hfl]; exact hfin)
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, o_kam, o_utm, o_iff, -, -, w_four⟩ := hwf
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_kaf, -, -, o_lh,
    -, -, -, -, -, -⟩ := w_four hft
  obtain ⟨_, hst2, hrecv2, _, _, _, _, _, _⟩ :=
    open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot) (hRows.cold_mask_sound _ _ hslot)
      hlift ⟨hlo, hhi⟩ hgo
  have hcw2 : c2.state = .CloseWait := by rw [hcw] at hst2; exact hst2
  have hcw_fin : c.state = .CloseWait → ∀ at', c.send.fin ≠ .Sent at' := by
    intro _ at' hsf
    obtain ⟨_, _, _, _, _, hpf, -⟩ := hmatch0.rcv_sync hft (by rw [hcw]; intro h; cases h)
    have hpf1 : (peerFinSeq inc.agreed inc.proto).isSome = true := hpf.trans hrfin
    have hof1 : ourFinSeq inc.proto = some (UInt32.ofNat at'.val) := (hmatch0.fin_sent_iff hft).1 at' hsf
    obtain ⟨htw0, hcl0, hla0, hofa0⟩ := hmatch0.state_sync hft
    rw [hcw] at htw0 hcl0 hla0 hofa0
    cases hac : activeClose inc.agreed inc.proto with
    | true => unfold closing at hcl0; simp [hac, hpf1, hofa0] at hcl0
    | false => unfold lastAck at hla0; simp [hac, hof1, hpf1] at hla0
  obtain ⟨hcms2, hnow2, hidle2, hkam2, hutm2, hkao2, hkaf2, hlh2, hpr2,
      hrto2, hpersF2, hpersW2, htw2, htwf2, hack2, hwake2, hidleOff2,
      hrlo2, hrhi2, hus2, hos2, hps2, hftw2, hisu2⟩ :=
    peerFin_ack_stage_timers hRows hNB hslot hopen hcs_nm hmatch0 env hgo
      (fun h => by rw [hcw] at h; cases h) hcw_fin hclk
  -- Accepted or let through by the zero-window allowance: the tail is the same but for the
  -- timestamp and CE steps, which only an acceptable segment takes.
  obtain ⟨_, _, isAcc, c3, c4, c5, c6, -, -, -, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    aogw_go_tail_shape _ _ _ _ c sg bytes sack sackLen ce _ c' c2 hrun hr' hm hpass hsyn' hack' hgo
  obtain ⟨hc5shape, _, _, h5rt, h5ack, h5tw, h5pers, h5wake, h5cms, _, h5off, h5on, -⟩ :=
    pre_text_shape_any (by rw [hrecv2]; exact env.next_lim) hc3 hc4a hc4b hc5a hc5b
  have hcw5 : c5.state = .CloseWait := by rw [hc5shape]; exact hcw2
  have hrecv5 : c5.recv = c.recv := by rw [hc5shape]; exact hrecv2
  have htext := arrive_text_closeWait_fin
    (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
    (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
    (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
    c5 sg bytes hcw5 (by rw [hrecv5]; exact hrfin) hfin_u8 (by rw [hrecv5]; exact env.next_lim)
  rw [htext] at hc6
  obtain rfl := TcpLayerArrive.ok_inj hc6
  obtain ⟨_, hshape, hown, -⟩ := htail (by change c5.state ≠ .Closed; rw [hcw5]; intro h; cases h)
  have hc'eq : c' = { c5 with incarnation.ack_owed := true, owes := true } := by
    rw [hshape, (hown rfl).1, (hown rfl).2]
  -- `c'` agrees with `c5` on all timer, clock, cold_mask, and config fields.
  have hcms' : ColdMaskSound c' := by
    have hcms5 : ColdMaskSound c5 := h5cms hcms2
    rw [hc'eq]; exact hcms5
  have hnow' : c'.now = c.now := by rw [hc'eq]; change c5.now = _; rw [hc5shape]; exact hnow2
  have hidle' : c'.idle = c.idle := by rw [hc'eq]; change c5.idle = _; rw [hc5shape]; exact hidle2
  have hkam' : c'.keep_alive_ms = c.keep_alive_ms := by
    rw [hc'eq]; change c5.keep_alive_ms = _; rw [hc5shape]; exact hkam2
  have hutm' : c'.user_timeout_ms = c.user_timeout_ms := by
    rw [hc'eq]; change c5.user_timeout_ms = _; rw [hc5shape]; exact hutm2
  have hrt' : c'.timers.retransmit = c2.timers.retransmit := by rw [hc'eq]; exact h5rt
  have hack' : c'.timers.ack = c.timers.ack := by rw [hc'eq]; exact h5ack.trans hack2
  have hpers' : c'.timers.persist = c2.timers.persist := by rw [hc'eq]; exact h5pers
  have htw' : c'.timers.time_wait = seq.FAR := by rw [hc'eq]; exact h5tw.trans htw2
  have htwf' : c'.incarnation.tw_at_far = false := by
    rw [hc'eq]; change c5.incarnation.tw_at_far = _; rw [hc5shape]; exact htwf2
  have hrtt' : c'.rtt = c2.rtt := by rw [hc'eq]; change c5.rtt = _; rw [hc5shape]
  have hretrans' : c'.retrans = c2.retrans := by rw [hc'eq]; change c5.retrans = _; rw [hc5shape]
  have hos' : c'.outstanding_since = c2.outstanding_since := by
    rw [hc'eq]; change c5.outstanding_since = _; rw [hc5shape]
  have hreopen' : c'.reopen = c2.reopen := by rw [hc'eq]; change c5.reopen = _; rw [hc5shape]
  have hsend' : c'.send = c2.send := by rw [hc'eq]; change c5.send = _; rw [hc5shape]
  have hagr' : c'.agreed = c2.agreed := by rw [hc'eq]; change c5.agreed = _; rw [hc5shape]
  have htm_eq : c'.timers = c5.timers := by rw [hc'eq]
  have hka_eq : c'.keep_alive_at = c5.keep_alive_at := by rw [hc'eq]
  have hut_eq : c'.user_timeout_at = c5.user_timeout_at := by rw [hc'eq]
  have hkao_eq : c'.keep_alive_owed = c5.keep_alive_owed := by rw [hc'eq]
  have hkaf_eq : c'.keep_alive_from = c5.keep_alive_from := by rw [hc'eq]
  have hlh_eq : c'.last_heard = c5.last_heard := by rw [hc'eq]
  have hpr_eq : c'.probes_unanswered = c5.probes_unanswered := by rw [hc'eq]
  -- Extract `c5.probes_unanswered = 0` when `c.idle = .On` directly from `hc3` (`alive.Conn.heard`).
  have hpr5_on : c.idle = .On → c5.probes_unanswered = 0#u8 := by
    intro hon0
    obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec _ _ _ _ c2 c2.now
    rw [hc3] at hc3'; obtain rfl := TcpLayerArrive.ok_inj hc3'
    have h4pr : c4.probes_unanswered = c3.probes_unanswered := by
      by_cases hAS : isAcc = true ∧ c3.agreed.stamps = .On
      · obtain ⟨hA, hs⟩ := hAS
        obtain ⟨c4', hc4', hform⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec _ _ _ _ c3 sg
          (by rw [hc3eq]; change c2.recv.next.val < _; rw [hrecv2]; exact env.next_lim)
        rw [hc4a hA hs] at hc4'; obtain rfl := TcpLayerArrive.ok_inj hc4'
        cases hst_sg : sg.stamps with
        | none => simp only [hst_sg] at hform; rw [hform]
        | some q =>
          simp only [hst_sg] at hform
          obtain ⟨_, _, hform'⟩ := hform
          split at hform' <;> rw [hform']
      · rw [hc4b (fun hA => by cases hs : c3.agreed.stamps; rfl; exact absurd ⟨hA, hs⟩ hAS)]
    have h5pr : c5.probes_unanswered = c4.probes_unanswered := by
      by_cases hce : isAcc = true ∧ ce = true ∧ c4.agreed.ecn = .On
      · obtain ⟨_, hm5, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec _ _ _ _
          { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } }
        rw [hc5a hce.1 hce.2.1 hce.2.2] at hm5; obtain rfl := TcpLayerArrive.ok_inj hm5; rfl
      · have hoff : isAcc = true → ce = true → c4.agreed.ecn = .Off := fun hA hc => by
          cases he : c4.agreed.ecn; rfl; exact absurd ⟨hA, hc, he⟩ hce
        rw [hc5b hoff]
    rw [h5pr, h4pr]
    exact (alive_heard_probes_unanswered (mem := mem) hc3).1 (hidle2.trans hon0)
  -- Also extract `c2.nagle`, `c2.opened`, `c2.tos`, `c2.hop_limit` from `arrive_ack_with_sync_total_spec`.
  have hcfg_keep : c'.nagle = c.nagle ∧ c'.opened = c.opened ∧ c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit := by
    have hfl' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    obtain ⟨ack', st', c2', hst', _, hout', hin2'⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
        env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl'
    rw [hgo] at hst'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hst')
    have hr : c.send.una.val - c.send.max_window.val ≤ ack'.val ∧ ack'.val ≤ c.send.max.val := by
      by_contra hn; cases (hout' (by omega)).1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hn2, -, -, -, -, -, hop2, -,
      -, -, -, -, -, -, -, -, -, htos2, hhop2, -⟩ := hin2' hr
    rw [hc'eq]
    exact ⟨by change c5.nagle = _; rw [hc5shape]; exact hn2,
      by change c5.opened = _; rw [hc5shape]; exact hop2,
      by change c5.tos = _; rw [hc5shape]; exact htos2,
      by change c5.hop_limit = _; rw [hc5shape]; exact hhop2⟩
  have hidle_cl :
      (c'.user_timeout_at ≠ seq.FAR →
        c'.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c'.state ∧
        (c'.send.una.val < c'.send.max.val ∨
          (c'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c'.probes_unanswered.val))) ∧
      (c'.timers.idle ≠ seq.FAR →
        IdleEligibleOrUserTimeoutActive c' ∧
        ∃ t_arm, t_arm ≤ c'.now.val ∧ t_arm < c'.timers.idle.val) ∧
      (c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val ∧
        (c'.keep_alive_ms = seq.FAR → c'.keep_alive_owed = conn.KeepAlive.No) ∧
        (c'.idle = conn.Idle.Off →
          c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
          c'.keep_alive_owed = conn.KeepAlive.No) ∧
        (c'.idle = conn.Idle.On →
          c'.keep_alive_at.val = keepAliveDeadline c' ∧
          c'.user_timeout_at.val = userTimeoutDeadline c')) ∧
      c'.keep_alive_from.val ≤ c'.now.val ∧ c'.last_heard.val ≤ c'.now.val ∧
      (c'.idle = .On → c'.probes_unanswered = 0#u8 ∧ c'.last_heard = c.now ∧ c'.keep_alive_from = c.now) := by
    cases hid0 : c.idle with
    | Off =>
      obtain ⟨e_tm, e_ka, e_ut, e_kao, e_kaf, e_lh, _⟩ := h5off (hidle2.trans hid0)
      obtain ⟨w1, w2, w3⟩ := hidleOff2 hid0
      obtain ⟨-, -, d_off, -⟩ := hNB.idle_deadlines_exact at_ c hslot
      obtain ⟨-, -, f_kao⟩ := d_off hid0
      have ka' : c'.keep_alive_at = seq.FAR := hka_eq.trans (e_ka.trans w2)
      have ut' : c'.user_timeout_at = seq.FAR := hut_eq.trans (e_ut.trans w3)
      have kao' : c'.keep_alive_owed = .No := hkao_eq.trans (e_kao.trans (hkao2.trans f_kao))
      have idl' : c'.timers.idle = seq.FAR := by rw [htm_eq, e_tm]; exact w1
      refine ⟨fun hne => absurd ut' hne, fun hne => absurd idl' hne,
        ⟨by rw [idl', ka', ut', Nat.min_self], fun _ => kao',
          fun _ => ⟨ka', ut', kao'⟩, fun hon => by rw [hidle', hid0] at hon; cases hon⟩,
        by rw [hkaf_eq, e_kaf, hkaf2, hnow']; exact o_kaf,
        by rw [hlh_eq, e_lh, hlh2, hnow']; exact o_lh,
        fun hon => by rw [hidle', hid0] at hon; cases hon⟩
    | On =>
      obtain ⟨e_kao, e_kaf, e_lh, hcl⟩ := h5on (hidle2.trans hid0)
        (by rw [hkam2]; exact o_kam) (by rw [hutm2]; exact o_utm)
        (by rw [hkam2, hutm2]; intro hb; rw [o_iff.mpr hb] at hid0; cases hid0)
        hisu2 (by rw [hnow2]; exact hos2)
      -- Transfer `IdleClauses c5` to `c'` (`c' = { c5 with ack_owed := true, owes := ... }`)
      have hcl' : IdleClauses c' := by
        rw [hc'eq]
        exact ⟨hcl.idle_min, hcl.ka_exact, hcl.ut_exact, hcl.ut_valid, hcl.idle_pos⟩
      refine ⟨hcl'.ut_valid, hcl'.idle_pos,
        ⟨hcl'.idle_min, (fun _ => hkao_eq.trans e_kao),
          (fun hoff => by rw [hidle', hid0] at hoff; cases hoff),
          (fun _ => ⟨hcl'.ka_exact, hcl'.ut_exact⟩)⟩,
        by rw [hkaf_eq, e_kaf, hnow2, hnow'],
        by rw [hlh_eq, e_lh, hnow2, hnow'],
        fun _ => ⟨hpr_eq.trans (hpr5_on hid0), hlh_eq.trans (e_lh.trans hnow2),
          hkaf_eq.trans (e_kaf.trans hnow2)⟩⟩
  refine ⟨hcms', hrt', hack', hpers', htw', htwf',
    by rw [hrt', hnow', hrtt']; exact hrto2,
    by rw [hpers', hnow']; exact hpersF2,
    by intro hf; rw [hpers'] at hf; rw [hsend', hagr', hpers']; exact hpersW2 hf,
    hidle_cl.1, hidle_cl.2.1, hidle_cl.2.2.1, ?wake,
    by rw [hreopen']; exact hftw2,
    by rw [hkam']; exact o_kam, by rw [hutm']; exact o_utm,
    by rw [hidle', hkam', hutm']; exact o_iff,
    by rw [hrtt']; exact hrlo2, by rw [hrtt']; exact hrhi2,
    hidle_cl.2.2.2.1, by rw [hretrans', hnow']; exact hus2,
    by rw [hos', hnow']; exact hos2, hidle_cl.2.2.2.2.1,
    by rw [hretrans', hnow']; exact hps2,
    hidle', by rw [hc'eq]; change c5.ack_delay_ms = _; rw [hc5shape],
    by rw [hc'eq]; change c5.challenge = _; rw [hc5shape],
    by rw [hc'eq]; change c5.tx_base_sum = _; rw [hc5shape],
    by rw [hc'eq]; change c5.tx_max_len = _; rw [hc5shape],
    hcfg_keep.1, hcfg_keep.2.1, hcfg_keep.2.2.1, hcfg_keep.2.2.2,
    hkam', hutm', hidle_cl.2.2.2.2.2, hos',
    by rw [hc'eq]; change c5.probe_answered = _; rw [hc5shape]⟩
  case wake =>
    rw [htm_eq]
    rcases h5wake with hw | hw
    · exact hw
    · rw [hw]
      rcases hwake2 with hw2 | hw2
      · exact hw2
      · rw [hw2]; exact hNB.timers_wake_eq at_ c hslot

/-- Unified timer, clock, `ColdMaskSound`, and `from_tw_clear` bundle for a bare in-order `<FIN>`
on `Established`, `FinWait1`, or `FinWait2` (handling both `→ TimeWait` and `→ CloseWait`/`Closing`). -/
theorem peerFin_bare_in_order_timers {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfresh : c.recv.fin = false) (_hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hroom : c.recv.next < c.recv.edge)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hurg : arv.segment.header.flags.urg = false)
    (htext0 : sg.text = 0#usize)
    (hpos : seq.lift_seq c.recv.next sg.seq = ok c.recv.next)
    (hverd : rxVerd c arv.segment = .accept)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (samp : Option UInt32)
    (_hready : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp)]) = true)
    (hfw2_um : c.state = .FinWait2 → c.send.una = c.send.max)
    (hclk : s.clock.val ≤ s'.clock.val) :
    ColdMaskSound c' ∧
    (c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .TimeWait) ∧
    (c'.state = .TimeWait → TwEntered c c') ∧
    (c'.state ≠ .TimeWait →
      c'.timers.retransmit = c2.timers.retransmit ∧
      c'.timers.ack = c.timers.ack ∧
      c'.timers.persist = c2.timers.persist ∧
      c'.timers.time_wait = seq.FAR ∧ c'.incarnation.tw_at_far = false) ∧
    (c'.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧
        min (t_arm + max 1000 c'.rtt.rto.val) seq.FAR.val ≤ c'.timers.retransmit.val) ∧
    (c'.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c'.timers.persist.val) ∧
    PersistWake s'.clock c' ∧
    (c'.user_timeout_at ≠ seq.FAR →
      c'.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c'.state ∧
      (c'.send.una.val < c'.send.max.val ∨
        (c'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c'.probes_unanswered.val))) ∧
    (c'.timers.idle ≠ seq.FAR →
      IdleEligibleOrUserTimeoutActive c' ∧
      ∃ t_arm, t_arm ≤ c'.now.val ∧ t_arm < c'.timers.idle.val) ∧
    (c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val ∧
      (c'.keep_alive_ms = seq.FAR → c'.keep_alive_owed = conn.KeepAlive.No) ∧
      (c'.idle = conn.Idle.Off →
        c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
        c'.keep_alive_owed = conn.KeepAlive.No) ∧
      (c'.idle = conn.Idle.On →
        c'.keep_alive_at.val = keepAliveDeadline c' ∧
        c'.user_timeout_at.val = userTimeoutDeadline c')) ∧
    c'.timers.wake.val = min c'.timers.retransmit.val
      (min c'.timers.ack.val (min c'.timers.time_wait.val
        (min c'.timers.persist.val c'.timers.idle.val))) ∧
    c'.reopen.from_tw = false ∧
    (c'.keep_alive_ms = seq.FAR ∨ (1 ≤ c'.keep_alive_ms.val ∧ c'.keep_alive_ms.val ≤ seq.FAR.val / 4)) ∧
    (c'.user_timeout_ms = seq.FAR ∨ (1 ≤ c'.user_timeout_ms.val ∧ c'.user_timeout_ms.val ≤ seq.FAR.val / 4)) ∧
    (c'.idle = conn.Idle.Off ↔ (c'.keep_alive_ms = seq.FAR ∧ c'.user_timeout_ms = seq.FAR)) ∧
    1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 ∧
    c'.keep_alive_from.val ≤ c'.now.val ∧ c'.retrans.una_since.val ≤ c'.now.val ∧
    c'.outstanding_since.val ≤ c'.now.val ∧ c'.last_heard.val ≤ c'.now.val ∧
    (c'.retrans.probe_since = seq.FAR ∨ c'.retrans.probe_since.val ≤ c'.now.val) ∧
    c'.idle = c.idle ∧
    c'.ack_delay_ms = c2.ack_delay_ms ∧ c'.challenge = c2.challenge ∧
    c'.tx_base_sum = c2.tx_base_sum ∧ c'.tx_max_len = c2.tx_max_len ∧
    c'.nagle = c.nagle ∧ c'.opened = c.opened ∧ c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧
    c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
    c'.recv.irs = c.recv.irs ∧ c'.recv.edge = c.recv.edge ∧
    c'.recv.unacknowledged = c.recv.unacknowledged ∧
    (c'.state = .TimeWait → c'.keep_alive_owed = .No) ∧
    (c'.idle = .On → c'.probes_unanswered = 0#u8 ∧ c'.last_heard = c.now ∧ c'.keep_alive_from = c.now) ∧
    c'.probe_answered = c2.probe_answered := by
  have hopen : IsOpenDataState c.state := by rcases hst with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hfin' : (Flags.ofNat sg.flags.val).fin = true := by rw [← hfl]; exact hfin
  have hurg' : (Flags.ofNat sg.flags.val).urg = false := by rw [← hfl]; exact hurg
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, o_kam, o_utm, o_iff, -, -, w_four⟩ := hwf
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hedge_lim, -, -, -, -, o_kaf, -, -, o_lh,
    -, -, -, -, -, -⟩ := w_four hft
  obtain ⟨_, hst2, hrecv2, _, _, _, _, _, _⟩ :=
    open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot) (hRows.cold_mask_sound _ _ hslot)
      hlift ⟨hlo, hhi⟩ hgo
  have hst2_open : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
    rcases hst with h0 | h0 | h0
    · rw [h0] at hst2; exact Or.inl hst2
    · cases hsf : c.send.fin with
      | Sent at' =>
        simp only [h0, hsf] at hst2
        by_cases hcond : (if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val
        · simp only [hcond, decide_true, ↓reduceIte] at hst2; exact Or.inr (Or.inr hst2)
        · simp only [hcond, decide_false, Bool.false_eq_true, ↓reduceIte] at hst2; exact Or.inr (Or.inl hst2)
      | None | Queued => simp only [h0, hsf] at hst2; exact Or.inr (Or.inl hst2)
    · rw [h0] at hst2; exact Or.inr (Or.inr hst2)
  obtain ⟨hcms2, hnow2, hidle2, hkam2, hutm2, hkao2, hkaf2, hlh2, hpr2,
      hrto2, hpersF2, hpersW2, htw2, htwf2, hack2, hwake2, hidleOff2,
      hrlo2, hrhi2, hus2, hos2, hps2, hftw2, hisu2⟩ :=
    peerFin_ack_stage_timers hRows hNB hslot hopen hcs_nm hmatch0 env hgo hfw2_um
      (fun h => by rcases hst with h0 | h0 | h0 <;> rw [h0] at h <;> cases h) hclk
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail _ _ _ _ c sg bytes sack sackLen ce _ c' c2
      hrun hr' hm hpass hsyn' hack' hgo
  have hA : isAcc = true := by
    have hB2 : c.recv.next.val < 2 ^ 62 := by
      have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this; exact this
    have hmiss : rxMissing c arv.segment = false := by
      cases h0 : rxMissing c arv.segment; rfl; simp [rxVerd, h0] at hverd
    have hrej : rxPawsRej c arv.segment = false := by
      cases h0 : rxPawsRej c arv.segment; rfl; simp [rxVerd, hmiss, h0] at hverd
    have hin : rxInWin c arv.segment = true := by
      cases h0 : rxInWin c arv.segment; simp [rxVerd, hmiss, hrej, h0] at hverd; rfl
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq _ _ _ _ c
    rw [hW] at hW'; obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [TcpLayerTopDataGeneralRxBridge.acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL
      hWv hacc]; exact hin
  obtain ⟨hc5shape, _, _, h5rt, h5ack, h5tw, h5pers, h5wake, _, _, h5off, h5on, -⟩ :=
    pre_text_shape_any (by rw [hrecv2]; exact env.next_lim) hc3 hc4a hc4b hc5a
      (fun h => hc5b (fun hc => h hA hc))
  have hst5 : c5.state = c2.state := by rw [hc5shape]
  have hrecv5 : c5.recv = c.recv := by rw [hc5shape]; exact hrecv2
  have hst5_open : c5.state = .Established ∨ c5.state = .FinWait1 ∨ c5.state = .FinWait2 := by
    rw [hst5]; exact hst2_open
  have hlim1 : c5.recv.next.val + 1 < seq.LIMIT.val := by
    rw [hrecv5]; have hlt : c.recv.next.val < c.recv.edge.val := hroom; omega
  have hbare := TcpLayerTopCloseArriveFinTake.arrive_text_bare_fin
    (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
    (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
    (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
    c5 c5 sg bytes hst5_open hfin' hsyn'
    (TcpLayerTopCloseArriveFinTake.urgStep_no_urg _ _ _ _ c5 sg hurg') rfl htext0
    (by rw [hrecv5]; exact hpos)
  obtain ⟨c6', hfinRun, htailFin⟩ := TcpLayerTopCloseArriveFinTake.finTail_fin
    (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
    (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
    (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
    c5 (by rw [hrecv5]; exact hroom) (by rw [hrecv5]; exact hfresh) hlim1
  rw [hbare, htailFin] at hc6
  obtain rfl := TcpLayerArrive.ok_inj hc6.symm
  obtain ⟨c6'', hrun'', -, hfreshSpec⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c5 (by change c5.recv.next.val < seq.LIMIT.val; rw [hrecv5]; exact env.next_lim)
  rw [hfinRun] at hrun''
  obtain rfl := TcpLayerArrive.ok_inj hrun''
  obtain ⟨next1, _, cm, _, hcms1, hestF, hfw1F, hfw2F, -⟩ :=
    hfreshSpec (by change c5.recv.fin = false; rw [hrecv5]; exact hfresh)
  let c1 : conn.Conn Bf Rn :=
    { c5 with
      incarnation.cold_mask := cm,
      incarnation.recv := { c5.incarnation.recv with next := next1, fin := true },
      early := { c5.early with len := 0#usize, dropped := 0#u64 } }
  -- Classify `c6` into two cases: (A) stays non-TW (`CloseWait` or `Closing`), or (B) enters `TimeWait`.
  have h6case :
      ((c6.state = .CloseWait ∨ c6.state = .Closing) ∧
        ((c5.idle = .Off ∧ c6 = { c1 with incarnation.state := c6.state, incarnation.ack_owed := true, changed := true }) ∨
         (c5.idle = .On ∧ ∃ idl w : U64,
           let c2f := { c1 with incarnation.state := c6.state, incarnation.ack_owed := true, changed := true }
           c6 = { c2f with
             incarnation.timers := { c1.incarnation.timers with idle := idl, wake := w },
             incarnation.keep_alive_at := TcpLayerTopCloseArriveSpec.keepAliveVal c2f,
             incarnation.user_timeout_at := TcpLayerTopCloseArriveSpec.userTimeoutVal c2f } ∧
           idl.val = min (TcpLayerTopCloseArriveSpec.keepAliveVal c2f).val
             (TcpLayerTopCloseArriveSpec.userTimeoutVal c2f).val ∧
           w.val = min c1.incarnation.timers.retransmit.val
             (min c1.incarnation.timers.ack.val (min c1.incarnation.timers.time_wait.val
               (min c1.incarnation.timers.persist.val idl.val)))))) ∨
      (∃ tm : conn.Timers,
        c6 = { c1 with
          incarnation.state := .TimeWait, incarnation.ack_owed := true, changed := true,
          incarnation.timers := tm,
          incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
          incarnation.tw_at_far := decide (c5.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
        tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
        tm.time_wait.val = min (c5.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
        tm.wake = tm.time_wait) := by
    rcases hst5_open with h5 | h5 | h5
    · obtain ⟨hoff, hon⟩ := hestF h5
      left; cases hid : c5.idle with
      | Off => have e := hoff hid; exact ⟨Or.inl (by rw [e]), Or.inl ⟨rfl, by rw [e]⟩⟩
      | On =>
        obtain ⟨idl, w, e, hidl, hw⟩ := hon hid
        exact ⟨Or.inl (by rw [e]), Or.inr ⟨rfl, idl, w, by rw [e], by rw [e]; exact hidl, hw⟩⟩
    · obtain ⟨huns, hsent⟩ := hfw1F h5
      cases hf : c5.incarnation.send.fin with
      | None =>
        obtain ⟨hoff, hon⟩ := huns (Or.inl hf)
        left; cases hid : c5.idle with
        | Off => have e := hoff hid; exact ⟨Or.inr (by rw [e]), Or.inl ⟨rfl, by rw [e]⟩⟩
        | On =>
          obtain ⟨idl, w, e, hidl, hw⟩ := hon hid
          exact ⟨Or.inr (by rw [e]), Or.inr ⟨rfl, idl, w, by rw [e], by rw [e]; exact hidl, hw⟩⟩
      | Queued =>
        obtain ⟨hoff, hon⟩ := huns (Or.inr hf)
        left; cases hid : c5.idle with
        | Off => have e := hoff hid; exact ⟨Or.inr (by rw [e]), Or.inl ⟨rfl, by rw [e]⟩⟩
        | On =>
          obtain ⟨idl, w, e, hidl, hw⟩ := hon hid
          exact ⟨Or.inr (by rw [e]), Or.inr ⟨rfl, idl, w, by rw [e], by rw [e]; exact hidl, hw⟩⟩
      | Sent at0 =>
        obtain ⟨hacked, hpend⟩ := hsent at0 hf
        by_cases hgt : c5.send.una.val > at0.val
        · exact Or.inr (hacked hgt)
        · obtain ⟨hoff, hon⟩ := hpend hgt
          left; cases hid : c5.idle with
          | Off => have e := hoff hid; exact ⟨Or.inr (by rw [e]), Or.inl ⟨rfl, by rw [e]⟩⟩
          | On =>
            obtain ⟨idl, w, e, hidl, hw⟩ := hon hid
            exact ⟨Or.inr (by rw [e]), Or.inr ⟨rfl, idl, w, by rw [e], by rw [e]; exact hidl, hw⟩⟩
    · exact Or.inr (hfw2F h5)
  have hncl6 : c6.state ≠ .Closed := by
    rcases h6case with ⟨h0 | h0, _⟩ | ⟨_, e, _⟩
    · rw [h0]; intro h; cases h
    · rw [h0]; intro h; cases h
    · rw [e]; intro h; cases h
  obtain ⟨_, _, hncl_tail⟩ := htail hA
  obtain ⟨u, _, hc'eq⟩ := hncl_tail hncl6
  -- Common fields kept from `c5` to `c6` and `c'`.
  have hkeep56 :
      ColdMaskSound c6 ∧ c6.now = c5.now ∧ c6.idle = c5.idle ∧
      c6.keep_alive_ms = c5.keep_alive_ms ∧ c6.user_timeout_ms = c5.user_timeout_ms ∧
      c6.keep_alive_owed = c5.keep_alive_owed ∧ c6.keep_alive_from = c5.keep_alive_from ∧
      c6.last_heard = c5.last_heard ∧ c6.probes_unanswered = c5.probes_unanswered ∧
      c6.rtt = c5.rtt ∧ c6.retrans = c5.retrans ∧ c6.outstanding_since = c5.outstanding_since ∧
      c6.reopen = c5.reopen ∧ c6.send = c5.send ∧ c6.agreed = c5.agreed ∧
      c6.ack_delay_ms = c5.ack_delay_ms ∧ c6.challenge = c5.challenge ∧
      c6.tx_base_sum = c5.tx_base_sum ∧ c6.tx_max_len = c5.tx_max_len ∧
      c6.nagle = c5.nagle ∧ c6.opened = c5.opened ∧ c6.tos = c5.tos ∧ c6.hop_limit = c5.hop_limit ∧
      c6.recv.irs = c5.recv.irs ∧ c6.recv.edge = c5.recv.edge ∧
      c6.recv.unacknowledged = c5.recv.unacknowledged := by
    have hcms6 : ColdMaskSound c6 := by
      rcases h6case with ⟨hst6, ⟨_, e⟩ | ⟨_, _, _, e, _, _⟩⟩ | ⟨_, e, _⟩
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [e] at h ⊢; apply hcms1.1
          unfold coldTx at h ⊢; simp only [c1] at h ⊢
          rcases hst5_open with h5 | h5 | h5 <;> rcases hst6 with h6 | h6 <;>
            (simp only [h5, h6] at h ⊢; exact h)
        · rw [e] at h ⊢; exact hcms1.2 h
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [e] at h ⊢; apply hcms1.1
          unfold coldTx at h ⊢; simp only [c1] at h ⊢
          rcases hst5_open with h5 | h5 | h5 <;> rcases hst6 with h6 | h6 <;>
            (simp only [h5, h6] at h ⊢; exact h)
        · rw [e] at h ⊢; exact hcms1.2 h
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [e] at h ⊢; apply hcms1.1
          unfold coldTx at h ⊢; simp only [c1] at h ⊢
          rcases hst5_open with h5 | h5 | h5 <;> (simp only [h5] at h ⊢; exact h)
        · rw [e] at h ⊢; exact hcms1.2 h
    rcases h6case with ⟨_, ⟨_, e⟩ | ⟨_, _, _, e, _, _⟩⟩ | ⟨_, e, _⟩
    · refine ⟨hcms6, ?_⟩; rw [e]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · refine ⟨hcms6, ?_⟩; rw [e]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · refine ⟨hcms6, ?_⟩; rw [e]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hpr5_on : c.idle = .On → c5.probes_unanswered = 0#u8 := by
    intro hon0
    obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec _ _ _ _ c2 c2.now
    rw [hc3] at hc3'; obtain rfl := TcpLayerArrive.ok_inj hc3'
    have h4pr : c4.probes_unanswered = c3.probes_unanswered := by
      cases hs : c3.agreed.stamps with
      | Off => rw [hc4b (fun _ => hs)]
      | On =>
        obtain ⟨c4', hc4', hform⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec _ _ _ _ c3 sg
          (by rw [hc3eq]; change c2.recv.next.val < _; rw [hrecv2]; exact env.next_lim)
        rw [hc4a hA hs] at hc4'; obtain rfl := TcpLayerArrive.ok_inj hc4'
        cases hst_sg : sg.stamps with
        | none => simp only [hst_sg] at hform; rw [hform]
        | some q =>
          simp only [hst_sg] at hform
          obtain ⟨_, _, hform'⟩ := hform
          split at hform' <;> rw [hform']
    have h5pr : c5.probes_unanswered = c4.probes_unanswered := by
      by_cases hce : ce = true ∧ c4.agreed.ecn = .On
      · obtain ⟨_, hm5, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec _ _ _ _
          { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } }
        rw [hc5a hA hce.1 hce.2] at hm5; obtain rfl := TcpLayerArrive.ok_inj hm5; rfl
      · have hoff : ce = true → c4.agreed.ecn = .Off := fun hc => by
          cases he : c4.agreed.ecn; rfl; exact absurd ⟨hc, he⟩ hce
        rw [hc5b hoff]
    rw [h5pr, h4pr]
    exact (alive_heard_probes_unanswered (mem := mem) hc3).1 (hidle2.trans hon0)
  have hcfg_keep : c'.nagle = c.nagle ∧ c'.opened = c.opened ∧ c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit := by
    have hfl' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    obtain ⟨ack', st', c2', hst', _, hout', hin2'⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
        env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl'
    rw [hgo] at hst'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hst')
    have hr : c.send.una.val - c.send.max_window.val ≤ ack'.val ∧ ack'.val ≤ c.send.max.val := by
      by_contra hn; cases (hout' (by omega)).1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hn2, -, -, -, -, -, hop2, -,
      -, -, -, -, -, -, -, -, -, htos2, hhop2, -⟩ := hin2' hr
    rw [hc'eq]
    exact ⟨by change c6.nagle = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape]; exact hn2,
      by change c6.opened = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape]; exact hop2,
      by change c6.tos = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape]; exact htos2,
      by change c6.hop_limit = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape]; exact hhop2⟩
  have hnow' : c'.now = c.now := by
    rw [hc'eq]; change c6.now = _; rw [hkeep56.2.1, hc5shape]; exact hnow2
  have hidle' : c'.idle = c.idle := by
    rw [hc'eq]; change c6.idle = _; rw [hkeep56.2.2.1, hc5shape]; exact hidle2
  have hkam' : c'.keep_alive_ms = c.keep_alive_ms := by
    rw [hc'eq]; change c6.keep_alive_ms = _; rw [hkeep56.2.2.2.1, hc5shape]; exact hkam2
  have hutm' : c'.user_timeout_ms = c.user_timeout_ms := by
    rw [hc'eq]; change c6.user_timeout_ms = _; rw [hkeep56.2.2.2.2.1, hc5shape]; exact hutm2
  have hrtt' : c'.rtt = c2.rtt := by
    rw [hc'eq]; change c6.rtt = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.1, hc5shape]
  have hretrans' : c'.retrans = c2.retrans := by
    rw [hc'eq]; change c6.retrans = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.1, hc5shape]
  have hos' : c'.outstanding_since = c2.outstanding_since := by
    rw [hc'eq]; change c6.outstanding_since = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape]
  have hreopen' : c'.reopen = c2.reopen := by
    rw [hc'eq]; change c6.reopen = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape]
  have hsend' : c'.send = c2.send := by
    rw [hc'eq]; change c6.send = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape]
  have hagr' : c'.agreed = c2.agreed := by
    rw [hc'eq]; change c6.agreed = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape]
  have hst'3 : c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .TimeWait := by
    rw [hc'eq]
    rcases h6case with ⟨h0 | h0, _⟩ | ⟨_, e, _⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (by rw [e]))
  have hft' : HasFourTuple c'.state := by
    rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hkao_no_all : c.idle = .Off → c'.keep_alive_owed = .No := by
    intro hoff0
    obtain ⟨-, -, -, e_kao, -, -, -⟩ := h5off (hidle2.trans hoff0)
    obtain ⟨-, -, d_off, -⟩ := hNB.idle_deadlines_exact at_ c hslot
    rw [hc'eq]; change c6.keep_alive_owed = _
    rw [hkeep56.2.2.2.2.2.1, e_kao, hkao2]; exact (d_off hoff0).2.2
  have hkao_on_all : c.idle = .On →
      c'.keep_alive_owed = .No ∧ c'.keep_alive_from = c.now ∧ c'.last_heard = c.now ∧
      c'.probes_unanswered = 0#u8 := by
    intro hon0
    obtain ⟨e_kao, e_kaf, e_lh, _⟩ := h5on (hidle2.trans hon0)
      (by rw [hkam2]; exact o_kam) (by rw [hutm2]; exact o_utm)
      (by rw [hkam2, hutm2]; intro hb; rw [o_iff.mpr hb] at hon0; cases hon0)
      hisu2 (by rw [hnow2]; exact hos2)
    rw [hc'eq]
    exact ⟨by change c6.keep_alive_owed = _; rw [hkeep56.2.2.2.2.2.1]; exact e_kao,
      by change c6.keep_alive_from = _; rw [hkeep56.2.2.2.2.2.2.1, e_kaf]; exact hnow2,
      by change c6.last_heard = _; rw [hkeep56.2.2.2.2.2.2.2.1, e_lh]; exact hnow2,
      by change c6.probes_unanswered = _; rw [hkeep56.2.2.2.2.2.2.2.2.1]; exact hpr5_on hon0⟩
  have hkao_tw : c'.keep_alive_owed = .No := by
    cases hid0 : c.idle with
    | Off => exact hkao_no_all hid0
    | On => exact (hkao_on_all hid0).1
  have hkaf_le' : c'.keep_alive_from.val ≤ c'.now.val := by
    cases hid0 : c.idle with
    | Off =>
      obtain ⟨-, -, -, -, e_kaf, -, -⟩ := h5off (hidle2.trans hid0)
      rw [hnow', hc'eq]; change c6.keep_alive_from.val ≤ _
      rw [hkeep56.2.2.2.2.2.2.1, e_kaf, hkaf2]; exact o_kaf
    | On => rw [(hkao_on_all hid0).2.1, hnow']
  have hlh_le' : c'.last_heard.val ≤ c'.now.val := by
    cases hid0 : c.idle with
    | Off =>
      obtain ⟨-, -, -, -, -, e_lh, -⟩ := h5off (hidle2.trans hid0)
      rw [hnow', hc'eq]; change c6.last_heard.val ≤ _
      rw [hkeep56.2.2.2.2.2.2.2.1, e_lh, hlh2]; exact o_lh
    | On => rw [(hkao_on_all hid0).2.2.1, hnow']
  -- Now finish all timer / idle clauses by splitting on `h6case`.
  have htimers :
      (c'.state = .TimeWait → TwEntered c c') ∧
      (c'.state ≠ .TimeWait →
        c'.timers.retransmit = c2.timers.retransmit ∧
        c'.timers.ack = c.timers.ack ∧
        c'.timers.persist = c2.timers.persist ∧
        c'.timers.time_wait = seq.FAR ∧ c'.incarnation.tw_at_far = false) ∧
      (c'.timers.retransmit ≠ seq.FAR →
        ∃ t_arm, t_arm ≤ c'.now.val ∧
          min (t_arm + max 1000 c'.rtt.rto.val) seq.FAR.val ≤ c'.timers.retransmit.val) ∧
      (c'.timers.persist ≠ seq.FAR →
        ∃ t_arm, t_arm ≤ c'.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c'.timers.persist.val) ∧
      PersistWake s'.clock c' ∧
      (c'.user_timeout_at ≠ seq.FAR →
        c'.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c'.state ∧
        (c'.send.una.val < c'.send.max.val ∨
          (c'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c'.probes_unanswered.val))) ∧
      (c'.timers.idle ≠ seq.FAR →
        IdleEligibleOrUserTimeoutActive c' ∧
        ∃ t_arm, t_arm ≤ c'.now.val ∧ t_arm < c'.timers.idle.val) ∧
      (c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val ∧
        (c'.keep_alive_ms = seq.FAR → c'.keep_alive_owed = conn.KeepAlive.No) ∧
        (c'.idle = conn.Idle.Off →
          c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
          c'.keep_alive_owed = conn.KeepAlive.No) ∧
        (c'.idle = conn.Idle.On →
          c'.keep_alive_at.val = keepAliveDeadline c' ∧
          c'.user_timeout_at.val = userTimeoutDeadline c')) ∧
      c'.timers.wake.val = min c'.timers.retransmit.val
        (min c'.timers.ack.val (min c'.timers.time_wait.val
          (min c'.timers.persist.val c'.timers.idle.val))) := by
    rcases h6case with ⟨hst6, h6off | h6on⟩ | ⟨tm, h6tw, htm_rt, htm_ack, htm_p, htm_i, htm_tw, htm_wk⟩
    · obtain ⟨h5off_id, h6eq⟩ := h6off
      have h5id : c5.idle = c2.idle := by rw [hc5shape]
      have hoff0 : c.idle = .Off := by rw [← hidle2, ← h5id]; exact h5off_id
      obtain ⟨e_tm, e_ka, e_ut, -, -, -, -⟩ := h5off (hidle2.trans hoff0)
      obtain ⟨w1, w2, w3⟩ := hidleOff2 hoff0
      have hntw' : c'.state ≠ .TimeWait := by
        rw [hc'eq]; rcases hst6 with h0 | h0 <;> (rw [h0]; intro h; cases h)
      have hrt' : c'.timers.retransmit = c2.timers.retransmit := by rw [hc'eq, h6eq]; exact h5rt
      have hack' : c'.timers.ack = c.timers.ack := by rw [hc'eq, h6eq]; exact h5ack.trans hack2
      have hpers' : c'.timers.persist = c2.timers.persist := by rw [hc'eq, h6eq]; exact h5pers
      have htw' : c'.timers.time_wait = seq.FAR := by rw [hc'eq, h6eq]; exact h5tw.trans htw2
      have htwf' : c'.incarnation.tw_at_far = false := by
        rw [hc'eq, h6eq]; change c5.incarnation.tw_at_far = _; rw [hc5shape]; exact htwf2
      have ka' : c'.keep_alive_at = seq.FAR := by rw [hc'eq, h6eq]; exact e_ka.trans w2
      have ut' : c'.user_timeout_at = seq.FAR := by rw [hc'eq, h6eq]; exact e_ut.trans w3
      have idl' : c'.timers.idle = seq.FAR := by rw [hc'eq, h6eq]; change c5.timers.idle = _; rw [e_tm]; exact w1
      have hwake' : c'.timers.wake.val = min c'.timers.retransmit.val
          (min c'.timers.ack.val (min c'.timers.time_wait.val
            (min c'.timers.persist.val c'.timers.idle.val))) := by
        rw [hc'eq, h6eq]
        change c5.timers.wake.val = min c5.timers.retransmit.val
          (min c5.timers.ack.val (min c5.timers.time_wait.val (min c5.timers.persist.val c5.timers.idle.val)))
        rcases h5wake with hw | hw
        · exact hw
        · rw [hw]
          rcases hwake2 with hw2 | hw2
          · exact hw2
          · rw [hw2]; exact hNB.timers_wake_eq at_ c hslot
      refine ⟨fun h => absurd h hntw', fun _ => ⟨hrt', hack', hpers', htw', htwf'⟩,
        by rw [hrt', hnow', hrtt']; exact hrto2,
        by rw [hpers', hnow']; exact hpersF2,
        by intro hf; rw [hpers'] at hf; rw [hsend', hagr', hpers']; exact hpersW2 hf,
        fun h => absurd ut' h, fun h => absurd idl' h,
        ⟨by rw [idl', ka', ut', Nat.min_self], fun _ => hkao_tw,
          fun _ => ⟨ka', ut', hkao_tw⟩, fun hon => by rw [hidle', hoff0] at hon; cases hon⟩,
        hwake'⟩
    · obtain ⟨h5on_id, idl, w, h6eq, hidlv, hwv⟩ := h6on
      have h5id : c5.idle = c2.idle := by rw [hc5shape]
      have hon0 : c.idle = .On := by rw [← hidle2, ← h5id]; exact h5on_id
      have hntw' : c'.state ≠ .TimeWait := by
        rw [hc'eq]; rcases hst6 with h0 | h0 <;> (rw [h0]; intro h; cases h)
      have hrt' : c'.timers.retransmit = c2.timers.retransmit := by rw [hc'eq, h6eq]; exact h5rt
      have hack' : c'.timers.ack = c.timers.ack := by rw [hc'eq, h6eq]; exact h5ack.trans hack2
      have hpers' : c'.timers.persist = c2.timers.persist := by rw [hc'eq, h6eq]; exact h5pers
      have htw' : c'.timers.time_wait = seq.FAR := by rw [hc'eq, h6eq]; exact h5tw.trans htw2
      have htwf' : c'.incarnation.tw_at_far = false := by
        rw [hc'eq, h6eq]; change c5.incarnation.tw_at_far = _; rw [hc5shape]; exact htwf2
      have hka_eq' : c'.keep_alive_at = TcpLayerTopCloseArriveSpec.keepAliveVal c' := by
        rw [hc'eq, h6eq]; rfl
      have hut_eq' : c'.user_timeout_at = TcpLayerTopCloseArriveSpec.userTimeoutVal c' := by
        rw [hc'eq, h6eq]; rfl
      have hidl_eq' : c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val := by
        rw [hc'eq, h6eq]; exact hidlv
      obtain ⟨e_kao, e_kaf, _, e_pr0⟩ := hkao_on_all hon0
      have hcl' := idleClauses_of_rearm c' (hidle'.trans hon0) hft'
        (by rw [hkam']; exact o_kam) (by rw [hutm']; exact o_utm)
        e_kao e_pr0 (e_kaf.trans hnow'.symm) (by rw [hos', hnow']; exact hos2)
        (by rw [hsend']; exact hisu2) hka_eq' hut_eq' hidl_eq'
      refine ⟨fun h => absurd h hntw', fun _ => ⟨hrt', hack', hpers', htw', htwf'⟩,
        by rw [hrt', hnow', hrtt']; exact hrto2,
        by rw [hpers', hnow']; exact hpersF2,
        by intro hf; rw [hpers'] at hf; rw [hsend', hagr', hpers']; exact hpersW2 hf,
        hcl'.ut_valid, hcl'.idle_pos,
        ⟨hcl'.idle_min, fun _ => e_kao,
          (fun hoff => by rw [hidle', hon0] at hoff; cases hoff),
          fun _ => ⟨hcl'.ka_exact, hcl'.ut_exact⟩⟩,
        by rw [hc'eq, h6eq]; exact hwv⟩
    · have hst_tw : c'.state = .TimeWait := by rw [hc'eq, h6tw]
      have h5now : c5.now = c.now := by rw [hc5shape]; exact hnow2
      have htw_ent : TwEntered c c' := by
        rw [hc'eq, h6tw]
        exact ⟨rfl, htm_rt, htm_ack, htm_p, htm_i, by rw [htm_tw, h5now], htm_wk, rfl, rfl,
          by rw [h5now]⟩
      have hle_far : tm.time_wait.val ≤ seq.FAR.val := by rw [htm_tw]; exact Nat.min_le_right _ _
      have hwake' : c'.timers.wake.val = min c'.timers.retransmit.val
          (min c'.timers.ack.val (min c'.timers.time_wait.val
            (min c'.timers.persist.val c'.timers.idle.val))) := by
        rw [hc'eq, h6tw]
        change tm.wake.val = min tm.retransmit.val
          (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val)))
        rw [htm_wk, htm_rt, htm_ack, htm_p, htm_i]
        simp only [Nat.min_self, Nat.min_eq_left hle_far, Nat.min_eq_right hle_far]
      refine ⟨fun _ => htw_ent, fun h => absurd hst_tw h,
        fun h => absurd htw_ent.retransmit h, fun h => absurd htw_ent.persist h,
        fun h => absurd htw_ent.persist h, fun h => absurd htw_ent.user_timeout h,
        fun h => absurd htw_ent.idle h,
        ⟨by rw [htw_ent.idle, htw_ent.keep_alive, htw_ent.user_timeout, Nat.min_self],
          fun _ => hkao_tw, fun _ => ⟨htw_ent.keep_alive, htw_ent.user_timeout, hkao_tw⟩,
          fun _ => ⟨by rw [htw_ent.keep_alive]; simp [keepAliveDeadline, hst_tw],
            by rw [htw_ent.user_timeout]; simp [userTimeoutDeadline, hst_tw]⟩⟩,
        hwake'⟩
  -- the receive tail keeps the ACK stage's probe answer
  have h6pa : c6.probe_answered = c5.probe_answered := by
    rcases h6case with ⟨_, ⟨_, e⟩ | ⟨_, _, _, e, _, _⟩⟩ | ⟨_, e, _⟩ <;> rw [e]
  have hpa' : c'.probe_answered = c2.probe_answered := by
    rw [hc'eq]; change c6.probe_answered = _; rw [h6pa, hc5shape]
  refine ⟨by rw [hc'eq]; exact hkeep56.1, hst'3, htimers.1, htimers.2.1, htimers.2.2.1,
    htimers.2.2.2.1, htimers.2.2.2.2.1, htimers.2.2.2.2.2.1, htimers.2.2.2.2.2.2.1,
    htimers.2.2.2.2.2.2.2.1, htimers.2.2.2.2.2.2.2.2,
    by rw [hreopen']; exact hftw2,
    by rw [hkam']; exact o_kam, by rw [hutm']; exact o_utm,
    by rw [hidle', hkam', hutm']; exact o_iff,
    by rw [hrtt']; exact hrlo2, by rw [hrtt']; exact hrhi2,
    hkaf_le', by rw [hretrans', hnow']; exact hus2,
    by rw [hos', hnow']; exact hos2, hlh_le',
    by rw [hretrans', hnow']; exact hps2,
    hidle',
    by rw [hc'eq]; change c6.ack_delay_ms = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape],
    by rw [hc'eq]; change c6.challenge = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape],
    by rw [hc'eq]; change c6.tx_base_sum = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape],
    by rw [hc'eq]; change c6.tx_max_len = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape],
    hcfg_keep.1, hcfg_keep.2.1, hcfg_keep.2.2.1, hcfg_keep.2.2.2,
    hkam', hutm',
    by rw [hc'eq]; change c6.recv.irs = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hrecv5],
    by rw [hc'eq]; change c6.recv.edge = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hrecv5],
    by rw [hc'eq]; change c6.recv.unacknowledged = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hrecv5],
    fun _ => hkao_tw,
    fun hon => by
      have hon0 : c.idle = .On := by rw [← hidle']; exact hon
      obtain ⟨_, hkaf, hlh, hpr0⟩ := hkao_on_all hon0
      exact ⟨hpr0, hlh, hkaf⟩, hpa'⟩

end Infrastructure

#print axioms peerFin_ack_stage_timers

#print axioms peerFin_closeWait_dup_timers

#print axioms peerFin_bare_in_order_timers

end TcpLayerTopCloseArrivePeerFinResidual
