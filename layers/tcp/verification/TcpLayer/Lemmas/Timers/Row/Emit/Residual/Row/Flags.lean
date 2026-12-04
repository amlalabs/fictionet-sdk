import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs
import TcpLayer.Lemmas.Data.General.Go.Reads.Reopens
import TcpLayer.Lemmas.Data.Send
import TcpLayer.Lemmas.Handshake.Host.ReadsSwap
import TcpLayer.Lemmas.Timers.Emit.Row
import TcpLayer.Lemmas.Handshake.Conn.Specs
import TcpLayer.Lemmas.Handshake.Conn.Ops
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Agreed
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs.End
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Trace
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Timers.Tick.Shared
import TcpLayer.Lemmas.Timers.Row.Emit.Active
import TcpLayer.Lemmas.Row.PeerFinSynAcked
import TcpProtoSpec.Progress
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags
import TcpLayer.Lemmas.RetransAllowed
/-! # TcpLayerTopTimersRowEmitResidual: the flag facts of the planned row, the offer, the choose loops and prepare_row -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs RowAgree rowBounds_of_rowsInv rowMatchesInc_frame
  Inc.appendOwn appendOwn_log appendOwn_entries appendOwn_proto NonOpenOf hostQuiet_kept)
open TcpLayerTopFrameHost (SlotStep slot_after slot_before
  active_before active_after recordId_eq)
open TcpLayerTopFrameHostRows (ChangedRows nextStart_ne_listen)
open TcpLayerTopFrameHostDue (ChangedNotBefore ChangedDue NoNewAck)
open TcpLayerTopRowsInvPlus (ReopenKept RecordsInv RowRecords RowsInvPlus TcpTopInvPlus
  recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersBurstSent (PlanFacts SentCursor sent_cursor sent_retransmit_timer
  sent_retransmit_armed sent_retransmit_armed_of_finite_hold sent_established_fin_frame)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry)
open TcpLayerTopTimersSendEndpoint (SentEndpointObl endpointTraceUntimed_and_noPending_snoc_sent)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore
  emitCallsEvs AuxTraceChainOk RowEmitInputs timer_row_emit prepare_row_origin_spec
  emit_row_exec_spec emit_row_wire_spec)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitSendLocal_held_ok
  emitSendLocal_receiveState_snoc emitSendLocal_window_syn emitSendLocal_window_nonSyn
  write_ports_rst_and_data emit_ports_from_pair emit_open_local_addr emit_ipFields_of_routeFree
  emit_ipFields_of_kept emit_open_source_sel_of_no_wildcard emit_locAddr_of_consistent
  emit_finAfter_obl emit_isn_non_first_syn emit_isn_seated_at_clock emit_sendUrg_of_inactive
  emit_sentObl_nonStream reopenOkUntimed_snoc_sent_opened emitAuxNil emitBaseKeptObs
  emit_obs_kept_base sentCore_four_not_tw reopenKept_of_emit rowPathCong_after_emit
  rowSackCong_after_emit RowEmitStepResidual RowEmitResidual rowEmitInputs_of_residual
  timer_row_emit_of_residual recordsInv_after_emit)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section PlanNoRst

private theorem clk_ge {a b c : U64} (h : (if a > b then ok a else ok b) = ok c) : b.val ≤ c.val := by
  split at h
  · rename_i hgt
    obtain rfl := ok_inj h
    have : b.val < a.val := hgt
    omega
  · obtain rfl := ok_inj h
    exact le_refl _

/-- **Unconditional `PlanFlagFacts` for `plan_row`** (`flags = 1#u8`). -/
theorem plan_row_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (key : Array U8 32#usize)
    (built built' : output.Built) (now : U64) (flags : U8)
    (hrun : plan_row bR bM eR eM row key built now = ok (flags, after, built'))
    (h1 : flags = 1#u8) :
    PlanFlagFacts after built'.plan ∧ HeldBelow eR eM after built'.plan := by
  have hne : flags ≠ 0#u8 := by rw [h1]; decide
  have hnot_pa : PLAN_AGAIN ≠ flags := by rw [h1]; unfold PLAN_AGAIN; decide
  have finishBuild : ∀ (cur : conn.Conn B E) (clk : U64) (chosen : output.Plan),
      PlanFlagFacts cur chosen → HeldBelow eR eM cur chosen →
      (do
        let output ← output.Conn.build bR bM eR eM { cur with now := clk } chosen
        match output with
        | none => ok (0#u8, { cur with now := clk }, built)
        | some out => ok (1#u8, { cur with now := clk }, out)) = ok (flags, after, built') →
      cur.now.val ≤ clk.val →
      PlanFlagFacts after built'.plan ∧ HeldBelow eR eM after built'.plan := by
    intro cur clk chosen hf hheld hbr hclk
    obtain ⟨o, hb, hfin⟩ := bind_ok_inv hbr
    cases o with
    | none => exact absurd (Prod.mk.inj (ok_inj hfin)).1.symm hne
    | some out =>
      obtain ⟨_, hp_ab⟩ := Prod.mk.inj (ok_inj hfin)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_ab
      rw [TcpLayerSegmentOut.build_facts bR bM eR eM { cur with now := clk } chosen out hb]
      exact ⟨⟨hf.no_rst, hf.syn_at_iss, hf.tw_ack_only, hf.synSent_only, hf.fin_queued_at_next, hf.fin_sent_at_ge,
        hf.syn_recv_syn_has_ack, hf.syn_only_at_unacked, hf.synRecv_no_text, hf.syn_flags, hf.ack_unless_syn,
        hf.synRecv_fin_empty, hf.fin_sent_fresh, hf.synSent_next_iss, hf.psh_of_text⟩,
        heldBelow_now_mono clk hclk hheld⟩
  unfold plan_row at hrun
  obtain ⟨_, _, hrun⟩ := bind_ok_inv hrun
  obtain ⟨selected, _, hrun⟩ := bind_ok_inv hrun
  obtain ⟨plan, planned, hrun⟩ := bind_ok_inv hrun
  cases plan with
  | Nothing => exact absurd (Prod.mk.inj (ok_inj hrun)).1.symm hne
  | Held =>
    obtain ⟨_, _, hrun⟩ := bind_ok_inv hrun
    exact absurd (Prod.mk.inj (ok_inj hrun)).1.symm hne
  | Segment pl =>
    have hpl_f : PlanFlagFacts selected pl := plan_flag_facts bR bM eR eM selected pl planned
    have hpl_h : HeldBelow eR eM selected pl := plan_held_below bR bM eR eM selected pl planned
    dsimp only at hrun
    by_cases hasText : pl.text > 0#u64
    case' neg =>
      rw [ite_eq_right hasText] at hrun
      let restarted := selected
      have unchanged : restarted = selected := rfl
      rw [← unchanged] at hrun
      have hrest_f : PlanFlagFacts restarted pl := hpl_f
      have hrest_h : HeldBelow eR eM restarted pl := hpl_h
    case' pos =>
      rw [ite_eq_left hasText] at hrun
      obtain ⟨idle, _, hrun⟩ := bind_ok_inv hrun
      obtain ⟨rto, _, hrun⟩ := bind_ok_inv hrun
      by_cases idleDue : idle > rto
      case' neg =>
        rw [ite_eq_right idleDue] at hrun
        let restarted := selected
        have unchanged : restarted = selected := rfl
        rw [← unchanged] at hrun
        have hrest_f : PlanFlagFacts restarted pl := hpl_f
        have hrest_h : HeldBelow eR eM restarted pl := hpl_h
      case' pos =>
        rw [ite_eq_left idleDue] at hrun
        obtain ⟨⟨again, restarted⟩, hrr, hrun⟩ := bind_ok_inv hrun; simp only [uncurry_apply_pair] at hrun
        have hrest_eqs : restarted.incarnation.state = selected.incarnation.state ∧
            restarted.incarnation.send = selected.incarnation.send ∧ HeldBelow eR eM restarted pl ∧
            restarted.send_buffer = selected.send_buffer := by
          unfold output.Conn.restart_after_idle at hrr
          obtain ⟨_, _, hrr⟩ := bind_ok_inv hrr; obtain ⟨_, _, hrr⟩ := bind_ok_inv hrr
          obtain ⟨⟨_, _⟩, _, hrr⟩ := bind_ok_inv hrr; simp only [uncurry_apply_pair] at hrr
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrr); exact ⟨rfl, rfl, hpl_h, rfl⟩
        have hrest_h : HeldBelow eR eM restarted pl := hrest_eqs.2.2.1
        have hrest_f : PlanFlagFacts restarted pl :=
          ⟨hpl_f.no_rst, fun hb => by rw [hrest_eqs.2.1]; exact hpl_f.syn_at_iss hb,
           fun htw => hpl_f.tw_ack_only (hrest_eqs.1.symm.trans htw),
           fun hss => hpl_f.synSent_only (hrest_eqs.1.symm.trans hss),
           fun h0 hq => by rw [hrest_eqs.2.1] at hq ⊢; exact hpl_f.fin_queued_at_next h0 hq,
           fun h0 at0 hs => by rw [hrest_eqs.2.1] at hs ⊢; exact hpl_f.fin_sent_at_ge h0 at0 hs,
           fun hsr h1 => hpl_f.syn_recv_syn_has_ack (hrest_eqs.1.symm.trans hsr) h1,
           fun h1 => by rw [hrest_eqs.1, hrest_eqs.2.1]; exact hpl_f.syn_only_at_unacked h1,
           fun hsr => hpl_f.synRecv_no_text (hrest_eqs.1.symm.trans hsr),
           fun h1 => by rw [hrest_eqs.1]; exact hpl_f.syn_flags h1,
           hpl_f.ack_unless_syn,
           fun hsr h0 => by rw [hrest_eqs.2.2.2]; exact hpl_f.synRecv_fin_empty (hrest_eqs.1.symm.trans hsr) h0,
           fun h0 at0 hs => by rw [hrest_eqs.2.1] at hs ⊢; exact hpl_f.fin_sent_fresh h0 at0 hs,
           fun hss => by rw [hrest_eqs.2.1]; exact hpl_f.synSent_next_iss (hrest_eqs.1.symm.trans hss),
           hpl_f.psh_of_text⟩
        by_cases retry : again = true
        case' neg => rw [ite_eq_right retry] at hrun
        case' pos =>
          rw [ite_eq_left retry] at hrun
          exact absurd (Prod.mk.inj (ok_inj hrun)).1 hnot_pa
    all_goals
      split at hrun
      · simp only [lift, bind_ok] at hrun
        split at hrun
        · rename_i hseq_lt _
          obtain ⟨⟨allow, checked⟩, hchk, hrun⟩ := bind_ok_inv hrun; simp only [uncurry_apply_pair] at hrun
          obtain ⟨actualAllow, actual, actualRun, denied, allowed⟩ :=
            TcpLayerRetransAllowed.retransmission_allowed_spec bR bM eR eM restarted pl.flags now
          obtain ⟨sameAllow, sameRow⟩ := Prod.mk.inj (ok_inj (actualRun.symm.trans hchk))
          subst actualAllow; subst actual
          cases allow with
          | true =>
            simp only [↓reduceIte] at hrun
            obtain ⟨clk, hclkE, hrun⟩ := bind_ok_inv hrun
            have hsh := (allowed rfl).1
            exact finishBuild checked clk pl
              ⟨hrest_f.no_rst,
                fun hb => by rw [show checked.incarnation.send = restarted.incarnation.send from congrArg (·.incarnation.send) hsh]; exact hrest_f.syn_at_iss hb,
                fun htw => hrest_f.tw_ack_only ((congrArg (·.incarnation.state) hsh).symm.trans htw),
                fun hss => hrest_f.synSent_only ((congrArg (·.incarnation.state) hsh).symm.trans hss),
                fun h0 hq => by
                  have hse : checked.incarnation.send = restarted.incarnation.send := congrArg (·.incarnation.send) hsh
                  rw [hse] at hq ⊢; exact hrest_f.fin_queued_at_next h0 hq,
                fun h0 at0 hs => by
                  have hse : checked.incarnation.send = restarted.incarnation.send := congrArg (·.incarnation.send) hsh
                  rw [hse] at hs ⊢; exact hrest_f.fin_sent_at_ge h0 at0 hs,
                fun hsr h1 => hrest_f.syn_recv_syn_has_ack ((congrArg (·.incarnation.state) hsh).symm.trans hsr) h1,
                fun h1 => by
                  rw [show checked.incarnation.state = restarted.incarnation.state from congrArg (·.incarnation.state) hsh,
                    show checked.incarnation.send = restarted.incarnation.send from congrArg (·.incarnation.send) hsh]
                  exact hrest_f.syn_only_at_unacked h1,
                fun hsr => hrest_f.synRecv_no_text ((congrArg (·.incarnation.state) hsh).symm.trans hsr),
                fun h1 => by
                  rw [show checked.incarnation.state = restarted.incarnation.state from congrArg (·.incarnation.state) hsh]
                  exact hrest_f.syn_flags h1,
                hrest_f.ack_unless_syn,
                fun hsr h0 => by rw [hsh] at hsr ⊢; exact hrest_f.synRecv_fin_empty hsr h0,
                fun h0 at0 hs => by rw [hsh] at hs ⊢; exact hrest_f.fin_sent_fresh h0 at0 hs,
                fun hss => by rw [hsh] at hss ⊢; exact hrest_f.synSent_next_iss hss,
                hrest_f.psh_of_text⟩
                (by rw [hsh]; exact hrest_h) hrun (by exact clk_ge hclkE)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hrun
            obtain ⟨_, _, hrun⟩ := bind_ok_inv hrun
            obtain ⟨timers, _, hrun⟩ := bind_ok_inv hrun
            obtain ⟨ack, hAck, hrun⟩ := bind_ok_inv hrun
            cases ack with
            | none => exact absurd (Prod.mk.inj (ok_inj hrun)).1.symm hne
            | some ack =>
              obtain ⟨clk, hclkE, hrun⟩ := bind_ok_inv hrun
              exact finishBuild _ clk ack (plan_ack_flag_facts bR bM eR eM _ ack hAck)
                (plan_ack_held_below bR bM eR eM _ ack hAck (fun hsr hmax huna hun hnm => by
                  have hden : checked = { restarted with incarnation.resend := conn.Resend.No } := (denied rfl).2
                  rw [hden] at hsr hmax huna hun hnm
                  have hb1 := hrest_h.2.2.2.2.2.2.1 hsr hmax huna hun hnm
                  have hseq_iss := (hrest_f.syn_at_iss hb1).1
                  have hlt : pl.seq.val < restarted.incarnation.send.max.val := by
                    simpa [UScalar.lt_equiv] using hseq_lt
                  have h1 : pl.seq.val = restarted.incarnation.send.iss.val := congrArg UScalar.val hseq_iss
                  have h2 : restarted.incarnation.send.max.val = restarted.incarnation.send.iss.val := congrArg UScalar.val hmax
                  omega)) hrun (by exact clk_ge hclkE)
        · obtain ⟨clk, hclkE, hrun⟩ := bind_ok_inv hrun
          exact finishBuild _ clk pl hrest_f hrest_h hrun (by exact clk_ge hclkE)
      · obtain ⟨clk, hclkE, hrun⟩ := bind_ok_inv hrun
        exact finishBuild _ clk pl hrest_f hrest_h hrun (by exact clk_ge hclkE)

/-- **Unconditional `no_rst_bit` for `plan_row`**. -/
theorem plan_row_no_rst_bit {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (key : Array U8 32#usize)
    (built built' : output.Built) (now : U64) (flags : U8)
    (hrun : plan_row bR bM eR eM row key built now = ok (flags, after, built'))
    (h1 : flags = 1#u8) :
    built'.plan.flags.val.testBit 2 = false :=
  (plan_row_flag_facts bR bM eR eM row after key built built' now flags hrun h1).1.no_rst

private theorem offer_flag_facts {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at0 at_ : Usize) (now : U64) (len : Usize)
    (h : Tcp.offer mem s at0 now = ok (some len, s1))
    (hsel : s1.prepared = Prepared.Row at_) :
    ∃ row : conn.Conn Bf Rn,
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row) ∧
      (PlanFlagFacts row s1.built.plan ∧ HeldBelow mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row s1.built.plan) := by
  have htail : ∀ (base : Tcp M Bf Rn Rw Ow) (r_in : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw),
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut base.rows at0 = ok (some r_in, back) →
      (if r_in.owes then do
        let (r, b) ← match r_in.reset with
          | conn.Reset.None => ok (conn.Reset.None, true)
          | conn.Reset.Owed _ _ _ _ _ _ _ => ok (r_in.reset, false)
        if b then
          let (i, eff1) ← if now > base.clock then ok (now, now) else ok (base.clock, base.clock)
          let (planned, c, b1) ← plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst
            { r_in with reset := r } base.key base.built eff1
          let (b2, c2, planned1) ←
            if planned = PLAN_AGAIN then do
              let (planned2, c3, b3) ← plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst c base.key b1 eff1
              ok (b3, c3, planned2)
            else ok (b1, c, planned)
          if planned1 != 1#u8 then
            ok (none, { base with rows := back (some c2), built := b2, clock := i })
          else
            let i2 ← output.Built.length b2
            ok (some i2, { base with rows := back (some c2), prepared := Prepared.Row at0, built := b2, clock := i })
        else
          Tcp.offer_reset mem { base with rows := back (some { r_in with reset := r }) } at0 now
      else ok (none, { base with rows := back (some r_in) })) = ok (some len, s1) →
      ∃ row : conn.Conn Bf Rn,
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row) ∧
        (PlanFlagFacts row s1.built.plan ∧ HeldBelow mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row s1.built.plan) := by
    intro base r_in back hmut ht
    split at ht
    · obtain ⟨⟨r, b⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at ht
        have hp := (TcpLayerTopTimersProgress.offer_reset_facts_at mem hRows _ s1 at0 now (some len) ht).2.2.2.1 len rfl
        rw [hp] at hsel; cases hsel
      | true =>
        simp only [↓reduceIte] at ht
        obtain ⟨⟨i_clk, eff1⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
        obtain ⟨⟨planned, c, b1⟩, hpr1, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
        obtain ⟨⟨b2, c2, planned1⟩, hstep, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
        have hpr : ∃ r0 b0, plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst r0 base.key b0 eff1 = ok (planned1, c2, b2) := by
          split at hstep
          · obtain ⟨⟨p2, c3, b3⟩, hpr2, hstep⟩ := bind_ok_inv hstep; simp only [uncurry_apply_pair] at hstep
            obtain ⟨rfl, hp⟩ := Prod.mk.inj (ok_inj hstep); obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            exact ⟨c, b1, hpr2⟩
          · obtain ⟨rfl, hp⟩ := Prod.mk.inj (ok_inj hstep); obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            exact ⟨{ r_in with reset := r }, base.built, hpr1⟩
        obtain ⟨r0, b0, hpr⟩ := hpr
        split at ht
        · cases (Prod.mk.inj (ok_inj ht)).1
        · rename_i hnot
          have h1 : planned1 = 1#u8 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hnot)
          obtain ⟨_, _, ht⟩ := bind_ok_inv ht
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj ht)
          have hat_eq : at0 = at_ := Prepared.Row.inj hsel
          subst at0
          obtain ⟨_, hread⟩ := hRows.2.1 base.rows at_ r_in back hmut c2
          exact ⟨c2, by rw [hread at_]; simp, plan_row_flag_facts _ _ _ _ r0 c2 base.key b0 b2 eff1 planned1 hpr h1⟩
    · cases (Prod.mk.inj (ok_inj ht)).1
  unfold Tcp.offer at h
  simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read] at h
  obtain ⟨⟨o, back⟩, hmut, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  cases o with
  | none => simp only at h; cases (Prod.mk.inj (ok_inj h)).1
  | some row =>
    simp only at h
    by_cases active : TcpLayerTier1.offerWakeActive row = true <;>
      simp only [active, ↓reduceIte] at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · unfold Tcp.offer_after_tick at h
        obtain ⟨⟨o0, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        cases o0 with
        | none => simp only at h; cases (Prod.mk.inj (ok_inj h)).1
        | some _ =>
          simp only at h
          obtain ⟨⟨⟨_, _, _⟩, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨self1, _, h⟩ := bind_ok_inv h
          obtain ⟨⟨o1, back1⟩, hmut1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
          cases o1 with
          | none => simp only at h; cases (Prod.mk.inj (ok_inj h)).1
          | some row2 => simp only at h; exact htail self1 row2 back1 hmut1 h
      · exact htail s row back hmut h
    · exact htail s row back hmut h

private theorem choose_rows_cold_loop_flag_facts {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at0 seen at_ len : Usize),
      count.val - seen.val ≤ fuel →
      Tcp.choose_rows_cold_loop mem s now count at0 seen = ok (some (at_, len), s1) →
      ∃ row : conn.Conn Bf Rn,
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row) ∧
        (PlanFlagFacts row s1.built.plan ∧ HeldBelow mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row s1.built.plan)
  | 0, s, s1, now, count, at0, seen, _, _, hfuel, h => by
    rw [Tcp.choose_rows_cold_loop] at h
    have hge : ¬ (seen < count) := fun hlt => by have : seen.val < count.val := hlt; omega
    simp only [hge, ↓reduceIte] at h; cases (Prod.mk.inj (ok_inj h)).1
  | fuel + 1, s, s1, now, count, at0, seen, at_, len, hfuel, h => by
    rw [Tcp.choose_rows_cold_loop] at h
    by_cases hlt : seen < count
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨⟨o, self1⟩, hof, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      cases o with
      | none =>
        obtain ⟨seen1, hseen1, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        have hseen_v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
        have hlt_v : seen.val < count.val := hlt
        split at h <;> exact choose_rows_cold_loop_flag_facts hRows fuel self1 s1 now count _ seen1 at_ len (by omega) h
      | some l0 =>
        cases hp : self1.prepared with
        | Nothing => simp only [hp] at h; cases (Prod.mk.inj (ok_inj h)).1
        | Reset => simp only [hp] at h; cases (Prod.mk.inj (ok_inj h)).1
        | Row ridx =>
          simp only [hp] at h
          obtain ⟨hpair, rfl⟩ := Prod.mk.inj (ok_inj h)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpair)
          exact offer_flag_facts hRows s self1 at0 ridx now l0 hof hp
    · simp only [hlt, ↓reduceIte] at h; cases (Prod.mk.inj (ok_inj h)).1

private theorem choose_len_loop0_flag_facts {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at0 seen at_ len : Usize),
      count.val - seen.val ≤ fuel →
      Tcp.choose_len_loop0 mem s now count at0 seen = ok (some len, s1) →
      s1.prepared = Prepared.Row at_ →
      ∃ row : conn.Conn Bf Rn,
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row) ∧
        (PlanFlagFacts row s1.built.plan ∧ HeldBelow mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row s1.built.plan)
  | 0, s, s1, now, count, at0, seen, _, _, hfuel, h, _ => by
    rw [Tcp.choose_len_loop0] at h
    have hge : ¬ (seen < count) := fun hlt => by have : seen.val < count.val := hlt; omega
    simp only [hge, ↓reduceIte] at h; cases (Prod.mk.inj (ok_inj h)).1
  | fuel + 1, s, s1, now, count, at0, seen, at_, len, hfuel, h, hsel => by
    rw [Tcp.choose_len_loop0] at h
    by_cases hlt : seen < count
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨⟨o, self1⟩, hof, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      cases o with
      | none =>
        obtain ⟨seen1, hseen1, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        have hseen_v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
        have hlt_v : seen.val < count.val := hlt
        split at h <;> exact choose_len_loop0_flag_facts hRows fuel self1 s1 now count _ seen1 at_ len (by omega) h hsel
      | some l0 =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact offer_flag_facts hRows s self1 at0 at_ now l0 hof hsel
    · simp only [hlt, ↓reduceIte] at h; cases (Prod.mk.inj (ok_inj h)).1

private theorem choose_len_loop1_flag_facts {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at0 seen at_ len : Usize),
      count.val - seen.val ≤ fuel →
      Tcp.choose_len_loop1 mem s now count at0 seen = ok (some len, s1) →
      s1.prepared = Prepared.Row at_ →
      ∃ row : conn.Conn Bf Rn,
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row) ∧
        (PlanFlagFacts row s1.built.plan ∧ HeldBelow mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row s1.built.plan)
  | 0, s, s1, now, count, at0, seen, _, _, hfuel, h, _ => by
    rw [Tcp.choose_len_loop1] at h
    have hge : ¬ (seen < count) := fun hlt => by have : seen.val < count.val := hlt; omega
    simp only [hge, ↓reduceIte] at h; cases (Prod.mk.inj (ok_inj h)).1
  | fuel + 1, s, s1, now, count, at0, seen, at_, len, hfuel, h, hsel => by
    rw [Tcp.choose_len_loop1] at h
    by_cases hlt : seen < count
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨⟨o, self1⟩, hof, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      cases o with
      | none =>
        obtain ⟨seen1, hseen1, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        have hseen_v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
        have hlt_v : seen.val < count.val := hlt
        split at h <;> exact choose_len_loop1_flag_facts hRows fuel self1 s1 now count _ seen1 at_ len (by omega) h hsel
      | some l0 =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact offer_flag_facts hRows s self1 at0 at_ now l0 hof hsel
    · simp only [hlt, ↓reduceIte] at h; cases (Prod.mk.inj (ok_inj h)).1

/-- **Unconditional `PlanFlagFacts` for `Layer.prepare`**: whenever `prepare s now` selects
`s'.prepared = .Row at_` with slot row `row`, `PlanFlagFacts row s'.built.plan` holds. -/
theorem prepare_row_plan_facts {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (hslot : SlotSome mem s' at_ row) :
    PlanFlagFacts row s'.built.plan ∧
      HeldBelow mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built.plan := by
  have hprep := prep
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
    ok (some hd, s') at hprep
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at hprep
  obtain ⟨⟨o, s1⟩, hcl, hprep⟩ := bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
  cases o with
  | none => cases (Prod.mk.inj (ok_inj hprep)).1
  | some len =>
    cases hp1 : s1.prepared with
    | Nothing => simp only [hp1] at hprep; cases (Prod.mk.inj (ok_inj hprep)).1
    | Reset =>
      simp only [hp1] at hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep)
      rw [hp1] at selected; cases selected
    | Row ridx =>
      simp only [hp1] at hprep
      obtain ⟨o1, _, hprep⟩ := bind_ok_inv hprep
      cases o1 with
      | none => cases (Prod.mk.inj (ok_inj hprep)).1
      | some _ =>
        simp only [lift, bind_ok] at hprep
        obtain ⟨⟨b_out, _, _⟩, hbo, hprep⟩ := bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
        obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
        obtain ⟨_, hs'_eq⟩ := Prod.mk.inj (ok_inj hprep)
        have hb_eq : b_out = s1.built := by
          split at hbo
          · obtain ⟨_, _, hbo⟩ := bind_ok_inv hbo; exact (Prod.mk.inj (ok_inj hbo)).1.symm
          · exact (Prod.mk.inj (ok_inj hbo)).1.symm
        have hs1_eq : s1 = s' := (by rw [← hs'_eq, hb_eq, ← hp1] : s' = s1).symm
        subst s1
        have hres : ∃ row0 : conn.Conn Bf Rn,
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row0) ∧
            (PlanFlagFacts row0 s'.built.plan ∧
              HeldBelow mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row0
                s'.built.plan) := by
          unfold Tcp.choose_len at hcl
          rw [TcpLayerStepClock.clock_at_eq, bind_ok] at hcl
          split at hcl
          · obtain ⟨⟨eff, _⟩, _, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
            obtain ⟨self2, _, hcl⟩ := bind_ok_inv hcl
            split at hcl
            · simp only [lift, bind_ok] at hcl
              split at hcl
              · obtain ⟨⟨o3, self3⟩, hc3, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
                cases o3 with
                | none =>
                  obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
                  obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
                  split at hcl
                  · obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
                    obtain ⟨_, hs_r⟩ := Prod.mk.inj (ok_inj hcl); rw [← hs_r] at selected; cases selected
                  · obtain ⟨_, hs_r⟩ := Prod.mk.inj (ok_inj hcl); rw [← hs_r] at selected; cases selected
                | some p =>
                  obtain ⟨p_at, p_len⟩ := p
                  obtain ⟨_, hs_r⟩ := Prod.mk.inj (ok_inj hcl)
                  have hat_eq : p_at = at_ := by
                    have : s'.prepared = Prepared.Row p_at := by rw [← hs_r]
                    exact Prepared.Row.inj (this.symm.trans selected)
                  subst p_at
                  have hrows_eq : s'.rows = self3.rows := by rw [← hs_r]
                  have hbuilt_eq : s'.built = self3.built := by rw [← hs_r]
                  rw [hrows_eq, hbuilt_eq]
                  unfold Tcp.choose_rows_cold at hc3
                  obtain ⟨cnt, _, hc3⟩ := bind_ok_inv hc3
                  obtain ⟨at0, _, hc3⟩ := bind_ok_inv hc3
                  exact choose_rows_cold_loop_flag_facts laws.rows cnt.val self2 self3 eff cnt at0 0#usize at_ p_len (by simp) hc3
              · obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
                obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
                split at hcl
                · obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
                  obtain ⟨_, hs_r⟩ := Prod.mk.inj (ok_inj hcl); rw [← hs_r] at selected; cases selected
                · obtain ⟨_, hs_r⟩ := Prod.mk.inj (ok_inj hcl); rw [← hs_r] at selected; cases selected
            · obtain ⟨cnt, _, hcl⟩ := bind_ok_inv hcl
              obtain ⟨at0, _, hcl⟩ := bind_ok_inv hcl
              exact choose_len_loop0_flag_facts laws.rows cnt.val self2 s' (TcpLayerStepClock.clockAt now) cnt at0 0#usize
                at_ len (by simp) hcl selected
          · obtain ⟨cnt, _, hcl⟩ := bind_ok_inv hcl
            obtain ⟨at0, _, hcl⟩ := bind_ok_inv hcl
            exact choose_len_loop1_flag_facts laws.rows cnt.val s s' (TcpLayerStepClock.clockAt now) cnt at0 0#usize
              at_ len (by simp) hcl selected
        obtain ⟨row0, hrow0, hff⟩ := hres
        obtain ⟨_, _, _, hr_at⟩ := hslot
        have hrow_eq : row0 = row := Option.some.inj (ok_inj (hrow0.symm.trans hr_at))
        subst row0
        exact hff

/-- **Unconditional `PlanFlagFacts` for `Layer.prepare`** (`prepare_row_plan_facts`). -/
theorem prepare_row_flag_facts {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (hslot : SlotSome mem s' at_ row) :
    PlanFlagFacts row s'.built.plan :=
  (prepare_row_plan_facts laws now hd at_ row prep selected hslot).1

/-- **Unconditional `no_rst_bit` for `Layer.prepare`**: whenever `prepare s now` selects
`s'.prepared = .Row at_`, the planned segment has `s'.built.plan.flags.val.testBit 2 = false`. -/
theorem prepare_row_no_rst_bit {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (hslot : SlotSome mem s' at_ row) :
    s'.built.plan.flags.val.testBit 2 = false :=
  (prepare_row_flag_facts laws now hd at_ row prep selected hslot).no_rst

/-- On any prepared row carrying text (`0 < built.plan.text.val`), `PreparedRowReady.plan_origin`
alone already discharges `no_rst_bit`. -/
theorem ready_text_no_rst_bit {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (b : output.Built) (len : Usize)
    (ready : PreparedRowReady bR bM eR eM c b len)
    (hpos : 0 < b.plan.text.val) :
    b.plan.flags.val.testBit 2 = false := by
  obtain ⟨src, _, _, hp⟩ := ready.plan_origin hpos
  exact plan_no_rst_bit bR bM eR eM src b.plan hp

/-- **Once our FIN is acknowledged no first hand-off can be armed.** A planned segment
(`PlanFlagFacts`, `PlanTextSpan`) on a row whose FIN went at `at' < SND.UNA`, with an empty
send buffer, SND.UNA ≤ SND.NXT and SND.UNA ≠ ISS, carries no text, SYN or FIN at SND.UNA:
text needs a queued octet past SND.UNA, a SYN starts at ISS, and a FIN goes at or after
SND.NXT or at its own place `at'`. So `canArmDeferredFirst` (`output.rs`
`arm_deferred_first`) is false there (FIN-WAIT-2). -/
theorem finAcked_cannot_arm {B E : Type} {row : conn.Conn B E} {plan : output.Plan}
    (flags : PlanFlagFacts row plan) (span : TcpLayerSegmentFin.PlanTextSpan row plan)
    {at' : U64} (sent : row.incarnation.send.fin = conn.Fin.Sent at')
    (acked : at'.val < row.incarnation.send.una.val)
    (empty : row.send_buffer.len = 0#usize)
    (unaNext : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (synAcked : row.incarnation.send.una ≠ row.incarnation.send.iss) :
    TcpLayerTopTimersChosen.canArmDeferredFirst row plan = false := by
  cases h : TcpLayerTopTimersChosen.canArmDeferredFirst row plan with
  | false => rfl
  | true =>
    exfalso
    simp only [TcpLayerTopTimersChosen.canArmDeferredFirst, Bool.and_eq_true,
      decide_eq_true_eq] at h
    have hseq : plan.seq = row.incarnation.send.una := h.1.1.2
    have hseqv : plan.seq.val = row.incarnation.send.una.val := congrArg UScalar.val hseq
    have hlen : row.send_buffer.len.val = 0 := by simp [empty]
    have hocc := h.2
    simp only [Bool.or_eq_true, bne_iff_ne] at hocc
    rcases hocc with htext | hmask
    · have hpos : 0 < plan.text.val :=
        Nat.pos_of_ne_zero (fun h0 => htext (UScalar.eq_of_val_eq (by simpa using h0)))
      obtain ⟨hsp1, hsp2, -⟩ := span hpos
      omega
    · cases hb1 : plan.flags.val.testBit 1 with
      | true =>
        exact synAcked (hseq.symm.trans (flags.syn_at_iss hb1).1)
      | false =>
        cases hb0 : plan.flags.val.testBit 0 with
        | true =>
          rcases flags.fin_sent_at_ge hb0 at' sent with hat | hat <;> omega
        | false =>
          apply hmask
          apply UScalar.eq_of_val_eq
          have hs : (arrive.SYN : U8).val = 2 := by simp [arrive.SYN]
          have hf : (arrive.FIN : U8).val = 1 := by simp [arrive.FIN]
          have hmask0 : plan.flags.val &&& 3 = 0 := by
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_and, Nat.zero_testBit]
            cases k with
            | zero => simp [hb0]
            | succ k =>
              cases k with
              | zero => simp [hb1]
              | succ k =>
                have hlt : 3 < 2 ^ (k + 1 + 1) := by
                  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k + 1 + 1 by omega)
                  omega
                rw [Nat.testBit_lt_two_pow hlt]; simp
          rw [UScalar.val_and, UScalar.val_or, hs, hf, show (2 : Nat) ||| 1 = 3 from rfl, hmask0]
          simp

end PlanNoRst

#print axioms plan_row_flag_facts

#print axioms plan_row_no_rst_bit

#print axioms prepare_row_flag_facts

#print axioms prepare_row_plan_facts

#print axioms finAcked_cannot_arm

#print axioms prepare_row_no_rst_bit

#print axioms ready_text_no_rst_bit

end TcpLayerTopTimersRowEmitResidual
