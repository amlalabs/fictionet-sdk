import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec.TailAndRtt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersBurstSent (PlanFacts SentCursor sent_cursor sent_retransmit_timer
  sent_retransmit_armed sent_retransmit_armed_of_finite_hold sent_established_fin_frame)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section SentPostSpec


open SentPostSpecInternal

/-- **Complete post-state readback of `output.Conn.sent`** on a prepared row. -/
theorem sent_post_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (_lwE : PoolProofs.Lawful eR eM)
    (c c1 : conn.Conn B E) (b : output.Built) (len : Usize) (now : U64)
    (ready : PreparedRowReady bR bM eR eM c b len)
    (hcms : ColdMaskSound c)
    (hwf_rb : RingWf lwB c.recv_buffer)
    (hrx_sh : c.incarnation.agreed.receive_shift.val ≤ 14)
    (hedge_room : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hedge_1g : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hedge_sh : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤
      65535 * 2 ^ c.incarnation.agreed.receive_shift.val)
    (hnxt_le : c.incarnation.recv.next.val ≤ c.incarnation.recv.edge.val)
    (hedge_lt : c.incarnation.recv.edge.val < seq.LIMIT.val - 1)
    (hka_off : c.settings.keep_alive_ms = seq.FAR → c.incarnation.keep_alive_owed = conn.KeepAlive.No)
    (hspan_txt : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hrun : output.Conn.sent bR bM eR eM c b now = ok c1) :
    ∃ end1 : U64, SentCursor c b.plan c1 end1 ∧ SentPost lwB c c1 b now end1 := by
  obtain ⟨end0, hcur⟩ := sent_cursor bR bM eR eM now c c1 b hrun
  refine ⟨end0, hcur, ?_⟩
  -- Walk `output.Conn.sent` cleanly once, tracking every field in `SentPost`.
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hu64_max : U64.max = 18446744073709551615 := by simp [U64.max, UScalar.max, U64.numBits]
  have hfar_val : seq.FAR.val = 18446744073709551615 := seq.FAR_val
  obtain ⟨_, htot_le, hmax_le, _, _⟩ :=
    build_header_and_len bR bM eR eM c b.plan b ready.cold_tx_sound ready.tx_ok ready.built_ok
  have htxt65 : b.plan.text.val ≤ 65535 := by
    by_cases h0 : b.plan.text.val = 0
    · omega
    · have hp := Nat.pos_of_ne_zero h0
      have htv : (UScalar.cast .Usize b.plan.text).val = b.plan.text.val := by
        rw [UScalar.cast_val_eq]
        have h1 := (hspan_txt hp).1
        have h2 := (hspan_txt hp).2.1
        have h3 := c.send_buffer.len.hBounds
        exact Nat.mod_eq_of_lt (by omega)
      omega
  have hseq_le : b.plan.seq.val ≤ c.incarnation.send.max.val := ready.plan_facts.seq_le_max
  have hmax_lt : c.incarnation.send.max.val < seq.LIMIT.val := ready.max_lt
  match (TcpEffect.sent_effect bR bM eR eM c b now c1).mp hrun with
  | .mk (self1 := self1) (self2 := self2) (self3 := self3) (self4 := self4) (self5 := self5)
      (self6 := self6_in) (self7 := self6_fin) (endSeq := end1) (idle := idle)
      (timerChanged1 := tc0) (timerChanged2 := tc_in) (f0 := f0) (f1 := f1) (dataEnd := i3)
      (repair_run := _hrepair_run) (flight_record_run := _hrecord_run)
      (resend_run := hresend_run) (idle_run := hidle_run) (end_run := hend_run)
      (karn_run := hkarn_run) (ack_run := hack_run) (retrans_run := hretrans_run)
      (syn_fin_cold_run := hsyn_fin_run) (tail_run := htail_run) =>
    -- Step 1: resent / resend_waits
    have hres_f : ∀ c0, output.Conn.resent bR bM eR eM { c with flight := f0, incarnation.wait_v6 := 0#u128 } b.plan.seq b.plan.text c.incarnation.send.max = ok c0 →
        ColdMaskSound c0 ∧ c0.incarnation.state = c.incarnation.state ∧ c0.incarnation.send = c.incarnation.send ∧
        c0.incarnation.recv = c.incarnation.recv ∧ c0.incarnation.agreed = c.incarnation.agreed ∧
        c0.incarnation.congestion = c.incarnation.congestion ∧ c0.incarnation.cc = c.incarnation.cc ∧
        c0.incarnation.ecn = c.incarnation.ecn ∧ c0.incarnation.rtt = c.incarnation.rtt ∧
        c0.incarnation.timers = c.incarnation.timers ∧ c0.incarnation.retrans = c.incarnation.retrans ∧
        c0.incarnation.idle = c.incarnation.idle ∧ c0.incarnation.ack_owed = c.incarnation.ack_owed ∧
        c0.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧
        c0.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧
        c0.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧
        c0.incarnation.probe_answered = c.incarnation.probe_answered ∧
        c0.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
        c0.incarnation.retrans.retry_since = c.incarnation.retrans.retry_since ∧
        c0.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∧
        c0.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∧
        (c0.incarnation.send_cold.ts_offset, c0.incarnation.send_cold.ts_bytes,
        c0.incarnation.send_cold.ts_bytes_at) =
        (c.incarnation.send_cold.ts_offset, c.incarnation.send_cold.ts_bytes,
        c.incarnation.send_cold.ts_bytes_at) ∧
        (c0.incarnation.send_cold.path_mss, c0.incarnation.send_cold.first_syn_ack) = (c.incarnation.send_cold.path_mss, c.incarnation.send_cold.first_syn_ack) ∧
        c0.settings = c.settings ∧ c0.owes = c.owes ∧ c0.reset = c.reset ∧
        c0.reopen = c.reopen ∧ c0.send_buffer = c.send_buffer ∧ c0.recv_buffer = c.recv_buffer := by
      intro c0 hc0
      obtain ⟨c0', hc0', h1, h2⟩ := TcpLayerTopTimersEmitSent.resent_spec bR bM eR eM { c with flight := f0, incarnation.wait_v6 := 0#u128 }
        b.plan.seq b.plan.text c.incarnation.send.max (fun _ _ => by omega)
      obtain rfl := ok_inj (hc0'.symm.trans hc0)
      by_cases hsk : c.incarnation.send.max.val ≤ b.plan.seq.val ∨ b.plan.text = 0#u64
      · rw [h1 hsk]; exact ⟨hcms, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have hnsk : b.plan.seq.val < c.incarnation.send.max.val ∧ b.plan.text ≠ 0#u64 :=
          ⟨by omega, fun he => hsk (Or.inr he)⟩
        obtain ⟨_, _, _, _, hrf, hrnf⟩ := h2 hnsk
        by_cases hf : c.incarnation.resend = .First
        · rw [hrf hf]; exact ⟨hcms, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rw [hrnf hf]; exact ⟨hcms, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hs1_f : ColdMaskSound self1 ∧
        self1.incarnation.state = c.incarnation.state ∧
        self1.incarnation.send = c.incarnation.send ∧
        self1.incarnation.recv = c.incarnation.recv ∧
        self1.incarnation.agreed = c.incarnation.agreed ∧
        self1.incarnation.congestion = c.incarnation.congestion ∧
        self1.incarnation.cc = c.incarnation.cc ∧
        self1.incarnation.ecn = c.incarnation.ecn ∧
        self1.incarnation.rtt = c.incarnation.rtt ∧
        self1.incarnation.timers = c.incarnation.timers ∧
        self1.incarnation.retrans = c.incarnation.retrans ∧
        self1.incarnation.idle = c.incarnation.idle ∧
        self1.incarnation.ack_owed = c.incarnation.ack_owed ∧
        self1.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧
        self1.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧
        self1.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧
        self1.incarnation.probe_answered = c.incarnation.probe_answered ∧
        self1.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
        self1.incarnation.retrans.retry_since = c.incarnation.retrans.retry_since ∧
        self1.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∧
        self1.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∧
        (self1.incarnation.send_cold.ts_offset, self1.incarnation.send_cold.ts_bytes,
          self1.incarnation.send_cold.ts_bytes_at) =
          (c.incarnation.send_cold.ts_offset, c.incarnation.send_cold.ts_bytes,
          c.incarnation.send_cold.ts_bytes_at) ∧
        (self1.incarnation.send_cold.path_mss, self1.incarnation.send_cold.first_syn_ack) = (c.incarnation.send_cold.path_mss, c.incarnation.send_cold.first_syn_ack) ∧
        self1.settings = c.settings ∧
        self1.owes = c.owes ∧
        self1.reset = c.reset ∧
        self1.reopen = c.reopen ∧
        self1.send_buffer = c.send_buffer ∧
        self1.recv_buffer = c.recv_buffer := by
      cases hresend_run with
      | no_resend _ | waits _ _ _ =>
        exact ⟨hcms, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | resent_text _ _ hc0 | resent_empty _ _ _ hc0 =>
        exact hres_f self1 hc0
    obtain ⟨hcms1, hs1_st, hs1_snd, hs1_rcv, hs1_ag, hs1_cg, hs1_cc, hs1_ecn, hs1_rtt,
      hs1_tm, hs1_ret, hs1_idl, hs1_ao, hs1_las, hs1_kao, hs1_pu, hs1_pa, hs1_kaf, hs1_os,
      hs1_kaa, hs1_uta, hs1_tso, hs1_pm, hs1_set, hs1_ow, hs1_rst, hs1_reop, hs1_sb, hs1_rb⟩ := hs1_f
    -- Step 2: idle_on + idle_sent
    have hidle_iff : idle = (match c.incarnation.idle with | .On => true | .Off => false) := by
      have hidle_on : alive.Conn.idle_on bR bM eR eM self1 = ok idle := by
        cases hidle_run with
        | on h _ => exact h
        | off h => exact h
      simp only [TcpLayerIdleOn.idle_on_eq, TcpLayerIdleOn.idleOn] at hidle_on
      rw [hs1_idl] at hidle_on
      cases hi : c.incarnation.idle <;> rw [hi] at hidle_on <;> exact (ok_inj hidle_on).symm
    have hs2_f : ColdMaskSound self2 ∧
        self2.incarnation.state = c.incarnation.state ∧
        self2.incarnation.send = c.incarnation.send ∧
        self2.incarnation.recv = c.incarnation.recv ∧
        self2.incarnation.agreed = c.incarnation.agreed ∧
        self2.incarnation.congestion = c.incarnation.congestion ∧
        self2.incarnation.cc = c.incarnation.cc ∧
        self2.incarnation.ecn = c.incarnation.ecn ∧
        self2.incarnation.rtt = c.incarnation.rtt ∧
        self2.incarnation.timers = c.incarnation.timers ∧
        self2.incarnation.retrans = c.incarnation.retrans ∧
        self2.incarnation.idle = c.incarnation.idle ∧
        self2.incarnation.ack_owed = c.incarnation.ack_owed ∧
        self2.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧
        self2.incarnation.probe_answered = c.incarnation.probe_answered ∧
        self2.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∧
        self2.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∧
        (self2.incarnation.send_cold.ts_offset, self2.incarnation.send_cold.ts_bytes,
          self2.incarnation.send_cold.ts_bytes_at) =
          (c.incarnation.send_cold.ts_offset, c.incarnation.send_cold.ts_bytes,
          c.incarnation.send_cold.ts_bytes_at) ∧
        (self2.incarnation.send_cold.path_mss, self2.incarnation.send_cold.first_syn_ack) = (c.incarnation.send_cold.path_mss, c.incarnation.send_cold.first_syn_ack) ∧
        self2.settings = c.settings ∧
        self2.owes = c.owes ∧
        self2.reset = c.reset ∧
        self2.reopen = c.reopen ∧
        self2.send_buffer = c.send_buffer ∧
        self2.recv_buffer = c.recv_buffer ∧
        (c.incarnation.idle = .Off →
          self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧
          self2.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
          self2.incarnation.retrans.retry_since = c.incarnation.retrans.retry_since) ∧
        (self2.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∨ self2.incarnation.keep_alive_from = now) ∧
        (self2.incarnation.retrans.retry_since = c.incarnation.retrans.retry_since ∨ self2.incarnation.retrans.retry_since = now) ∧
        (c.settings.keep_alive_ms = seq.FAR → self2.incarnation.keep_alive_owed = conn.KeepAlive.No) ∧
        (c.incarnation.keep_alive_owed = conn.KeepAlive.No → self2.incarnation.keep_alive_owed = conn.KeepAlive.No) ∧
        (self2.incarnation.probes_unanswered =
          match c.incarnation.idle with
          | .On =>
            if b.plan.seq.val < c.incarnation.send.una.val ∧ b.plan.text = 0#u64 ∧
                (b.plan.flags &&& arrive.FIN) = 0#u8 then
              core.num.U8.saturating_add c.incarnation.probes_unanswered 1#u8
            else c.incarnation.probes_unanswered
          | .Off => c.incarnation.probes_unanswered) ∧
        self2.incarnation.keep_alive_from =
          match c.incarnation.idle with
          | .On =>
            if b.plan.seq.val < c.incarnation.send.una.val ∧ b.plan.text = 0#u64 ∧
                (b.plan.flags &&& arrive.FIN) = 0#u8 then now
            else c.incarnation.keep_alive_from
          | .Off => c.incarnation.keep_alive_from := by
      cases hidle_run with
      | off _ =>
        refine ⟨hcms1, hs1_st, hs1_snd, hs1_rcv, hs1_ag, hs1_cg, hs1_cc, hs1_ecn, hs1_rtt, hs1_tm,
          hs1_ret, hs1_idl, hs1_ao, hs1_las, hs1_pa, hs1_kaa, hs1_uta, hs1_tso, hs1_pm, hs1_set,
          hs1_ow, hs1_rst, hs1_reop, hs1_sb, hs1_rb,
          fun _ => ⟨hs1_kao, hs1_kaf, hs1_os⟩,
          Or.inl hs1_kaf, Or.inl hs1_os, fun hfar => hs1_kao.trans (hka_off hfar), fun hno => hs1_kao.trans hno, ?_⟩
        have off : c.incarnation.idle = .Off := by
          cases mode : c.incarnation.idle
          · rfl
          · rw [mode] at hidle_iff
            cases hidle_iff
        exact ⟨by rwa [off], by rw [off]; exact hs1_kaf⟩
      | on _ hs2 =>
        rw [TcpEffect.idle_sent_eq] at hs2
        obtain rfl := ok_inj hs2
        refine ⟨⟨fun hct => hcms1.1 hct, fun hcr => hcms1.2 hcr⟩, hs1_st, hs1_snd, hs1_rcv, hs1_ag,
          hs1_cg, hs1_cc, hs1_ecn, hs1_rtt, hs1_tm, hs1_ret, hs1_idl, hs1_ao, hs1_las, hs1_pa,
          hs1_kaa, hs1_uta, hs1_tso, hs1_pm, hs1_set, hs1_ow, hs1_rst, hs1_reop, hs1_sb, hs1_rb,
          (fun hoff => by rw [hoff] at hidle_iff; cases hidle_iff), ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only; split; exact Or.inr rfl; exact Or.inl hs1_kaf
        · dsimp only; split; exact Or.inr rfl; exact Or.inl hs1_os
        · intro hfar; dsimp only; split; rfl; exact hs1_kao.trans (hka_off hfar)
        · intro hno; dsimp only; split; rfl; exact hs1_kao.trans hno
        · have on : c.incarnation.idle = .On := by
            cases mode : c.incarnation.idle
            · rw [mode] at hidle_iff
              cases hidle_iff
            · rfl
          refine ⟨?_, ?_⟩
          · dsimp only
            simp only [on, hs1_snd, hs1_pu, decide_eq_true_eq]
          · dsimp only
            simp only [on, hs1_snd, hs1_kaf, decide_eq_true_eq]
    obtain ⟨hcms2, hs2_st, hs2_snd, hs2_rcv, hs2_ag, hs2_cg, hs2_cc, hs2_ecn, hs2_rtt, hs2_tm,
      hs2_ret, hs2_idl, hs2_ao, hs2_las, hs2_pa, hs2_kaa, hs2_uta, hs2_tso, hs2_pm, hs2_set,
      hs2_ow, hs2_rst, hs2_reop, hs2_sb, hs2_rb, hs2_ioff, hs2_kaf, hs2_os, hs2_ka_far, hs2_ka_no, hs2_pu, hs2_kafe⟩ := hs2_f
    -- Step 3: end1 + after_fin_sent
    set syn_fin : U8 := b.plan.flags &&& (arrive.SYN ||| arrive.FIN)
    have hend1_eq : end1 = end0 := by
      apply UScalar.eq_of_val_eq
      rw [hcur.end_val]
      have hfb : ∀ b : Bool, (core.convert.num.FromU64Bool.from b).val = if b = true then 1 else 0 := by
        intro b; cases b <;> rfl
      cases hend_run with
      | plain hsf0 he =>
        have hv := add_ok b.plan.seq b.plan.text _ he
        have hs0 : ((syn_fin &&& arrive.SYN) != 0#u8) = false := by
          rw [show syn_fin = 0#u8 from hsf0]; rewrite [arrive.SYN_eq]; decide
        have hf0 : ((syn_fin &&& arrive.FIN) != 0#u8) = false := by
          rw [show syn_fin = 0#u8 from hsf0]; rewrite [arrive.FIN_eq]; decide
        change _ = b.plan.seq.val + b.plan.text.val +
          (if ((syn_fin &&& arrive.SYN) != 0#u8) = true then 1 else 0) +
          (if ((syn_fin &&& arrive.FIN) != 0#u8) = true then 1 else 0)
        rw [hs0, hf0, hv]; simp
      | syn_only _ _ he1 he2 he3 | with_fin _ _ he1 _ _ _ he2 he3 =>
        have hv1 := add_ok b.plan.seq b.plan.text _ he1
        have hv2 := add_ok _ _ _ he2
        have hv3 := add_ok _ _ end1 he3
        rw [hv3, hv2, hv1]
        unfold TcpEffect.sentHasSyn TcpEffect.sentHasFin TcpEffect.sentSynFin
        rw [hfb, hfb]
    have hs3_f : ColdMaskSound self3 ∧
        self3.incarnation.send.fin =
          (if ((syn_fin &&& arrive.FIN) != 0#u8) then
            conn.Fin.Sent (UScalar.mk (BitVec.ofNat 64 (b.plan.seq.val + b.plan.text.val)))
          else c.incarnation.send.fin) ∧
        self3.incarnation.state =
          (if ((syn_fin &&& arrive.FIN) != 0#u8) then
            match c.incarnation.state with
            | .SynReceived | .Established => .FinWait1
            | .CloseWait => .LastAck
            | s => s
          else c.incarnation.state) ∧
        self3.reopen =
          (if ((syn_fin &&& arrive.FIN) != 0#u8) then
            match c.incarnation.state with
            | .SynReceived => { c.reopen with from_tw := false }
            | _ => c.reopen
          else c.reopen) ∧
        self3.incarnation.send.iss = c.incarnation.send.iss ∧
        self3.incarnation.send.una = c.incarnation.send.una ∧
        self3.incarnation.send.next = c.incarnation.send.next ∧
        self3.incarnation.send.max = c.incarnation.send.max ∧
        self3.incarnation.send.window = c.incarnation.send.window ∧
        self3.incarnation.recv = c.incarnation.recv ∧
        self3.incarnation.agreed = c.incarnation.agreed ∧
        self3.incarnation.congestion = c.incarnation.congestion ∧
        self3.incarnation.cc = c.incarnation.cc ∧
        self3.incarnation.ecn = c.incarnation.ecn ∧
        self3.incarnation.rtt = c.incarnation.rtt ∧
        self3.incarnation.timers = c.incarnation.timers ∧
        self3.incarnation.retrans = c.incarnation.retrans ∧
        self3.incarnation.idle = c.incarnation.idle ∧
        self3.incarnation.ack_owed = c.incarnation.ack_owed ∧
        self3.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧
        self3.incarnation.probe_answered = c.incarnation.probe_answered ∧
        self3.incarnation.keep_alive_owed = self2.incarnation.keep_alive_owed ∧
        self3.incarnation.probes_unanswered = self2.incarnation.probes_unanswered ∧
        self3.incarnation.keep_alive_from = self2.incarnation.keep_alive_from ∧
        self3.incarnation.retrans.retry_since = self2.incarnation.retrans.retry_since ∧
        self3.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∧
        self3.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∧
        (self3.incarnation.send_cold.ts_offset, self3.incarnation.send_cold.ts_bytes,
          self3.incarnation.send_cold.ts_bytes_at) =
          (c.incarnation.send_cold.ts_offset, c.incarnation.send_cold.ts_bytes,
          c.incarnation.send_cold.ts_bytes_at) ∧
        (self3.incarnation.send_cold.path_mss, self3.incarnation.send_cold.first_syn_ack) = (c.incarnation.send_cold.path_mss, c.incarnation.send_cold.first_syn_ack) ∧
        self3.settings = c.settings ∧
        self3.owes = c.owes ∧
        self3.reset = c.reset ∧
        self3.send_buffer = c.send_buffer ∧
        self3.recv_buffer = c.recv_buffer := by
      cases hend_run with
      | plain hsf0 _ =>
        have hfb : ((syn_fin &&& arrive.FIN) != 0#u8) = false := by
          rw [show syn_fin = 0#u8 from hsf0]; rewrite [arrive.FIN_eq]; decide
        simp only [hfb, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hcms2, by rw [hs2_snd], hs2_st, hs2_reop, by rw [hs2_snd], by rw [hs2_snd],
          by rw [hs2_snd], by rw [hs2_snd], by rw [hs2_snd], hs2_rcv, hs2_ag, hs2_cg, hs2_cc,
          hs2_ecn, hs2_rtt, hs2_tm, hs2_ret, hs2_idl, hs2_ao, hs2_las, hs2_pa, True.intro, True.intro, True.intro, True.intro,
          hs2_kaa, hs2_uta, hs2_tso, hs2_pm, hs2_set, hs2_ow, hs2_rst, hs2_sb, hs2_rb⟩
      | syn_only _ hfn _ _ _ =>
        have hff : ((syn_fin &&& arrive.FIN) != 0#u8) = false := by
          cases hb : ((syn_fin &&& arrive.FIN) != 0#u8)
          · rfl
          · unfold TcpEffect.sentHasFin TcpEffect.sentSynFin at hfn; rw [hb] at hfn; cases hfn
        simp only [hff, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hcms2, by rw [hs2_snd], hs2_st, hs2_reop, by rw [hs2_snd], by rw [hs2_snd],
          by rw [hs2_snd], by rw [hs2_snd], by rw [hs2_snd], hs2_rcv, hs2_ag, hs2_cg, hs2_cc,
          hs2_ecn, hs2_rtt, hs2_tm, hs2_ret, hs2_idl, hs2_ao, hs2_las, hs2_pa, True.intro, True.intro, True.intro, True.intro,
          hs2_kaa, hs2_uta, hs2_tso, hs2_pm, hs2_set, hs2_ow, hs2_rst, hs2_sb, hs2_rb⟩
      | with_fin _ hfn hi3 _ _ hs4 _ _ =>
        have hfin : ((syn_fin &&& arrive.FIN) != 0#u8) = true := by
          cases hb : ((syn_fin &&& arrive.FIN) != 0#u8)
          · unfold TcpEffect.sentHasFin TcpEffect.sentSynFin at hfn
            rw [hb] at hfn; exact absurd rfl hfn
          · rfl
        simp only [hfin, ↓reduceIte]
        have hi3_eq : i3 = UScalar.mk (ty := .U64) (BitVec.ofNat 64 (b.plan.seq.val + b.plan.text.val)) := by
          apply UScalar.eq_of_val_eq
          have hv : i3.val = b.plan.seq.val + b.plan.text.val := add_ok b.plan.seq b.plan.text i3 hi3
          have hlt : b.plan.seq.val + b.plan.text.val < 2 ^ 64 := by
            have := i3.hBounds; simp [UScalarTy.numBits] at this; omega
          change i3.val = (BitVec.ofNat 64 (b.plan.seq.val + b.plan.text.val)).toNat
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
          exact hv
        rw [TcpLayerTopTimersEmitSent.after_fin_sent_spec] at hs4
        obtain rfl := ok_inj hs4
        refine ⟨?_, by dsimp only; rw [hi3_eq],
          by dsimp only; rw [hs2_st]; cases c.incarnation.state <;> rfl,
          by dsimp only; rw [hs2_st, hs2_reop]; cases c.incarnation.state <;> rfl,
          by dsimp only; rw [hs2_snd], by dsimp only; rw [hs2_snd], by dsimp only; rw [hs2_snd],
          by dsimp only; rw [hs2_snd], by dsimp only; rw [hs2_snd], hs2_rcv, hs2_ag, hs2_cg, hs2_cc,
          hs2_ecn, hs2_rtt, hs2_tm, hs2_ret, hs2_idl, hs2_ao, hs2_las, hs2_pa, rfl, rfl, rfl, rfl,
          hs2_kaa, hs2_uta, hs2_tso, hs2_pm, hs2_set, hs2_ow, hs2_rst, hs2_sb, hs2_rb⟩
        constructor
        · intro hct; apply hcms2.1
          unfold coldTx conn.Conn.state at hct ⊢
          dsimp only at hct ⊢
          cases hst : self2.incarnation.state <;> simp only [hst] at hct ⊢ <;> exact hct
        · intro hcr; apply hcms2.2
          cases htw : self2.reopen.from_tw
          · unfold coldRx at hcr ⊢; dsimp only at hcr ⊢
            cases hst : self2.incarnation.state <;> simp only [hst, htw, Bool.false_eq_true, ↓reduceIte] at hcr ⊢ <;> exact hcr
          · unfold coldRx; simp [htw]
    obtain ⟨hcms3, hs3_fin, hs3_st, hs3_reop, hs3_iss, hs3_una, hs3_nxt, hs3_max, hs3_win,
      hs3_rcv, hs3_ag, hs3_cg, hs3_cc, hs3_ecn, hs3_rtt, hs3_tm, hs3_ret, hs3_idl, hs3_ao, hs3_las,
      hs3_pa, hs3_kao, hs3_pu, hs3_kaf, hs3_os, hs3_kaa, hs3_uta, hs3_tso, hs3_pm, hs3_set,
      hs3_ow, hs3_rst, hs3_sb, hs3_rb⟩ := hs3_f
    -- Step 4: sent_karn
    have hs4_f : ColdMaskSound self4 ∧
        self4.incarnation.send = self3.incarnation.send ∧
        self4.incarnation.state = self3.incarnation.state ∧
        self4.reopen = self3.reopen ∧
        self4.incarnation.recv = self3.incarnation.recv ∧
        self4.incarnation.agreed = self3.incarnation.agreed ∧
        self4.incarnation.congestion = self3.incarnation.congestion ∧
        self4.incarnation.cc = self3.incarnation.cc ∧
        self4.incarnation.ecn = self3.incarnation.ecn ∧
        self4.incarnation.rtt = self3.incarnation.rtt ∧
        self4.incarnation.timers = self3.incarnation.timers ∧
        self4.incarnation.retrans = self3.incarnation.retrans ∧
        self4.incarnation.idle = self3.incarnation.idle ∧
        self4.incarnation.ack_owed = self3.incarnation.ack_owed ∧
        self4.incarnation.last_ack_sent = self3.incarnation.last_ack_sent ∧
        self4.incarnation.probe_answered = self3.incarnation.probe_answered ∧
        self4.incarnation.keep_alive_owed = self3.incarnation.keep_alive_owed ∧
        self4.incarnation.probes_unanswered = self3.incarnation.probes_unanswered ∧
        self4.incarnation.keep_alive_from = self3.incarnation.keep_alive_from ∧
        self4.incarnation.retrans.retry_since = self3.incarnation.retrans.retry_since ∧
        self4.incarnation.keep_alive_at = self3.incarnation.keep_alive_at ∧
        self4.incarnation.user_timeout_at = self3.incarnation.user_timeout_at ∧
        self4.incarnation.send_cold = self3.incarnation.send_cold ∧
        self4.settings = self3.settings ∧
        self4.owes = self3.owes ∧
        self4.reset = self3.reset ∧
        self4.send_buffer = self3.send_buffer ∧
        self4.recv_buffer = self3.recv_buffer := by
      cases hkarn_run with
      | karn _ hs4 =>
        rw [TcpLayerTopTimersEmitSent.sent_karn_spec] at hs4
        obtain rfl := ok_inj hs4
        split
        · exact ⟨hcms3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · split <;> exact ⟨hcms3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | skip _ =>
        exact ⟨hcms3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨hcms4, hs4_snd, hs4_st, hs4_reop, hs4_rcv, hs4_ag, hs4_cg, hs4_cc, hs4_ecn, hs4_rtt,
      hs4_tm, hs4_ret, hs4_idl, hs4_ao, hs4_las, hs4_pa, hs4_kao, hs4_pu, hs4_kaf, hs4_os,
      hs4_kaa, hs4_uta, hs4_sc, hs4_set, hs4_ow, hs4_rst, hs4_sb, hs4_rb⟩ := hs4_f
    -- Step 5: next1, max1, ACK/offered/offer_window
    let next1 : U64 := TcpEffect.sentNextSeq self4 b.plan end1
    let max1 : U64 := TcpEffect.sentMaxSeq self4 end1
    have hs5_f := sent_ack_step lwB c self4 self5 b end1 f1 idle tc0 ready.built_ok hcms4
      (hs4_rcv.trans hs3_rcv) (hs4_ag.trans hs3_ag) (hs4_ao.trans hs3_ao) (hs4_las.trans hs3_las)
      (hs4_tm.trans hs3_tm) hwf_rb hrx_sh hedge_room hedge_1g hedge_sh hnxt_le hedge_lt hack_run
    obtain ⟨hcms5, hs5_st, hs5_reop, hs5_fin, hs5_iss, hs5_una, hs5_nxt, hs5_max, hs5_win,
      hs5_ag, hs5_cg, hs5_cc, hs5_ecn, hs5_rtt, hs5_tm_r, hs5_tm_p, hs5_tm_tw, hs5_tm_i, hs5_tm_w,
      hs5_ret, hs5_idl, hs5_pa, hs5_kao, hs5_pu, hs5_kaf, hs5_os, hs5_kaa, hs5_uta, hs5_sc,
      hs5_set, hs5_ow, hs5_rst, hs5_sb, hs5_rb, hs5_tc0, hs5_ack_set, hs5_ack_clr, hs5_fsa⟩ := hs5_f
    -- Steps 6-9 via SentRetransRun, SentSynFinColdRun, and SentTailRun
    obtain ⟨hcms_in, hs_in, htc_in_f, hpers_in, hret_in⟩ :=
      sentRetrans_preserves bR bM eR eM c self5 self6_in b.plan end1 now tc0 tc_in hcms5 hretrans_run
    have hrest : (do
        let self6 ←
          if syn_fin != 0#u8 then
            if b.plan.text = 0#u64 then
              if (self6_in.incarnation.cold_mask &&& conn.COLD_TX != 0#u8) = true then
                output.Conn.sent_cold bR bM eR eM self6_in b.plan c.incarnation.send.max end1 now
              else ok self6_in
            else ok self6_in
          else ok self6_in
        sentTailExec bR bM eR eM self6 tc_in now idle) = ok c1 := by
      have htail_eq := sentTailExec_of_run bR bM eR eM htail_run
      cases hsyn_fin_run with
      | cold hsf htxt0 hctx hcold =>
        have hsf' : (syn_fin != 0#u8) = true := bne_iff_ne.mpr hsf
        have hctx' : ((self6_in.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8) = true := bne_iff_ne.mpr hctx
        simp only [hsf', htxt0, hctx', ↓reduceIte, hcold, bind_ok]
        exact htail_eq
      | skip hsk =>
        rcases hsk with hsf | htxt | hctx
        · have hsf' : (syn_fin != 0#u8) = false := by
            rw [show syn_fin = 0#u8 from hsf]; decide
          simp only [hsf', Bool.false_eq_true, ↓reduceIte, bind_ok]
          exact htail_eq
        · by_cases hsf' : (syn_fin != 0#u8) = true <;>
            simp only [hsf', htxt, Bool.false_eq_true, ↓reduceIte, bind_ok]
          all_goals exact htail_eq
        · have hctx' : ((self6_in.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8) = false :=
            bne_eq_false_iff_eq.mpr hctx
          by_cases hsf' : (syn_fin != 0#u8) = true <;>
            by_cases ht0 : b.plan.text = 0#u64 <;>
            simp only [hsf', ht0, hctx', Bool.false_eq_true, ↓reduceIte, bind_ok]
          all_goals exact htail_eq
    have hmid_spec := sent_post_finish bR bM eR eM self5 c1 self6_in b.plan c.incarnation.send.max end1 now syn_fin tc0 idle tc_in
      hcms_in hpers_in htc_in_f hret_in hs_in hrest
    obtain ⟨self6, tc1, htail, hcms6,
      ⟨hs6_st, hs6_reop, hs6_snd, hs6_rcv, hs6_ag, hs6_cg, hs6_cc,
       hs6_rtt, hs6_ece, hs6_red, hs6_hold_le, hs6_hold_kp, hs6_tm_a, hs6_tm_tw, hs6_tm_i, hs6_tm_w, hs6_r2s,
       hs6_idl, hs6_ao, hs6_las, hs6_kao, hs6_pu, hs6_kaf, hs6_os, hs6_kaa, hs6_uta, hs6_tso, hs6_pm,
       hs6_set, hs6_ow, hs6_rst, hs6_sb, hs6_rb, hs6_us, hs6_ps, hs6_pa, hs6_handoff, hs6_cwr, hs6_ts, hs6_pr, hs6_pat⟩,
      hs6_tc1, hs6_pers, hs6_ret_emp⟩ := hmid_spec
    have hiss6 : self6.incarnation.send.iss.val ≤ self6.incarnation.send.una.val := by
      rw [hs6_snd, hs5_iss, hs5_una, hs4_snd, hs3_iss, hs3_una]
      exact ready.iss_una
    have hpers6 : self6.incarnation.timers.persist = c.incarnation.timers.persist ∧ b.plan.text = 0#u64 ∨
        self6.incarnation.timers.persist = seq.FAR := by
      rcases hs6_pers with ⟨hp, ht0⟩ | hfar
      · exact Or.inl ⟨hp.trans (hs5_tm_p.trans (by rw [hs4_tm, hs3_tm])), ht0⟩
      · exact Or.inr hfar
    have htc6 : tc1 = false → self6.incarnation.timers = c.incarnation.timers ∧ idle = false := by
      intro htc
      have ⟨ht6, htc0⟩ := hs6_tc1 htc
      have ⟨ht5, hid⟩ := hs5_tc0 htc0
      exact ⟨ht6.trans (ht5.trans (hs4_tm.trans hs3_tm)), hid⟩
    obtain ⟨hc1_outer, hc1_inc6, hc1_tr, hc1_ttw, hc1_ta, hpers_out, hioff_out, hion_out, hwake_out, howes_out⟩ :=
      sent_tail_preserves bR bM eR eM c self6 c1 b.plan now tc1 idle hiss6 hidle_iff hpers6 htc6 htail
    have hc1_st : c1.incarnation.state = self6.incarnation.state := by rw [hc1_inc6]
    have hc1_reop : c1.reopen = self6.reopen := by rw [hc1_outer]
    have hc1_snd : c1.incarnation.send = self6.incarnation.send := by rw [hc1_inc6]
    have hc1_rcv : c1.incarnation.recv = self6.incarnation.recv := by rw [hc1_inc6]
    have hc1_cg : c1.incarnation.congestion = self6.incarnation.congestion := by rw [hc1_inc6]
    have hc1_cc : c1.incarnation.cc = self6.incarnation.cc := by rw [hc1_inc6]
    have hc1_ecn : c1.incarnation.ecn = self6.incarnation.ecn := by rw [hc1_inc6]
    have hc1_ret : c1.incarnation.retrans = self6.incarnation.retrans := by rw [hc1_inc6]
    have hc1_ao : c1.incarnation.ack_owed = self6.incarnation.ack_owed := by rw [hc1_inc6]
    have hc1_las : c1.incarnation.last_ack_sent = self6.incarnation.last_ack_sent := by rw [hc1_inc6]
    have hc1_kao : c1.incarnation.keep_alive_owed = self6.incarnation.keep_alive_owed := by rw [hc1_inc6]
    have hc1_pu : c1.incarnation.probes_unanswered = self6.incarnation.probes_unanswered := by rw [hc1_inc6]
    have hc1_kaf : c1.incarnation.keep_alive_from = self6.incarnation.keep_alive_from := by rw [hc1_inc6]
    have hc1_os : c1.incarnation.retrans.retry_since = self6.incarnation.retrans.retry_since := by rw [hc1_inc6]
    have hc1_pa : c1.incarnation.probe_answered = self6.incarnation.probe_answered := by rw [hc1_inc6]
    have hc1_sc : c1.incarnation.send_cold = self6.incarnation.send_cold := by rw [hc1_inc6]
    have hs5_ece : self5.incarnation.ecn.ece_owed = self4.incarnation.ecn.ece_owed := by rw [hs5_ecn]
    have hs5_hold : self5.incarnation.ecn.timer_hold = self4.incarnation.ecn.timer_hold := by
      rw [hs5_ecn]
    have hfields : TcpEffect.sentHandshakeFields self4 b.plan c.incarnation.send.max
        self5.incarnation.send =
          TcpEffect.sentHandshakeFields c b.plan c.incarnation.send.max c1.incarnation.send :=
      TcpEffect.sentHandshakeFields_congr _ _ (hs4_cg.trans hs3_cg) (hs4_ecn.trans hs3_ecn)
        ((congrArg conn.SendCold.first_syn_ack hs4_sc).trans (congrArg Prod.snd hs3_pm))
        (hc1_snd.trans hs6_snd).symm
    refine {
      cold_mask_sound := by
          have hcm : c1.cold_mask = self6.cold_mask := by unfold conn.Conn.cold_mask; rw [hc1_inc6]
          constructor
          · intro hct; rw [hcm]; apply hcms6.1; unfold coldTx conn.Conn.state at hct ⊢
            rw [hc1_outer, hc1_inc6] at hct; exact hct
          · intro hcr; rw [hcm]; apply hcms6.2
            unfold coldRx at hcr ⊢
            dsimp only [conn.Conn.send_cold, conn.Conn.congestion, conn.Conn.retrans,
              conn.Conn.ecn, conn.Conn.agreed, conn.Conn.recv_cold] at hcr ⊢
            rw [hc1_outer, hc1_inc6] at hcr; exact hcr
      congestion_eq := by
        have h := hc1_cg.trans (hs6_cg.trans hs5_cg)
        simp only [hfields, hs4_cg.trans hs3_cg] at h
        exact h
      cc_eq := hc1_cc.trans (hs6_cc.trans (hs5_cc.trans (hs4_cc.trans hs3_cc)))
      ts_offset_eq := (congrArg conn.SendCold.ts_offset hc1_sc).trans (hs6_tso.trans ((congrArg conn.SendCold.ts_offset hs5_sc).trans ((congrArg conn.SendCold.ts_offset hs4_sc).trans (congrArg Prod.fst hs3_tso))))
      ts_sent := tsSent_congr hs6_ts
        (by rw [hs5_ag, hs4_ag, hs3_ag])
        ((congrArg conn.SendCold.ts_bytes hs5_sc).trans ((congrArg conn.SendCold.ts_bytes hs4_sc).trans
          (congrArg (fun q => q.2.1) hs3_tso))).symm
        ((congrArg conn.SendCold.ts_bytes_at hs5_sc).trans ((congrArg conn.SendCold.ts_bytes_at hs4_sc).trans
          (congrArg (fun q => q.2.2) hs3_tso))).symm
        (congrArg conn.SendCold.ts_bytes hc1_sc) (congrArg conn.SendCold.ts_bytes_at hc1_sc)
      probe_sent := probeSent_congr hs6_pr
        (hs5_win.trans ((congrArg conn.Sending.window hs4_snd).trans hs3_win)).symm
        (hs5_una.trans ((congrArg conn.Sending.una hs4_snd).trans hs3_una)).symm
        (by
          rw [hs5_st.trans (hs4_st.trans hs3_st)]
          by_cases hF : (syn_fin &&& arrive.FIN != 0#u8) = true
          · simp only [hF, ↓reduceIte]; cases c.incarnation.state <;> rfl
          · simp only [hF, ↓reduceIte, Bool.false_eq_true])
        (hs5_pa.trans (hs4_pa.trans hs3_pa)).symm hc1_pa
      path_mss_eq := (congrArg conn.SendCold.path_mss hc1_sc).trans ((congrArg Prod.fst hs6_pm).trans
        ((congrArg conn.SendCold.path_mss hs5_sc).trans ((congrArg conn.SendCold.path_mss hs4_sc).trans
          (congrArg Prod.fst hs3_pm))))
      first_syn_ack_eq := by
        have h6 : self6.incarnation.send_cold.first_syn_ack =
            self5.incarnation.send_cold.first_syn_ack := congrArg Prod.snd hs6_pm
        have h3 : self3.incarnation.send_cold.first_syn_ack =
            c.incarnation.send_cold.first_syn_ack := congrArg Prod.snd hs3_pm
        rw [hc1_sc, h6, hs5_fsa, hs4_sc, h3]
        rfl
      probe_at_sent := probeAtSent_right
        (probeAtSent_left hs6_pat
          (hs5_win.trans ((congrArg conn.Sending.window hs4_snd).trans hs3_win)).symm
          (hs5_una.trans ((congrArg conn.Sending.una hs4_snd).trans hs3_una)).symm
          (congrArg conn.RetransLimits.probe_at (hs5_ret.trans (hs4_ret.trans hs3_ret))).symm
          (by
            rw [hs5_st.trans (hs4_st.trans hs3_st)]
            by_cases hF : (syn_fin &&& arrive.FIN != 0#u8) = true
            · simp only [hF, ↓reduceIte]; cases c.incarnation.state <;> rfl
            · simp only [hF, ↓reduceIte, Bool.false_eq_true]))
        (congrArg conn.RetransLimits.probe_at hc1_ret)
      r2_syn_ms_eq := (congrArg conn.RetransLimits.r2_syn_ms hc1_ret).trans (hs6_r2s.trans (congrArg conn.RetransLimits.r2_syn_ms (hs5_ret.trans (hs4_ret.trans hs3_ret))))
      next_rtt_config_eq := sent_next_rtt_config bR bM eR eM c c1 b now hrun
      ecn_cwr_eq := by
        rw [hc1_ecn, hs6_cwr]
        unfold sentCwrAfter
        rw [hs5_ecn, hs4_ecn, hs3_ecn, hs5_ag, hs4_ag, hs3_ag, hs5_win, hs4_snd, hs3_win]
      ecn_ece_eq := (congrArg conn.EcnState.ece_owed hc1_ecn).trans (hs6_ece.trans (hs5_ece.trans (congrArg conn.EcnState.ece_owed (hs4_ecn.trans hs3_ecn))))
      ecn_reduced_eq := by
        have h := (congrArg conn.EcnState.reduced_until hc1_ecn).trans
          (hs6_red.trans (congrArg conn.EcnState.reduced_until hs5_ecn))
        simp only [hfields] at h
        exact h
      ecn_hold_le := fun ht => by
        have h1 := hs6_hold_le (by rw [← hc1_ecn]; exact ht)
        rw [hs5_hold, hs4_ecn, hs3_ecn] at h1
        exact h1
      ecn_hold_kept := (congrArg conn.EcnState.timer_hold hc1_ecn).trans
        ((congrArg Prod.fst hs6_hold_kp).trans
          (hs5_hold.trans (congrArg conn.EcnState.timer_hold (hs4_ecn.trans hs3_ecn))))
      ecn_hold_end_kept := (congrArg conn.EcnState.hold_end hc1_ecn).trans
        ((congrArg Prod.snd hs6_hold_kp).trans
          (by rw [hs5_ecn, hs4_ecn, hs3_ecn]))
      fin_eq := (congrArg conn.Sending.fin hc1_snd).trans ((congrArg conn.Sending.fin hs6_snd).trans (hs5_fin.trans ((congrArg conn.Sending.fin hs4_snd).trans hs3_fin)))
      state_eq := hc1_st.trans (hs6_st.trans (hs5_st.trans (hs4_st.trans hs3_st)))
      reopen_eq := hc1_reop.trans (hs6_reop.trans (hs5_reop.trans (hs4_reop.trans hs3_reop)))
      ack_set := fun ha => by
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hs5_ack_set ha
        refine ⟨hc1_ao.trans (hs6_ao.trans a1), hc1_las.trans (hs6_las.trans a2),
          hc1_ta.trans (hs6_tm_a.trans a3), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hc1_rcv, hs6_rcv]; exact a4
        · rw [hc1_rcv, hs6_rcv]; exact a5
        · rw [hc1_rcv, hs6_rcv]; exact a6
        · rw [hc1_rcv, hs6_rcv]; exact a7
        · rw [hc1_rcv, hs6_rcv]; exact a8
        · rw [hc1_rcv, hs6_rcv]; exact a9
        · intro hs; rw [hc1_rcv, hs6_rcv]; exact a10 hs
        · intro hs; rw [hc1_rcv, hs6_rcv]; exact a11 hs
      ack_clear := fun ha => by
        obtain ⟨a1, a2, a3, a4, a5⟩ := hs5_ack_clr ha
        exact ⟨hc1_ao.trans (hs6_ao.trans a1), hc1_las.trans (hs6_las.trans a2),
          hc1_ta.trans (hs6_tm_a.trans a3), by rw [hc1_rcv, hs6_rcv]; exact a4,
          by rw [hc1_rcv, hs6_rcv]; exact a5⟩
      persist_eq := hpers_out
      idle_off := fun hoff => by
        obtain ⟨o1, o2, o3⟩ := hioff_out hoff
        obtain ⟨i1, i3, i4⟩ := hs2_ioff hoff
        exact ⟨o1.trans (hs6_kaa.trans (hs5_kaa.trans (hs4_kaa.trans hs3_kaa))),
          o2.trans (hs6_uta.trans (hs5_uta.trans (hs4_uta.trans hs3_uta))),
          o3.trans (hs6_tm_i.trans (hs5_tm_i.trans (by rw [hs4_tm, hs3_tm]))),
          hc1_kao.trans (hs6_kao.trans (hs5_kao.trans (hs4_kao.trans (hs3_kao.trans i1)))),
          by
            rw [hc1_pu, hs6_pu, hs5_pu, hs4_pu, hs3_pu, hs2_pu, hoff],
          hc1_kaf.trans (hs6_kaf.trans (hs5_kaf.trans (hs4_kaf.trans (hs3_kaf.trans i3)))),
          hc1_os.trans (hs6_os.trans (hs5_os.trans (hs4_os.trans (hs3_os.trans i4))))⟩
      idle_on := fun hon => by
        obtain ⟨n1, n2, n3⟩ := hion_out hon
        exact ⟨n1, n2, n3,
          by rw [hc1_kaf, hs6_kaf, hs5_kaf, hs4_kaf, hs3_kaf]; exact hs2_kaf,
          by rw [hc1_os, hs6_os, hs5_os, hs4_os, hs3_os]; exact hs2_os,
          fun hfar => by rw [hc1_kao, hs6_kao, hs5_kao, hs4_kao, hs3_kao]; exact hs2_ka_far hfar⟩
      probes_unanswered_eq := by
        rw [hc1_pu, hs6_pu, hs5_pu, hs4_pu, hs3_pu, hs2_pu]
        cases c.incarnation.idle <;> rfl
      keep_alive_from_eq := by rw [hc1_kaf, hs6_kaf, hs5_kaf, hs4_kaf, hs3_kaf]; exact hs2_kafe
      first_handoff_cleared_or_kept := by
        rw [hc1_ret]
        rcases hs6_handoff with cleared | kept
        · exact Or.inl cleared
        · exact Or.inr (kept.trans (congrArg conn.RetransLimits.first_handoff (hs5_ret.trans (hs4_ret.trans hs3_ret))))
      una_since_le := fun hle => by
        rw [hc1_ret]; exact hs6_us (by rw [hs5_ret, hs4_ret, hs3_ret]; exact hle)
      probe_since_ok := fun hp => by
        rw [hc1_ret]; exact hs6_ps (by rw [hs5_ret, hs4_ret, hs3_ret]; exact hp)
      probe_answered_le := fun hp => by
        rw [hc1_pa] at hp
        have := hs6_pa hp
        rw [hs5_pa, hs4_pa, hs3_pa] at this; exact this
      keep_alive_owed_no := fun hno => by
        rw [hc1_kao, hs6_kao, hs5_kao, hs4_kao, hs3_kao]; exact hs2_ka_no hno
      wake_eq := hwake_out
      owes_kept := fun hcond =>
        (howes_out hcond).trans (hs6_ow.trans (hs5_ow.trans (hs4_ow.trans hs3_ow)))
      retransmit_kept_empty := fun he =>
        hc1_tr.trans ((hs6_ret_emp (hend1_eq.trans he)).trans (hs5_tm_r.trans (by rw [hs4_tm, hs3_tm]))) }

end SentPostSpec

#print axioms sent_post_spec

end TcpLayerTopTimersRowEmitResidual
