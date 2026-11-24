import TcpLayerTopTimersRtoSpecs

/-! # Phase 4 `output.Conn.retransmit_timeout` specification (`TcpLayerTopTimersRetransmit`)

All four branches: `restore_time_wait`, `listen_again`, R2 `close_row`, and the
non-closing RTO backoff.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersTickRow

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRto

/-! ## 4. `output.Conn.retransmit_timeout` -/

/-- Branch outcome classification for `output.Conn.retransmit_timeout`. -/
inductive RtoOutcome {B E : Type} (row : conn.Conn B E) (now : U64) where
  /-- R2 reached on a TIME-WAIT-reopened `SynReceived`: restored to `TimeWait`. -/
  | restoreTimeWait (row' : conn.Conn B E)
  /-- R2 reached on a passive `SynReceived`: returned to `Listen`. -/
  | listenAgain (row' : conn.Conn B E)
  /-- R2 reached on any other connection: closed with `CloseReport.Aborted`. -/
  | closeR2 (row' : conn.Conn B E)
  /-- Non-closing RTO backoff: SACK/Karn/ECN-hold cleared, CC/RTT backed off, timer re-armed. -/
  | backoff (row' : conn.Conn B E) (zwp : Bool) (c' : congestion.Congestion)
      (cb' : congestion.Cubic) (rtt' : fictionet_core.rtt.Tcp) (mask : U8)

open Classical in
theorem retransmit_timeout_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (huna : row.send.una.val ≤ row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hmss : row.congestion.mss.val ≤ 65535)
    (hcfg : row.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                               minimum := 1000#u64, maximum := some 60000#u64 })
    (hvalid : (RttProofs.config row.rtt_config).Valid)
    (hbounded : (RttProofs.tcp row.rtt).Bounded)
    (hrto_lo : 1000 ≤ row.rtt.rto.val) (hrto_hi : row.rtt.rto.val ≤ 60000) :
    let syn : Bool := decide (row.send.una = row.send.iss)
    let zwp : Bool := !syn && (row.send.window == 0#u64)
    let zwpAnswered : Prop :=
      row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes
    let since : U64 := if zwp then row.retrans.probe_since else row.retrans.una_since
    let r2 : U64 := if syn then row.retrans.r2_syn_ms else row.retrans.r2_ms
    let elapsed : Nat := now.val - since.val
    let r1Hit : Prop := since.val < seq.FAR.val ∧ row.retrans.r1_ms.val ≤ elapsed ∧ ¬ zwpAnswered
    let r2Hit : Prop := since.val < seq.FAR.val ∧ r2.val < seq.FAR.val ∧ r2.val ≤ elapsed ∧ ¬ zwpAnswered
    let rowR1 : conn.Conn B E :=
      if r1Hit then
        { row with
          retrans := { row.retrans with r1_advised := true, negative_advice_owed := true },
          reports :=
            match row.retrans.r1_advised, row.reports.enabled with
            | false, conn.ReportSwitch.On => { row.reports with r1 := true, pending := true }
            | _, _ => row.reports }
      else row
    ∃ row',
      output.Conn.retransmit_timeout bR bM eR eM row now = ok row' ∧
      (r2Hit →
        (row.state = .SynReceived ∧ row.reopen.from_tw = true ∧ row.reopen.saved.active = true →
          arrive.Conn.restore_time_wait bR bM eR eM rowR1 = ok row') ∧
        (row.state = .SynReceived ∧ ¬ (row.reopen.from_tw = true ∧ row.reopen.saved.active = true) ∧
          row.opened = conn.Opened.Passive →
          arrive.Conn.listen_again bR bM eR eM rowR1 = ok row') ∧
        (¬ (row.state = .SynReceived ∧
            ((row.reopen.from_tw = true ∧ row.reopen.saved.active = true) ∨
              row.opened = conn.Opened.Passive)) →
          ∃ rs, conn.ReopenState.NONE = ok rs ∧
            row' = { rowR1 with
              state := conn.State.Closed,
              owes := match rowR1.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true,
              ack_owed := false,
              changed := true,
              keep_alive_owed := conn.KeepAlive.No,
              cold_mask := rowR1.cold_mask &&& ~~~ conn.COLD_DEFERRED,
              timers := conn.Timers.NONE,
              send := { rowR1.send with
                buffer := { rowR1.send.buffer with start := 0#usize, len := 0#usize },
                fin := conn.Fin.None },
              recv := { rowR1.recv with
                buffer := { rowR1.recv.buffer with start := 0#usize, len := 0#usize },
                early := { rowR1.recv.early with len := 0#usize } },
              sacked := { rowR1.sacked with len := 0#usize },
              reports := { rowR1.reports with close := conn.CloseReport.Aborted, pending := true },
              keep_alive_at := seq.FAR,
              user_timeout_at := seq.FAR,
              reopen := rs })) ∧
      (¬ r2Hit →
        ∃ (c' : congestion.Congestion) (cb' : congestion.Cubic) (rtt' : fictionet_core.rtt.Tcp) (mask : U8)
          (cwr_owed' : Bool) (red_until' pls' ple' next' persist' retrans' : U64),
          (mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          (RttProofs.tcp rtt').Bounded ∧
          rtt'.rto.val = min 60000 (2 * row.rtt.rto.val) ∧
          1000 ≤ rtt'.rto.val ∧ rtt'.rto.val ≤ 60000 ∧
          rtt'.short_syn_timeout = (row.rtt.short_syn_timeout || syn) ∧
          next' = (if syn then row.send.iss else row.send.una) ∧
          retrans'.val = min (now.val + rtt'.rto.val) seq.FAR.val ∧
          (zwp = true →
            c' = { row.congestion with duplicate_acks := 0#u64, recovery := congestion.Recovery.None } ∧
            cb' = row.cc.cubic ∧
            cwr_owed' = row.ecn.cwr_owed ∧ red_until' = row.ecn.reduced_until ∧
            pls' = row.send_cold.prev_loss_start ∧ ple' = row.send_cold.prev_loss_end) ∧
          (zwp = false →
            (row.agreed.ecn = .On → cwr_owed' = true ∧ red_until' = row.send.max) ∧
            (row.agreed.ecn = .Off → cwr_owed' = row.ecn.cwr_owed ∧ red_until' = row.ecn.reduced_until) ∧
            (row.congestion.recovery = .Fast →
              pls'.val = min (row.congestion.recover.val + 1) seq.FAR.val ∧
              ple'.val = min (row.send.max.val + max row.send_cold.loss_flight.val 1) seq.FAR.val) ∧
            (row.congestion.recovery ≠ .Fast →
              pls' = row.send_cold.prev_loss_start ∧ ple' = row.send_cold.prev_loss_end) ∧
            (row.cc.algorithm = .Reno →
              ∃ fl, congestion.flight row.send.una row.send.max = ok fl ∧
                fl.val = row.send.max.val - row.send.una.val ∧
                congestion.timeout row.congestion fl row.send.max = ok c' ∧
                cb' = row.cc.cubic) ∧
            (row.cc.algorithm = .Cubic →
              ∃ fl, congestion.flight row.send.una row.send.max = ok fl ∧
                fl.val = row.send.max.val - row.send.una.val ∧
                congestion.cubic_timeout row.congestion row.cc.cubic fl row.send.max = ok (c', cb'))) ∧
          (persist' = if (row.send.window = 0#u64) ∧ !syn ∧
              0 < row.send.buffer.len.val - (next'.val - row.send.una.val)
            then now else row.timers.persist) ∧
          row' = { rowR1 with
            cold_mask := mask,
            resend := conn.Resend.No,
            timers := { rowR1.timers with persist := persist', retransmit := retrans' },
            send := { rowR1.send with next := next' },
            congestion := c',
            rtt := rtt',
            karn := { rowR1.karn with active := false },
            ecn := { rowR1.ecn with cwr_owed := cwr_owed', reduced_until := red_until', timer_hold := false },
            send_cold := { rowR1.send_cold with
              prev_loss_start := pls', prev_loss_end := ple',
              sack_resent := 0#u64, ep_seg_budget := 0#u64,
              ep_seg_sent := 0#u64, ep_round_end := 0#u64 },
            sacked := { rowR1.sacked with len := 0#usize },
            cc := { rowR1.cc with cubic := cb' } }) := by
  dsimp only
  unfold output.Conn.retransmit_timeout
  set syn : Bool := decide (row.send.una = row.send.iss)
  set zwp : Bool := !syn && (row.send.window == 0#u64)
  set since : U64 := if zwp then row.retrans.probe_since else row.retrans.una_since
  have hsince_eq : (if (decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) = true
      then ok row.retrans.probe_since else ok row.retrans.una_since) = ok since := by
    by_cases h1 : row.send.una = row.send.iss <;> by_cases h2 : row.send.window = 0#u64 <;>
      simp [since, zwp, syn, h1, h2]
  rw [hsince_eq, bind_ok]
  obtain ⟨el, hel, helv⟩ := seq_sub0_spec now since
  rw [hel, bind_ok]
  set r2 : U64 := if syn then row.retrans.r2_syn_ms else row.retrans.r2_ms
  have hr2_eq : (if row.send.una = row.send.iss
      then ok row.retrans.r2_syn_ms else ok row.retrans.r2_ms) = ok r2 := by
    by_cases h1 : row.send.una = row.send.iss <;> simp [r2, syn, h1]
  rw [hr2_eq, bind_ok]
  set pa : Bool := match row.probe_answered with | .Yes => true | .No => false
  have hpa_iff : pa = true ↔ row.probe_answered = conn.Answered.Yes := by
    dsimp only [pa]; cases row.probe_answered <;> simp
  have hb_eq : (match row.probe_answered with | .No => ok false | .Yes => ok true) =
      ok pa := by
    dsimp only [pa]; cases row.probe_answered <;> rfl
  rw [hb_eq, bind_ok]
  set zwpAns : Prop :=
    row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes
  have hza_iff : (((decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) &&
      pa) = true) ↔ zwpAns := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, hpa_iff, zwpAns]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  set r1Hit : Prop := since.val < seq.FAR.val ∧ row.retrans.r1_ms.val ≤ now.val - since.val ∧ ¬ zwpAns
  set r2Hit : Prop := since.val < seq.FAR.val ∧ r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧ ¬ zwpAns
  set rowR1 : conn.Conn B E :=
    if r1Hit then
      { row with
        retrans := { row.retrans with r1_advised := true, negative_advice_owed := true },
        reports :=
          match row.retrans.r1_advised, row.reports.enabled with
          | false, conn.ReportSwitch.On => { row.reports with r1 := true, pending := true }
          | _, _ => row.reports }
    else row
  have hr1_cond_iff :
      (((decide (since < seq.FAR) && decide (el >= row.retrans.r1_ms)) &&
        !((decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) &&
          pa)) = true) ↔ r1Hit := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, UScalar.lt_equiv, uscalar_ge_iff,
      helv, r1Hit]
    rw [← Bool.ne_true_iff_eq_false, ne_eq, hza_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  have hr1_step :
      (if (((since < seq.FAR) && (el >= row.retrans.r1_ms)) &&
          (¬ (((¬ (row.send.una = row.send.iss)) && (row.send.window = 0#u64)) &&
            pa))) = true
       then do
         let (b3, r1) ←
           if row.retrans.r1_advised = true then ok (row.retrans.r1_advised, row.reports)
           else do
             let b4 ← match row.reports.enabled with | .Off => ok false | .On => ok true
             let (b5, b6) ← if b4 = true then ok (true, true) else ok (row.reports.r1, row.reports.pending)
             ok (true, { row.reports with r1 := b5, pending := b6 })
         ok (b3, true, r1)
       else ok (row.retrans.r1_advised, row.retrans.negative_advice_owed, row.reports)) =
      ok (rowR1.retrans.r1_advised, rowR1.retrans.negative_advice_owed, rowR1.reports) := by
    by_cases h1 : r1Hit
    · have ht := hr1_cond_iff.mpr h1
      simp only [ht, ↓reduceIte, rowR1, h1]
      cases ha : row.retrans.r1_advised with
      | true => simp [ha]
      | false =>
        cases he : row.reports.enabled with
        | Off => simp [ha, he]
        | On => simp [ha, he]
    · have hf : ¬ ((((decide (since < seq.FAR) && decide (el >= row.retrans.r1_ms)) &&
          !((decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) &&
            pa)) = true)) :=
        fun ht => h1 (hr1_cond_iff.mp ht)
      simp [hf, rowR1, h1]
  rw [hr1_step, bind_ok]
  have hr2_cond_iff :
      ((((decide (since < seq.FAR) && decide (r2 < seq.FAR)) && decide (el >= r2)) &&
        !((decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) &&
          pa)) = true) ↔ r2Hit := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, UScalar.lt_equiv, uscalar_ge_iff,
      helv, r2Hit]
    rw [← Bool.ne_true_iff_eq_false, ne_eq, hza_iff]
    exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩,
           fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
  have hrowR1_eq : { row with
      state := row.state,
      retrans := { row.retrans with
        r1_advised := rowR1.retrans.r1_advised,
        negative_advice_owed := rowR1.retrans.negative_advice_owed },
      reports := rowR1.reports } = rowR1 := by
    dsimp only [rowR1]; split <;> rfl
  have hrowR1_eq2 : { row with
      state := row.state,
      opened := row.opened,
      retrans := { row.retrans with
        r1_advised := rowR1.retrans.r1_advised,
        negative_advice_owed := rowR1.retrans.negative_advice_owed },
      reports := rowR1.reports } = rowR1 := by
    dsimp only [rowR1]; split <;> rfl
  by_cases h2 : r2Hit
  · have ht2 := hr2_cond_iff.mpr h2
    simp only [ht2, ↓reduceIte]
    set isSynRx : Bool := match row.state with | .SynReceived => true | _ => false
    have hisSynRx_iff : isSynRx = true ↔ row.state = conn.State.SynReceived := by
      dsimp only [isSynRx]; cases row.state <;> simp
    have hst_m : (match row.state with
        | .Closed => ok (conn.State.Closed, false)
        | .Listen => ok (conn.State.Listen, false)
        | .SynSent => ok (conn.State.SynSent, false)
        | .SynReceived => ok (conn.State.SynReceived, true)
        | .Established => ok (conn.State.Established, false)
        | .FinWait1 => ok (conn.State.FinWait1, false)
        | .FinWait2 => ok (conn.State.FinWait2, false)
        | .CloseWait => ok (conn.State.CloseWait, false)
        | .Closing => ok (conn.State.Closing, false)
        | .LastAck => ok (conn.State.LastAck, false)
        | .TimeWait => ok (conn.State.TimeWait, false)) =
        ok (row.state, isSynRx) := by
      dsimp only [isSynRx]; cases row.state <;> rfl
    rw [hst_m, bind_ok]
    by_cases hrtw : row.state = .SynReceived ∧ row.reopen.from_tw = true ∧ row.reopen.saved.active = true
    · have hrtw_b : ((isSynRx && row.reopen.from_tw) &&
          row.reopen.saved.active) = true := by simp [hisSynRx_iff.mpr hrtw.1, hrtw.2.1, hrtw.2.2]
      simp only [hrtw_b, ↓reduceIte, hrowR1_eq]
      obtain ⟨_, _, _, row', _, hres, _, _, _⟩ := restore_time_wait_spec bR bM eR eM rowR1
      refine ⟨row', hres, fun _ => ⟨fun _ => hres, fun h => absurd ⟨hrtw.2.1, hrtw.2.2⟩ h.2.1,
        fun h => absurd ⟨hrtw.1, Or.inl ⟨hrtw.2.1, hrtw.2.2⟩⟩ h⟩, fun h => absurd h2 h⟩
    · have hrtw_b : ¬ (((isSynRx && row.reopen.from_tw) &&
          row.reopen.saved.active) = true) := by
        simp only [Bool.and_eq_true, hisSynRx_iff]
        rintro ⟨⟨h1, h2'⟩, h3⟩; exact hrtw ⟨h1, h2', h3⟩
      simp only [hrtw_b, ↓reduceIte]
      have hst_m2 : (match row.state with
          | .Closed => ok false | .Listen => ok false | .SynSent => ok false
          | .SynReceived => ok true | .Established => ok false | .FinWait1 => ok false
          | .FinWait2 => ok false | .CloseWait => ok false | .Closing => ok false
          | .LastAck => ok false | .TimeWait => ok false) =
          ok isSynRx := by
        dsimp only [isSynRx]; cases row.state <;> rfl
      set isPass : Bool := match row.opened with | .Passive => true | .Active => false
      have hisPass_iff : isPass = true ↔ row.opened = conn.Opened.Passive := by
        dsimp only [isPass]; cases row.opened <;> simp
      have hop_m : (match row.opened with
          | .Active => ok (conn.Opened.Active, false)
          | .Passive => ok (conn.Opened.Passive, true)) =
          ok (row.opened, isPass) := by
        dsimp only [isPass]; cases row.opened <;> rfl
      rw [hst_m2, bind_ok, hop_m, bind_ok]
      by_cases hpas : row.state = .SynReceived ∧ row.opened = conn.Opened.Passive
      · have hpas_b : (isSynRx && isPass) = true := by
          simp [hisSynRx_iff.mpr hpas.1, hisPass_iff.mpr hpas.2]
        simp only [hpas_b, ↓reduceIte, hrowR1_eq2]
        obtain ⟨_, row', _, hres, _, _, _, _, _⟩ := listen_again_spec bR bM eR eM rowR1
        refine ⟨row', hres, fun _ => ⟨fun h => absurd h hrtw, fun _ => hres,
          fun h => absurd ⟨hpas.1, Or.inr hpas.2⟩ h⟩, fun h => absurd h2 h⟩
      · have hpas_b : ¬ ((isSynRx && isPass) = true) := by
          simp only [Bool.and_eq_true, hisSynRx_iff, hisPass_iff]; exact hpas
        simp only [hpas_b, ↓reduceIte, ring.Ring.clear, assemble.Runs.clear, bind_ok]
        set rowMid : conn.Conn B E :=
          { rowR1 with
            send := { rowR1.send with buffer := { rowR1.send.buffer with start := 0#usize, len := 0#usize } },
            recv := { rowR1.recv with
              buffer := { rowR1.recv.buffer with start := 0#usize, len := 0#usize },
              early := { rowR1.recv.early with len := 0#usize } },
            reports := { rowR1.reports with close := conn.CloseReport.Aborted, pending := true },
            sacked := { rowR1.sacked with len := 0#usize } }
        have hmid_eq : { row with
            state := row.state,
            send := { row.send with buffer := { row.send.buffer with start := 0#usize, len := 0#usize } },
            recv := { row.recv with
              buffer := { row.recv.buffer with start := 0#usize, len := 0#usize },
              early := { row.recv.early with len := 0#usize } },
            opened := row.opened,
            retrans := { row.retrans with
              r1_advised := rowR1.retrans.r1_advised,
              negative_advice_owed := rowR1.retrans.negative_advice_owed },
            reports := { rowR1.reports with close := conn.CloseReport.Aborted, pending := true },
            sacked := { row.sacked with len := 0#usize } } = rowMid := by
          dsimp only [rowMid, rowR1]; split <;> rfl
        rw [hmid_eq]
        obtain ⟨rs, row', hrs_eq, hcl_eq, hrow'_eq, _, _, _, _⟩ := close_row_spec bR bM eR eM rowMid
        refine ⟨row', hcl_eq, fun _ => ⟨fun h => absurd h hrtw, fun h => absurd ⟨h.1, h.2.2⟩ hpas,
          fun _ => ⟨rs, hrs_eq, hrow'_eq⟩⟩, fun h => absurd h2 h⟩
  · have hf2 : ¬ (((((decide (since < seq.FAR) && decide (r2 < seq.FAR)) && decide (el >= r2)) &&
        !((decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) &&
          pa)) = true)) :=
      fun ht => h2 (hr2_cond_iff.mp ht)
    simp only [hf2, ↓reduceIte, assemble.Runs.clear, bind_ok]
    -- Inner CC / ECN / prev_loss update branch (`zwp` vs `!zwp`).
    have hcc_branch : ∃ (c' : congestion.Congestion) (cb' : congestion.Cubic)
        (cwr_owed' : Bool) (red_until' pls' ple' : U64),
        (if (decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) = true
         then ok (row.agreed,
           { row.congestion with duplicate_acks := 0#u64, recovery := congestion.Recovery.None },
           row.ecn.cwr_owed, row.ecn.reduced_until,
           row.send_cold.prev_loss_start, row.send_cold.prev_loss_end, row.cc)
         else do
           let (e, b4) ← match row.agreed.ecn with | .Off => ok (conn.Ecn.Off, false) | .On => ok (conn.Ecn.On, true)
           let (b5, i3) ← if b4 = true then ok (true, row.send.max) else ok (row.ecn.cwr_owed, row.ecn.reduced_until)
           let (r3, b6) ← match row.congestion.recovery with
             | .None => ok (congestion.Recovery.None, false)
             | .Fast => ok (congestion.Recovery.Fast, true)
             | .Timeout => ok (congestion.Recovery.Timeout, false)
           let (i4, i5) ← if b6 = true then do
               let i6 ← lift (core.num.U64.saturating_add row.congestion.recover 1#u64)
               let span ← seq.max64 row.send_cold.loss_flight 1#u64
               let i7 ← lift (core.num.U64.saturating_add row.send.max span)
               ok (i6, i7)
             else ok (row.send_cold.prev_loss_start, row.send_cold.prev_loss_end)
           let fl ← congestion.flight row.send.una row.send.max
           let (c2, c3) ← match row.cc.algorithm with
             | .Reno => do
                 let c4 ← congestion.timeout { row.congestion with recovery := r3 } fl row.send.max
                 ok (c4, row.cc.cubic)
             | .Cubic => congestion.cubic_timeout { row.congestion with recovery := r3 } row.cc.cubic fl row.send.max
           ok ({ row.agreed with ecn := e }, c2, b5, i3, i4, i5, { row.cc with cubic := c3 })) =
        ok (row.agreed, c', cwr_owed', red_until', pls', ple', { row.cc with cubic := cb' }) ∧
        (zwp = true →
          c' = { row.congestion with duplicate_acks := 0#u64, recovery := congestion.Recovery.None } ∧
          cb' = row.cc.cubic ∧
          cwr_owed' = row.ecn.cwr_owed ∧ red_until' = row.ecn.reduced_until ∧
          pls' = row.send_cold.prev_loss_start ∧ ple' = row.send_cold.prev_loss_end) ∧
        (zwp = false →
          (row.agreed.ecn = .On → cwr_owed' = true ∧ red_until' = row.send.max) ∧
          (row.agreed.ecn = .Off → cwr_owed' = row.ecn.cwr_owed ∧ red_until' = row.ecn.reduced_until) ∧
          (row.congestion.recovery = .Fast →
            pls'.val = min (row.congestion.recover.val + 1) seq.FAR.val ∧
            ple'.val = min (row.send.max.val + max row.send_cold.loss_flight.val 1) seq.FAR.val) ∧
          (row.congestion.recovery ≠ .Fast →
            pls' = row.send_cold.prev_loss_start ∧ ple' = row.send_cold.prev_loss_end) ∧
          (row.cc.algorithm = .Reno →
            ∃ fl, congestion.flight row.send.una row.send.max = ok fl ∧
              fl.val = row.send.max.val - row.send.una.val ∧
              congestion.timeout row.congestion fl row.send.max = ok c' ∧
              cb' = row.cc.cubic) ∧
          (row.cc.algorithm = .Cubic →
            ∃ fl, congestion.flight row.send.una row.send.max = ok fl ∧
              fl.val = row.send.max.val - row.send.una.val ∧
              congestion.cubic_timeout row.congestion row.cc.cubic fl row.send.max = ok (c', cb'))) := by
      have hzwp_eq : (decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) = zwp := by
        by_cases h1 : row.send.una = row.send.iss <;> by_cases h2' : row.send.window = 0#u64 <;>
          simp [zwp, syn, h1, h2']
      rw [hzwp_eq]
      cases hz : zwp with
      | true =>
        refine ⟨_, row.cc.cubic, row.ecn.cwr_owed, row.ecn.reduced_until,
          row.send_cold.prev_loss_start, row.send_cold.prev_loss_end,
          by simp, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun h => by cases h⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        set ecnOn : Bool := match row.agreed.ecn with | .On => true | .Off => false
        have hecn_m : (match row.agreed.ecn with | .Off => ok (conn.Ecn.Off, false) | .On => ok (conn.Ecn.On, true)) =
            ok (row.agreed.ecn, ecnOn) := by
          dsimp only [ecnOn]; cases row.agreed.ecn <;> rfl
        rw [hecn_m, bind_ok]
        set cwr_owed' : Bool := if row.agreed.ecn = .On then true else row.ecn.cwr_owed
        set red_until' : U64 := if row.agreed.ecn = .On then row.send.max else row.ecn.reduced_until
        have hcwr_eq : (if ecnOn = true
            then ok (true, row.send.max) else ok (row.ecn.cwr_owed, row.ecn.reduced_until)) =
            ok (cwr_owed', red_until') := by
          dsimp only [ecnOn, cwr_owed', red_until']; cases row.agreed.ecn <;> simp
        rw [hcwr_eq, bind_ok]
        set recFast : Bool := match row.congestion.recovery with | .Fast => true | _ => false
        have hrec_m : (match row.congestion.recovery with
            | .None => ok (congestion.Recovery.None, false)
            | .Fast => ok (congestion.Recovery.Fast, true)
            | .Timeout => ok (congestion.Recovery.Timeout, false)) =
            ok (row.congestion.recovery, recFast) := by
          dsimp only [recFast]; cases row.congestion.recovery <;> rfl
        rw [hrec_m, bind_ok]
        obtain ⟨span, hspan, hspanv⟩ := seq_max64_spec row.send_cold.loss_flight 1#u64
        set pls' : U64 := if row.congestion.recovery = .Fast
          then core.num.U64.saturating_add row.congestion.recover 1#u64
          else row.send_cold.prev_loss_start
        set ple' : U64 := if row.congestion.recovery = .Fast
          then core.num.U64.saturating_add row.send.max span
          else row.send_cold.prev_loss_end
        have hpl_eq : (if recFast = true then do
              let i6 ← lift (core.num.U64.saturating_add row.congestion.recover 1#u64)
              let sp ← seq.max64 row.send_cold.loss_flight 1#u64
              let i7 ← lift (core.num.U64.saturating_add row.send.max sp)
              ok (i6, i7)
            else ok (row.send_cold.prev_loss_start, row.send_cold.prev_loss_end)) =
            ok (pls', ple') := by
          dsimp only [recFast, pls', ple']; cases hr : row.congestion.recovery <;> simp [lift, hspan]
        rw [hpl_eq, bind_ok]
        obtain ⟨fl, hfl, hflv⟩ := congestion_flight_spec row.send.una row.send.max
        rw [hfl, bind_ok]
        have hfl_le : fl.val ≤ 1073741826 := by omega
        have hcong_eq : { row.congestion with recovery := row.congestion.recovery } = row.congestion := rfl
        have hag_eq : { row.agreed with ecn := row.agreed.ecn } = row.agreed := rfl
        cases halg : row.cc.algorithm with
        | Reno =>
          obtain ⟨c', hc', _, _, _, _, _, _⟩ := congestion_timeout_spec row.congestion fl row.send.max hmss
          rw [hcong_eq, hc', bind_ok, hag_eq]
          refine ⟨c', row.cc.cubic, cwr_owed', red_until', pls', ple', rfl,
            (fun h => by cases h), (fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩)⟩
          · intro h; simp [cwr_owed', red_until', h]
          · intro h; simp [cwr_owed', red_until', h]
          · intro h; simp only [pls', ple', h, ↓reduceIte, u64_sat_add_val, hspanv]
            exact ⟨rfl, rfl⟩
          · intro h; simp [pls', ple', h]
          · intro _; exact ⟨fl, hfl, hflv, hc', rfl⟩
          · intro h; cases h
        | Cubic =>
          obtain ⟨c', cb', hc', _, _, _, _, _, _⟩ :=
            congestion_cubic_timeout_spec row.congestion row.cc.cubic fl row.send.max hfl_le hmss
          rw [hcong_eq, hc', bind_ok, hag_eq]
          refine ⟨c', cb', cwr_owed', red_until', pls', ple', rfl,
            (fun h => by cases h), (fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩)⟩
          · intro h; simp [cwr_owed', red_until', h]
          · intro h; simp [cwr_owed', red_until', h]
          · intro h; simp only [pls', ple', h, ↓reduceIte, u64_sat_add_val, hspanv]
            exact ⟨rfl, rfl⟩
          · intro h; simp [pls', ple', h]
          · intro h; cases h
          · intro _; exact ⟨fl, hfl, hflv, hc'⟩
    obtain ⟨c', cb', cwr_owed', red_until', pls', ple', hcc_eq, hcc_zwp, hcc_nzwp⟩ := hcc_branch
    rw [hcc_eq, bind_ok]
    set rowPreMask : conn.Conn B E :=
      { rowR1 with
        congestion := c',
        karn := { rowR1.karn with active := false },
        ecn := { rowR1.ecn with cwr_owed := cwr_owed', reduced_until := red_until', timer_hold := false },
        send_cold := { rowR1.send_cold with
          prev_loss_start := pls', prev_loss_end := ple',
          sack_resent := 0#u64, ep_seg_budget := 0#u64,
          ep_seg_sent := 0#u64, ep_round_end := 0#u64 },
        sacked := { rowR1.sacked with len := 0#usize },
        cc := { rowR1.cc with cubic := cb' } }
    have hpm_eq : { row with
        agreed := row.agreed,
        congestion := c',
        retrans := { row.retrans with
          r1_advised := rowR1.retrans.r1_advised,
          negative_advice_owed := rowR1.retrans.negative_advice_owed },
        karn := { row.karn with active := false },
        reports := rowR1.reports,
        ecn := { row.ecn with cwr_owed := cwr_owed', reduced_until := red_until', timer_hold := false },
        send_cold := { row.send_cold with
          prev_loss_start := pls', prev_loss_end := ple',
          sack_resent := 0#u64, ep_seg_budget := 0#u64,
          ep_seg_sent := 0#u64, ep_round_end := 0#u64 },
        sacked := { row.sacked with len := 0#usize },
        cc := { row.cc with cubic := cb' } } = rowPreMask := by
      dsimp only [rowPreMask, rowR1]; split <;> rfl
    rw [hpm_eq]
    obtain ⟨mask, hmask, hcm_eq⟩ := refresh_cold_mask_spec bR bM eR eM rowPreMask
    rw [hmask, bind_ok]
    have hcm_orig : (mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
      have hpm_cm : rowPreMask.cold_mask = row.cold_mask := by dsimp only [rowPreMask, rowR1]; split <;> rfl
      rwa [hpm_cm] at hcm_eq
    have hcfg_pm : rowPreMask.rtt_config = row.rtt_config := by dsimp only [rowPreMask, rowR1]; split <;> rfl
    have hrtt_pm : rowPreMask.rtt = row.rtt := by dsimp only [rowPreMask, rowR1]; split <;> rfl
    obtain ⟨rtt', hrtt_ex, hrtt_bd, hrtt_v, hrtt_lo, hrtt_hi, hrtt_ss⟩ :=
      rtt_expire_spec row.rtt_config row.rtt syn hcfg hvalid hbounded hrto_lo hrto_hi
    have hex_eq : fictionet_core.rtt.Tcp.expire rowPreMask.rtt_config rowPreMask.rtt
        (decide (row.send.una = row.send.iss)) = ok rtt' := by
      rw [hcfg_pm, hrtt_pm]; exact hrtt_ex
    rw [hex_eq, bind_ok]
    have hsend_pm : rowPreMask.send = row.send := by dsimp only [rowPreMask, rowR1]; split <;> rfl
    set next' : U64 := if syn then row.send.iss else row.send.una
    have hnext_eq : (if row.send.una = row.send.iss then ok rowPreMask.send.iss else ok rowPreMask.send.una) =
        ok next' := by
      rw [hsend_pm]; by_cases h1 : row.send.una = row.send.iss <;> simp [next', syn, h1]
    rw [hnext_eq, bind_ok]
    set rowUns : conn.Conn B E :=
      { rowPreMask with
        cold_mask := mask, resend := conn.Resend.No,
        send := { rowPreMask.send with next := next' }, rtt := rtt' }
    obtain ⟨u, hu, huv⟩ := conn_unsent_spec bR bM eR eM rowUns
    rw [hu, bind_ok]
    have huv' : u.val = row.send.buffer.len.val - (next'.val - row.send.una.val) := by
      simpa [rowUns, hsend_pm] using huv
    set persist' : U64 :=
      if (row.send.window = 0#u64) ∧ !syn ∧
         0 < row.send.buffer.len.val - (next'.val - row.send.una.val)
      then now else row.timers.persist
    have htim_pm : rowPreMask.timers = row.timers := by dsimp only [rowPreMask, rowR1]; split <;> rfl
    have hpers_eq :
        (if ((decide (rowPreMask.send.window = 0#u64) && decide (u > 0#u64)) &&
            decide (¬ (row.send.una = row.send.iss))) = true
         then ok { rowPreMask.timers with persist := now }
         else ok rowPreMask.timers) =
        ok { rowR1.timers with persist := persist' } := by
      have htim_r1 : rowR1.timers = row.timers := by dsimp only [rowR1]; split <;> rfl
      rw [hsend_pm, htim_pm, htim_r1]
      by_cases hcond : (row.send.window = 0#u64) ∧ !syn ∧
          0 < row.send.buffer.len.val - (next'.val - row.send.una.val)
      · have hcb : ((decide (row.send.window = 0#u64) && decide (u > 0#u64)) &&
            decide (¬ (row.send.una = row.send.iss))) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, uscalar_gt_iff, huv']
          have hns : row.send.una ≠ row.send.iss := by
            have := hcond.2.1; simp [syn] at this; exact this
          exact ⟨⟨hcond.1, hcond.2.2⟩, hns⟩
        simp [hcb, persist', hcond]
      · have hcb : ¬ (((decide (row.send.window = 0#u64) && decide (u > 0#u64)) &&
            decide (¬ (row.send.una = row.send.iss))) = true) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, uscalar_gt_iff, huv']
          rintro ⟨⟨h1, h2'⟩, h3⟩
          exact hcond ⟨h1, by simp [syn, h3], h2'⟩
        simp [hcb, persist', hcond]
    rw [hpers_eq, bind_ok]
    set rowRto : conn.Conn B E :=
      { rowPreMask with
        cold_mask := mask, resend := conn.Resend.No,
        timers := { rowR1.timers with persist := persist' },
        send := { rowPreMask.send with next := next' }, rtt := rtt' }
    obtain ⟨rto_u64, hrto_ms, hrto_ms_v⟩ := conn_rto_ms_spec bR bM eR eM rowRto
    rw [hrto_ms, bind_ok]
    simp only [lift, bind_ok]
    set retrans' := core.num.U64.saturating_add now rto_u64
    have hretrans_v : retrans'.val = min (now.val + rtt'.rto.val) seq.FAR.val := by
      have hfar : rtt'.rto.val ≤ seq.FAR.val := by rw [seq_FAR_val]; simp [U64.max]; omega
      have hms_eq : rto_u64.val = rtt'.rto.val := by
        have : rowRto.rtt = rtt' := rfl
        rw [this] at hrto_ms_v; omega
      rw [show retrans' = core.num.U64.saturating_add now rto_u64 from rfl, u64_sat_add_val, hms_eq]
    refine ⟨_, rfl, fun h => absurd h h2, fun _ =>
      ⟨c', cb', rtt', mask, cwr_owed', red_until', pls', ple', next', persist', retrans',
       hcm_orig, hrtt_bd, hrtt_v, hrtt_lo, hrtt_hi, hrtt_ss, rfl, hretrans_v,
       hcc_zwp, hcc_nzwp, rfl, ?_⟩⟩
    dsimp only [rowPreMask, rowR1]; split <;> rfl

#print axioms retransmit_timeout_spec

end TcpLayerTopTimersTickRto
