import TcpLayerTopTimersRetransmit

/-! # Phase 4 `output.Conn.tick` specification (`TcpLayerTopTimersTickRto`)

Full branch decomposition of `output.Conn.tick` and `tick_if_not_deferred`.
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

/-! ## 5. `output.Conn.tick` and `tick_if_not_deferred` -/

/-- Exact branch decomposition of `output.Conn.tick`:
1. Early return (neither `timers.wake` reached nor `time_wait_due`): only `now := max row.now now`.
2. `time_wait_due = true`: closes row via `close_row` with `CloseReport.Normal`, `pending = true`.
3. `idle_due` closes (`closed = true`): returns the closed row from `idle_due`.
4. Non-closing tick: runs `idle_due` (`closed = false`), optional `retransmit_timeout` (when
   `una < max`) or ECN-hold clear (when `una = max`), optional `incarnation.ack_owed := true` (`timers.ack := FAR`),
   optional `timers.persist := FAR`, and `Timers.settle`. -/
private theorem tick_bind_exists {α β : Type _} {m : Result α} {f : α → Result β}
    {P : β → Prop} (v : α) (hm : m = ok v) (h : ∃ r, f v = ok r ∧ P r) :
    ∃ r, (do let x ← m; f x) = ok r ∧ P r := by
  rw [hm, bind_ok]; exact h

private local instance : DecidableEq conn.State := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

/-- The retransmission deadline ends ECN pacing and records the current data end. -/
def releasedEcn {B E : Type} (row : conn.Conn B E) : conn.EcnState :=
  { row.ecn with timer_hold := false, reduced_until := TcpLayerTier1.eceDataEnd row.send }

/-- The idle hold releases the ECN wait, using a retained first handoff to
restore the ordinary deadline before checking whether its retry is due. -/
def tickEcnRelease {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) : Result (conn.Conn B E) := do
  let released : conn.Conn B E := { row with incarnation.ecn := releasedEcn row }
  let deadline ← match row.retrans.first_handoff with
    | .None => ok seq.FAR
    | .Deferred => do
        let rto ← conn.Conn.rto_ms bR bM eR eM released
        ok (core.num.U64.saturating_add row.retrans.una_since rto)
  let ready ← conn.Conn.refresh_cold_mask bR bM eR eM
    { released with incarnation.timers.retransmit := deadline }
  let due ← seq.reached ready.timers.retransmit now
  if due then output.Conn.retransmit_timeout bR bM eR eM ready now else ok ready

/-- The extracted ECN release reads and writes the same handoff marker. -/
def tickEcnReleaseNative {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row1 : conn.Conn B E) (now : U64) : Result (conn.Conn B E) := do
  let reduced ← conn.Sending.data_end row1.send
  let (fh, pending) ←
    match row1.incarnation.retrans.first_handoff with
    | .None => ok (conn.FirstHandoff.None, false)
    | .Deferred => ok (conn.FirstHandoff.Deferred, true)
  let deadline ←
    if pending then do
      let rto ← conn.Conn.rto_ms bR bM eR eM
        { row1 with
          incarnation.retrans.first_handoff := fh,
          incarnation.ecn := { row1.ecn with timer_hold := false, reduced_until := reduced } }
      ok (core.num.U64.saturating_add row1.incarnation.retrans.una_since rto)
    else ok seq.FAR
  let ready ← conn.Conn.refresh_cold_mask bR bM eR eM
    { row1 with
      incarnation.timers.retransmit := deadline,
      incarnation.retrans.first_handoff := fh,
      incarnation.ecn := { row1.ecn with timer_hold := false, reduced_until := reduced } }
  let due ← seq.reached ready.incarnation.timers.retransmit now
  if due then output.Conn.retransmit_timeout bR bM eR eM ready now else ok ready

theorem tickEcnRelease_native_eq {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row1 : conn.Conn B E) (now : U64) :
    tickEcnReleaseNative bR bM eR eM row1 now = tickEcnRelease bR bM eR eM row1 now := by
  unfold tickEcnReleaseNative
  rw [TcpLayerTier1.eceDataEnd_read, bind_ok]
  have hr (fh : conn.FirstHandoff) (eq : row1.retrans.first_handoff = fh) :
      ({ row1 with
          incarnation.retrans.first_handoff := fh,
          incarnation.ecn := releasedEcn row1 } : conn.Conn B E) =
        { row1 with incarnation.ecn := releasedEcn row1 } := by rw [← eq]
  have ht (fh : conn.FirstHandoff) (eq : row1.retrans.first_handoff = fh) (deadline : U64) :
      ({ row1 with
          incarnation.timers.retransmit := deadline,
          incarnation.retrans.first_handoff := fh,
          incarnation.ecn := releasedEcn row1 } : conn.Conn B E) =
        { row1 with incarnation.timers.retransmit := deadline, incarnation.ecn := releasedEcn row1 } := by
    rw [← eq]
  simp only [releasedEcn] at hr ht
  cases mark : row1.incarnation.retrans.first_handoff <;>
    simp only [tickEcnRelease, releasedEcn, mark, bind_ok, uncurry_apply_pair, Bool.false_eq_true,
      ↓reduceIte, hr _ mark, ht _ mark]

/-- An idle hold with no handoff disarms the retransmission timer. -/
theorem tickEcnRelease_no_handoff {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (none : row.retrans.first_handoff = .None) :
    tickEcnRelease bR bM eR eM row now =
      conn.Conn.refresh_cold_mask bR bM eR eM
        { row with
          incarnation.timers.retransmit := seq.FAR,
          incarnation.ecn := releasedEcn row } := by
  let released : conn.Conn B E := { row with
    incarnation.timers.retransmit := seq.FAR,
    incarnation.ecn := releasedEcn row }
  obtain ⟨mask, run, _⟩ := refresh_cold_mask_spec bR bM eR eM released
  let ready : conn.Conn B E := { released with incarnation.cold_mask := mask }
  change conn.Conn.refresh_cold_mask bR bM eR eM released = ok ready at run
  unfold tickEcnRelease
  dsimp only
  have run' : conn.Conn.refresh_cold_mask bR bM eR eM
      { row with
        incarnation.timers.retransmit := seq.FAR,
        incarnation.ecn := releasedEcn row } = ok ready := run
  have finite : ¬ (ready.timers.retransmit.val ≤ now.val ∧
      ready.timers.retransmit.val < seq.FAR.val) := fun h => Nat.lt_irrefl _ h.2
  simp only [none, bind_ok, run', seq_reached_eq, decide_eq_false finite, Bool.false_eq_true,
    ↓reduceIte]

/-- A retained first handoff reuses its origin and the current RTO.
Only a finite reached deadline enters the ordinary timeout handler. -/
theorem tickEcnRelease_deferred_step {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (pending : row.retrans.first_handoff = .Deferred) :
    ∃ mask deadline,
      let ready : conn.Conn B E := { row with
        incarnation.ecn := releasedEcn row,
        incarnation.timers.retransmit := deadline,
        incarnation.cold_mask := mask }
      deadline.val = min (row.retrans.una_since.val + row.rtt.rto.val) seq.FAR.val ∧
      conn.Conn.refresh_cold_mask bR bM eR eM
        { row with
          incarnation.ecn := releasedEcn row
          incarnation.timers.retransmit := deadline } = ok ready ∧
      tickEcnRelease bR bM eR eM row now =
        if deadline.val ≤ now.val ∧ deadline.val < seq.FAR.val then
          output.Conn.retransmit_timeout bR bM eR eM ready now
        else ok ready := by
  let released : conn.Conn B E := { row with incarnation.ecn := releasedEcn row }
  obtain ⟨rto, hRto, val⟩ := conn_rto_ms_spec bR bM eR eM released
  let deadline := core.num.U64.saturating_add row.retrans.una_since rto
  let pre : conn.Conn B E := { released with incarnation.timers.retransmit := deadline }
  obtain ⟨mask, hMask, _⟩ := refresh_cold_mask_spec bR bM eR eM pre
  refine ⟨mask, deadline, ?_, hMask, ?_⟩
  · unfold deadline
    rw [u64_sat_add_val, val]
    change min (row.retrans.una_since.val + min row.rtt.rto.val seq.FAR.val) seq.FAR.val = _
    omega
  · have hRto' : conn.Conn.rto_ms bR bM eR eM
        { row with incarnation.ecn := releasedEcn row } = ok rto := hRto
    unfold tickEcnRelease
    dsimp only
    simp only [pending, hRto', bind_ok]
    change Aeneas.Std.bind (conn.Conn.refresh_cold_mask bR bM eR eM pre)
      (fun ready => Aeneas.Std.bind (seq.reached ready.timers.retransmit now)
        (fun due => if due then output.Conn.retransmit_timeout bR bM eR eM ready now else ok ready)) = _
    rw [hMask, bind_ok, seq_reached_eq, bind_ok]
    let ready : conn.Conn B E := { pre with incarnation.cold_mask := mask }
    change (if decide (deadline.val ≤ now.val ∧ deadline.val < seq.FAR.val) = true then
        output.Conn.retransmit_timeout bR bM eR eM ready now else ok ready) =
      (if deadline.val ≤ now.val ∧ deadline.val < seq.FAR.val then
        output.Conn.retransmit_timeout bR bM eR eM ready now else ok ready)
    by_cases due : deadline.val ≤ now.val ∧ deadline.val < seq.FAR.val
    · rw [ite_eq_left (decide_eq_true due), ite_eq_left due]
    · rw [ite_eq_right (by simpa only [decide_eq_true_eq] using due), ite_eq_right due]

/-- The retained handoff deadline determines whether the tick invokes the
ordinary timeout handler immediately. -/
theorem tickEcnRelease_deferred {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (pending : row.retrans.first_handoff = .Deferred) :
    ∃ mask deadline,
      let ready : conn.Conn B E := { row with
        incarnation.ecn := releasedEcn row,
        incarnation.timers.retransmit := deadline,
        incarnation.cold_mask := mask }
      deadline.val = min (row.retrans.una_since.val + row.rtt.rto.val) seq.FAR.val ∧
      tickEcnRelease bR bM eR eM row now =
        if deadline.val ≤ now.val ∧ deadline.val < seq.FAR.val then
          output.Conn.retransmit_timeout bR bM eR eM ready now
        else ok ready := by
  obtain ⟨mask, deadline, read, _, run⟩ :=
    tickEcnRelease_deferred_step bR bM eR eM row now pending
  exact ⟨mask, deadline, read, run⟩

theorem output_tick_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (hiss : HasFourTuple row.incarnation.state → row.send.iss.val ≤ row.send.una.val)
    (huna : row.send.una.val ≤ row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hmss : row.congestion.mss.val ≤ 65535)
    (hcfg : row.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                               minimum := 1000#u64, maximum := some 60000#u64 })
    (hvalid : (RttProofs.config row.rtt_config).Valid)
    (hbounded : (RttProofs.tcp row.rtt).Bounded)
    (hrto_lo : 1000 ≤ row.rtt.rto.val) (hrto_hi : row.rtt.rto.val ≤ 60000)
    (hidle_exact :
      row.incarnation.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
      (row.idle = conn.Idle.Off →
        row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR) ∧
      (row.idle = conn.Idle.On →
        row.keep_alive_at.val = keepAliveDeadline row ∧
        row.user_timeout_at.val = userTimeoutDeadline row)) :
    let now' : U64 := if row.now.val < now.val then now else row.now
    let row0 : conn.Conn B E := { row with now := now' }
    let twDue : Prop := row.incarnation.state = conn.State.TimeWait ∧
      ((row.incarnation.timers.time_wait.val ≤ now.val ∧ row.incarnation.timers.time_wait.val < seq.FAR.val) ∨
       (now = seq.FAR ∧ row.incarnation.tw_at_far = true))
    let wakeDue : Prop := row.incarnation.timers.wake.val ≤ now.val ∧ row.incarnation.timers.wake.val < seq.FAR.val
    ∃ row',
      output.Conn.tick bR bM eR eM row now = ok row' ∧
      (¬ wakeDue ∧ ¬ twDue → row' = row0) ∧
      (twDue →
        arrive.Conn.close_row bR bM eR eM
          { row0 with
            owes := true,
            reports := { row0.reports with close := conn.CloseReport.Normal, pending := true } } = ok row') ∧
      ((wakeDue ∧ ¬ twDue) →
        ∃ closed row1,
          alive.Conn.idle_due bR bM eR eM { row0 with owes := true } now = ok (closed, row1) ∧
          (closed = true → row' = row1) ∧
          (closed = false →
            ∃ row2,
              (if row1.incarnation.timers.retransmit.val ≤ now.val ∧ row1.incarnation.timers.retransmit.val < seq.FAR.val then
                if (decide (row1.send.max = row1.send.una) && row1.incarnation.ecn.timer_hold) = true then
                  tickEcnRelease bR bM eR eM row1 now = ok row2
                else output.Conn.retransmit_timeout bR bM eR eM row1 now = ok row2
               else row2 = row1) ∧
              ∃ (ack_owed' : Bool) (ack_t' persist_t' wake_t' : U64),
                (if row2.incarnation.timers.ack.val ≤ now.val ∧ row2.incarnation.timers.ack.val < seq.FAR.val
                 then ack_owed' = true ∧ ack_t' = seq.FAR
                 else ack_owed' = row2.incarnation.ack_owed ∧ ack_t' = row2.incarnation.timers.ack) ∧
                (if (row2.incarnation.timers.persist.val ≤ now.val ∧ row2.incarnation.timers.persist.val < seq.FAR.val) ∧
                    (row2.send_buffer.len.val - (row2.send.next.val - row2.send.una.val) = 0 ∨
                     row2.send.next ≠ row2.send.una ∨
                     row2.incarnation.state = .SynSent ∨ row2.incarnation.state = .SynReceived)
                 then persist_t' = seq.FAR
                 else persist_t' = row2.incarnation.timers.persist) ∧
                wake_t'.val = min row2.incarnation.timers.retransmit.val
                  (min ack_t'.val (min row2.incarnation.timers.time_wait.val
                    (min persist_t'.val row2.incarnation.timers.idle.val))) ∧
                row' = { row2 with
                  incarnation.ack_owed := ack_owed',
                  incarnation.timers := { row2.incarnation.timers with ack := ack_t', persist := persist_t', wake := wake_t' } })) := by
  dsimp only
  unfold output.Conn.tick
  set now' : U64 := if row.now.val < now.val then now else row.now
  have hnow_eq : (if now > row.now then ok now else ok row.now) = ok now' := by
    by_cases h : row.now.val < now.val
    · have hgt : now > row.now := by simpa [uscalar_gt_iff] using h
      simp [now', h, hgt]
    · have hngt : ¬ (now > row.now) := by simpa [uscalar_gt_iff] using h
      simp [now', h, hngt]
  rw [hnow_eq, bind_ok]
  set row0 : conn.Conn B E := { row with now := now' }
  obtain ⟨tw_b, htw_eq, htw_iff⟩ := time_wait_due_spec bR bM eR eM row0 now
  rw [htw_eq, bind_ok]
  rw [seq_reached_eq, bind_ok]
  set twDue : Prop := row.incarnation.state = conn.State.TimeWait ∧
    ((row.incarnation.timers.time_wait.val ≤ now.val ∧ row.incarnation.timers.time_wait.val < seq.FAR.val) ∨
     (now = seq.FAR ∧ row.incarnation.tw_at_far = true))
  have htw_iff' : tw_b = true ↔ twDue := htw_iff
  set wakeDue : Prop := row.incarnation.timers.wake.val ≤ now.val ∧ row.incarnation.timers.wake.val < seq.FAR.val
  -- Helper for the active body when `wakeDue ∨ twDue`.
  have hbody_tw : twDue →
      ∃ row', arrive.Conn.close_row bR bM eR eM
        { row0 with
          owes := true,
          reports := { row0.reports with close := conn.CloseReport.Normal, pending := true } } = ok row' := by
    intro _
    obtain ⟨_, row', _, hcl, _, _, _, _, _⟩ := close_row_spec bR bM eR eM
      { row0 with
        owes := true,
        reports := { row0.reports with close := conn.CloseReport.Normal, pending := true } }
    exact ⟨row', hcl⟩
  have hbody_not_tw :
      ∃ closed row1,
        alive.Conn.idle_due bR bM eR eM { row0 with owes := true } now = ok (closed, row1) ∧
        (closed = false →
          ∃ row2,
            (if row1.incarnation.timers.retransmit.val ≤ now.val ∧ row1.incarnation.timers.retransmit.val < seq.FAR.val then
              if (decide (row1.send.max = row1.send.una) && row1.incarnation.ecn.timer_hold) = true then
                tickEcnRelease bR bM eR eM row1 now = ok row2
              else output.Conn.retransmit_timeout bR bM eR eM row1 now = ok row2
             else row2 = row1)) := by
    have hidle_ex0 :
        ({ row0 with owes := true } : conn.Conn B E).timers.idle.val =
          min ({ row0 with owes := true } : conn.Conn B E).keep_alive_at.val
              ({ row0 with owes := true } : conn.Conn B E).user_timeout_at.val ∧
        (({ row0 with owes := true } : conn.Conn B E).idle = conn.Idle.Off →
          ({ row0 with owes := true } : conn.Conn B E).keep_alive_at = seq.FAR ∧
          ({ row0 with owes := true } : conn.Conn B E).user_timeout_at = seq.FAR) ∧
        (({ row0 with owes := true } : conn.Conn B E).idle = conn.Idle.On →
          ({ row0 with owes := true } : conn.Conn B E).keep_alive_at.val =
            keepAliveDeadline { row0 with owes := true } ∧
          ({ row0 with owes := true } : conn.Conn B E).user_timeout_at.val =
            userTimeoutDeadline { row0 with owes := true }) := by
      simpa [row0, keepAliveDeadline, userTimeoutDeadline] using hidle_exact
    obtain ⟨closed, row1, hidle_eq, _, hidle_f⟩ :=
      idle_due_spec bR bM eR eM { row0 with owes := true } now hiss hidle_ex0
    refine ⟨closed, row1, hidle_eq, fun hcl_f => ?_⟩
    obtain ⟨_, hrow1_shape⟩ := hidle_f hcl_f
    have hrow1_send : row1.send = row.send := by
      rcases hrow1_shape with ⟨_, rfl⟩ | ⟨_, r1, _, _, _, _, hr1, rfl, _, _, _, _⟩
      · rfl
      · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
    have hrow1_cong : row1.congestion = row.congestion := by
      rcases hrow1_shape with ⟨_, rfl⟩ | ⟨_, r1, _, _, _, _, hr1, rfl, _, _, _, _⟩
      · rfl
      · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
    have hrow1_cfg : row1.rtt_config = row.rtt_config := by
      rcases hrow1_shape with ⟨_, rfl⟩ | ⟨_, r1, _, _, _, _, hr1, rfl, _, _, _, _⟩
      · rfl
      · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
    have hrow1_rtt : row1.rtt = row.rtt := by
      rcases hrow1_shape with ⟨_, rfl⟩ | ⟨_, r1, _, _, _, _, hr1, rfl, _, _, _, _⟩
      · rfl
      · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
    have hretry (wait : conn.Conn B E) (hs : wait.send = row1.send)
        (hc : wait.congestion = row1.congestion) (hf : wait.rtt_config = row1.rtt_config)
        (hr : wait.rtt = row1.rtt) :
        ∃ row2, output.Conn.retransmit_timeout bR bM eR eM wait now = ok row2 := by
      obtain ⟨row2, run, _, _⟩ := retransmit_timeout_spec bR bM eR eM wait now
        (by rw [hs, hrow1_send]; exact huna) (by rw [hs, hrow1_send]; exact hdiff)
        (by rw [hc, hrow1_cong]; exact hmss) (by rw [hf, hrow1_cfg]; exact hcfg)
        (by rw [hf, hrow1_cfg]; exact hvalid) (by rw [hr, hrow1_rtt]; exact hbounded)
        (by rw [hr, hrow1_rtt]; exact hrto_lo) (by rw [hr, hrow1_rtt]; exact hrto_hi)
      exact ⟨row2, run⟩
    by_cases hret : row1.incarnation.timers.retransmit.val ≤ now.val ∧ row1.incarnation.timers.retransmit.val < seq.FAR.val
    · simp only [hret, and_self, ↓reduceIte]
      by_cases hold : (decide (row1.send.max = row1.send.una) && row1.incarnation.ecn.timer_hold) = true
      · simp only [hold, ↓reduceIte]
        let released : conn.Conn B E := { row1 with incarnation.ecn := releasedEcn row1 }
        have hsettle (deadline : U64) :
            ∃ row2, (do
              let ready ← conn.Conn.refresh_cold_mask bR bM eR eM
                { released with incarnation.timers.retransmit := deadline }
              let due ← seq.reached ready.timers.retransmit now
              if due then output.Conn.retransmit_timeout bR bM eR eM ready now else ok ready) = ok row2 := by
          let base : conn.Conn B E := { released with incarnation.timers.retransmit := deadline }
          obtain ⟨mask, refreshed, _⟩ := refresh_cold_mask_spec bR bM eR eM base
          let ready : conn.Conn B E := { base with incarnation.cold_mask := mask }
          change conn.Conn.refresh_cold_mask bR bM eR eM base = ok ready at refreshed
          rw [refreshed, bind_ok, seq_reached_eq, bind_ok]
          by_cases due : deadline.val ≤ now.val ∧ deadline.val < seq.FAR.val
          · have eq : (decide (ready.timers.retransmit.val ≤ now.val ∧
                ready.timers.retransmit.val < seq.FAR.val)) = true := decide_eq_true due
            rw [eq, ite_eq_left rfl]
            exact hretry ready rfl rfl rfl rfl
          · have eq : (decide (ready.timers.retransmit.val ≤ now.val ∧
                ready.timers.retransmit.val < seq.FAR.val)) = false := decide_eq_false due
            exact ⟨ready, by simp only [eq, Bool.false_eq_true, ↓reduceIte]⟩
        unfold tickEcnRelease
        cases mark : row1.incarnation.retrans.first_handoff
        · simp only [bind_ok]
          exact hsettle seq.FAR
        · obtain ⟨rto, run, _⟩ := conn_rto_ms_spec bR bM eR eM released
          have run' : conn.Conn.rto_ms bR bM eR eM
              { row1 with incarnation.ecn := releasedEcn row1 } = ok rto := run
          simp only [run', bind_ok]
          exact hsettle (core.num.U64.saturating_add row1.retrans.una_since rto)
      · simp only [hold, ↓reduceIte]
        exact hretry row1 rfl rfl rfl rfl
    · exact ⟨row1, by simp [hret]⟩
  -- Dispatch the 4 cases of `(wakeDue, twDue)`.
  by_cases hw : wakeDue
  · have hwb : decide (row.incarnation.timers.wake.val ≤ now.val ∧ row.incarnation.timers.wake.val < seq.FAR.val) = true :=
      decide_eq_true hw
    simp only [hwb, ↓reduceIte]
    by_cases htw : twDue
    · have htwt := htw_iff'.mpr htw
      simp only [htwt, ↓reduceIte]
      obtain ⟨row', hcl⟩ := hbody_tw htw
      exact ⟨row', hcl, fun h => absurd hw h.1, fun _ => hcl, fun h => absurd htw h.2⟩
    · have htwf : tw_b = false := by
        cases h : tw_b with
        | false => rfl
        | true => exact absurd (htw_iff'.mp h) htw
      simp only [htwf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨closed, row1, hidle_eq, hcont⟩ := hbody_not_tw
      rw [hidle_eq, bind_ok, uncurry_apply_pair]
      cases closed with
      | true =>
        simp only [↓reduceIte]
        exact ⟨row1, rfl, fun h => absurd hw h.1, fun h => absurd h htw,
          fun _ => ⟨true, row1, rfl, fun _ => rfl, fun h => by cases h⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨row2, hrow2_spec⟩ := hcont rfl
        rw [seq_reached_eq, bind_ok]
        have hstep2 :
            (if decide (row1.incarnation.timers.retransmit.val ≤ now.val ∧ row1.incarnation.timers.retransmit.val < seq.FAR.val) = true
             then
               if (decide (row1.send.max = row1.send.una) && row1.incarnation.ecn.timer_hold) = true
               then tickEcnRelease bR bM eR eM row1 now
               else output.Conn.retransmit_timeout bR bM eR eM row1 now
             else ok row1) = ok row2 := by
          by_cases hret : row1.incarnation.timers.retransmit.val ≤ now.val ∧ row1.incarnation.timers.retransmit.val < seq.FAR.val
          · by_cases hold : (decide (row1.send.max = row1.send.una) && row1.incarnation.ecn.timer_hold) = true <;>
              simpa only [hret, hold, and_self, decide_true, Bool.false_eq_true, ↓reduceIte] using hrow2_spec
          · rw [ite_eq_right hret] at hrow2_spec
            simp only [decide_eq_false_iff_not.mpr hret, Bool.false_eq_true, ↓reduceIte, hrow2_spec]
        have hrelease := tickEcnRelease_native_eq bR bM eR eM row1 now
        unfold tickEcnReleaseNative at hrelease
        simp only [seq_reached_eq, bind_ok] at hrelease ⊢
        conv =>
          enter [1, row', 1, 1, 1, 2, 2]
          tactic => exact hrelease
        rw [hstep2, bind_ok]
        set ack_owed' : Bool :=
          if row2.incarnation.timers.ack.val ≤ now.val ∧ row2.incarnation.timers.ack.val < seq.FAR.val then true else row2.incarnation.ack_owed
        set ack_t' : U64 :=
          if row2.incarnation.timers.ack.val ≤ now.val ∧ row2.incarnation.timers.ack.val < seq.FAR.val then seq.FAR else row2.incarnation.timers.ack
        set persist_t' : U64 :=
          if (row2.incarnation.timers.persist.val ≤ now.val ∧ row2.incarnation.timers.persist.val < seq.FAR.val) ∧
             (row2.send_buffer.len.val - (row2.send.next.val - row2.send.una.val) = 0 ∨
              row2.send.next ≠ row2.send.una ∨
              row2.incarnation.state = .SynSent ∨ row2.incarnation.state = .SynReceived)
          then seq.FAR else row2.incarnation.timers.persist
        have hack_step :
            (if decide (row2.incarnation.timers.ack.val ≤ now.val ∧ row2.incarnation.timers.ack.val < seq.FAR.val) = true
             then ok (true, seq.FAR) else ok (row2.incarnation.ack_owed, row2.incarnation.timers.ack)) =
            ok (ack_owed', ack_t') := by
          by_cases h : row2.incarnation.timers.ack.val ≤ now.val ∧ row2.incarnation.timers.ack.val < seq.FAR.val <;>
            simp [ack_owed', ack_t', h]
        rw [hack_step, bind_ok, uncurry_apply_pair]
        obtain ⟨u, hu, huv⟩ := conn_unsent_spec bR bM eR eM
          { row2 with incarnation.ack_owed := ack_owed', incarnation.timers := { row2.incarnation.timers with ack := ack_t' } }
        rw [hu, bind_ok]
        set isSyn : Bool := match row2.incarnation.state with | .SynSent | .SynReceived => true | _ => false
        apply tick_bind_exists (row2.incarnation.state, isSyn)
          (by cases hst : row2.incarnation.state <;> simp only [isSyn, hst])
        simp only [uncurry_apply_pair]
        have hpers_step :
            (if (decide (row2.incarnation.timers.persist.val ≤ now.val ∧ row2.incarnation.timers.persist.val < seq.FAR.val) &&
                 (((decide (u = 0#u64) || (row2.send.next != row2.send.una)) || isSyn))) = true
             then ok seq.FAR else ok row2.incarnation.timers.persist) = ok persist_t' := by
          have hu0 : (u = 0#u64) ↔ row2.send_buffer.len.val - (row2.send.next.val - row2.send.una.val) = 0 := by
            constructor
            · intro h; rw [h] at huv; simpa using huv.symm
            · intro h; apply UScalar.eq_of_val_eq; simpa [huv] using h
          have hsyn_iff : isSyn = true ↔ (row2.incarnation.state = .SynSent ∨ row2.incarnation.state = .SynReceived) := by
            dsimp only [isSyn]; cases row2.incarnation.state <;> simp
          by_cases hc : (row2.incarnation.timers.persist.val ≤ now.val ∧ row2.incarnation.timers.persist.val < seq.FAR.val) ∧
              (row2.send_buffer.len.val - (row2.send.next.val - row2.send.una.val) = 0 ∨
               row2.send.next ≠ row2.send.una ∨
               row2.incarnation.state = .SynSent ∨ row2.incarnation.state = .SynReceived)
          · have hb : (decide (row2.incarnation.timers.persist.val ≤ now.val ∧ row2.incarnation.timers.persist.val < seq.FAR.val) &&
                ((decide (u = 0#u64) || (row2.send.next != row2.send.una)) || isSyn)) = true := by
              simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
                hu0, hsyn_iff]
              refine ⟨hc.1, ?_⟩
              rcases hc.2 with h1 | h2 | h3 | h4
              · exact Or.inl (Or.inl h1)
              · exact Or.inl (Or.inr h2)
              · exact Or.inr (Or.inl h3)
              · exact Or.inr (Or.inr h4)
            rw [ite_eq_left hb]
            dsimp only [persist_t']
            rw [ite_eq_left hc]
          · have hb : ¬ ((decide (row2.incarnation.timers.persist.val ≤ now.val ∧ row2.incarnation.timers.persist.val < seq.FAR.val) &&
                ((decide (u = 0#u64) || (row2.send.next != row2.send.una)) || isSyn)) = true) := by
              simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
                hu0, hsyn_iff]
              rintro ⟨h1, (h2 | h3) | (h4 | h5)⟩
              · exact hc ⟨h1, Or.inl h2⟩
              · exact hc ⟨h1, Or.inr (Or.inl h3)⟩
              · exact hc ⟨h1, Or.inr (Or.inr (Or.inl h4))⟩
              · exact hc ⟨h1, Or.inr (Or.inr (Or.inr h5))⟩
            rw [ite_eq_right hb]
            dsimp only [persist_t']
            rw [ite_eq_right hc]
        rw [hpers_step, bind_ok]
        obtain ⟨wake_t', hwake, hwakev⟩ := timers_settle_spec
          { row2.incarnation.timers with persist := persist_t', ack := ack_t' }
        rw [hwake, bind_ok]
        have hack_s :
            (if row2.incarnation.timers.ack.val ≤ now.val ∧ row2.incarnation.timers.ack.val < seq.FAR.val
             then ack_owed' = true ∧ ack_t' = seq.FAR
             else ack_owed' = row2.incarnation.ack_owed ∧ ack_t' = row2.incarnation.timers.ack) := by
          by_cases h : row2.incarnation.timers.ack.val ≤ now.val ∧ row2.incarnation.timers.ack.val < seq.FAR.val <;>
            simp [ack_owed', ack_t', h]
        have hpers_s :
            (if (row2.incarnation.timers.persist.val ≤ now.val ∧ row2.incarnation.timers.persist.val < seq.FAR.val) ∧
                (row2.send_buffer.len.val - (row2.send.next.val - row2.send.una.val) = 0 ∨
                 row2.send.next ≠ row2.send.una ∨
                 row2.incarnation.state = .SynSent ∨ row2.incarnation.state = .SynReceived)
             then persist_t' = seq.FAR
             else persist_t' = row2.incarnation.timers.persist) := by
          by_cases h : (row2.incarnation.timers.persist.val ≤ now.val ∧ row2.incarnation.timers.persist.val < seq.FAR.val) ∧
              (row2.send_buffer.len.val - (row2.send.next.val - row2.send.una.val) = 0 ∨
               row2.send.next ≠ row2.send.una ∨
               row2.incarnation.state = .SynSent ∨ row2.incarnation.state = .SynReceived)
          · rw [ite_eq_left h]; dsimp only [persist_t']; rw [ite_eq_left h]
          · rw [ite_eq_right h]; dsimp only [persist_t']; rw [ite_eq_right h]
        exact ⟨{ row2 with
            incarnation.ack_owed := ack_owed',
            incarnation.timers := { row2.incarnation.timers with ack := ack_t', persist := persist_t', wake := wake_t' } },
          rfl, fun h => absurd hw h.1, fun h => absurd h htw,
          fun _ => ⟨false, row1, rfl, (fun h => by cases h),
            (fun _ => ⟨row2, hrow2_spec, ack_owed', ack_t', persist_t', wake_t',
              hack_s, hpers_s, hwakev, rfl⟩)⟩⟩
  · have hwb : decide (row.incarnation.timers.wake.val ≤ now.val ∧ row.incarnation.timers.wake.val < seq.FAR.val) = false :=
      decide_eq_false hw
    simp only [hwb, Bool.false_eq_true, ↓reduceIte]
    by_cases htw : twDue
    · have htwt := htw_iff'.mpr htw
      simp only [htwt, ↓reduceIte]
      obtain ⟨row', hcl⟩ := hbody_tw htw
      exact ⟨row', hcl, fun h => absurd htw h.2, fun _ => hcl, fun h => absurd h.1 hw⟩
    · have htwf : tw_b = false := by
        cases h : tw_b with
        | false => rfl
        | true => exact absurd (htw_iff'.mp h) htw
      simp only [htwf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨row0, rfl, fun _ => rfl, fun h => absurd h htw, fun h => absurd h.1 hw⟩

/-- The normal tick tail cannot retain a reached persist timer with the send cursor away from UNA.
The premises are the exact persist branch and returned row of `output_tick_spec`. -/
theorem tick_tail_reached_persist_next_eq {B E : Type}
    (row after : conn.Conn B E) (now : U64) (ack : Bool) (ackAt persist wake : U64)
    (persistStep :
      if (row.incarnation.timers.persist.val ≤ now.val ∧ row.incarnation.timers.persist.val < seq.FAR.val) ∧
          (row.send_buffer.len.val - (row.send.next.val - row.send.una.val) = 0 ∨
           row.send.next ≠ row.send.una ∨ row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived)
      then persist = seq.FAR else persist = row.incarnation.timers.persist)
    (tail : after = { row with
      incarnation.ack_owed := ack
      incarnation.timers := { row.incarnation.timers with ack := ackAt, persist := persist, wake := wake } })
    (finite : after.timers.persist ≠ seq.FAR)
    (reached : after.timers.persist.val ≤ now.val) :
    after.send.next = after.send.una := by
  rw [tail] at finite reached ⊢
  change persist ≠ seq.FAR at finite
  change persist.val ≤ now.val at reached
  change row.send.next = row.send.una
  by_cases same : row.send.next = row.send.una
  · exact same
  · split at persistStep
    · exact (finite persistStep).elim
    · rename_i notCleared
      have bound := persist.hBounds
      have far := seq_FAR_nat
      have unequal : persist.val ≠ seq.FAR.val := fun equal => finite (UScalar.eq_of_val_eq equal)
      have below : persist.val < seq.FAR.val := by
        dsimp only [UScalar.max, UScalarTy.numBits] at bound
        omega
      apply False.elim
      apply notCleared
      rw [← persistStep]
      exact ⟨⟨reached, below⟩, Or.inr (Or.inl same)⟩

#print axioms tick_tail_reached_persist_next_eq

theorem tick_if_not_deferred_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (htick : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 →
      ∃ row1, output.Conn.tick bR bM eR eM row now = ok row1) :
    ((row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      tick_if_not_deferred bR bM eR eM row now = ok ((false, false, false), row)) ∧
    ((row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 →
      ∃ row1, output.Conn.tick bR bM eR eM row now = ok row1 ∧
        tick_if_not_deferred bR bM eR eM row now =
          ok ((row1.reports.pending, row1.retrans.negative_advice_owed,
            decide (row.incarnation.state = .SynReceived) && decide (row1.incarnation.state = .Listen)), row1)) := by
  have hval : (row.incarnation.cold_mask &&& conn.COLD_DEFERRED).val =
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := rfl
  constructor
  · intro hne
    unfold tick_if_not_deferred
    simp only [lift, bind_ok]
    have hne_u8 : row.incarnation.cold_mask &&& conn.COLD_DEFERRED ≠ 0#u8 := by
      intro h; apply hne; rw [← hval, h]; rfl
    simp [hne_u8]
  · intro hzero
    obtain ⟨row1, htick_eq⟩ := htick hzero
    refine ⟨row1, htick_eq, ?_⟩
    have hself : ∀ (r : conn.Conn B E) (x : conn.State), r.incarnation.state = x →
        ({ r with incarnation.state := x } : conn.Conn B E) = r := fun r x hx => by rw [← hx]
    unfold tick_if_not_deferred
    simp only [lift, bind_ok]
    have hzero_u8 : row.incarnation.cold_mask &&& conn.COLD_DEFERRED = 0#u8 :=
      UScalar.eq_of_val_eq (by simpa [hval] using hzero)
    simp only [hzero_u8, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rcases hst : row.incarnation.state <;> rcases hst1 : row1.incarnation.state <;>
      simp [hst, hst1, htick_eq, hself row _ hst, hself row1 _ hst1]

#print axioms tickEcnRelease_no_handoff
#print axioms tickEcnRelease_deferred_step
#print axioms tickEcnRelease_deferred
#print axioms output_tick_spec
#print axioms tick_if_not_deferred_spec

end TcpLayerTopTimersTickRto
