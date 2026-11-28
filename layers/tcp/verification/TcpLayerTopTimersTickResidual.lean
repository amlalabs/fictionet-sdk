import TcpLayerTopTimersTickRecordInputs
import TcpLayerTopTimersTickDeferredReceipt
import TcpLayerTopTimersPrepareCompose

/-! # Phase 4 (`TcpLayerTopTimersTickResidual`): discharge and formal audit of `TickRecordResidual` and `DeferredHostInputs`

Discharges every clause of `TcpLayerTopTimersTickRecordInputs.TickRecordResidual`
and `TcpLayerTopTimersTickDeferredReceipt.DeferredHostInputs` / `DeferredOriginFacts`
that follows from `TcpTopInvPlus` (`RowsInvPlus` + `NotBeforeInv` + `DueInv` +
`ClockInv`), isolates every genuinely missing invariant into minimal residuals with
formal counterexamples, and exports drop-in composers into
`TcpLayerTopTimersPrepareCompose.prepareStep_of_plus_inputs`.

## 1. Audit of `TcpLayerTopTimersTickRecordInputs.TickRecordResidual`

1. **`backoff_since_lt_far` (clock finiteness):**
   * **Non-ZWP (`rtoZwp r = false`) — 100% DISCHARGED (`rtoSince_lt_far_of_not_zwp`):**
     `rtoSince r = r.retrans.una_since`, and `RowsInv.slot_wf` + `ClockInv.row_now_le` +
     `effNow_val` give `r.retrans.una_since.val ≤ r.now.val ≤ s.clock.val ≤ (effNow s now).val < seq.FAR.val`
     on every `TickRtoBackoff r (effNow s now)`.
   * **ZWP (`rtoZwp r = true`) — UNGUARDED COUNTEREXAMPLE (`zwp_probe_since_far_counterexample`):**
     Both initial rows and rows after `alive.Conn.zwp_acked` have `r.retrans.probe_since = seq.FAR`
     with `rtoZwp r = true` and `TickRtoBackoff r clk` satisfied (`rtoSince r = seq.FAR`), and native
     `check_retrans_r1_r2` returns `ok (true, _)`. Guarded by `r.retrans.probe_since ≠ seq.FAR`
     in `rtoSince_lt_far_of_zwp`.
2. **`r2_idle_syn` and `r2_all_logs` (flight guard & unrestricted-log quantification):**
   * **Guarded `SynRetryMatches` — 100% DISCHARGED (`synRetryMatches_of_rowsInvPlus_rtoR2Hit`):**
     Under the missing guard `HasFourTuple r.state ∧ r.send.una.val < r.send.max.val`,
     `synRetryMatches_of_rowsInvPlus_flight` discharges `SynRetryMatches` unconditionally.
   * **Guarded selected-log `R2RetryMatches` (`r2RetryMatches_last_of_rowsInvPlus_guarded`):**
     Discharged on the actual incarnation `(cs (slotRecordId i r)).getLast? = some inc` under
     `HasFourTuple r.state ∧ r.send.una.val < r.send.max.val` and the ZWP deferred probe sync.
   * **Unguarded `RtoR2Hit` counterexample (`rtoR2Hit_unguarded_idle_counterexample`):**
     An idle four-tuple row (`una = max`, `first_handoff = .None`, `una_since = 0`,
     `retransmissions = 4 > R1`, `r2_ms = 1000`, `clk = 2000`) satisfies `RtoR2Hit r clk` and
     `¬ (HasFourTuple r.state ∧ r.send.una.val < r.send.max.val)` while `ordinaryRtoStallSince = none`
     and `rtoStallSince = none`, falsifying both `SynRetryMatches` and `R2RetryMatches`.
   * **Unrestricted-`l'` `R2RetryMatches` counterexample (`r2RetryMatches_not_implied_by_rowMatchesInc`):**
     Because `R2RetryMatches` quantifies over all logs `l'` satisfying only `RowMatchesInc` (which
     never constrains `retrans.retransmissions`), varying `retrans.retransmissions` preserves
     `RowMatchesInc` and `RtoR2Hit` while falsifying `R2RetryMatches`.
3. **`resent_range` — INDEPENDENCE COUNTEREXAMPLE (`timerResentRange_not_implied_by_rowRecords`):**
   `send_cold.timer_resent_end` is not read by `RowMatchesInc`, `RowRecords`, `ColdMaskSound`,
   or `TickRtoBackoff`; flipping `timer_resent_end` preserves all of them while falsifying `TimerResentRange`.
4. **`deferred_probe_none` — OVER-STRONG WITNESS (`deferred_probe_none_false_on_lowerDeferred_sent`):**
   A reachable `.lowerDeferred t y false` followed by `.sent` in `zeroWindowRegime = true` leaves
   `deferredRtoOrigin = some ⟨t, y, false, some t⟩` (so `.bind (·.probe) = some t ≠ none`) even
   though `rtoStallSince` matches `some probe_since.val`. `rtoStallSince_of_zwp_deferred_sync` and
   `TickRecordSoundResidual` relax `deferred_probe_none` to `p = none ∨ (probe_since ≠ FAR ∧ p = some probe_since.val)`.
5. **`deferred_syn_sync`:** genuine residual (both conjuncts on `deferredRtoOrigin` during `una < max`
   are unpinned by `RowMatchesInc` and `RowRecovery`).

## 2. Audit of `TcpLayerTopTimersTickDeferredReceipt.DeferredHostInputs` / `DeferredOriginFacts`

1. **`RowRecovery row inc` — 100% DISCHARGED (`RowsInvPlus.recovery`).**
2. **`origin_shape` base — DISCHARGED (`deferred_origin_shape_base_of_rowsInvPlus`):**
   `RowRecovery.handoff_sync` discharges `∃ o, deferredRtoOrigin = some o ∧ o.seq = UInt32.ofNat row.send.una.val ∧ o.time = row.retrans.una_since.val`;
   `RowsInv.slot_wf` + `ClockInv.row_now_le` discharge `row.retrans.una_since.val < seq.FAR.val`
   whenever `s.clock.val < seq.FAR.val`.
3. **Genuinely missing from `TcpTopInvPlus` (`DeferredOriginResidual`):**
   * `unheld_deferred` (note: newly landed `DueInv` proves progress/arming lower bounds, not the
     converse `retrans.first_handoff = .Deferred`; witness `unheld_deferred_not_implied_by_records`).
   * `origin_syn_probe` (`o.syn` and `o.probe` on `deferredRtoOrigin`) and `deferred_syn_prefix`
     (witness `origin_syn_probe_not_implied_by_handoff_sync`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus (RowRecords RowsInvPlus RecordsInv)
open TcpLayerTopTimersChosen (effNow effNow_val)
open TcpLayerTopTimersOfferRow (DueOfferReceipt IdleRestartReceipt)
open TcpLayerTopTimersOfferRowInputs (OfferRowResidual dueOffer_of_tick_inputs)
open TcpLayerTopTimersTickRto (rtoExpiryCount)
open TcpLayerTopTimersTickRtoShape (TickRtoBackoff RtoR2Hit)
open TcpLayerTopTimersTickRtoCond (rtoSyn rtoZwp rtoSince)
open TcpLayerTopTimersTickReturnListenStep (SynRetryMatches)
open TcpLayerTopTimersTickCloseR2 (R2RetryMatches)
open TcpLayerTopTimersTickRtoOk (TickRecordInputs TimerResentRange BackoffRetry
  TickDeferredReceipt SelectedTickReceipt TickHeldDeferred DeferredDeadlineDue)
open TcpLayerTopTimersTickRecordInputs
open TcpLayerTopTimersTickDeferredReceipt
open TcpLayerTopTimersRowEmit (RowEmitInputs)
open TcpLayerTopTimersPrepareCompose (prepareStep_of_live_inputs phaseFourTimers_of_live_inputs
  prepareStep_of_plus_inputs phaseFourTimers_of_plus_inputs)
open TcpLayerTopPhases (PrepareStep)
open TcpLayerTopAssembly (Phase4Timers)

set_option autoImplicit false

namespace TcpLayerTopTimersTickResidual

/-! ## Concrete `conn.Conn Unit Unit` builder for counterexample witnesses -/

section ConcreteWitnessHelpers

private def sampleCongestion : congestion.Congestion :=
  { cwnd := 1460#u64
    ssthresh := seq.FAR
    mss := conn.DEFAULT_MSS_V4
    duplicate_acks := 0#u64
    recovery := congestion.Recovery.None
    round_end := seq.CYCLE
    recover := seq.CYCLE
    repair := congestion.Repair.Partial }

private def sampleRtt : fictionet_core.rtt.Tcp :=
  { estimate := none
    rto := 1000#u128
    backoffs := 0#u8
    short_syn_timeout := false }

private def sampleConn
    (st : conn.State) (iss una max window : U64)
    (probeSince unaSince retTimer wakeTimer : U64)
    (retransCount : U8) (probeAns : conn.Answered)
    (firstHandoff : conn.FirstHandoff) (r2Ms : U64) : conn.Conn Unit Unit :=
  { incarnation :=
      { state := st
        ack_owed := false
        idle := conn.Idle.Off
        resend := conn.Resend.No
        keep_alive_owed := conn.KeepAlive.No
        ts_recent := 0#u32
        cold_mask := 0#u8
        has_rx_ack_window := false
        last_rx_ack_window := 0#u16
        last_ack_sent := seq.CYCLE
        last_send := 0#u64
        ends := conn.NO_ENDS
        tx_base_sum := 0#u64
        tx_max_len := 0#usize
        agreed :=
          { send_mss := conn.DEFAULT_MSS_V4
            receive_mss := conn.MSS_V4
            send_shift := 0#u8
            receive_shift := 0#u8
            stamps := conn.Stamps.Off
            scaling := conn.Scaling.Off
            sack := conn.Sack.Off
            ecn := conn.Ecn.Off }
        timers := { conn.Timers.NONE with retransmit := retTimer, wake := wakeTimer }
        send :=
          { conn.Sending.EMPTY with
            iss := iss
            una := una
            next := max
            max := max
            window := window }
        recv := conn.Receiving.EMPTY
        congestion := sampleCongestion
        rtt := sampleRtt
        rtt_config := fictionet_core.rtt.TcpConfig.DEFAULT
        opened := conn.Opened.Active
        isn := conn.Isn.Seated
        probes_unanswered := 0#u8
        probe_answered := probeAns
        last_heard := 0#u64
        keep_alive_from := 0#u64
        outstanding_since := 0#u64
        keep_alive_at := seq.FAR
        user_timeout_at := seq.FAR
        soft_error := none
        retrans :=
          { conn.RetransLimits.DEFAULT with
            una_since := unaSince
            probe_since := probeSince
            retransmissions := retransCount
            first_handoff := firstHandoff }
        karn := conn.KarnRtt.OFF
        challenge := conn.ChallengeLimit.DEFAULT
        ecn := conn.EcnState.OFF
        send_cold := conn.SendCold.EMPTY
        recv_cold := conn.RecvCold.EMPTY
        cc := conn.Cc.DEFAULT
        tw_at_far := false }
    settings := { conn.Settings.DEFAULT with r2_ms := r2Ms }
    owes := false
    changed := false
    now := 0#u64
    bound := conn.Bound.Any
    reset := conn.Reset.None
    generation := 1#u64
    reports := conn.Reports.EMPTY
    reopen := conn.ReopenState.NONE
    sacked := { rows := (), len := 0#usize, dropped := 0#u64 }
    send_buffer := { storage := (), start := 0#usize, len := 0#usize }
    recv_buffer := { storage := (), start := 0#usize, len := 0#usize }
    early := { rows := (), len := 0#usize, dropped := 0#u64 } }

private theorem u64_lt_far_iff (u : U64) : u.val < seq.FAR.val ↔ u ≠ seq.FAR := by
  constructor
  · intro hlt heq; rw [heq] at hlt; exact Nat.lt_irrefl _ hlt
  · intro hne
    have hbd := u.hBounds
    have hne' : u.val ≠ seq.FAR.val := fun h => hne (UScalar.eq_of_val_eq h)
    rw [TcpLayerTopTimersTickRow.seq_FAR_nat] at hne' ⊢
    dsimp only [UScalar.max, UScalarTy.numBits] at hbd
    omega

end ConcreteWitnessHelpers

/-! ## Section 1: Discharges, guarded theorems, and audit of `TickRecordResidual` -/

section TickRecordSection

private theorem una_since_le_now_of_rowsInv {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (rows : RowsInv mem laws config key s cs l)
    {i : Usize} {r : conn.Conn Bf Rn} (slot : SlotSome mem s i r)
    (four : HasFourTuple r.state) :
    r.retrans.una_since.val ≤ r.now.val := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hft⟩ := rows.slot_wf i r slot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, huna_le, -⟩ := hft four
  exact huna_le

/-- **Unconditional non-ZWP discharge (open-window / SYN side at finite host clock):**
whenever `rtoZwp r = false` and `s.clock.val < seq.FAR.val`, `RowsInv.slot_wf` and
`ClockInv.row_now_le` bound `(rtoSince r).val = r.retrans.una_since.val < seq.FAR.val`. -/
theorem rtoSince_lt_far_of_not_zwp {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopRel mem laws config key s l h)
    (rows : RowsInv mem laws config key s cs l)
    {i : Usize} {r : conn.Conn Bf Rn} (slot : SlotSome mem s i r)
    (four : HasFourTuple r.state)
    (hclk : s.clock.val < seq.FAR.val)
    (hzwp : rtoZwp r = false) :
    (rtoSince r).val < seq.FAR.val := by
  have huna_le := una_since_le_now_of_rowsInv rows slot four
  have hnow_le : r.now.val ≤ s.clock.val := rel.clock_inv.row_now_le i r slot
  have hsince : rtoSince r = r.retrans.una_since := by
    unfold rtoSince; rw [hzwp]; rfl
  rw [hsince]
  omega

/-- Corollary discharging `TickRecordResidual.backoff_since_lt_far` unconditionally
whenever `rtoZwp r = false` and `s.clock.val < seq.FAR.val`. -/
theorem backoff_since_lt_far_of_not_zwp {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopRel mem laws config key s l h)
    (rows : RowsInv mem laws config key s cs l)
    {i : Usize} {r : conn.Conn Bf Rn} (slot : SlotSome mem s i r)
    (now : U64) (branch : TickRtoBackoff r (effNow s now))
    (hclk : s.clock.val < seq.FAR.val)
    (hzwp : rtoZwp r = false) :
    (rtoSince r).val < seq.FAR.val :=
  rtoSince_lt_far_of_not_zwp rel rows slot
    (hasFourTuple_of_wake_lt_far rows slot branch.2.1.2) hclk hzwp

/-- **Guarded ZWP clock-finiteness discharge:** when `rtoZwp r = true` and `probe_since ≠ seq.FAR`,
`(rtoSince r).val < seq.FAR.val`. -/
theorem rtoSince_lt_far_of_zwp {Bf Rn : Type} {r : conn.Conn Bf Rn}
    (hzwp : rtoZwp r = true) (hprobe : r.retrans.probe_since ≠ seq.FAR) :
    (rtoSince r).val < seq.FAR.val := by
  have hsince : rtoSince r = r.retrans.probe_since := by
    unfold rtoSince; rw [hzwp]; rfl
  rw [hsince]
  exact (u64_lt_far_iff _).mpr hprobe

/-- **Relaxed ZWP `rtoStallSince` readback:** works both when `deferred.bind (·.probe) = none`
and when a ZWP was `.lowerDeferred` and then `.sent` (`deferred.bind (·.probe) = some probe_since.val`
with `probe_since ≠ seq.FAR`). -/
theorem rtoStallSince_of_zwp_deferred_sync {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc lwB lwE l nm r inc)
    (rec : RowRecovery r inc)
    (four : HasFourTuple r.state)
    (issUna : r.send.iss.val ≤ r.send.una.val)
    (outstanding : r.send.una.val < r.send.max.val)
    (unaFinite : rtoZwp r = false → r.retrans.una_since ≠ seq.FAR)
    (defProbe : rtoZwp r = true →
      let p := ((deferredRtoOrigin inc.agreed (entries inc.log)).filter
        (fun o => o.seq == UInt32.ofNat r.send.una.val)).bind (·.probe)
      p = none ∨ (r.retrans.probe_since ≠ seq.FAR ∧ p = some r.retrans.probe_since.val)) :
    rtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat r.send.una.val) =
      if rtoSince r = seq.FAR then none else some (rtoSince r).val := by
  cases hzwp : rtoZwp r with
  | false =>
    rw [rtoStallSince_of_not_zwp hrm rec four issUna outstanding hzwp]
    have hne : rtoSince r ≠ seq.FAR := by
      unfold rtoSince; rw [hzwp]; exact unaFinite hzwp
    simp [hne]
  | true =>
    rcases defProbe hzwp with hnone | ⟨hpNe, hsome⟩
    · exact rtoStallSince_of_rowRecovery hrm rec four issUna outstanding
        (fun hf => by rw [hzwp] at hf; cases hf) (fun _ => hnone)
    · have noTw : r.state ≠ .TimeWait := fun tw => by
        rw [hrm.tw_una_max tw] at outstanding
        exact Nat.lt_irrefl _ outstanding
      have hreg : zeroWindowRegime inc.agreed (proj (entries inc.log)) = true :=
        (zeroWindowRegime_eq_rtoZwp hrm four noTw issUna outstanding).trans hzwp
      unfold rtoStallSince rtoProbeSince rtoSince
      rw [hreg, hzwp]
      simp only [↓reduceIte, hsome, Option.some_or, hpNe]

/-- **Guarded `SynRetryMatches` discharge:** once `HasFourTuple r.state ∧ r.send.una.val < r.send.max.val`
holds on `RtoR2Hit`, `SynRetryMatches` follows unconditionally from `RowsInvPlus`. -/
theorem synRetryMatches_of_rowsInvPlus_rtoR2Hit {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {r : conn.Conn Bf Rn}
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (slot : SlotSome mem s i r)
    (hguard : HasFourTuple r.state ∧ r.send.una.val < r.send.max.val) :
    SynRetryMatches (cs := cs) i r :=
  synRetryMatches_of_rowsInvPlus_flight rowsPlus slot hguard.1 hguard.2

/-- **Guarded selected-incarnation `R2RetryMatches` discharge:** strengthens
`r2RetryMatches_last_of_rowsInvPlus` to accept the relaxed `defProbe` sync. -/
theorem r2RetryMatches_last_of_rowsInvPlus_guarded {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {r : conn.Conn Bf Rn} {clk : U64}
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (slot : SlotSome mem s i r)
    (four : HasFourTuple r.state)
    (flight : r.send.una.val < r.send.max.val)
    (hit : RtoR2Hit r clk)
    (defProbe : ∀ inc, (cs (slotRecordId i r)).getLast? = some inc → rtoZwp r = true →
      let p := ((deferredRtoOrigin inc.agreed (entries inc.log)).filter
        (fun o => o.seq == UInt32.ofNat r.send.una.val)).bind (·.probe)
      p = none ∨ (r.retrans.probe_since ≠ seq.FAR ∧ p = some r.retrans.probe_since.val)) :
    ∀ inc, (cs (slotRecordId i r)).getLast? = some inc →
      let pos := UInt32.ofNat r.send.una.val
      (rtoStallSince inc.agreed (entries inc.log) pos =
          some (if r.send.una ≠ r.send.iss ∧ r.send.window = 0#u64
            then r.retrans.probe_since.val else r.retrans.una_since.val)) ∧
        (rtoExpiryCount r).val =
          min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired clk.val]) pos) U8.max := by
  intro inc last
  obtain ⟨issUna, _, flightLe, rmi⟩ := rowMatchesInc_of_last rowsPlus.rows slot four last
  have hrec : RowRecovery r inc := rowsPlus.recovery slot last
  have hsince_lt : (rtoSince r).val < seq.FAR.val := hit.1
  have hsince_ne : rtoSince r ≠ seq.FAR := fun heq => by
    rw [heq] at hsince_lt
    exact Nat.lt_irrefl _ hsince_lt
  have huna_ne : rtoZwp r = false → r.retrans.una_since ≠ seq.FAR := by
    intro hz
    have h0 : rtoSince r = r.retrans.una_since := by unfold rtoSince; rw [hz]; rfl
    exact h0 ▸ hsince_ne
  have hstall := rtoStallSince_of_zwp_deferred_sync rmi hrec four issUna flight huna_ne (defProbe inc last)
  have hcnt := rtoExpiryCount_after_timeout clk rmi hrec four issUna flight flightLe hstall
  rw [ite_eq_right hsince_ne] at hstall
  refine ⟨?_, hcnt⟩
  rw [hstall]
  apply congrArg some
  unfold rtoSince
  by_cases hs : r.send.una = r.send.iss <;> by_cases hw : r.send.window = 0#u64 <;>
    simp [rtoZwp, rtoSyn, hs, hw]

/-- Minimized `TickRecordResidual` at `effNow s now` for `TcpLayerTopTimersPrepareCompose.prepareStep_of_plus_inputs`:
non-ZWP `backoff_since_lt_far` is discharged unconditionally, `r2_idle_syn` is replaced by the
flight guard `HasFourTuple ∧ una < max` (`SynRetryMatches` is then discharged unconditionally), and
only the genuinely unproved gaps remain. -/
structure TickRecordAuditResidual {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (cs : Nat → List (Inc Msg)) (i : Usize) (r : conn.Conn Bf Rn) (clk : U64) : Prop where
  resent_range : TickRtoBackoff r clk → ∀ init inc, cs (slotRecordId i r) = init ++ [inc] →
    TimerResentRange r inc
  zwp_probe_since_ne_far : TickRtoBackoff r clk → rtoZwp r = true → r.retrans.probe_since ≠ seq.FAR
  non_zwp_una_since_ne_far : TickRtoBackoff r clk → rtoZwp r = false → r.retrans.una_since ≠ seq.FAR
  deferred_probe_none : TickRtoBackoff r clk → ∀ init inc, cs (slotRecordId i r) = init ++ [inc] →
    rtoZwp r = true →
    (((deferredRtoOrigin inc.agreed (entries inc.log)).filter
      (fun o => o.seq == UInt32.ofNat r.send.una.val)).bind (·.probe)) = none
  deferred_syn_sync : TickRtoBackoff r clk → ∀ init inc, cs (slotRecordId i r) = init ++ [inc] →
    ((deferredRtoOrigin inc.agreed (entries inc.log)).any (·.syn) = true →
      r.send.una = r.send.iss) ∧
    (r.send.una = r.send.iss → ∀ pre, pre <+: entries inc.log →
      earliestOutstanding inc.agreed (proj pre) = none →
      ∀ origin, deferredRtoOrigin inc.agreed pre = some origin → origin.syn = true)
  r2_guarded : RtoR2Hit r clk → HasFourTuple r.state ∧ r.send.una.val < r.send.max.val
  r2_all_logs : RtoR2Hit r clk → ∀ l', R2RetryMatches laws l' i r clk

/-- Convert `TickRecordAuditResidual` at `effNow s now` into the verbatim `TickRecordResidual`
accepted by `TcpLayerTopTimersPrepareCompose.prepareStep_of_plus_inputs`. -/
theorem tickRecordResidual_of_audit {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {cs : Nat → List (Inc Msg)}
    (now : U64) {s : Tcp M Bf Rn Rw Ow} {i : Usize} {r : conn.Conn Bf Rn}
    (audit : TickRecordAuditResidual laws cs i r (effNow s now)) :
    TickRecordResidual laws cs i r (effNow s now) where
  resent_range := audit.resent_range
  backoff_since_lt_far := fun branch => by
    cases hzwp : rtoZwp r with
    | false =>
      have hs : rtoSince r = r.retrans.una_since := by unfold rtoSince; rw [hzwp]; rfl
      rw [hs]
      exact (u64_lt_far_iff _).mpr (audit.non_zwp_una_since_ne_far branch hzwp)
    | true => exact rtoSince_lt_far_of_zwp hzwp (audit.zwp_probe_since_ne_far branch hzwp)
  deferred_probe_none := audit.deferred_probe_none
  deferred_syn_sync := audit.deferred_syn_sync
  r2_idle_syn := fun hit hnot => absurd (audit.r2_guarded hit) hnot
  r2_all_logs := audit.r2_all_logs

/-- Constructor for `TickRecordAuditResidual` at any finite host clock `s.clock.val < seq.FAR.val`,
discharging `non_zwp_una_since_ne_far` automatically from `RowsInv.slot_wf` + `ClockInv.row_now_le`. -/
theorem tickRecordAuditResidual_of_finiteClock {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) {i : Usize} {r : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (rows : RowsInv mem laws config key s cs l)
    (slot : SlotSome mem s i r)
    (hclk : s.clock.val < seq.FAR.val)
    (resent : TickRtoBackoff r (effNow s now) → ∀ init inc, cs (slotRecordId i r) = init ++ [inc] →
      TimerResentRange r inc)
    (zwpProbe : TickRtoBackoff r (effNow s now) → rtoZwp r = true → r.retrans.probe_since ≠ seq.FAR)
    (defProbe : TickRtoBackoff r (effNow s now) → ∀ init inc, cs (slotRecordId i r) = init ++ [inc] →
      rtoZwp r = true →
      (((deferredRtoOrigin inc.agreed (entries inc.log)).filter
        (fun o => o.seq == UInt32.ofNat r.send.una.val)).bind (·.probe)) = none)
    (defSyn : TickRtoBackoff r (effNow s now) → ∀ init inc, cs (slotRecordId i r) = init ++ [inc] →
      ((deferredRtoOrigin inc.agreed (entries inc.log)).any (·.syn) = true →
        r.send.una = r.send.iss) ∧
      (r.send.una = r.send.iss → ∀ pre, pre <+: entries inc.log →
        earliestOutstanding inc.agreed (proj pre) = none →
        ∀ origin, deferredRtoOrigin inc.agreed pre = some origin → origin.syn = true))
    (r2Guarded : RtoR2Hit r (effNow s now) → HasFourTuple r.state ∧ r.send.una.val < r.send.max.val)
    (r2Logs : RtoR2Hit r (effNow s now) → ∀ l', R2RetryMatches laws l' i r (effNow s now)) :
    TickRecordAuditResidual laws cs i r (effNow s now) where
  resent_range := resent
  zwp_probe_since_ne_far := zwpProbe
  non_zwp_una_since_ne_far := fun branch hzwp =>
    (u64_lt_far_iff _).mp (by
      have hlt := backoff_since_lt_far_of_not_zwp rel rows slot now branch hclk hzwp
      have hs : rtoSince r = r.retrans.una_since := by unfold rtoSince; rw [hzwp]; rfl
      rwa [hs] at hlt)
  deferred_probe_none := defProbe
  deferred_syn_sync := defSyn
  r2_guarded := r2Guarded
  r2_all_logs := r2Logs

/-- Sound repaired residual relaxing `deferred_probe_none` to allow deferred-then-sent ZWP probes
(`p = none ∨ (probe_since ≠ FAR ∧ p = some probe_since.val)`). -/
structure TickRecordSoundResidual {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (cs : Nat → List (Inc Msg)) (i : Usize) (r : conn.Conn Bf Rn) (clk : U64) : Prop where
  resent_range : TickRtoBackoff r clk → ∀ init inc, cs (slotRecordId i r) = init ++ [inc] →
    TimerResentRange r inc
  zwp_probe_since_ne_far : TickRtoBackoff r clk → rtoZwp r = true → r.retrans.probe_since ≠ seq.FAR
  non_zwp_una_since_ne_far : TickRtoBackoff r clk → rtoZwp r = false → r.retrans.una_since ≠ seq.FAR
  deferred_probe_sync : TickRtoBackoff r clk → ∀ init inc, cs (slotRecordId i r) = init ++ [inc] →
    rtoZwp r = true →
    let p := ((deferredRtoOrigin inc.agreed (entries inc.log)).filter
      (fun o => o.seq == UInt32.ofNat r.send.una.val)).bind (·.probe)
    p = none ∨ (r.retrans.probe_since ≠ seq.FAR ∧ p = some r.retrans.probe_since.val)
  deferred_syn_sync : TickRtoBackoff r clk → ∀ init inc, cs (slotRecordId i r) = init ++ [inc] →
    ((deferredRtoOrigin inc.agreed (entries inc.log)).any (·.syn) = true →
      r.send.una = r.send.iss) ∧
    (r.send.una = r.send.iss → ∀ pre, pre <+: entries inc.log →
      earliestOutstanding inc.agreed (proj pre) = none →
      ∀ origin, deferredRtoOrigin inc.agreed pre = some origin → origin.syn = true)
  r2_guarded : RtoR2Hit r clk → HasFourTuple r.state ∧ r.send.una.val < r.send.max.val
  r2_all_logs : RtoR2Hit r clk → ∀ l', R2RetryMatches laws l' i r clk

/-- Direct `TickRecordInputs` builder from `RowsInvPlus` and `TickRecordSoundResidual`
at `effNow s now`. -/
theorem tickRecordInputs_of_sound_residual {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) {i : Usize} {r : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (slot : SlotSome mem s i r)
    (res : TickRecordSoundResidual laws cs i r (effNow s now)) :
    TickRecordInputs laws config key cs i r (effNow s now) := by
  refine ⟨?_, ?_, ecnRelease_no_rto_of_rowsInvPlus rowsPlus slot⟩
  · intro branch init inc hcs
    have last : (cs (slotRecordId i r)).getLast? = some inc := by simp [hcs]
    have four := hasFourTuple_of_wake_lt_far rowsPlus.rows slot branch.2.1.2
    have flight : r.send.una.val < r.send.max.val := branch.2.2.2.2.1
    obtain ⟨issUna, _, flightLe, rmi⟩ := rowMatchesInc_of_last rowsPlus.rows slot four last
    have hrec : RowRecovery r inc := rowsPlus.recovery slot last
    have hsince_lt : (rtoSince r).val < seq.FAR.val := by
      cases hzwp : rtoZwp r with
      | false =>
        have hs : rtoSince r = r.retrans.una_since := by unfold rtoSince; rw [hzwp]; rfl
        rw [hs]
        exact (u64_lt_far_iff _).mpr (res.non_zwp_una_since_ne_far branch hzwp)
      | true => exact rtoSince_lt_far_of_zwp hzwp (res.zwp_probe_since_ne_far branch hzwp)
    have hsince_ne : rtoSince r ≠ seq.FAR := fun heq => by
      rw [heq] at hsince_lt
      exact Nat.lt_irrefl _ hsince_lt
    have huna_ne : rtoZwp r = false → r.retrans.una_since ≠ seq.FAR := by
      intro hz
      have h0 : rtoSince r = r.retrans.una_since := by unfold rtoSince; rw [hz]; rfl
      exact h0 ▸ hsince_ne
    have hstall := rtoStallSince_of_zwp_deferred_sync rmi hrec four issUna flight huna_ne
      (res.deferred_probe_sync branch init inc hcs)
    have hcnt := rtoExpiryCount_after_timeout (effNow s now) rmi hrec four issUna flight flightLe hstall
    rw [ite_eq_right hsince_ne] at hstall
    obtain ⟨hsyn1, hsyn2⟩ := res.deferred_syn_sync branch init inc hcs
    exact ⟨res.resent_range branch init inc hcs,
      hcnt, hsince_lt, hstall, hsyn1, hsyn2,
      smss_le_smssCap_of_rowsInvPlus rel reads rowsPlus slot four flight last⟩
  · intro hit
    exact ⟨synRetryMatches_of_rowsInvPlus_rtoR2Hit rowsPlus slot (res.r2_guarded hit),
      res.r2_all_logs hit⟩

end TickRecordSection

/-! ## Section 2: Formal counterexamples for `TickRecordResidual` (`zwp_probe_since`, unguarded `RtoR2Hit`, `resent_range`, `deferred_probe_none`) -/

section TickRecordCounterexamples

/-- **ZWP `probe_since = FAR` formal counterexample:** on a zero-window-probe row where `alive.Conn.zwp_acked`
cleared `probe_since := seq.FAR` and set `probe_answered := .Yes`, `TickRtoBackoff row clk`
holds (`r.timers.retransmit ≤ clk < seq.FAR` and `r.send.una < r.send.max`), yet
`rtoSince row = seq.FAR` falsifies `TickRecordResidual.backoff_since_lt_far`.
Moreover, native `arrive.Conn.check_retrans_r1_r2` succeeds with `true`. -/
theorem zwp_probe_since_far_counterexample
    {B E : Type} (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) :
    ∃ (row : conn.Conn Unit Unit) (clk : U64),
      HasFourTuple row.state ∧
      row.send.una.val < row.send.max.val ∧
      rtoZwp row = true ∧
      row.retrans.probe_since = seq.FAR ∧
      row.probe_answered = conn.Answered.Yes ∧
      TickRtoBackoff row clk ∧
      ¬ ((rtoSince row).val < seq.FAR.val) ∧
      ∀ (r0 : conn.Conn B E),
        r0.incarnation.send = row.incarnation.send →
        r0.incarnation.retrans = row.incarnation.retrans →
        r0.incarnation.probe_answered = row.incarnation.probe_answered →
        arrive.Conn.check_retrans_r1_r2 bR bM eR eM r0 clk = ok (true, r0) := by
  let row := sampleConn conn.State.Established 100#u64 101#u64 102#u64 0#u64
    seq.FAR 50#u64 200#u64 200#u64 0#u8 conn.Answered.Yes conn.FirstHandoff.None 60000#u64
  refine ⟨row, 200#u64, trivial, by decide, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · refine ⟨?_, ?_, ?_, ?_, by decide, ?_⟩
    · intro h; cases h.1
    · refine ⟨by decide, ?_⟩
      change (200#u64).val < seq.FAR.val
      rw [TcpLayerTopTimersTickRow.seq_FAR_nat]
      decide
    · refine ⟨fun h => Nat.lt_irrefl _ h.2, ?_⟩
      intro h
      simp [TcpLayerTopTimersTickRow.idleUtAtFar, row, sampleConn] at h
    · refine ⟨by decide, ?_⟩
      change (200#u64).val < seq.FAR.val
      rw [TcpLayerTopTimersTickRow.seq_FAR_nat]
      decide
    · intro hit
      have hlt := hit.1
      change row.retrans.probe_since.val < seq.FAR.val at hlt
      exact Nat.lt_irrefl _ hlt
  · intro hlt
    change row.retrans.probe_since.val < seq.FAR.val at hlt
    exact Nat.lt_irrefl _ hlt
  · intro r0 hsend hretrans hpa
    unfold arrive.Conn.check_retrans_r1_r2
    rw [hretrans]
    have hle : row.incarnation.retrans.retransmissions ≤ conn.R1_RETRANSMISSIONS := by decide
    simp [hle]

/-- **Unguarded `RtoR2Hit` formal counterexample:** an idle four-tuple row with
`send.una = send.max` and `first_handoff = .None` can satisfy `RtoR2Hit row clk` and
`¬ (HasFourTuple row.state ∧ row.send.una.val < row.send.max.val)` while the log has
`ordinaryRtoStallSince = none` and `rtoStallSince = none`, falsifying both
`SynRetryMatches` (`TickRecordResidual.r2_idle_syn`) and `R2RetryMatches`
(`TickRecordResidual.r2_all_logs`). -/
theorem rtoR2Hit_unguarded_idle_counterexample :
    ∃ (row : conn.Conn Unit Unit) (clk : U64) (a : Agreed) (tr : List (Entry Msg)),
      HasFourTuple row.state ∧
      row.send.una = row.send.max ∧
      row.retrans.first_handoff = conn.FirstHandoff.None ∧
      ¬ (HasFourTuple row.state ∧ row.send.una.val < row.send.max.val) ∧
      RtoR2Hit row clk ∧
      tr = [] ∧
      ordinaryRtoStallSince a tr (UInt32.ofNat row.send.una.val) ≠ some row.retrans.una_since.val ∧
      rtoStallSince a tr (UInt32.ofNat row.send.una.val) ≠
        some (if row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64
          then row.retrans.probe_since.val else row.retrans.una_since.val) := by
  let row := sampleConn conn.State.Established 100#u64 101#u64 101#u64 1000#u64
    seq.FAR 0#u64 2000#u64 2000#u64 4#u8 conn.Answered.No conn.FirstHandoff.None 1000#u64
  let a : Agreed := { sendMss := 1460, rcvShift := 0, sndShift := 0, tsOk := false }
  refine ⟨row, 2000#u64, a, [], trivial, rfl, rfl, ?_, ?_, rfl, ?_, ?_⟩
  · intro ⟨_, hlt⟩
    exact Nat.lt_irrefl _ hlt
  · dsimp only [RtoR2Hit, row, sampleConn]
    have hlt0 : (0#u64 : U64) < seq.FAR := by
      change (0#u64).val < seq.FAR.val
      rw [TcpLayerTopTimersTickRow.seq_FAR_nat]
      decide
    have hlt1000 : (1000#u64 : U64) < seq.FAR := by
      change (1000#u64).val < seq.FAR.val
      rw [TcpLayerTopTimersTickRow.seq_FAR_nat]
      decide
    have hcnt : (rtoExpiryCount row).val = 5 := by
      unfold rtoExpiryCount
      have hzwp : (decide (row.send.una ≠ row.send.iss) && decide (row.send.window = 0#u64)) = false := by decide
      have hpa : row.incarnation.probe_answered = conn.Answered.No := rfl
      have hs : row.retrans.una_since = 0#u64 := rfl
      have hr : row.retrans.retransmissions = 4#u8 := rfl
      rw [hzwp]
      change (if (decide (row.retrans.una_since < seq.FAR) &&
          decide (¬ (false && match row.incarnation.probe_answered with | .Yes => true | .No => false) = true)) = true then
          core.num.U8.saturating_add row.retrans.retransmissions 1#u8
        else row.retrans.retransmissions).val = 5
      rw [hs, hpa, hr]
      have hpos : (0 : Nat) < seq.FAR.val := hlt0
      simp [hpos]
      have hsat : (core.num.U8.saturating_add 4#u8 1#u8).val = 5 := by
        rw [core.num.U8.saturating_add_val_eq]
        have hmax : UScalar.max UScalarTy.U8 = 255 := by simp only [UScalar.max, UScalarTy.numBits]; decide
        rw [hmax]
        have h4 : (4#u8 : U8).val = 4 := rfl
        have h1 : (1#u8 : U8).val = 1 := rfl
        omega
      rw [hsat]
    have hr1 : conn.R1_RETRANSMISSIONS.val = 3 := by
      unfold conn.R1_RETRANSMISSIONS; rfl
    refine ⟨hlt0, ?_, hlt1000, by decide, by decide⟩
    change conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val
    rw [hr1, hcnt]
    decide
  · simp [ordinaryRtoStallSince, deferredRtoOrigin, stalledSince, prefixes, prefixesAux]
  · simp [rtoStallSince, zeroWindowRegime, rtoProbeSince, ordinaryRtoStallSince,
      deferredRtoOrigin, stalledSince, probeTransmissions, prefixes, prefixesAux]

/-- **`R2RetryMatches` independence across unrestricted `l'`:**
`RowMatchesInc` and `RtoR2Hit` do not read `retrans.retransmissions` beyond `> R1`, so for
any row with `4#u8 ≤ r.retrans.retransmissions`, shifting `retrans.retransmissions` between
`4#u8` and `5#u8` preserves `RowMatchesInc` (and `RtoR2Hit`) while making at least one fail
`R2RetryMatches`. -/
theorem r2RetryMatches_not_implied_by_rowMatchesInc {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {l : List (CallsEv Msg)} {i : Usize}
    {r : conn.Conn Bf Rn} {inc : Inc Msg} {clk : U64}
    (_bounds : HasFourTuple r.state → RowBounds r)
    (hrm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r) r inc)
    (hr2 : RtoR2Hit r clk) :
    let r4 : conn.Conn Bf Rn := { r with incarnation.retrans.retransmissions := 4#u8 }
    let r5 : conn.Conn Bf Rn := { r with incarnation.retrans.retransmissions := 5#u8 }
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r4) r4 inc ∧
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r5) r5 inc ∧
    RtoR2Hit r4 clk ∧ RtoR2Hit r5 clk ∧
    (¬ R2RetryMatches laws l i r4 clk ∨ ¬ R2RetryMatches laws l i r5 clk) := by
  dsimp only
  let r4 : conn.Conn Bf Rn := { r with incarnation.retrans.retransmissions := 4#u8 }
  let r5 : conn.Conn Bf Rn := { r with incarnation.retrans.retransmissions := 5#u8 }
  have sameSlot : ∀ (x : conn.Conn Bf Rn),
      x.generation = r.generation → slotRecordId i x = slotRecordId i r := by
    intro x hg
    simp [slotRecordId, hg]
  have keepRmi : ∀ (k : U8),
      let rx : conn.Conn Bf Rn := { r with incarnation.retrans.retransmissions := k }
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i rx) rx inc := by
    intro k rx
    have hid : slotRecordId i rx = slotRecordId i r := sameSlot rx rfl
    rw [hid]
    have hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r) r inc := hrm
    have unch : ∀ p : Part, p ∉ ([] : List Part) → p.Same r rx := fun p _ => by
      cases p <;> dsimp only [Part.Same] <;> repeat (first | exact rfl | exact le_refl _ | apply And.intro)
    exact rowMatchesInc_row_step hrm0 [] unch fun f hf => by simp at hf
  have exp_eq : ∀ (k : U8),
      let rx : conn.Conn Bf Rn := { r with incarnation.retrans.retransmissions := k }
      rtoExpiryCount rx =
        if (decide ((if decide (r.send.una ≠ r.send.iss) && decide (r.send.window = 0#u64)
            then r.retrans.probe_since else r.retrans.una_since) < seq.FAR) &&
          decide (¬ ((decide (r.send.una ≠ r.send.iss) && decide (r.send.window = 0#u64)) &&
            match r.incarnation.probe_answered with | .Yes => true | .No => false) = true)) = true then
          core.num.U8.saturating_add k 1#u8
        else k := fun _ => by unfold rtoExpiryCount; rfl
  have exp_r :
      rtoExpiryCount r =
        if (decide ((if decide (r.send.una ≠ r.send.iss) && decide (r.send.window = 0#u64)
            then r.retrans.probe_since else r.retrans.una_since) < seq.FAR) &&
          decide (¬ ((decide (r.send.una ≠ r.send.iss) && decide (r.send.window = 0#u64)) &&
            match r.incarnation.probe_answered with | .Yes => true | .No => false) = true)) = true then
          core.num.U8.saturating_add r.retrans.retransmissions 1#u8
        else r.retrans.retransmissions := by unfold rtoExpiryCount; rfl
  have keepR2 : ∀ (k : U8), conn.R1_RETRANSMISSIONS.val < k.val →
      RtoR2Hit ({ r with incarnation.retrans.retransmissions := k } : conn.Conn Bf Rn) clk := by
    intro k hk
    obtain ⟨h1, h2, h3, h4, h5⟩ := hr2
    refine ⟨h1, ?_, h3, h4, h5⟩
    rw [exp_eq]
    rw [exp_r] at h2
    by_cases hcond :
        (decide ((if decide (r.send.una ≠ r.send.iss) && decide (r.send.window = 0#u64)
            then r.retrans.probe_since else r.retrans.una_since) < seq.FAR) &&
          decide (¬ ((decide (r.send.una ≠ r.send.iss) && decide (r.send.window = 0#u64)) &&
            match r.incarnation.probe_answered with | .Yes => true | .No => false) = true)) = true
    · simp only [hcond, ↓reduceIte] at h2 ⊢
      have hmin : (core.num.U8.saturating_add k 1#u8).val = min (k.val + 1) U8.max := by
        rw [core.num.U8.saturating_add_val_eq]
        simp only [U8.max, UScalar.max, U8.numBits, UScalarTy.numBits]
        have h1v : (1#u8 : U8).val = 1 := rfl
        omega
      rw [hmin]
      have hmax : U8.max = 255 := by simp only [U8.max, U8.numBits, UScalarTy.numBits]; decide
      have hk_le : k.val ≤ 255 := by have hb := k.hBounds; simp only [UScalarTy.numBits] at hb; omega
      have hr1 : conn.R1_RETRANSMISSIONS.val = 3 := by unfold conn.R1_RETRANSMISSIONS; rfl
      omega
    · have hf : (decide ((if decide (r.send.una ≠ r.send.iss) && decide (r.send.window = 0#u64)
            then r.retrans.probe_since else r.retrans.una_since) < seq.FAR) &&
          decide (¬ ((decide (r.send.una ≠ r.send.iss) && decide (r.send.window = 0#u64)) &&
            match r.incarnation.probe_answered with | .Yes => true | .No => false) = true)) = false :=
        Bool.eq_false_iff.mpr hcond
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
      exact hk
  have hmi4 := keepRmi 4#u8
  have hmi5 := keepRmi 5#u8
  refine ⟨hmi4, hmi5, keepR2 4#u8 (by unfold conn.R1_RETRANSMISSIONS; decide),
    keepR2 5#u8 (by unfold conn.R1_RETRANSMISSIONS; decide), ?_⟩
  by_contra hboth
  rw [not_or, not_not, not_not] at hboth
  have c4 := (hboth.1 inc hmi4).2
  have c5 := (hboth.2 inc hmi5).2
  change (rtoExpiryCount r4).val = _ at c4
  change (rtoExpiryCount r5).val = _ at c5
  have heq_rhs :
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired clk.val])
        (UInt32.ofNat r4.send.una.val)) U8.max =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired clk.val])
        (UInt32.ofNat r5.send.una.val)) U8.max := rfl
  have h4eq5 : (rtoExpiryCount r4).val = (rtoExpiryCount r5).val := by
    rw [c4, c5, heq_rhs]
  change (rtoExpiryCount { r with incarnation.retrans.retransmissions := 4#u8 }).val =
    (rtoExpiryCount { r with incarnation.retrans.retransmissions := 5#u8 }).val at h4eq5
  rw [exp_eq 4#u8, exp_eq 5#u8] at h4eq5
  by_cases hcond :
      (decide ((if decide (r.send.una ≠ r.send.iss) && decide (r.send.window = 0#u64)
          then r.retrans.probe_since else r.retrans.una_since) < seq.FAR) &&
        decide (¬ ((decide (r.send.una ≠ r.send.iss) && decide (r.send.window = 0#u64)) &&
          match r.incarnation.probe_answered with | .Yes => true | .No => false) = true)) = true
  · simp only [hcond, ↓reduceIte] at h4eq5
    rw [core.num.U8.saturating_add_val_eq, core.num.U8.saturating_add_val_eq] at h4eq5
    simp only [UScalar.max, UScalarTy.numBits] at h4eq5
    have v4 : (4#u8 : U8).val = 4 := rfl
    have v5 : (5#u8 : U8).val = 5 := rfl
    have v1 : (1#u8 : U8).val = 1 := rfl
    omega
  · have hf : (decide ((if decide (r.send.una ≠ r.send.iss) && decide (r.send.window = 0#u64)
          then r.retrans.probe_since else r.retrans.una_since) < seq.FAR) &&
        decide (¬ ((decide (r.send.una ≠ r.send.iss) && decide (r.send.window = 0#u64)) &&
          match r.incarnation.probe_answered with | .Yes => true | .No => false) = true)) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at h4eq5
    have v4 : (4#u8 : U8).val = 4 := rfl
    have v5 : (5#u8 : U8).val = 5 := rfl
    omega

/-- **`TimerResentRange` independence (`TickRecordResidual.resent_range`):**
neither `RowMatchesInc`, `RowRecords`, `ColdMaskSound`, nor `TickRtoBackoff` depends on
`send_cold.timer_resent_end`, so for any row with `r.send.una.val < r.send.max.val`, setting
`timer_resent_end := r.send.una` vs `r.send.max` keeps all of them while falsifying at least
one `TimerResentRange`. -/
theorem timerResentRange_not_implied_by_rowRecords {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg} {clk : U64}
    (_bounds : HasFourTuple r.state → RowBounds r)
    (hrm : RowMatchesInc lwB lwE l nm r inc)
    (hrec : RowRecords lwE r inc)
    (hcold : ColdMaskSound r)
    (hback : TickRtoBackoff r clk) :
    let rUna : conn.Conn Bf Rn := { r with incarnation.send_cold.timer_resent_end := r.send.una }
    let rMax : conn.Conn Bf Rn := { r with incarnation.send_cold.timer_resent_end := r.send.max }
    RowMatchesInc lwB lwE l nm rUna inc ∧ RowRecords lwE rUna inc ∧
      ColdMaskSound rUna ∧ TickRtoBackoff rUna clk ∧
    RowMatchesInc lwB lwE l nm rMax inc ∧ RowRecords lwE rMax inc ∧
      ColdMaskSound rMax ∧ TickRtoBackoff rMax clk ∧
    (¬ TimerResentRange rUna inc ∨ ¬ TimerResentRange rMax inc) := by
  dsimp only
  let rUna : conn.Conn Bf Rn := { r with incarnation.send_cold.timer_resent_end := r.send.una }
  let rMax : conn.Conn Bf Rn := { r with incarnation.send_cold.timer_resent_end := r.send.max }
  have keepAll : ∀ (v : U64),
      let rx : conn.Conn Bf Rn := { r with incarnation.send_cold.timer_resent_end := v }
      RowMatchesInc lwB lwE l nm rx inc ∧ RowRecords lwE rx inc ∧
        ColdMaskSound rx ∧ TickRtoBackoff rx clk := by
    intro v rx
    refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, hcold, hback⟩
    · have unch : ∀ p : Part, p ∉ ([] : List Part) → p.Same r rx := fun p _ => by
        cases p <;> dsimp only [Part.Same] <;> repeat (first | exact rfl | exact le_refl _ | apply And.intro)
      exact rowMatchesInc_row_step hrm [] unch fun f hf => by simp at hf
    · exact ⟨hrec.1.newreno_sync, hrec.1.limited_sync, hrec.1.retrans_origin_sync,
        hrec.1.rto_sync, hrec.1.handoff_sync, hrec.1.syn_resent_timeout,
        hrec.1.karn_before, hrec.1.rto_est_sync, hrec.1.last_send_sync, hrec.1.karn_after⟩
    · exact
        { ka_off_probes := hrec.2.1.ka_off_probes
          tw_probes_zero := hrec.2.1.tw_probes_zero
          ecn_off_quiet := hrec.2.1.ecn_off_quiet
          ecn_may_mark := hrec.2.1.ecn_may_mark
          tw_no_handoff := hrec.2.1.tw_no_handoff
          challenge_sync := hrec.2.1.challenge_sync
          syn_sent := fun hss => { hrec.2.1.syn_sent hss with }
          probe_sync := hrec.2.1.probe_sync
          crossing_taken := hrec.2.1.crossing_taken
          crossing_awaited := hrec.2.1.crossing_awaited
          unsent_wnd := hrec.2.1.unsent_wnd
          unsent_crossing := hrec.2.1.unsent_crossing
          awaited_syns := hrec.2.1.awaited_syns
          reopened_settled := hrec.2.1.reopened_settled
          fin_ack_owed := hrec.2.1.fin_ack_owed
          awaited_fresh := hrec.2.1.awaited_fresh
          synrecv_max := hrec.2.1.synrecv_max
          awaited_open := hrec.2.1.awaited_open
          awaited_quiet := hrec.2.1.awaited_quiet }
    · exact ⟨hrec.2.2.1.path_sync, hrec.2.2.1.mss_path, hrec.2.2.1.path_floor⟩
    · exact ⟨hrec.2.2.2.sack_board⟩
  obtain ⟨m1, rec1, c1, b1⟩ := keepAll r.send.una
  obtain ⟨m2, rec2, c2, b2⟩ := keepAll r.send.max
  refine ⟨m1, rec1, c1, b1, m2, rec2, c2, b2, ?_⟩
  by_contra hboth
  rw [not_or, not_not, not_not] at hboth
  have flight : r.send.una.val < r.send.max.val := hback.2.2.2.2.1
  have t1 := hboth.1 r.send.una.val (le_refl _) flight
  have t2 := hboth.2 r.send.una.val (le_refl _) flight
  change (timerResentPosition inc.agreed (entries inc.log) (UInt32.ofNat r.send.una.val)).2 =
    decide (r.send.una.val < r.send.una.val) at t1
  change (timerResentPosition inc.agreed (entries inc.log) (UInt32.ofNat r.send.una.val)).2 =
    decide (r.send.una.val < r.send.max.val) at t2
  rw [t1] at t2
  simp [flight] at t2

/-- **`deferred_probe_none` over-strong witness:** when a zero-window probe is first deferred
(`.lowerDeferred t y false` in `zeroWindowRegime = true`) and then emitted (`.sent x m` before
any ACK), `deferredRtoOrigin` keeps `.probe = some t ≠ none` while `rtoStallSince a tr y = some t`. -/
theorem deferred_probe_none_false_on_lowerDeferred_sent
    (a : Agreed) (tr0 : List (Entry Msg)) (t : Nat) (y : UInt32) (x : Tx) (m : SendMore)
    (hflight0 : earliestOutstanding a (proj tr0) = none)
    (horig0 : deferredRtoOrigin a tr0 = none)
    (hzw0 : zeroWindowRegime a (proj tr0) = true)
    (hzwAfter : zeroWindowRegime a (proj (tr0 ++ [.lowerDeferred t y false, .sent x m])) = true) :
    let tr := tr0 ++ [.lowerDeferred t y false, .sent x m]
    (((deferredRtoOrigin a tr).filter (fun o => o.seq == y)).bind (·.probe)) = some t ∧
    (((deferredRtoOrigin a tr).filter (fun o => o.seq == y)).bind (·.probe)) ≠ none ∧
    rtoStallSince a tr y = some t := by
  intro tr
  have htr : tr = (tr0 ++ [.lowerDeferred t y false]) ++ [.sent x m] := by simp [tr]
  have hd : deferredRtoOrigin a tr = some ⟨t, y, false, some t⟩ := by
    rw [htr, deferredRtoOrigin_snoc_sent,
      deferredRtoOrigin_snoc_lowerDeferred a tr0 t y false hflight0 horig0, hzw0]
    rfl
  have hbind : (((deferredRtoOrigin a tr).filter (fun o => o.seq == y)).bind (·.probe)) = some t := by
    rw [hd, Option.filter_some]
    simp
  refine ⟨hbind, by rw [hbind]; simp, ?_⟩
  unfold rtoStallSince rtoProbeSince
  rw [hzwAfter]
  dsimp only
  rw [hbind]
  rfl

end TickRecordCounterexamples

/-! ## Section 3: Discharges, minimal residual, and counterexamples for `DeferredHostInputs` / `DeferredOriginFacts` -/

section DeferredOriginSection

/-- **Minimal residual for `DeferredOriginFacts`:** strips out `RowRecovery` (100% discharged by
`RowsInvPlus.recovery`), the `o, deferredRtoOrigin = some o, o.seq, o.time` facts of `origin_shape`
(100% discharged by `RowRecovery.handoff_sync`), and `una_since.val < seq.FAR.val` whenever
`s.clock.val < seq.FAR.val` (discharged by `RowsInv.slot_wf` + `ClockInv.row_now_le`). -/
structure DeferredOriginResidual {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  unheld_deferred : HasFourTuple row.state → row.send.una = row.send.max →
    row.timers.retransmit ≠ seq.FAR → row.ecn.timer_hold = false →
    row.retrans.first_handoff = .Deferred
  origin_syn_probe : HasFourTuple row.state → row.send.una = row.send.max →
    row.retrans.first_handoff = .Deferred →
    ∀ o, deferredRtoOrigin inc.agreed (entries inc.log) = some o →
      o.syn = decide (row.send.una = row.send.iss) ∧
      o.probe = (if row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 then
        if row.retrans.probe_since = seq.FAR then none else some row.retrans.probe_since.val
        else none)
  una_since_lt_far : HasFourTuple row.state → row.send.una = row.send.max →
    row.retrans.first_handoff = .Deferred →
    row.retrans.una_since.val < seq.FAR.val
  deferred_syn_prefix : HasFourTuple row.state → row.send.una = row.send.iss →
    ∀ pre, pre <+: entries inc.log → earliestOutstanding inc.agreed (proj pre) = none →
      ∀ origin, deferredRtoOrigin inc.agreed pre = some origin → origin.syn = true

/-- **Base `origin_shape` discharge from `RowsInvPlus` + `ClockInv`:**
discharges `∃ o, deferredRtoOrigin = some o ∧ o.seq = ... ∧ o.time = ...` unconditionally,
and `una_since.val < seq.FAR.val` whenever `s.clock.val < seq.FAR.val`. -/
theorem deferred_origin_shape_base_of_rowsInvPlus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopRel mem laws config key s l h)
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (slot : SlotSome mem s i row)
    (last : (cs (slotRecordId i row)).getLast? = some inc)
    (four : HasFourTuple row.state)
    (una : row.send.una = row.send.max)
    (defH : row.retrans.first_handoff = .Deferred) :
    (∃ o, deferredRtoOrigin inc.agreed (entries inc.log) = some o ∧
      o.seq = UInt32.ofNat row.send.una.val ∧
      o.time = row.retrans.una_since.val) ∧
    (s.clock.val < seq.FAR.val → row.retrans.una_since.val < seq.FAR.val) := by
  obtain ⟨o, ho, hseq, htime, _⟩ := ((rowsPlus.recovery slot last).handoff_sync four una).1 defH
  refine ⟨⟨o, ho, hseq, htime⟩, fun hclk => ?_⟩
  have huna_le := una_since_le_now_of_rowsInv rowsPlus.rows slot four
  have hnow_le : row.now.val ≤ s.clock.val := rel.clock_inv.row_now_le i row slot
  omega

/-- Assemble `DeferredOriginFacts` from `RowsInvPlus` and `DeferredOriginResidual`. -/
theorem deferredOriginFacts_of_rowsInvPlus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopRel mem laws config key s l h)
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (slot : SlotSome mem s i row)
    (last : (cs (slotRecordId i row)).getLast? = some inc)
    (res : DeferredOriginResidual row inc) :
    DeferredOriginFacts row inc where
  unheld_deferred := res.unheld_deferred
  origin_shape := fun four una defH => by
    obtain ⟨⟨o, ho, hseq, htime⟩, _⟩ :=
      deferred_origin_shape_base_of_rowsInvPlus rel rowsPlus slot last four una defH
    obtain ⟨hsyn, hprobe⟩ := res.origin_syn_probe four una defH o ho
    exact ⟨o, ho, hseq, htime, hsyn, hprobe, res.una_since_lt_far four una defH⟩
  deferred_syn_prefix := res.deferred_syn_prefix

/-- Assemble `DeferredOriginFacts` without needing `una_since_lt_far` whenever `s.clock.val < seq.FAR.val`. -/
theorem deferredOriginFacts_of_finiteClock {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopRel mem laws config key s l h)
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (slot : SlotSome mem s i row)
    (last : (cs (slotRecordId i row)).getLast? = some inc)
    (hclk : s.clock.val < seq.FAR.val)
    (unheld : HasFourTuple row.state → row.send.una = row.send.max →
      row.timers.retransmit ≠ seq.FAR → row.ecn.timer_hold = false →
      row.retrans.first_handoff = .Deferred)
    (synProbe : HasFourTuple row.state → row.send.una = row.send.max →
      row.retrans.first_handoff = .Deferred →
      ∀ o, deferredRtoOrigin inc.agreed (entries inc.log) = some o →
        o.syn = decide (row.send.una = row.send.iss) ∧
        o.probe = (if row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 then
          if row.retrans.probe_since = seq.FAR then none else some row.retrans.probe_since.val
          else none))
    (synPrefix : HasFourTuple row.state → row.send.una = row.send.iss →
      ∀ pre, pre <+: entries inc.log → earliestOutstanding inc.agreed (proj pre) = none →
        ∀ origin, deferredRtoOrigin inc.agreed pre = some origin → origin.syn = true) :
    DeferredOriginFacts row inc :=
  deferredOriginFacts_of_rowsInvPlus rel rowsPlus slot last
    ⟨unheld, synProbe, fun four una defH =>
      (deferred_origin_shape_base_of_rowsInvPlus rel rowsPlus slot last four una defH).2 hclk,
      synPrefix⟩

/-- **Assemble `DeferredHostInputs` from `RowsInvPlus` (`RowRecovery` 100% discharged) +
`DeferredOriginResidual`.** -/
theorem deferredHostInputs_of_rowsInvPlus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {_h : List LayerEv}
    (rel : TcpTopRel mem laws config key s l _h)
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (res : ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
      DeferredOriginResidual row inc) :
    DeferredHostInputs mem s cs :=
  fun i row slot inc last =>
    ⟨rowsPlus.recovery slot last,
      deferredOriginFacts_of_rowsInvPlus rel rowsPlus slot last (res i row slot inc last)⟩

end DeferredOriginSection

section DeferredCounterexamples

/-- **Independence witness for `DeferredOriginFacts.unheld_deferred`:**
for any four-tuple non-`TimeWait` row with `una = max` and `timer_hold = false`, clearing
`first_handoff := .None` and arming `timers.retransmit := 1000#u64` (below `seq.FAR`) keeps
`RowMatchesInc`, `RowReads`, `RowPathCong`, `RowSackCong`, and `NotBeforeInv.rto_floor`
(as well as `RowRecovery` whenever `deferredRtoOrigin = none`), while `first_handoff = .None ≠ .Deferred`. -/
theorem unheld_deferred_not_implied_by_records {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (_bounds : HasFourTuple row.state → RowBounds row)
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hrec : RowRecovery row inc)
    (hreads : RowReads row inc)
    (hpath : RowPathCong row inc)
    (hsack : RowSackCong lwE row inc)
    (four : HasFourTuple row.state)
    (noTw : row.state ≠ .TimeWait)
    (unaMax : row.send.una = row.send.max)
    (noHold : row.ecn.timer_hold = false)
    (hrtoBound : row.rtt.rto.val ≤ 60000)
    (noDef : deferredRtoOrigin inc.agreed (entries inc.log) = none) :
    let retTime : U64 := UScalar.ofNatCore (seq.FAR.val - 1) (by
      have hb := seq.FAR.hBounds
      dsimp only [U64.max, UScalar.max, U64.numBits, UScalarTy.numBits] at hb ⊢
      rw [TcpLayerTopTimersTickRow.seq_FAR_nat] at hb ⊢
      omega)
    let row' : conn.Conn Bf Rn :=
      { row with
        incarnation.retrans.first_handoff := .None
        incarnation.timers.retransmit := retTime }
    HasFourTuple row'.state ∧
    row'.send.una = row'.send.max ∧
    row'.timers.retransmit ≠ seq.FAR ∧
    row'.ecn.timer_hold = false ∧
    RowMatchesInc lwB lwE l nm row' inc ∧
    RowRecovery row' inc ∧
    RowReads row' inc ∧
    RowPathCong row' inc ∧
    RowSackCong lwE row' inc ∧
    (row'.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ row'.now.val ∧
        min (t_arm + max 1000 row'.rtt.rto.val) seq.FAR.val ≤ row'.timers.retransmit.val) ∧
    row'.retrans.first_handoff ≠ conn.FirstHandoff.Deferred := by
  dsimp only
  let retTime : U64 := UScalar.ofNatCore (seq.FAR.val - 1) (by
    have hb := seq.FAR.hBounds
    dsimp only [U64.max, UScalar.max, U64.numBits, UScalarTy.numBits] at hb ⊢
    rw [TcpLayerTopTimersTickRow.seq_FAR_nat] at hb ⊢
    omega)
  let row' : conn.Conn Bf Rn :=
    { row with
      incarnation.retrans.first_handoff := .None
      incarnation.timers.retransmit := retTime }
  have hretNe : retTime ≠ seq.FAR := fun h => by
    have hv : retTime.val = seq.FAR.val := congrArg UScalar.val h
    simp only [retTime, UScalar.ofNatCore_val_eq] at hv
    rw [TcpLayerTopTimersTickRow.seq_FAR_nat] at hv
    omega
  refine ⟨four, unaMax, hretNe, noHold, ?_, ?_, ?_,
    ⟨hpath.path_sync, hpath.mss_path, hpath.path_floor⟩, ⟨hsack.sack_board⟩, ?_,
    by intro h; cases h⟩
  · have unch : ∀ p : Part, p ∉ ([Part.timersRetransmit] : List Part) → p.Same row row' := fun p hp => by
      cases p
      case timersRetransmit => exact absurd (by decide : Part.timersRetransmit ∈ [Part.timersRetransmit]) hp
      all_goals
        dsimp only [Part.Same]
        repeat (first | exact rfl | exact le_refl _ | apply And.intro)
    refine rowMatchesInc_row_step hrm [.timersRetransmit] unch fun f hf => ?_
    cases f with
    | ecn_sync =>
      intro four'
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, _, c9, c10, c11⟩ := hrm.ecn_sync four'
      refine ⟨c1, c2, c3, c4, c5, c6, c7, ?_, ?_, c10, c11⟩
      · intro _ hhold; change row.ecn.timer_hold = true at hhold; rw [noHold] at hhold; cases hhold
      · intro hntw _tr i x m hx hp hece hecn hred c hc hcwnd hno
        have hfalse := (c9 hntw i x m hx hp hece hecn hred c hc hcwnd hno).1
        change row.ecn.timer_hold = true at hfalse
        rw [noHold] at hfalse
        cases hfalse
    | tw_retransmit_clear =>
      intro htw; exact absurd htw noTw
    | retrans_timer_ge_lastSend =>
      intro _ _ hlt; change row.send.una.val < row.send.max.val at hlt; rw [unaMax] at hlt; exact False.elim (Nat.lt_irrefl _ hlt)
    | _ => simp [Fld.rowReads] at hf
  · exact
      { newreno_sync := hrec.newreno_sync
        limited_sync := hrec.limited_sync
        retrans_origin_sync := hrec.retrans_origin_sync
        rto_sync := hrec.rto_sync
        handoff_sync := fun _ _ =>
          ⟨(fun hdef => by cases hdef), (fun _ => noDef)⟩
        syn_resent_timeout := hrec.syn_resent_timeout
        karn_before := hrec.karn_before
        rto_est_sync := hrec.rto_est_sync
        last_send_sync := hrec.last_send_sync
        karn_after := hrec.karn_after }
  · exact
      { ka_off_probes := hreads.ka_off_probes
        tw_probes_zero := hreads.tw_probes_zero
        ecn_off_quiet := hreads.ecn_off_quiet
        ecn_may_mark := hreads.ecn_may_mark
        tw_no_handoff := fun _ => rfl
        challenge_sync := hreads.challenge_sync
        syn_sent := fun hss => { hreads.syn_sent hss with handoff_sent := fun _ => rfl }
        probe_sync := hreads.probe_sync
        crossing_taken := hreads.crossing_taken
        crossing_awaited := hreads.crossing_awaited
        unsent_wnd := hreads.unsent_wnd
        unsent_crossing := hreads.unsent_crossing
        awaited_syns := hreads.awaited_syns
        reopened_settled := hreads.reopened_settled
        fin_ack_owed := hreads.fin_ack_owed
        awaited_fresh := hreads.awaited_fresh
        synrecv_max := hreads.synrecv_max
        awaited_open := hreads.awaited_open
        awaited_quiet := hreads.awaited_quiet }
  · intro _
    refine ⟨0, Nat.zero_le _, ?_⟩
    have hret : row'.timers.retransmit.val = seq.FAR.val - 1 := by
      change retTime.val = seq.FAR.val - 1
      simp [retTime, UScalar.ofNatCore_val_eq]
    rw [hret]
    refine Nat.le_trans (Nat.min_le_left _ _) ?_
    have hrto : row'.rtt.rto.val = row.rtt.rto.val := rfl
    have hle60 : 0 + max 1000 row'.rtt.rto.val ≤ 60000 := by
      rw [hrto]
      omega
    have h60far : 60000 ≤ seq.FAR.val - 1 := by
      rw [TcpLayerTopTimersTickRow.seq_FAR_nat]
      decide
    exact Nat.le_trans hle60 h60far

/-- **Witness for `DeferredOriginFacts.origin_shape.syn` and `deferred_syn_prefix`:**
`RowRecovery.handoff_sync` checks `o.seq` and `o.time`, not `o.syn` or `o.probe`. On a trace
prefix `[.lowerDeferred t y false]` with `earliestOutstanding = none` and `una = iss`,
`deferredRtoOrigin` produces `o` with matching `seq` and `time` yet `o.syn = false ≠ true`. -/
theorem origin_syn_probe_not_implied_by_handoff_sync
    (a : Agreed) (t : Nat) (y : UInt32) :
    let tr : List (Entry Msg) := [.lowerDeferred t y false]
    earliestOutstanding a (proj tr) = none ∧
    ∃ o, deferredRtoOrigin a tr = some o ∧
      o.seq = y ∧
      o.time = t ∧
      o.syn = false := by
  refine ⟨rfl, ⟨t, y, false, none⟩, ?_, rfl, rfl, rfl⟩
  have hd : @deferredRtoOrigin Msg a [Entry.lowerDeferred t y false] =
      @deferredRtoOrigin Msg a ([] ++ [Entry.lowerDeferred t y false]) := rfl
  rw [hd, deferredRtoOrigin_snoc_lowerDeferred a ([] : List (Entry Msg)) t y false rfl rfl]
  simp [zeroWindowRegime, proj, sndState, withPrefix, withPrefixAux, SndState.init]

end DeferredCounterexamples

/-! ## Section 4: Drop-in composers into `TcpLayerTopTimersPrepareCompose` -/

section Composers

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Drop-in `TickDeferredReceipt` builder from `TcpTopRel`, `RowsInvPlus`,
per-slot `DeferredOriginResidual`, and `heldFuture`. -/
theorem tickDeferredReceipt_of_plus_residual
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      RecordsInv laws s cs)
    (originResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem laws config key s l h →
      RowsInvPlus mem laws config key s cs l →
      NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        DeferredOriginResidual row inc)
    (heldFuture : SelectedTickReceipt laws config key
      (fun row now => TickHeldDeferred row now ∧ ¬ DeferredDeadlineDue row now)
      (some fun es => ∀ nm pair t, TcpLayerTopTimersTickCloseLog.closeEv nm pair (.timerExpired t) ∉ es)) :
    TickDeferredReceipt laws config key :=
  tickDeferredReceipt_of_inputs
    (fun s cs l _h rel reads rows nb due =>
      let rowsPlus : RowsInvPlus mem laws config key s cs l := ⟨rows, plusRecords rel reads rows⟩
      deferredHostInputs_of_rowsInvPlus rel rowsPlus (originResidual rel rowsPlus nb due))
    heldFuture

/-- Drop-in `PrepareStep` composer wiring `RowsInvPlus`, `TickRecordAuditResidual`,
and `DeferredOriginResidual` straight into `TcpLayerTopTimersPrepareCompose.prepareStep_of_plus_inputs`. -/
theorem prepareStep_of_tick_residuals
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      RecordsInv laws s cs)
    (tickAudit : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TickRecordAuditResidual laws cs i row (effNow s now))
    (originResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem laws config key s l h →
      RowsInvPlus mem laws config key s cs l →
      NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        DeferredOriginResidual row inc)
    (heldFuture : SelectedTickReceipt laws config key
      (fun row now => TickHeldDeferred row now ∧ ¬ DeferredDeadlineDue row now)
      (some fun es => ∀ nm pair t, TcpLayerTopTimersTickCloseLog.closeEv nm pair (.timerExpired t) ∉ es))
    (idleRestart : IdleRestartReceipt mem laws config key)
    (offerResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      OfferRowResidual row (effNow s now))
    (rowEmitInputs : RowEmitInputs mem laws config key)
    (timerRowUnsent : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (at_ : Usize),
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      TcpTopRel mem laws config key s l h →
      m.LayerInst.prepare s now = ok (some hd, s') →
      s'.prepared = .Row at_ →
      TcpTopRel mem laws config key s' (l ++ es) h →
      ∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
        TcpTopRel mem laws config key s'' (l ++ es ++ es')
          (h ++ [.down (.request hd.requested), .unsent f]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) :
    PrepareStep mem laws config key :=
  prepareStep_of_plus_inputs mem plusRecords
    (fun {_ _ _ _} now {_ _} rel slot => tickRecordResidual_of_audit now (tickAudit now rel slot))
    (tickDeferredReceipt_of_plus_residual mem plusRecords originResidual heldFuture)
    idleRestart offerResidual rowEmitInputs timerRowUnsent

/-- Drop-in `Phase4Timers` composer powered by `prepareStep_of_tick_residuals`. -/
theorem phaseFourTimers_of_tick_residuals
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      RecordsInv laws s cs)
    (tickAudit : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TickRecordAuditResidual laws cs i row (effNow s now))
    (originResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem laws config key s l h →
      RowsInvPlus mem laws config key s cs l →
      NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        DeferredOriginResidual row inc)
    (heldFuture : SelectedTickReceipt laws config key
      (fun row now => TickHeldDeferred row now ∧ ¬ DeferredDeadlineDue row now)
      (some fun es => ∀ nm pair t, TcpLayerTopTimersTickCloseLog.closeEv nm pair (.timerExpired t) ∉ es))
    (idleRestart : IdleRestartReceipt mem laws config key)
    (offerResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      OfferRowResidual row (effNow s now))
    (rowEmitInputs : RowEmitInputs mem laws config key)
    (timerRowUnsent : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (at_ : Usize),
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      TcpTopRel mem laws config key s l h →
      m.LayerInst.prepare s now = ok (some hd, s') →
      s'.prepared = .Row at_ →
      TcpTopRel mem laws config key s' (l ++ es) h →
      ∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
        TcpTopRel mem laws config key s'' (l ++ es ++ es')
          (h ++ [.down (.request hd.requested), .unsent f]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) :
    Phase4Timers mem laws config key :=
  phaseFourTimers_of_plus_inputs mem plusRecords
    (fun {_ _ _ _} now {_ _} rel slot => tickRecordResidual_of_audit now (tickAudit now rel slot))
    (tickDeferredReceipt_of_plus_residual mem plusRecords originResidual heldFuture)
    idleRestart offerResidual rowEmitInputs timerRowUnsent

/-- Drop-in `DueOfferReceipt` builder using the repaired `TickRecordSoundResidual`
(ZWP `probe_since` / flight guarded and weakened ZWP `deferred_probe_sync`) directly on `RowsInvPlus`. -/
theorem dueOffer_of_sound_tick_residuals
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      RecordsInv laws s cs)
    (tickSound : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TickRecordSoundResidual laws cs i row (effNow s now))
    (originResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem laws config key s l h →
      RowsInvPlus mem laws config key s cs l →
      NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        DeferredOriginResidual row inc)
    (heldFuture : SelectedTickReceipt laws config key
      (fun row now => TickHeldDeferred row now ∧ ¬ DeferredDeadlineDue row now)
      (some fun es => ∀ nm pair t, TcpLayerTopTimersTickCloseLog.closeEv nm pair (.timerExpired t) ∉ es)) :
    DueOfferReceipt mem laws config key := by
  intro s cs l h i row back now rel reads rows notBefore due slot mutable hDue hDef
  have rowsPlus : RowsInvPlus mem laws config key s cs l := ⟨rows, plusRecords rel reads rows⟩
  have tickInputs := tickRecordInputs_of_sound_residual now rel reads rowsPlus slot (tickSound now rel slot)
  have tickDeferred := tickDeferredReceipt_of_plus_residual mem plusRecords originResidual heldFuture
  obtain ⟨ticked, planned, planBack, hCall, hSlot, hMut, hFrame, hRecords, hAtClk, hOnClk⟩ :=
    TcpLayerTopTimersTickRtoOk.offer_due_records now rel reads rows notBefore due slot mutable hDue hDef
      tickInputs tickDeferred
  obtain ⟨esTick, hRel, hAtTick, _, cs', hReads', hRows', hNb', hDue', _, hOnTick⟩ := hRecords
  have hClock : ticked.clock = effNow s now := by simpa only using hFrame.clock
  exact ⟨ticked, planned, planBack, esTick, cs', hCall, hSlot, hMut, hClock,
    hRel, hReads', hRows', hNb', hDue', hAtTick, hOnTick, hAtClk, hOnClk⟩

private theorem prepareStep_of_dueOffer_local
    (dueOffer : DueOfferReceipt mem laws config key)
    (idleRestart : IdleRestartReceipt mem laws config key)
    (offerResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      OfferRowResidual row (effNow s now))
    (rowEmitInputs : RowEmitInputs mem laws config key)
    (timerRowUnsent : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (at_ : Usize),
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      TcpTopRel mem laws config key s l h →
      m.LayerInst.prepare s now = ok (some hd, s') →
      s'.prepared = .Row at_ →
      TcpTopRel mem laws config key s' (l ++ es) h →
      ∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
        TcpTopRel mem laws config key s'' (l ++ es ++ es')
          (h ++ [.down (.request hd.requested), .unsent f]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) :
    PrepareStep mem laws config key := by
  intro s l h now rel
  by_cases hcase : s.owed_len.val > 0 ∧
      ((s.deferred_mask &&& DEFERRED_OWED) = 0#u8 ∨
        s.deferred_at ≠ effNow s now)
  · obtain ⟨o, s', es, run, _, kept, timed, rest, hnone⟩ :=
      TcpLayerTopTimersProgressWrap.prepare_owed_reset_step mem now rel hcase.1 hcase.2
    exact ⟨o, s', es, run, kept, timed, rest, hnone⟩
  · have hrem : s.owed_len = 0#usize ∨
        ((s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧
          s.deferred_at = effNow s now) := by
      by_cases hemp : s.owed_len = 0#usize
      · exact Or.inl hemp
      · right
        have hpos : s.owed_len.val > 0 :=
          Nat.pos_of_ne_zero (fun z => hemp (UScalar.eq_of_val_eq z))
        by_cases hbit : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8
        · exact absurd ⟨hpos, Or.inl hbit⟩ hcase
        · refine ⟨hbit, ?_⟩
          by_contra hne
          exact hcase ⟨hpos, Or.inr hne⟩
    obtain ⟨_, _, rows, _, _⟩ := rel.witness
    obtain ⟨count, counted, _⟩ := rows.count_ok
    obtain ⟨o, s', es, run, kept, timed, onTime⟩ :=
      TcpLayerTopTimersProgressWrap.prepare_records_of_offers_at_prior mem now rel count counted
        (fun asked current prior i hAsked currRel priorAt _ => by
          obtain ⟨present, back, actual, write⟩ := laws.rows.1 current.rows i
          cases present with
          | none =>
            have offerNone : Tcp.offer mem current i asked = ok (none, current) := by
              unfold Tcp.offer
              rw [write, bind_ok]
              have hback := laws.rows.2.2.2 current.rows i back write
              simp [hback]
            refine ⟨none, current, [], offerNone, by simpa only [List.append_nil] using currRel, ?_, ?_⟩
            · intro _ hmem; cases hmem
            · intro hrec; simpa only [List.append_nil] using hrec
          | some row =>
            exact TcpLayerTopTimersOfferRow.offer_row_records_at_prior mem now asked rel hAsked currRel priorAt actual
              dueOffer idleRestart (fun {_ _ _} now0 {_ _} rel0 slot0 =>
                TcpLayerTopTimersOfferRowInputs.offerRowInputs_of_residual mem now0 rel0 slot0
                  (offerResidual now0 rel0 slot0)))
    refine ⟨o, s', es, run, kept, timed, ?_, ?_⟩
    · intro hd eq
      subst o
      obtain ⟨_, hreset | ⟨at_, row, hrow, _, _⟩⟩ := TcpLayerTopTimersBurstHost.prepare_some_spec now hd rel run
      · obtain ⟨hbound, hemit, hunsent, hdef⟩ :=
          TcpLayerTopTimersColdReset.timerResetColdFallback_live now hd rel hrem run hreset kept
        exact ⟨hbound, trivial, onTime, hemit, hunsent, hdef⟩
      · exact ⟨TcpLayerTopTimersBurstHost.prepare_row_payload_bound rel run hrow, trivial, onTime,
          TcpLayerTopTimersRowEmit.timer_row_emit rowEmitInputs now hd at_ rel run hrow kept,
          timerRowUnsent now hd at_ rel run hrow kept,
          TcpLayerTopTimersRowDeferred.timerRowDeferred_live now hd at_ rel run hrow kept⟩
    · intro eq
      subst o
      exact TcpLayerTopTimersFinished.prepare_none_continuations mem now rel run kept onTime

/-- Drop-in `PrepareStep` composer using the repaired `TickRecordSoundResidual`
(ZWP `probe_since` / flight guarded and weakened ZWP `deferred_probe_sync`) on `RowsInvPlus`. -/
theorem prepareStep_of_sound_tick_residuals
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      RecordsInv laws s cs)
    (tickSound : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TickRecordSoundResidual laws cs i row (effNow s now))
    (originResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem laws config key s l h →
      RowsInvPlus mem laws config key s cs l →
      NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        DeferredOriginResidual row inc)
    (heldFuture : SelectedTickReceipt laws config key
      (fun row now => TickHeldDeferred row now ∧ ¬ DeferredDeadlineDue row now)
      (some fun es => ∀ nm pair t, TcpLayerTopTimersTickCloseLog.closeEv nm pair (.timerExpired t) ∉ es))
    (idleRestart : IdleRestartReceipt mem laws config key)
    (offerResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      OfferRowResidual row (effNow s now))
    (rowEmitInputs : RowEmitInputs mem laws config key)
    (timerRowUnsent : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (at_ : Usize),
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      TcpTopRel mem laws config key s l h →
      m.LayerInst.prepare s now = ok (some hd, s') →
      s'.prepared = .Row at_ →
      TcpTopRel mem laws config key s' (l ++ es) h →
      ∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
        TcpTopRel mem laws config key s'' (l ++ es ++ es')
          (h ++ [.down (.request hd.requested), .unsent f]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) :
    PrepareStep mem laws config key :=
  prepareStep_of_dueOffer_local mem
    (dueOffer_of_sound_tick_residuals mem plusRecords tickSound originResidual heldFuture)
    idleRestart offerResidual rowEmitInputs timerRowUnsent

/-- Drop-in `Phase4Timers` composer powered by `prepareStep_of_sound_tick_residuals`. -/
theorem phaseFourTimers_of_sound_tick_residuals
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      RecordsInv laws s cs)
    (tickSound : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TickRecordSoundResidual laws cs i row (effNow s now))
    (originResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem laws config key s l h →
      RowsInvPlus mem laws config key s cs l →
      NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        DeferredOriginResidual row inc)
    (heldFuture : SelectedTickReceipt laws config key
      (fun row now => TickHeldDeferred row now ∧ ¬ DeferredDeadlineDue row now)
      (some fun es => ∀ nm pair t, TcpLayerTopTimersTickCloseLog.closeEv nm pair (.timerExpired t) ∉ es))
    (idleRestart : IdleRestartReceipt mem laws config key)
    (offerResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      OfferRowResidual row (effNow s now))
    (rowEmitInputs : RowEmitInputs mem laws config key)
    (timerRowUnsent : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (at_ : Usize),
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      TcpTopRel mem laws config key s l h →
      m.LayerInst.prepare s now = ok (some hd, s') →
      s'.prepared = .Row at_ →
      TcpTopRel mem laws config key s' (l ++ es) h →
      ∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
        TcpTopRel mem laws config key s'' (l ++ es ++ es')
          (h ++ [.down (.request hd.requested), .unsent f]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) :
    Phase4Timers mem laws config key :=
  TcpLayerTopPhases.phase_four_timers
    (prepareStep_of_sound_tick_residuals mem plusRecords tickSound originResidual heldFuture
      idleRestart offerResidual rowEmitInputs timerRowUnsent)

end Composers

#print axioms rtoSince_lt_far_of_not_zwp
#print axioms backoff_since_lt_far_of_not_zwp
#print axioms rtoSince_lt_far_of_zwp
#print axioms rtoStallSince_of_zwp_deferred_sync
#print axioms synRetryMatches_of_rowsInvPlus_rtoR2Hit
#print axioms r2RetryMatches_last_of_rowsInvPlus_guarded
#print axioms tickRecordResidual_of_audit
#print axioms tickRecordAuditResidual_of_finiteClock
#print axioms tickRecordInputs_of_sound_residual
#print axioms zwp_probe_since_far_counterexample
#print axioms rtoR2Hit_unguarded_idle_counterexample
#print axioms r2RetryMatches_not_implied_by_rowMatchesInc
#print axioms timerResentRange_not_implied_by_rowRecords
#print axioms deferred_probe_none_false_on_lowerDeferred_sent
#print axioms deferred_origin_shape_base_of_rowsInvPlus
#print axioms deferredOriginFacts_of_rowsInvPlus
#print axioms deferredOriginFacts_of_finiteClock
#print axioms deferredHostInputs_of_rowsInvPlus
#print axioms unheld_deferred_not_implied_by_records
#print axioms origin_syn_probe_not_implied_by_handoff_sync
#print axioms tickDeferredReceipt_of_plus_residual
#print axioms dueOffer_of_sound_tick_residuals
#print axioms prepareStep_of_tick_residuals
#print axioms phaseFourTimers_of_tick_residuals
#print axioms prepareStep_of_sound_tick_residuals
#print axioms phaseFourTimers_of_sound_tick_residuals

end TcpLayerTopTimersTickResidual
