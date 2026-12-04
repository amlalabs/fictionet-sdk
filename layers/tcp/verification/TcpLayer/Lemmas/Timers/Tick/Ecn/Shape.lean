import TcpLayer.Lemmas.Timers.Tick.Calm.Tail
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc
import TcpLayer.Lemmas.Timers.Tick.Ecn.Slot
import TcpProtoSpec.SendStream
import TcpLayer.Lemmas.Timers.Tick.Bridges
/-! # Phase 4 (`TcpLayerTopTimersTickEcnShape`): the run of an ECN timer-hold release

`TickEcnRelease row now` is the branch of `Conn::tick` (`layers/tcp/src/output.rs`
`pub fn tick`) at `now` that releases an ECN timer hold: TIME-WAIT is not due, the
wake is reached, `idle_due` does not close the row (the user timeout is not reached;
its `now = FAR` branch needs something outstanding), the retransmission timer is
reached with nothing outstanding (`send.una < send.max` fails), and the row holds the
timer (`ecn.timer_hold = true`).

* `tick_ecn_shape_native`: the tick keeps the row through `idle_due`, releases the
  hold, and settles the tail (delayed ACK, persist stop, wake). The release can
  process a retry at the same tick when a first handoff is still pending.
* `tick_ecn_shape`: without a retained handoff the release disarms the retry.
* `cong_clean_of_row`: the congestion history is clean on a row with nothing
  outstanding, from `una_eq_nxt_cong_clean`.
* `ended_of_nextStart_listen`: a log whose next log starts in LISTEN has ended.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickCalmIdle
open TcpLayerTopTimersTickCalmTail
open TcpLayerTopTimersTickRow (idleUtAtFar)
open TcpLayerTopRecoverable (extendLast)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersTickEcnShape

/-- The branch of `output.Conn.tick` at `now` that releases an ECN timer hold, as
conditions on the row before the tick. -/
def TickEcnRelease {B E : Type} (row : conn.Conn B E) (now : U64) : Prop :=
  ¬ (row.state = conn.State.TimeWait ∧
      ((row.timers.time_wait.val ≤ now.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
       (now = seq.FAR ∧ row.incarnation.tw_at_far = true))) ∧
  (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) ∧
  ¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∧
  (row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val) ∧
  ¬ row.send.una.val < row.send.max.val ∧
  row.ecn.timer_hold = true

/-- A connection log whose next log starts in LISTEN has ended: its last protocol
event returned it to LISTEN or closed it. -/
theorem ended_of_nextStart_listen {M : Type} (c : Conn M) (h : nextStart c = .listen) :
    ended c.proto = true := by
  unfold nextStart at h
  cases hl : c.proto.getLast? with
  | none => simp [hl] at h
  | some e =>
    obtain ⟨init, hsplit⟩ := List.getLast?_eq_some_iff.mp hl
    simp only [hl] at h
    unfold ended
    rw [hsplit, TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.any_append]
    cases e with
    | received x =>
      by_cases ht : x.d.action = .toListen
      · simp [ht]
      · by_cases hr : x.d.action = .reopen
        · simp [hr]
        · simp [ht, hr] at h
    | closed t cause => simp
    | _ => simp at h

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

/-- **The congestion history is clean on a row with nothing outstanding.** With a SYN
sent, SND.UNA = SND.NXT in the protocol log (`snd_sync`), and `una_eq_nxt_cong_clean`
applies; with none sent, the connection is not established. -/
theorem cong_clean_of_row {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    (hmw : row.send.max_window.val ≤ 1073725440)
    (htr : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened) :
    HasFourTuple row.state → established inc.agreed inc.proto = true →
      dupAcks inc.agreed (entries inc.log) = 0 ∧
      inRecovery inc.agreed (entries inc.log) = false ∧
      (lossEpisode inc.agreed (entries inc.log)).1 = none := by
  intro hft hest
  by_cases him : row.send.iss.val < row.send.max.val
  · obtain ⟨_, h2, h3, _, h5, _⟩ := hrm.snd_sync hft him
    refine TcpLayerTopTimersTickBridges.una_eq_nxt_cong_clean htr ?_ ?_
    · change (sndState inc.agreed inc.proto).maxWnd ≤ 1073725440
      rw [h5]; exact hmw
    · change (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt
      rw [h2, h3, huna]
  · exfalso
    have hmeq : row.send.max.val = row.send.iss.val := by
      have : row.send.una.val = row.send.max.val := by rw [huna]
      omega
    have hnosyn := (hrm.unsent_syn_no_syns hft hmeq).1
    have hiss_n := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnosyn
    have hevs := htr.events_ok
    have hnoiss := TcpProtoSpec.SendStream.noIss_inv inc.proto hevs hiss_n
    unfold established at hest
    rw [hnoiss.synAcked] at hest
    simp at hest

end

section

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **The run of an ECN timer-hold release.** On a row of slot `i` at the host clock,
`Conn::tick` in the branch `TickEcnRelease` is: `idle_due` keeping the row (`IdleKept`),
the hold release (giving `r2`), and the tail on `r2` (`output_tick_spec`).
The hold release may run an ordinary deferred retry at the same tick. The row has a
four-tuple: a CLOSED or LISTEN row has no wake. -/
theorem tick_ecn_shape_native_exact
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    (h : SlotInv laws config key cs l clk ro ao i row)
    (hnow : now = clk)
    (hbr : TickEcnRelease row now)
    (hrun : output.Conn.tick bR bM eR eM row now = ok row1) :
    HasFourTuple row.state ∧
    ∃ (rowI r2 : conn.Conn Bf Rn) (a' : Bool) (at' pt' wt' : U64),
      IdleKept ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        rowI now ∧
      TcpLayerTopTimersTickRto.tickEcnRelease bR bM eR eM rowI now = ok r2 ∧
      (if r2.timers.ack.val ≤ now.val ∧ r2.timers.ack.val < seq.FAR.val
       then a' = true ∧ at' = seq.FAR
       else a' = r2.ack_owed ∧ at' = r2.timers.ack) ∧
      (let reached := (r2.timers.persist.val ≤ now.val ∧ r2.timers.persist.val < seq.FAR.val) ∧
          (r2.send_buffer.len.val - (r2.send.next.val - r2.send.una.val) = 0 ∨
           r2.send.max ≠ r2.send.una ∨ r2.state = .SynSent ∨ r2.state = .SynReceived)
       (reached → pt' = seq.FAR) ∧ (¬ reached → pt' = r2.timers.persist)) ∧
      wt'.val = min r2.timers.retransmit.val
        (min at'.val (min r2.timers.time_wait.val (min pt'.val r2.timers.idle.val))) ∧
      row1 = { r2 with
        incarnation.ack_owed := a',
        incarnation.timers := { r2.timers with ack := at', persist := pt', wake := wt' } } := by
  subst hnow
  obtain ⟨htw, hw, hut, hrt, hnlt, hold⟩ := hbr
  have hcl := h.slot_wf.closed
  have hli := h.slot_wf.listener
  have hfr := h.slot_wf.connected
  have hft : HasFourTuple row.state := by
    have hwf : row.timers.wake ≠ seq.FAR := fun he => by
      rw [he] at hw; exact Nat.lt_irrefl _ hw.2
    cases hs : row.state with
    | Closed => exact absurd (hcl hs).2.1 hwf
    | Listen => exact absurd (hli hs).1 hwf
    | _ => trivial
  obtain ⟨_, a2, a3, a4, _, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, a21, _, _, _,
    _, a26, _⟩ := hfr hft
  have hle : row.now.val ≤ now.val := h.row_now_le
  have hnow' : (if row.now.val < now.val then now else row.now) = now := by
    split
    · rfl
    · rename_i hn
      exact UScalar.eq_of_val_eq (by omega)
  have hidle : row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
      (row.idle = conn.Idle.Off →
        row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR) ∧
      (row.idle = conn.Idle.On →
        row.keep_alive_at.val = keepAliveDeadline row ∧
        row.user_timeout_at.val = userTimeoutDeadline row) := by
    obtain ⟨e1, _, e3, e4, -⟩ := h.idle_deadlines_exact
    exact ⟨e1, fun hoff => ⟨(e3 hoff).1, (e3 hoff).2.1⟩, e4⟩
  have hspec := TcpLayerTopTimersTickRto.output_tick_spec bR bM eR eM row now (fun _ => a2)
    (by omega) (span_of_room a6) a26.1 h.rtt_min_floor.2 a17 a18 a19 a20 hidle
  dsimp only at hspec
  rw [hnow'] at hspec
  obtain ⟨row', htick, _, _, hwake⟩ := hspec
  rw [hrun] at htick
  have hr1 : row1 = row' := ok_inj htick
  subst hr1
  have hfar : ¬ idleUtAtFar
      ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn) now :=
    fun hf => hnlt hf.2.2.2.2.2.1
  obtain ⟨closed, rowI, hidl, _, hcf⟩ := hwake ⟨hw, htw⟩
  obtain ⟨rI', hI'⟩ := idle_due_kept_of bR bM eR eM
    ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn) now
    (fun _ => a2) hidle ⟨hut, hfar⟩
  have hpair : (closed, rowI) = (false, rI') := ok_inj (hidl.symm.trans hI')
  have hcl0 : closed = false := (Prod.mk.inj hpair).1
  have hrI : rowI = rI' := (Prod.mk.inj hpair).2
  subst hcl0
  subst hrI
  obtain ⟨hk, _⟩ := idle_due_kept bR bM eR eM
    ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn) rowI now
    (fun _ => a2) hidle hI'
  obtain ⟨_, _, _, _, _, _, _, _, _, f10, _, f12, _, _, f15, _, _, _, _, _, _⟩ := idleKept_fields hk
  have hrtI : rowI.timers.retransmit.val ≤ now.val ∧ rowI.timers.retransmit.val < seq.FAR.val := by
    rw [f15]; exact hrt
  have sameFlight : rowI.send.max = rowI.send.una := by
    rw [f10]
    apply UScalar.eq_of_val_eq
    change row.send.max.val = row.send.una.val
    omega
  have held : rowI.ecn.timer_hold = true := by
    rw [f12]
    exact hold
  have release : (decide (rowI.send.max = rowI.send.una) && rowI.ecn.timer_hold) = true := by
    simp [sameFlight, held]
  obtain ⟨row2, hstep, a', at', pt', wt', hack_s, hpers_s, hwt, hrow1⟩ := hcf rfl
  have hstep' : TcpLayerTopTimersTickRto.tickEcnRelease bR bM eR eM rowI now = ok row2 := by
    simpa only [hrtI, release, and_self, ↓reduceIte] using hstep
  refine ⟨hft, rowI, row2, a', at', pt', wt', hk, hstep', hack_s, ?_, hwt, hrow1⟩
  refine ⟨?_, ?_⟩
  · intro reached
    simpa only [ite_eq_left reached] using hpers_s
  · intro notReached
    simpa only [ite_eq_right notReached] using hpers_s

/-- The persist deadline is cleared or preserved by the native release. -/
theorem tick_ecn_shape_native
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    (h : SlotInv laws config key cs l clk ro ao i row)
    (hnow : now = clk)
    (hbr : TickEcnRelease row now)
    (hrun : output.Conn.tick bR bM eR eM row now = ok row1) :
    HasFourTuple row.state ∧
    ∃ (rowI r2 : conn.Conn Bf Rn) (a' : Bool) (at' pt' wt' : U64),
      IdleKept ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        rowI now ∧
      TcpLayerTopTimersTickRto.tickEcnRelease bR bM eR eM rowI now = ok r2 ∧
      (if r2.timers.ack.val ≤ now.val ∧ r2.timers.ack.val < seq.FAR.val
       then a' = true ∧ at' = seq.FAR
       else a' = r2.ack_owed ∧ at' = r2.timers.ack) ∧
      (pt' = seq.FAR ∨ pt' = r2.timers.persist) ∧
      wt'.val = min r2.timers.retransmit.val
        (min at'.val (min r2.timers.time_wait.val (min pt'.val r2.timers.idle.val))) ∧
      row1 = { r2 with
        incarnation.ack_owed := a',
        incarnation.timers := { r2.timers with ack := at', persist := pt', wake := wt' } } := by
  obtain ⟨four, idleRow, ready, ack, ackAt, persist, wake, kept, release, ackStep,
    persistStep, wakeStep, settled⟩ := tick_ecn_shape_native_exact bR bM eR eM h hnow hbr hrun
  refine ⟨four, idleRow, ready, ack, ackAt, persist, wake, kept, release, ackStep, ?_,
    wakeStep, settled⟩
  rcases Classical.em _ with reached | notReached
  · exact Or.inl (persistStep.1 reached)
  · exact Or.inr (persistStep.2 notReached)

/-- Releasing a hold before any retry leaves the selected SYN-RECEIVED row
with the same send state and no reached retransmit, ACK, or persist deadline. -/
theorem synRecv_ecn_release_quiet_fields
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    (inv : SlotInv laws config key cs l clk ro ao i row)
    (clock : now = clk) (release : TickEcnRelease row now)
    (state : row.state = .SynReceived)
    (noRetry : row.retrans.first_handoff = .None ∨
      (row.retrans.first_handoff = .Deferred ∧
        ¬ (row.retrans.retry_since.val + row.rtt.rto.val ≤ now.val ∧
          row.retrans.retry_since.val + row.rtt.rto.val < seq.FAR.val)))
    (run : output.Conn.tick bR bM eR eM row now = ok row1) :
    row1.state = .SynReceived ∧ row1.now = now ∧ row1.send = row.send ∧ row1.ends = row.ends ∧
    ¬ (row1.timers.retransmit.val ≤ now.val ∧ row1.timers.retransmit.val < seq.FAR.val) ∧
    ¬ (row1.timers.ack.val ≤ now.val ∧ row1.timers.ack.val < seq.FAR.val) ∧
    ¬ (row1.timers.persist.val ≤ now.val ∧ row1.timers.persist.val < seq.FAR.val) := by
  obtain ⟨_, idleRow, ready, _, ackAt, persist, _, kept, released, ackStep,
    persistStep, _, settled⟩ := tick_ecn_shape_native_exact bR bM eR eM inv clock release run
  obtain ⟨idleState, _, idleEnds, _, _, _, idleRet, _, _, idleSend, _, _, _, idleNow,
    _, _, _, _, _, idleRtt, _⟩ := idleKept_fields kept
  have prepared :
      ∃ deadline mask ecn, ready = { idleRow with
        incarnation.ecn := ecn,
        incarnation.timers.retransmit := deadline,
        incarnation.cold_mask := mask } ∧
        ¬ (deadline.val ≤ now.val ∧ deadline.val < seq.FAR.val) := by
    rcases noRetry with none | ⟨pending, notReached⟩
    · have idleNone : idleRow.retrans.first_handoff = .None := by rw [idleRet, none]
      rw [TcpLayerTopTimersTickRto.tickEcnRelease_no_handoff bR bM eR eM idleRow now idleNone] at released
      obtain ⟨mask, refreshed, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM
        { idleRow with
          incarnation.timers.retransmit := seq.FAR,
          incarnation.ecn := TcpLayerTier1.releasedEcn idleRow }
      exact ⟨seq.FAR, mask, _, ok_inj (released.symm.trans refreshed),
        fun reached => (Nat.lt_irrefl _) reached.2⟩
    · have idlePending : idleRow.retrans.first_handoff = .Deferred := by rw [idleRet, pending]
      obtain ⟨mask, deadline, exactAt, _, observed⟩ :=
        TcpLayerTopTimersTickRto.tickEcnRelease_deferred_step bR bM eR eM idleRow now idlePending
      dsimp only at exactAt observed
      rw [idleRet, idleRtt] at exactAt
      have deadlineFuture : ¬ (deadline.val ≤ now.val ∧ deadline.val < seq.FAR.val) := by
        rw [exactAt]
        by_cases finite : row.retrans.retry_since.val + row.rtt.rto.val < seq.FAR.val
        · rwa [Nat.min_eq_left (Nat.le_of_lt finite)]
        · rw [Nat.min_eq_right (Nat.le_of_not_gt finite)]
          exact fun reached => (Nat.lt_irrefl _) reached.2
      rw [ite_eq_right deadlineFuture, released] at observed
      exact ⟨deadline, mask, _, ok_inj observed, deadlineFuture⟩
  obtain ⟨deadline, mask, ecn, prepared, future⟩ := prepared
  have readyState : ready.state = .SynReceived := by rw [prepared]; exact idleState.trans state
  have rtoAt : row1.timers.retransmit = deadline := by rw [settled, prepared]
  have ackAtEq : row1.timers.ack = ackAt := by rw [settled]
  have persistAt : row1.timers.persist = persist := by rw [settled]
  refine ⟨by rw [settled]; exact readyState, by rw [settled, prepared]; exact idleNow,
    by rw [settled, prepared]; exact idleSend, by rw [settled, prepared]; exact idleEnds,
    by rw [rtoAt]; exact future, ?_, ?_⟩
  · rw [ackAtEq]
    split at ackStep
    · rw [ackStep.2]
      exact fun reached => (Nat.lt_irrefl _) reached.2
    · rename_i ackFuture
      rw [ackStep.2]
      exact ackFuture
  · rw [persistAt]
    by_cases reached : ready.timers.persist.val ≤ now.val ∧ ready.timers.persist.val < seq.FAR.val
    · rw [persistStep.1 ⟨reached, Or.inr (Or.inr (Or.inr readyState))⟩]
      exact fun impossible => (Nat.lt_irrefl _) impossible.2
    · rw [persistStep.2 (fun condition => reached condition.1)]
      exact reached

/-- Without a retained handoff the exact native release disarms the retry. -/
theorem tick_ecn_shape
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    (h : SlotInv laws config key cs l clk ro ao i row)
    (hnow : now = clk)
    (hbr : TickEcnRelease row now)
    (noHandoff : row.retrans.first_handoff = .None)
    (hrun : output.Conn.tick bR bM eR eM row now = ok row1) :
    HasFourTuple row.state ∧
    ∃ (rowI r2 : conn.Conn Bf Rn) (a' : Bool) (at' pt' wt' : U64),
      IdleKept ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        rowI now ∧
      conn.Conn.refresh_cold_mask bR bM eR eM
        { rowI with
          incarnation.timers := { rowI.timers with retransmit := seq.FAR },
          incarnation.ecn := TcpLayerTier1.releasedEcn rowI } = ok r2 ∧
      (if r2.timers.ack.val ≤ now.val ∧ r2.timers.ack.val < seq.FAR.val
       then a' = true ∧ at' = seq.FAR
       else a' = r2.ack_owed ∧ at' = r2.timers.ack) ∧
      (pt' = seq.FAR ∨ pt' = r2.timers.persist) ∧
      wt'.val = min r2.timers.retransmit.val
        (min at'.val (min r2.timers.time_wait.val (min pt'.val r2.timers.idle.val))) ∧
      row1 = { r2 with
        incarnation.ack_owed := a',
        incarnation.timers := { r2.timers with ack := at', persist := pt', wake := wt' } } := by
  obtain ⟨hft, rowI, r2, ack, ackAt, persist, wake, kept, release, tail⟩ :=
    tick_ecn_shape_native bR bM eR eM h hnow hbr hrun
  have retrans := (idleKept_fields kept).retrans
  have noHandoff' : rowI.retrans.first_handoff = .None := by
    rw [retrans]
    exact noHandoff
  rw [TcpLayerTopTimersTickRto.tickEcnRelease_no_handoff bR bM eR eM rowI now noHandoff'] at release
  exact ⟨hft, rowI, r2, ack, ackAt, persist, wake, kept, release, tail⟩



/-- A reached retained deadline goes through the ordinary retransmission
handler in the same row tick, before the delayed ACK, persist and wake tail. -/
theorem tick_ecn_deferred_due
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row after : conn.Conn Bf Rn} {now : U64}
    (h : SlotInv laws config key cs l clk ro ao i row)
    (hnow : now = clk) (release : TickEcnRelease row now)
    (pending : row.retrans.first_handoff = .Deferred)
    (due : row.retrans.retry_since.val + row.rtt.rto.val ≤ now.val ∧
      row.retrans.retry_since.val + row.rtt.rto.val < seq.FAR.val)
    (run : output.Conn.tick bR bM eR eM row now = ok after) :
    ∃ (rowI rowRto : conn.Conn Bf Rn) (mask : U8) (deadline : U64)
      (ack : Bool) (ackAt persist wake : U64),
      let ready : conn.Conn Bf Rn := { rowI with
        incarnation.ecn := TcpLayerTier1.releasedEcn rowI,
        incarnation.timers.retransmit := deadline,
        incarnation.cold_mask := mask }
      IdleKept ({ row with now := now, owes := true } : conn.Conn Bf Rn) rowI now ∧
      deadline.val = row.retrans.retry_since.val + row.rtt.rto.val ∧
      ready.send = row.send ∧
      ready.retrans = row.retrans ∧
      output.Conn.retransmit_timeout bR bM eR eM ready now = ok rowRto ∧
      (if rowRto.timers.ack.val ≤ now.val ∧ rowRto.timers.ack.val < seq.FAR.val
       then ack = true ∧ ackAt = seq.FAR
       else ack = rowRto.ack_owed ∧ ackAt = rowRto.timers.ack) ∧
      (persist = seq.FAR ∨ persist = rowRto.timers.persist) ∧
      wake.val = min rowRto.timers.retransmit.val
        (min ackAt.val (min rowRto.timers.time_wait.val (min persist.val rowRto.timers.idle.val))) ∧
      after = { rowRto with
        incarnation.ack_owed := ack,
        incarnation.timers := { rowRto.timers with ack := ackAt, persist := persist, wake := wake } } := by
  obtain ⟨_, rowI, rowRto, ack, ackAt, persist, wake, kept, released, tail⟩ :=
    tick_ecn_shape_native bR bM eR eM h hnow release run
  obtain ⟨_, _, _, _, _, _, retrans, _, _, send, _, _, _, _, _, _, _, _, _, rtt, _⟩ :=
    idleKept_fields kept
  change rowI.retrans = row.retrans at retrans
  change rowI.send = row.send at send
  change rowI.rtt = row.rtt at rtt
  have pending' : rowI.retrans.first_handoff = .Deferred := by rw [retrans, pending]
  obtain ⟨mask, deadline, exactAt, observed⟩ :=
    TcpLayerTopTimersTickRto.tickEcnRelease_deferred bR bM eR eM rowI now pending'
  dsimp only at exactAt observed
  rw [retrans, rtt, Nat.min_eq_left (Nat.le_of_lt due.2)] at exactAt
  have reached : deadline.val ≤ now.val ∧ deadline.val < seq.FAR.val := by
    rw [exactAt]
    exact due
  rw [ite_eq_left reached, released] at observed
  simp only [TcpLayerTopTimersTickRto.deferredReleaseEcn, reached] at observed
  exact ⟨rowI, rowRto, mask, deadline, ack, ackAt, persist, wake,
    kept, exactAt, send, retrans, observed.symm, tail⟩


/-- A retained handoff with its own deadline still pending releases ECN pacing
and keeps its original retry history. The rest of the tick settles the actual
ACK, persist, and wake timers. -/
theorem tick_ecn_deferred_not_due
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row after : conn.Conn Bf Rn} {now : U64}
    (inv : SlotInv laws config key cs l clk ro ao i row)
    (clock : now = clk) (release : TickEcnRelease row now)
    (pending : row.retrans.first_handoff = .Deferred)
    (notDue : ¬ (row.retrans.retry_since.val + row.rtt.rto.val ≤ now.val ∧
      row.retrans.retry_since.val + row.rtt.rto.val < seq.FAR.val))
    (run : output.Conn.tick bR bM eR eM row now = ok after) :
    ∃ (idleRow : conn.Conn Bf Rn) (mask : U8) (deadline : U64)
      (ack : Bool) (ackAt persist wake : U64),
      let ready : conn.Conn Bf Rn := { idleRow with
        incarnation.ecn.timer_hold := false,
        incarnation.timers.retransmit := deadline,
        incarnation.cold_mask := mask }
      IdleKept ({ row with now := now, owes := true } : conn.Conn Bf Rn) idleRow now ∧
      deadline.val = min (row.retrans.retry_since.val + row.rtt.rto.val) seq.FAR.val ∧
      ready.send = row.send ∧ ready.retrans = row.retrans ∧
      (if ready.timers.ack.val ≤ now.val ∧ ready.timers.ack.val < seq.FAR.val
       then ack = true ∧ ackAt = seq.FAR
       else ack = ready.ack_owed ∧ ackAt = ready.timers.ack) ∧
      (persist = seq.FAR ∨ persist = ready.timers.persist) ∧
      wake.val = min ready.timers.retransmit.val
        (min ackAt.val (min ready.timers.time_wait.val (min persist.val ready.timers.idle.val))) ∧
      after = { ready with
        incarnation.ack_owed := ack,
        incarnation.timers := { ready.timers with ack := ackAt, persist := persist, wake := wake } } := by
  obtain ⟨_, idleRow, ready, ack, ackAt, persist, wake, kept, released, tail⟩ :=
    tick_ecn_shape_native bR bM eR eM inv clock release run
  obtain ⟨_, _, _, _, _, _, retrans, _, _, send, _, _, _, _, _, _, _, _, _, rtt, _⟩ :=
    idleKept_fields kept
  change idleRow.retrans = row.retrans at retrans
  change idleRow.send = row.send at send
  change idleRow.rtt = row.rtt at rtt
  have pending' : idleRow.retrans.first_handoff = .Deferred := by rw [retrans, pending]
  obtain ⟨mask, deadline, exactAt, observed⟩ :=
    TcpLayerTopTimersTickRto.tickEcnRelease_deferred bR bM eR eM idleRow now pending'
  dsimp only at exactAt observed
  rw [retrans, rtt] at exactAt
  have notReached : ¬ (deadline.val ≤ now.val ∧ deadline.val < seq.FAR.val) := by
    rw [exactAt]
    by_cases finite : row.retrans.retry_since.val + row.rtt.rto.val < seq.FAR.val
    · rwa [Nat.min_eq_left (Nat.le_of_lt finite)]
    · rw [Nat.min_eq_right (Nat.le_of_not_gt finite)]
      exact fun h => (Nat.lt_irrefl _) h.2
  rw [ite_eq_right notReached, released] at observed
  simp only [TcpLayerTopTimersTickRto.deferredReleaseEcn, notReached, ↓reduceIte] at observed
  obtain rfl := ok_inj observed
  exact ⟨idleRow, mask, deadline, ack, ackAt, persist, wake, kept, exactAt, send, retrans, tail⟩


/-- Releasing ECN pacing before the retained deadline keeps the ordinary
retry history, estimator, retransmit cursor, and report flags. -/
theorem tick_ecn_pacing_only_fields
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row after : conn.Conn Bf Rn} {now : U64}
    (inv : SlotInv laws config key cs l clk ro ao i row)
    (clock : now = clk) (release : TickEcnRelease row now)
    (pending : row.retrans.first_handoff = .Deferred)
    (notDue : ¬ (row.retrans.retry_since.val + row.rtt.rto.val ≤ now.val ∧
      row.retrans.retry_since.val + row.rtt.rto.val < seq.FAR.val))
    (run : output.Conn.tick bR bM eR eM row now = ok after) :
    after.state = row.state ∧ after.send = row.send ∧ after.retrans = row.retrans ∧
    after.rtt = row.rtt ∧ after.karn = row.karn ∧ after.resend = row.resend ∧
    after.send_cold = row.send_cold ∧ after.reports = row.reports ∧
    after.ecn = { row.ecn with timer_hold := false } ∧
    after.timers.retransmit.val = min (row.retrans.retry_since.val + row.rtt.rto.val) seq.FAR.val := by
  obtain ⟨idleRow, mask, deadline, ack, ackAt, persist, wake, kept, exactAt, send,
    retrans, _, _, _, tail⟩ :=
    tick_ecn_deferred_not_due bR bM eR eM inv clock release pending notDue run
  obtain ⟨state, _, _, _, _, reports, _, _, _, _, _, ecn, _, _, _, _, _, _, _, rtt, _⟩ :=
    idleKept_fields kept
  obtain ⟨_, _, _, sendCold, _, karn, resend, _⟩ := TcpLayerTopTimersTickRtoShape.idleKept_more kept
  rw [tail]
  exact ⟨state, send, retrans, rtt, karn, resend, sendCold, reports,
    congrArg (fun state : conn.EcnState => { state with timer_hold := false }) ecn, exactAt⟩


end

#print axioms ended_of_nextStart_listen
#print axioms cong_clean_of_row
#print axioms tick_ecn_shape_native_exact
#print axioms synRecv_ecn_release_quiet_fields
#print axioms tick_ecn_shape_native
#print axioms tick_ecn_shape
#print axioms tick_ecn_deferred_due
#print axioms tick_ecn_deferred_not_due
#print axioms tick_ecn_pacing_only_fields

end TcpLayerTopTimersTickEcnShape
