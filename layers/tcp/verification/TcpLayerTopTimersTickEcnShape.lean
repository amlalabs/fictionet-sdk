import TcpLayerTopTimersTickCalm
import TcpLayerTopTimersTickEcnRfc
import TcpLayerTopTimersTickEcnSlot
import TcpProtoSpec.SendStream

/-! # Phase 4 (`TcpLayerTopTimersTickEcnShape`): the run of an ECN timer-hold release

`TickEcnRelease row now` is the branch of `Conn::tick` (`layers/tcp/src/output.rs`
`pub fn tick`) at `now` that releases an ECN timer hold: TIME-WAIT is not due, the
wake is reached, `idle_due` does not close the row (the user timeout is not reached;
its `now = FAR` branch needs something outstanding), the retransmission timer is
reached with nothing outstanding (`send.una < send.max` fails), and the row holds the
timer (`ecn.timer_hold = true`; `TcpLayerTopTimersTickCalm` covers the release without
a hold, which logs nothing).

* `tick_ecn_shape`: on such a row the tick is `idle_due` keeping the row, the release
  (`timers.retransmit := FAR`, `timer_hold := false`, `refresh_cold_mask`), and the
  tail (delayed ACK, persist stop, wake settle), as `output_tick_spec` states them.
* `EcnHoldClearExpired`, `UnaEqNxtCongClean`: the statements of CODEX's
  `TcpLayerTopTimersTickBridges.rmi_ecn_hold_clear_expired` (rebuild/codex-tick-bridges-checked
  9e6e8f70c3) and `una_eq_nxt_cong_clean` (draft, not committed yet), taken as named
  hypotheses until the bridges module is in this branch.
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
       (now = seq.FAR ∧ row.reopen.tw_at_far = true))) ∧
  (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) ∧
  ¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∧
  (row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val) ∧
  ¬ row.send.una.val < row.send.max.val ∧
  row.ecn.timer_hold = true

/-- The statement of `TcpLayerTopTimersTickBridges.rmi_ecn_hold_clear_expired` (CODEX,
rebuild/codex-tick-bridges-checked 9e6e8f70c3). -/
def EcnHoldClearExpired : Prop :=
  ∀ {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {now : U64} {mask : U8},
    RowMatchesInc lwB lwE l nm row inc →
    row.state ≠ .Listen →
    (HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val) →
    row.send.una = row.send.max →
    (HasFourTuple row.state → established inc.agreed inc.proto = true →
      dupAcks inc.agreed (entries inc.log) = 0 ∧
      inRecovery inc.agreed (entries inc.log) = false ∧
      (lossEpisode inc.agreed (entries inc.log)).1 = none) →
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (extendLast inc (.entry (.timerExpired now.val))).log) inc.start.isReopened →
    nm ∈ names (toHostLog (l ++ [.host (.conn nm ⟨some inc.pair, none, .entry (.timerExpired now.val)⟩)])) →
    RowMatchesInc lwB lwE
      (l ++ [.host (.conn nm ⟨some inc.pair, none, .entry (.timerExpired now.val)⟩)]) nm
      { row with
        cold_mask := mask,
        timers := { row.timers with retransmit := seq.FAR },
        ecn := { row.ecn with timer_hold := false } }
      (extendLast inc (.entry (.timerExpired now.val)))

/-- The statement of `TcpLayerTopTimersTickBridges.una_eq_nxt_cong_clean` (CODEX's
draft, not committed yet). -/
def UnaEqNxtCongClean : Prop :=
  ∀ {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry M)} {reopened : Bool},
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened →
    (sndState a (proj tr)).maxWnd ≤ 1073725440 →
    (sndState a (proj tr)).una = (sndState a (proj tr)).nxt →
    dupAcks a tr = 0 ∧ inRecovery a tr = false ∧ (lossEpisode a tr).1 = none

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
    (hcong : UnaEqNxtCongClean)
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
    refine hcong htr ?_ ?_
    · change (sndState inc.agreed inc.proto).maxWnd ≤ 1073725440
      rw [h5]; exact hmw
    · change (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt
      rw [h2, h3, huna]
  · exfalso
    have hmeq : row.send.max.val = row.send.iss.val := by
      have : row.send.una.val = row.send.max.val := by rw [huna]
      omega
    have hnosyn := hrm.unsent_syn_no_syns hft hmeq
    have hiss_n := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnosyn
    have hevs := htr.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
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
the release (`refresh_cold_mask` on the row with the timer stopped and the hold
cleared, giving `r2`), and the tail on `r2` (`output_tick_spec`). The row has a
four-tuple: a CLOSED or LISTEN row has no wake. -/
theorem tick_ecn_shape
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
      conn.Conn.refresh_cold_mask bR bM eR eM
        { rowI with
          timers := { rowI.timers with retransmit := seq.FAR },
          ecn := { rowI.ecn with timer_hold := false } } = ok r2 ∧
      (if r2.timers.ack.val ≤ now.val ∧ r2.timers.ack.val < seq.FAR.val
       then a' = true ∧ at' = seq.FAR
       else a' = r2.ack_owed ∧ at' = r2.timers.ack) ∧
      (pt' = seq.FAR ∨ pt' = r2.timers.persist) ∧
      wt'.val = min r2.timers.retransmit.val
        (min at'.val (min r2.timers.time_wait.val (min pt'.val r2.timers.idle.val))) ∧
      row1 = { r2 with
        ack_owed := a',
        timers := { r2.timers with ack := at', persist := pt', wake := wt' } } := by
  subst hnow
  obtain ⟨htw, hw, hut, hrt, hnlt, _⟩ := hbr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hcl, hli, hfr⟩ := h.slot_wf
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
    obtain ⟨e1, _, e3, e4⟩ := h.idle_deadlines_exact
    exact ⟨e1, fun hoff => ⟨(e3 hoff).1, (e3 hoff).2.1⟩, e4⟩
  have hspec := TcpLayerTopTimersTickRto.output_tick_spec bR bM eR eM row now (fun _ => a2)
    (by omega) a6 a26.1 h.rtt_min_floor.2 a17 a18 a19 a20 hidle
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
  obtain ⟨_, _, _, _, _, _, _, _, _, f10, _, _, _, _, f15, _, _, _, _, _, _⟩ := idleKept_fields hk
  have hrtI : rowI.timers.retransmit.val ≤ now.val ∧ rowI.timers.retransmit.val < seq.FAR.val := by
    rw [f15]; exact hrt
  have hnltI : ¬ rowI.send.una.val < rowI.send.max.val := by rw [f10]; exact hnlt
  obtain ⟨row2, hstep, a', at', pt', wt', hack_s, hpers_s, hwt, hrow1⟩ := hcf rfl
  have hstep' : conn.Conn.refresh_cold_mask bR bM eR eM
      { rowI with
        timers := { rowI.timers with retransmit := seq.FAR },
        ecn := { rowI.ecn with timer_hold := false } } = ok row2 := by
    rw [ite_eq_left_of_eq_true _ _ (eq_true hrtI), ite_eq_right_of_eq_false _ _ (eq_false hnltI)] at hstep
    exact hstep
  exact ⟨hft, rowI, row2, a', at', pt', wt', hk, hstep', hack_s, ite_eq_cases hpers_s, hwt, hrow1⟩

end

#print axioms ended_of_nextStart_listen
#print axioms cong_clean_of_row
#print axioms tick_ecn_shape

end TcpLayerTopTimersTickEcnShape
