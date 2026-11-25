import TcpLayerTopTimersTickCalmTail
import TcpLayerTopTimersTickRto

/-! # Phase 4 (`TcpLayerTopTimersTickCalm`): a row tick that logs nothing keeps the slot facts

`TickCalm row now` names the branches of `output.Conn.tick` (`layers/tcp/src/output.rs`
`fn tick`) that log nothing:
* the early return: the wake is not reached and TIME-WAIT is not due;
* the wake is reached, TIME-WAIT is not due, `idle_due` does not close the row (the
  user timeout is not reached and the `now = FAR` user-timeout branch does not apply),
  and the retransmission timer is either not reached or reached with nothing
  outstanding (`send.una = send.max`) and no ECN timer hold (`ecn.timer_hold = false`),
  so `Conn::tick` only stops the timer and refreshes the cold mask.

The ECN branch with `ecn.timer_hold = true` releases a hold that `RowMatchesInc.ecn_sync`
ties to the log (a reaction to ECE with no `timerExpired` after it), so it logs a
`timerExpired` entry and is not covered here; neither is `retransmit_timeout`.

`slotInv_tick_calm`: on such a tick `SlotInv` holds for the ticked row, which keeps the
fields `rel_of_slot_update` (Frame A) asks for, and every incarnation the row matched it
still matches.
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
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersTickCalm

/-- The branches of `output.Conn.tick` at `now` that log nothing (see the module
docstring), as conditions on the row before the tick. -/
def TickCalm {B E : Type} (row : conn.Conn B E) (now : U64) : Prop :=
  ¬ (row.state = conn.State.TimeWait ∧
      ((row.timers.time_wait.val ≤ now.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
       (now = seq.FAR ∧ row.reopen.tw_at_far = true))) ∧
  ((row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) →
    ¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∧
    ¬ idleUtAtFar row now ∧
    ((row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val) →
      row.send.una = row.send.max ∧ row.ecn.timer_hold = false))

private theorem ack_pos_transfer {Bf Rn : Type} {r r0 : conn.Conn Bf Rn} {now : U64}
    (hs : r.state = r0.state) (ha : r.timers.ack = r0.timers.ack) (hr : r.recv = r0.recv)
    (hft : HasFourTuple r0.state)
    (hp : HasFourTuple r0.state → r0.state ≠ .SynSent → r0.timers.ack ≠ seq.FAR →
      0 < r0.recv.unacknowledged.val) :
    r.timers.ack.val ≤ now.val → r.timers.ack.val < seq.FAR.val → r.ack_owed = false →
      r.state ≠ .SynSent → 0 < r.recv.unacknowledged.val := by
  intro _ h2 _ hns
  rw [hr]
  rw [hs] at hns
  rw [ha] at h2
  exact hp hft hns (fun he => by rw [he] at h2; exact Nat.lt_irrefl _ h2)

section

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **A row tick that logs nothing.** Slot `i` holds `row` with a four-tuple, the tick
runs at the host clock (`now = clk`) and takes a branch that logs nothing
(`TickCalm`). Then the ticked row `row1` satisfies `SlotInv`, keeps generation,
four-tuple, binding, state, reset, reports, advice flag and deferred bit, and matches
every incarnation `row` matched.

`hack_pos` (a running delayed-ACK timer outside SYN-SENT means a segment is not yet
acknowledged) is not among the facts of `SlotInv` or `RowsInv` yet. It holds in the Rust:
the timer is armed only by `text_taken_delayed` after `recv.unacknowledged` was raised
(saturating, so it stays positive), and every write of `unacknowledged := 0` also
stops the timer (`timers.ack := FAR` or `Timers::NONE`). -/
theorem slotInv_tick_calm
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    (h : SlotInv laws config key cs l clk ro ao i row)
    (hft : HasFourTuple row.state)
    (hnow : now = clk)
    (hcalm : TickCalm row now)
    (hack_pos : HasFourTuple row.state → row.state ≠ .SynSent → row.timers.ack ≠ seq.FAR →
      0 < row.recv.unacknowledged.val)
    (hrun : output.Conn.tick bR bM eR eM row now = ok row1) :
    SlotInv laws config key cs l clk ro ao i row1 ∧
    row1.state = row.state ∧ row1.generation = row.generation ∧ row1.ends = row.ends ∧
    row1.bound = row.bound ∧ row1.reset = row.reset ∧ row1.reports = row.reports ∧
    row1.retrans.negative_advice_owed = row.retrans.negative_advice_owed ∧
    (row1.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    (∀ inc, RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row1 inc) := by
  subst hnow
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfr⟩ := h.slot_wf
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
  obtain ⟨row', htick, hearly, _, hwake⟩ := hspec
  rw [hrun] at htick
  have hr1 : row1 = row' := ok_inj htick
  subst hr1
  have h0 := slotInv_now_bump h hle (Nat.le_refl _)
  by_cases hw : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val
  swap
  · have heq := hearly ⟨hw, hcalm.1⟩
    subst heq
    exact ⟨h0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun inc hm => TcpLayerTopTimersTickRfc.rmi_now_bump hm hle⟩
  obtain ⟨hut, hfar, hret⟩ := hcalm.2 hw
  obtain ⟨closed, rowI, hidl, _, hcf⟩ := hwake ⟨hw, hcalm.1⟩
  have hA := slotInv_owes_true h0 hft
  obtain ⟨rI', hI'⟩ := idle_due_kept_of bR bM eR eM
    ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn) now
    (fun _ => a2) hidle ⟨hut, hfar⟩
  have hpair : (closed, rowI) = (false, rI') := ok_inj (hidl.symm.trans hI')
  have hcl : closed = false := (Prod.mk.inj hpair).1
  have hrI : rowI = rI' := (Prod.mk.inj hpair).2
  subst hcl
  subst hrI
  obtain ⟨hk, _⟩ := idle_due_kept bR bM eR eM
    ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn) rowI now
    (fun _ => a2) hidle hI'
  have hB := slotInv_idle_kept hA hft rfl hk
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, _, _, f15, f16, _, _, _, _, _⟩ :=
    idleKept_fields hk
  have g1 : rowI.state = row.state := f1
  have g2 : rowI.generation = row.generation := f2
  have g3 : rowI.ends = row.ends := f3
  have g4 : rowI.bound = row.bound := f4
  have g5 : rowI.reset = row.reset := f5
  have g6 : rowI.reports = row.reports := f6
  have g7 : rowI.retrans = row.retrans := f7
  have g8 : rowI.cold_mask = row.cold_mask := f8
  have g9 : rowI.owes = true := f9
  have g10 : rowI.send = row.send := f10
  have g11 : rowI.recv = row.recv := f11
  have g12 : rowI.ecn = row.ecn := f12
  have g15 : rowI.timers.retransmit = row.timers.retransmit := f15
  have g16 : rowI.timers.ack = row.timers.ack := f16
  have hftI : HasFourTuple rowI.state := by rw [g1]; exact hft
  have hrmiI : ∀ inc, RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) rowI inc := fun inc hm =>
    rmi_idle_kept (TcpLayerTopTimersTickRfc.rmi_owes_true (TcpLayerTopTimersTickRfc.rmi_now_bump hm hle))
      (Nat.le_refl _) (fun _ => Nat.le_trans a21 hle) hk
  obtain ⟨row2, hstep, a', at', pt', wt', hack_s, hpers_s, hwt, hrow1⟩ := hcf rfl
  subst hrow1
  by_cases hrt : rowI.timers.retransmit.val ≤ now.val ∧ rowI.timers.retransmit.val < seq.FAR.val
  · -- ECN timer-hold release
    have hrt0 : row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val := by
      rw [← g15]; exact hrt
    obtain ⟨hmx, hhold⟩ := hret hrt0
    have hmaxI : rowI.send.una = rowI.send.max := by rw [g10]; exact hmx
    have hholdI : rowI.ecn.timer_hold = false := by rw [g12]; exact hhold
    have hnlt : ¬ rowI.send.una.val < rowI.send.max.val := by rw [hmaxI]; exact Nat.lt_irrefl _
    have hstep' : conn.Conn.refresh_cold_mask bR bM eR eM
        { rowI with
          timers := { rowI.timers with retransmit := seq.FAR },
          ecn := { rowI.ecn with timer_hold := false } } = ok row2 := by
      rw [ite_eq_left_of_eq_true _ _ (eq_true hrt), ite_eq_right_of_eq_false _ _ (eq_false hnlt)] at hstep
      exact hstep
    obtain ⟨w, _, hwv⟩ := TcpLayerTopTimersTickRow.timers_settle_spec row2.timers
    obtain ⟨hC, hr2, hbit⟩ := slotInv_ecn_hold_clear bR bM eR eM hB hftI hmaxI hholdI hstep' hwv
    have k1 : row2.state = row.state := (congrArg conn.Conn.state hr2).trans g1
    have k16 : row2.timers.ack = row.timers.ack :=
      (congrArg (fun r => r.timers.ack) hr2).trans g16
    have k11 : row2.recv = row.recv := (congrArg conn.Conn.recv hr2).trans g11
    have hftC : HasFourTuple row2.state := by rw [k1]; exact hft
    have hposC := ack_pos_transfer (now := now) k1 k16 k11 hft hack_pos
    have hT := slotInv_tick_tail hC hftC ((congrArg conn.Conn.owes hr2).trans g9)
      (tick_ack_cases hack_s) (ite_eq_cases hpers_s) hwt hposC
    refine ⟨hT, k1, (congrArg conn.Conn.generation hr2).trans g2,
      (congrArg conn.Conn.ends hr2).trans g3, (congrArg conn.Conn.bound hr2).trans g4,
      (congrArg conn.Conn.reset hr2).trans g5, (congrArg conn.Conn.reports hr2).trans g6,
      (congrArg (fun r => r.retrans.negative_advice_owed) hr2).trans
        (congrArg conn.RetransLimits.negative_advice_owed g7),
      hbit.trans (by rw [g8]), fun inc hm => ?_⟩
    have hm2 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row2 inc := by
      rw [hr2]
      exact TcpLayerTopTimersTickRfc.rmi_ecn_hold_clear (hrmiI inc hm) hholdI
    exact rmi_tick_tail_of (row := { row2 with timers := { row2.timers with wake := w } })
      (rmi_wake_set w hm2) (tick_ack_cases hack_s) hposC
  · -- retransmission timer not reached
    have hstep' : row2 = rowI := by
      rw [ite_eq_right_of_eq_false _ _ (eq_false hrt)] at hstep
      exact hstep
    subst hstep'
    have hpos := ack_pos_transfer (now := now) g1 g16 g11 hft hack_pos
    have hT := slotInv_tick_tail hB hftI g9 (tick_ack_cases hack_s) (ite_eq_cases hpers_s) hwt hpos
    refine ⟨hT, g1, g2, g3, g4, g5, g6, congrArg conn.RetransLimits.negative_advice_owed g7, by rw [g8],
      fun inc hm => rmi_tick_tail_of (hrmiI inc hm) (tick_ack_cases hack_s) hpos⟩

end

#print axioms slotInv_tick_calm

end TcpLayerTopTimersTickCalm
