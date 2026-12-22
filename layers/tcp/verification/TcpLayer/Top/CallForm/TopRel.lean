import RfcFormTcpCalls
import RfcFormTcpCalls.Bridge
import LayerRfc
import Pool
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Top.CallForm.PseudoHeaderOnesSumSwap
import TcpLayer.Top.CallForm.OwedEncodes
import TcpLayer.Top.CallForm.ClockLog
import TcpLayer.Top.CallForm.HostNoConn

/-! # The relation `tcp_meets_rfc_quiet_of_rows` keeps

`topRel`: the rows stay closed, no report is owed, the only deferral is the owed-reset
queue's, the queue matches the log's owed replies (`QueueMatch`), the log's host events
name no connection (`HostNoConnOk`), its times do not decrease, the clock stays within
the log, and the log is kept against what crossed (`Kept`).

The lemmas after it are the facts every call of `tcp_meets_rfc_quiet_of_rows` uses to step the
relation: such a log is recoverable and allowed, a call at its clock keeps the clock
within the log, a clock tick keeps the log's queues, and stepping the clock keeps
`QueueMatch`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTop

variable {M Bf Rn Rw Ow : Type}

/-- Every connection row in a quiet table has an empty resolution marker, and no OPEN has
given it a generation, and no application released it. -/
def RowsUntagged (mem : memory.Memory M Bf Rn Rw Ow) (table : Rw) : Prop :=
  ∀ i row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row table i = ok (some row) →
    row.incarnation.wait_v6 = 0#u64 ∧ row.generation = 0#u64 ∧ row.orphaned = false

theorem RowsUntagged.of_reads {mem : memory.Memory M Bf Rn Rw Ow} {before after : Rw}
    (reads : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before j)
    (untagged : RowsUntagged mem before) : RowsUntagged mem after :=
  fun i row read => untagged i row ((reads i).symm.trans read)

/-- The relation `tcp_meets_rfc_quiet_of_rows` keeps between the host, the RFC log and what crossed. -/
abbrev topRel (mem : memory.Memory M Bf Rn Rw Ow)
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (cap : Nat) (n : Usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (rfc : Rfc (TcpProtoSpec.HostCalls.CallsEv Msg) (TcpProtoSpec.HostCalls.CallsBelow Msg)
      TcpProtoSpec.HostForm.Up TcpProtoSpec.HostForm.Above TcpProtoSpec.HostForm.Down)
    (rd : Reading (TcpProtoSpec.HostCalls.CallsBelow Msg) TcpProtoSpec.HostForm.Up
      TcpProtoSpec.HostForm.Above TcpProtoSpec.HostForm.Down
      (Took Bl Nr) (Told Ab Empty Nr) (Asked fictionet_core.layer.NoUnit Ur Empty) (Item Rd Rf))
    (rowsOk : Rw → Prop) :
    Tcp M Bf Rn Rw Ow → List (TcpProtoSpec.HostCalls.CallsEv Msg) →
      List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Empty Empty Nr) → Prop :=
  fun s l h =>
    ∃ q,
      ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows ∧
      s.reports_owed = false ∧
      (s.deferred_mask = 0#u8 ∨ (s.deferred_mask = DEFERRED_OWED ∧ 0 < s.owed_len.val)) ∧
      QueueMatch lw cap s q ∧
      TcpProtoSpec.HostCalls.owedState l = some { replies := q, aborts := [] } ∧
      TcpProtoSpec.HostCalls.pendingReports l = some [] ∧
      TcpProtoSpec.HostCalls.NonDecreasing l ∧
      HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l) ∧
      (s.clock.val ≤ max (rfc.latest l) s₀.clock.val ∧ rfc.latest l < seq.FAR.val) ∧
      rowsOk s.rows ∧ Kept rfc rd l h

/-- The relation reads no stashed cookie MTU. -/
theorem topRel_cookie_ack_mtu (mem : memory.Memory M Bf Rn Rw Ow)
    {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst}
    {cap : Nat} {n : Usize} {s₀ : Tcp M Bf Rn Rw Ow}
    {rfc : Rfc (TcpProtoSpec.HostCalls.CallsEv Msg) (TcpProtoSpec.HostCalls.CallsBelow Msg)
      TcpProtoSpec.HostForm.Up TcpProtoSpec.HostForm.Above TcpProtoSpec.HostForm.Down}
    {rd : Reading (TcpProtoSpec.HostCalls.CallsBelow Msg) TcpProtoSpec.HostForm.Up
      TcpProtoSpec.HostForm.Above TcpProtoSpec.HostForm.Down
      (Took Bl Nr) (Told Ab Empty Nr) (Asked fictionet_core.layer.NoUnit Ur Empty) (Item Rd Rf)}
    {s : Tcp M Bf Rn Rw Ow} {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
    {h : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Empty Empty Nr)} (c : U32)
    {rowsOk : Rw → Prop}
    (H : topRel mem lw cap n s₀ rfc rd rowsOk s l h) :
    topRel mem lw cap n s₀ rfc rd rowsOk { s with cookie_ack_mtu := c } l h := by
  obtain ⟨q, h1, h2, h3, h4, rest⟩ := H
  exact ⟨q, h1, h2, h3, (by cases h4; constructor <;> assumption), rest⟩

/-- A log the form allows says of every RECEIVE the host refused what it must. -/
theorem recv_of_kept {Secret : Type}
    {cfgOf : Secret → TcpProtoSpec.LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : TcpProtoSpec.EndpointConfig}
    {rd : Reading (TcpProtoSpec.HostCalls.CallsBelow Msg) TcpProtoSpec.HostForm.Up
      TcpProtoSpec.HostForm.Above TcpProtoSpec.HostForm.Down
      (Took Bl Nr) (Told Ab Empty Nr) (Asked fictionet_core.layer.NoUnit Ur Empty) (Item Rd Rf)}
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
    {h : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Empty Empty Nr)}
    (kept : Kept (TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg) rd l h) :
    TcpProtoSpec.HostCalls.HostReceiveRefusedOk l
      fun _ _ => False :=
  kept.allowed.2.2.2.2.2.2.2

/-- The rule on a refused RECEIVE for the log of a `Kept` hypothesis, or for that log with
events added that refuse none. -/
macro "recv_kept" : tactic =>
  `(tactic| first
    | exact recv_of_kept (by assumption)
    | exact TcpProtoSpec.HostCalls.hostReceiveRefusedOk_append (recv_of_kept (by assumption))
        (by receive_quiet)
    | exact TcpProtoSpec.HostCalls.hostReceiveRefusedOk_append
        (TcpProtoSpec.HostCalls.hostReceiveRefusedOk_append (recv_of_kept (by assumption))
          (by receive_quiet)) (by receive_quiet))

/-- A log whose host events name no connection, with only replies owed, no report pending
and non-decreasing times, is recoverable at every time. -/
theorem topRel_recoverable {Secret : Type}
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : TcpProtoSpec.EndpointConfig)
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {q : List TcpProtoSpec.HostCalls.QueuedReply}
    (hnc : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l))
    (hq : TcpProtoSpec.HostCalls.owedState l = some { replies := q, aborts := [] })
    (hprs : TcpProtoSpec.HostCalls.pendingReports l = some [])
    (hnd : TcpProtoSpec.HostCalls.NonDecreasing l)
    (recv : TcpProtoSpec.HostCalls.HostReceiveRefusedOk l
      (fun _ _ => False) := by recv_kept) (t : Nat) :
    (TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg).Recoverable l t :=
  TcpProtoSpec.HostCalls.recoverable_of_hostFinished
    (hostFinished_of_noConn cfgOf secret tolPpm cfg hnc hnd) hq hprs hnd
    (unmatchedIcmp_of_noConn hnc) (hostThrottle_of_noConn hnc) (pathLimit_of_noConn hnc recv).1 recv t

/-- Such a log is allowed. -/
theorem topRel_allowed {Secret : Type}
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : TcpProtoSpec.EndpointConfig)
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {q : List TcpProtoSpec.HostCalls.QueuedReply}
    (hnc : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l))
    (hq : TcpProtoSpec.HostCalls.owedState l = some { replies := q, aborts := [] })
    (hprs : TcpProtoSpec.HostCalls.pendingReports l = some [])
    (hnd : TcpProtoSpec.HostCalls.NonDecreasing l)
    (recv : TcpProtoSpec.HostCalls.HostReceiveRefusedOk l
      (fun _ _ => False) := by recv_kept) :
    (TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg).Allowed l :=
  ⟨TcpProtoSpec.HostForm.form_finished_allowed
      (hostFinished_of_noConn cfgOf secret tolPpm cfg hnc hnd),
    ⟨_, hq⟩, ⟨_, hprs⟩, hnd, unmatchedIcmp_of_noConn hnc, hostThrottle_of_noConn hnc,
    pathLimit_of_noConn hnc recv⟩

/-- A call that steps the host's clock to `effNow` and logs an event at the call's clock
keeps the clock within the log. -/
theorem clock_step_effNow {E B U W D : Type} (r : Rfc E B U W D) (s₀ : Tcp M Bf Rn Rw Ow)
    {s : Tcp M Bf Rn Rw Ow} {l : List E} {e : E} (now : U64) (s' : Tcp M Bf Rn Rw Ow)
    (h : s.clock.val ≤ max (r.latest l) s₀.clock.val ∧ r.latest l < seq.FAR.val)
    (hs' : s'.clock = TcpLayerStepClock.effNow s now)
    (he : r.time e = some (r.clock l now)) :
    s'.clock.val ≤ max (r.latest (l ++ [e])) s₀.clock.val ∧
      r.latest (l ++ [e]) < seq.FAR.val := by
  rw [hs']
  exact TcpLayerTopClock.clock_step r h (Nat.le_of_eq (TcpLayerStepClock.effNow_val _ now)) he

/-- A clock tick at or after the log's latest time keeps the owed replies, the pending
reports, the non-decreasing times and `HostNoConnOk`. -/
theorem tick_keeps {Secret : Type}
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : TcpProtoSpec.EndpointConfig)
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {q : List TcpProtoSpec.HostCalls.QueuedReply}
    (t : Nat)
    (hle : (TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg).latest l ≤ t)
    (hnc : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l))
    (hoq : TcpProtoSpec.HostCalls.owedState l = some { replies := q, aborts := [] })
    (hprs : TcpProtoSpec.HostCalls.pendingReports l = some [])
    (hnd : TcpProtoSpec.HostCalls.NonDecreasing l) :
    TcpProtoSpec.HostCalls.owedState (l ++ [.clockTick t]) = some { replies := q, aborts := [] } ∧
    TcpProtoSpec.HostCalls.pendingReports (l ++ [.clockTick t]) = some [] ∧
    TcpProtoSpec.HostCalls.NonDecreasing (l ++ [.clockTick t]) ∧
    HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [.clockTick t])) := by
  refine ⟨?_, ?_, nonDecreasing_snoc cfgOf secret tolPpm cfg hnd rfl hle, ?_⟩
  · unfold TcpProtoSpec.HostCalls.owedState at hoq ⊢
    rw [TcpProtoSpec.HostCalls.owedFrom_append, hoq]; rfl
  · unfold TcpProtoSpec.HostCalls.pendingReports at hprs ⊢
    rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprs]; rfl
  · rw [TcpProtoSpec.HostCalls.toHostLog_append]
    simpa [TcpProtoSpec.HostCalls.toHostLog] using hnc

/-- Stepping the clock keeps `QueueMatch`. -/
theorem queueMatch_clockAt {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (cap : Nat) (s : Tcp M Bf Rn Rw Ow) (q : List TcpProtoSpec.HostCalls.QueuedReply) (now : U64)
    (hqm : QueueMatch lw cap s q) :
    QueueMatch lw cap (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) q := by
  by_cases hgt : TcpLayerStepClock.clockAt now > s.clock
  · simp only [hgt, ↓reduceIte]
    exact
      (hqm.frame rfl rfl rfl)
  · simp only [hgt, ↓reduceIte]
    exact hqm

end TcpLayerTop
