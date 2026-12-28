import TcpLayer.Lemmas.Timers.Finished.PrepareNoneContinuations
import TcpLayer.Lemmas.Timers.Deferred.UnblockedStep

/-! # An ACK the host still owes once nothing is put off

RFC 9293 3.8.6.3 (MUST-40). `DueInv.ack_deadline_armed` gives an owed ACK three places: a row that owes, a
row the layer below put off, or the ACK timer. With `deferred_mask` 0 no row is put off. Then the host
wakes at once or before the ACK is 500 ms late, and a `prepare` that has no segment leaves none late. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersPlan (planOf_total ack_owed_plan_not_nothing)

set_option autoImplicit false

namespace TcpLayerLetGo

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l es : List (CallsEv Msg)}
  {h : List LayerEv}

/-- No segment of `inc` after `x`, its event `i`, acknowledges what `x` brought. -/
def Unacked (inc : Inc Msg) (i : Nat) (x : Rx) : Prop :=
  inc.proto[i]? = some (.received x) ∧ needsAck inc.agreed (inc.proto.take i) x = true ∧
    ∀ k t, i < k → inc.proto[k]? = some (.sent t) → acksRx inc.agreed (inc.proto.take i) x t = false

/-- With nothing put off, a row whose connection owes an ACK owes a segment, or its ACK timer ends before
the ACK is 500 ms late. -/
theorem owes_or_timer (due : DueInv deviceMtu mem laws s cs l) (queue : HostQueueInv mem laws s l)
    (free : s.deferred_mask = 0#u8) {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (active : ActiveRowInc deviceMtu mem laws s cs l at_ row inc) {i : Nat} {x : Rx}
    (owed : Unacked inc i x) :
    row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ row.state ≠ .SynSent ∧
      ((row.ack_owed = true ∧ row.owes = true) ∨
        (row.timers.ack ≠ seq.FAR ∧ row.timers.ack.val < x.t + ackDelayMs)) := by
  obtain ⟨open_, connected, sent, where_⟩ :=
    due.ack_deadline_armed at_ row inc i x active owed.1 owed.2.1 owed.2.2
  refine ⟨open_, connected, sent, ?_⟩
  rcases where_ with now | ⟨-, putOff, -⟩ | timer
  · exact .inl now
  · exact absurd (queue.deferred_rows_sync ⟨at_, row, active.1, open_, putOff⟩) (by rw [free]; simp)
  · exact .inr timer

/-- With nothing put off, the wake is 0 or no ACK is 500 ms late by then. -/
theorem wake_in_time (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (due : DueInv deviceMtu mem laws s cs l) (notBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (queue : HostQueueInv mem laws s l) (free : s.deferred_mask = 0#u8) {w : U64}
    (run : (tcpTakes mem).LayerInst.wake s = ok w) {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (active : ActiveRowInc deviceMtu mem laws s cs l at_ row inc) {i : Nat} {x : Rx}
    (owed : Unacked inc i x) : w = 0#u64 ∨ w.val < x.t + ackDelayMs := by
  obtain ⟨open_, connected, sent, where_⟩ := owes_or_timer due queue free active owed
  obtain ⟨count, counted, inside, there⟩ := active.1
  by_cases reset : s.owed_len = 0#usize
  · change Tcp.earliest mem s = ok w at run
    rw [TcpLayerTopTimersChosen.earliest_spec mem s count reset free counted] at run
    rcases TcpLayerTopTimersWake.earliest_loop_spec mem laws.rows s count.val count 0#usize seq.FAR (by simp)
        (fun j r _ low read _ => planOf_total mem laws config key rows ⟨count, counted, low, read⟩) with
      ⟨-, zero⟩ | ⟨cold, m, least, ends⟩
    · rw [zero] at run; exact .inl (TcpLayerScoreboard.ok_inj run).symm
    · rcases where_ with ⟨ack, owes⟩ | ⟨armed, inTime⟩
      · obtain ⟨p, plan⟩ := planOf_total mem laws config key rows active.1
        exact absurd ⟨at_, row, p, Nat.zero_le _, inside, there, plan, owes,
          .inr (ack_owed_plan_not_nothing mem row p plan ack open_ connected sent)⟩ cold
      · have le := least.2.1 at_ row (Nat.zero_le _) inside there
        have wakes := notBefore.timers_wake_eq at_ row active.1
        have far : row.timers.ack.val < seq.FAR.val := by
          have bound := row.timers.ack.hBounds
          have ne : row.timers.ack.val ≠ seq.FAR.val := fun e => armed (UScalar.eq_of_val_eq e)
          rw [seq.FAR_val] at ne ⊢; scalar_tac
        have small : m.val ≤ row.timers.ack.val := by
          change m.val ≤ row.timers.wake.val at le
          omega
        rw [ends, TcpLayerTopTimersWake.walkEnd, ite_eq_right (by rintro ⟨rfl, -⟩; omega)] at run
        rw [← TcpLayerScoreboard.ok_inj run]
        exact .inr (by omega)
  · -- A reset owed and not put off goes at once.
    left
    change Tcp.earliest mem s = ok w at run
    have some_ : s.owed_len > 0#usize := by
      have : s.owed_len.val ≠ 0 := fun e => reset (UScalar.eq_of_val_eq e)
      change (0#usize).val < s.owed_len.val
      simp; omega
    rw [TcpEffect.Tcp.earliest_eq, TcpEffect.chosenOwed_first (s := s) (by rw [free]; simp), ite_eq_left some_] at run
    simpa using (TcpLayerScoreboard.ok_inj run).symm

/-- With nothing put off, a `prepare` that has no segment leaves no ACK 500 ms late. -/
theorem none_late (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (free : s.deferred_mask = 0#u8) {now : U64}
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (due : DueInv deviceMtu mem laws s' cs (l ++ es)) (queue : HostQueueInv mem laws s' (l ++ es))
    {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (active : ActiveRowInc deviceMtu mem laws s' cs (l ++ es) at_ row inc) {i : Nat} {x : Rx}
    (owed : Unacked inc i x) : max s.clock.val (callTime now) < x.t + ackDelayMs := by
  obtain ⟨_, -, rows, -⟩ := rel.witness
  obtain ⟨count, counted, -⟩ := rows.count_ok
  have after := TcpEffect.Tcp.choose_len_free free (TcpLayerTopTimersProgress.prepare_none_inv mem laws.rows
    s s' now count counted rel.clock_inv.clock_lt_far run)
  obtain ⟨-, -, -, where_⟩ := owes_or_timer due queue after active owed
  obtain ⟨quiet, -, late⟩ := TcpLayerTopTimersQuiet.prepare_none_quiet mem now rel run at_ row active.1
    (by rintro ⟨some_, -⟩; simp [after] at some_)
  rcases where_ with ⟨-, owes⟩ | ⟨armed, inTime⟩
  · rcases quiet with idle | ⟨-, -, -, putOff, -⟩
    · rw [idle] at owes; cases owes
    · exact absurd (by rw [after]; simp) putOff
  · have past := late armed
    change _ < row.timers.ack.val at past
    omega

end TcpLayerLetGo
