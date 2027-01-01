import TcpLayer.Top.Wake.Never
import TcpLayer.Top.Wake.QuietRow

/-! # A host that never asks to be woken

Such a host has nothing to do until the program makes a call or a segment comes: in the files beside this one every other call
leaves it so, and `prepare` has no segment for it. That it never asks to be woken is the answer of `wake`. `TcpHostSound` is what
every reached host is (`host_sound`). Left out: what gives such a host work again. -/

open Aeneas Aeneas.Std Result fictionet_core
open fictionet_layer_tcp Machines.Storage

set_option autoImplicit false

namespace TcpTop

variable {TM B G C O : Type}

section Rows

variable {mem : memory.Memory TM B G C O}
local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "wake" => Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem

theorem never_wakes_rest (law : RowsLawful rowOps) {host : Tcp TM B G C O}
    (idle : TcpHostSound mem host ∧ wake host = ok core.num.U64.MAX) : TcpHostRest mem host :=
  (tcp_wake_max_iff mem law idle.1).1 idle.2

/-- Such a host has no timer, so a SYN,ACK can wait in the clock's upper half alone, where a row at rest has no user timeout. -/
theorem never_wakes_untimed (law : RowsLawful rowOps) {host : Tcp TM B G C O}
    (idle : TcpHostSound mem host ∧ wake host = ok core.num.U64.MAX) {count i : Usize}
    {row : conn.Conn B G} (counted : (rowOps).count host.rows = ok count) (inside : i < count)
    (read : (rowOps).row host.rows i = ok (some row)) (halfOpen : row.incarnation.state = .SynReceived)
    (waits : TcpEffect.undelivered row = true) : row.settings.user_timeout_ms = seq.FAR := by
  obtain ⟨still, settled⟩ := (never_wakes_rest law idle).rows count i row counted inside read
  rcases settled (idle.1.armed count i row counted inside read halfOpen waits still.wake) with
    closed | listens | ⟨-, -, -, -, off⟩
  · exact nomatch halfOpen.symm.trans closed
  · exact nomatch halfOpen.symm.trans listens
  · exact (idle.1.row i row read).untimed off

variable (mem)

/-- `next` differs from `row` at most in what TCP reports up, is at a new time, or owes nothing at a new time. -/
inductive TcpRowReported (row : conn.Conn B G) : conn.Conn B G → Prop where
  | same : TcpRowReported row row
  | reported (reports : conn.Reports) (changed : Bool) (wait : U128)
      (soft : Option fictionet_interface_datagrams.IcmpMessage) :
      TcpRowReported row { row with
        reports, changed, incarnation := { row.incarnation with wait_v6 := wait, soft_error := soft } }
  | clocked (now : U64) : TcpRowReported row { row with now }
  | settled (now : U64) : TcpRowReported row { row with owes := false, now }

private theorem plan_reads_no_report (row : conn.Conn B G) (reports : conn.Reports) (changed : Bool) (wait : U128)
    (soft : Option fictionet_interface_datagrams.IcmpMessage) :
    output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst { row with
          reports, changed, incarnation := { row.incarnation with wait_v6 := wait, soft_error := soft } } =
      output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row := by
  rfl

theorem TcpRowReported.rest {deferred deferred' : Bool} {row next : conn.Conn B G}
    (reported : TcpRowReported row next) (sound : RowSound row) (fewer : deferred' = true → deferred = true)
    (rest : TcpRowRest mem deferred row) : TcpRowRest mem deferred' next := by
  cases reported with
  | same => exact ⟨rest.wake, fun h => rest.mark (fewer h), rest.owes⟩
  | reported reports changed wait soft =>
    exact ⟨rest.wake, fun h => rest.mark (fewer h), fun owes =>
      ⟨(rest.owes owes).1, (plan_reads_no_report mem row reports changed wait soft).trans (rest.owes owes).2⟩⟩
  | clocked now =>
    exact ⟨rest.wake, fun h => rest.mark (fewer h), fun owes =>
      ⟨(rest.owes owes).1, plan_nothing_later mem sound now (rest.owes owes).2⟩⟩
  | settled now => exact ⟨rest.wake, fun h => rest.mark (fewer h), fun owes => by cases owes⟩

theorem TcpRowReported.row_settled {row next : conn.Conn B G} (reported : TcpRowReported row next)
    (settled : TcpRowSettled row) : TcpRowSettled next := by
  cases reported <;> exact settled

/-- Every row of `after` is the row of `before` there, with at most its reports changed. -/
structure TcpRowsReported (before after : C) : Prop where
  count : (rowOps).count after = (rowOps).count before
  row : ∀ (i : Usize) next, (rowOps).row after i = ok (some next) →
    ∃ row, (rowOps).row before i = ok (some row) ∧ TcpRowReported row next

theorem TcpRowsReported.refl (rows : C) : TcpRowsReported mem rows rows :=
  ⟨rfl, fun _ next read => ⟨next, read, .same⟩⟩

theorem TcpRowsReported.of_agree {before after : C} (agree : RowsAgree rowOps before after) :
    TcpRowsReported mem before after :=
  ⟨agree.count.symm, fun i next read => ⟨next, (agree.row i).trans read, .same⟩⟩

variable {mem} in
/-- A host that keeps its ring and its deferral, or drops it, and whose rows only
changed their reports still never asks to be woken, with the clock in the same half of its range. -/
theorem never_wakes_of_rows (law : RowsLawful rowOps) {host next : Tcp TM B G C O}
    (idle : TcpHostSound mem host ∧ wake host = ok core.num.U64.MAX)
    (rows : TcpRowsReported mem host.rows next.rows) (owed : next.owed_len = host.owed_len)
    (ring : next.owed = host.owed)
    (fewer : tcpRowsDeferred next = true → tcpRowsDeferred host = true)
    (high : TcpClockHigh next ↔ TcpClockHigh host) (clock : next.clock.val < seq.FAR.val) :
    TcpHostSound mem next ∧ wake next = ok core.num.U64.MAX := by
  have sound : TcpHostSound mem next := by
    refine ⟨idle.1.counted.imp fun _ read => rows.count.trans read, clock, by rw [ring]; exact idle.1.ring,
      fun i row readRow => ?_, fun count i row read lt readRow => ?_⟩
    · obtain ⟨old, oldRead, reported⟩ := rows.row i row readRow
      have sound := idle.1.row i old oldRead
      cases reported with
      | same => exact sound
      | reported | clocked => exact sound.frame id
      | settled => exact sound.frame nofun
    · obtain ⟨old, oldRead, reported⟩ := rows.row i row readRow
      have armed := idle.1.armed count i old (rows.count.symm.trans read) lt oldRead
      cases reported <;> exact fun halfOpen waits stopped => high.mpr (armed halfOpen waits stopped)
  refine ⟨sound, (tcp_wake_max_iff mem law sound).2 ⟨owed.trans (never_wakes_rest law idle).owed, fun count i row read lt readRow => ?_⟩⟩
  obtain ⟨old, oldRead, reported⟩ := rows.row i row readRow
  obtain ⟨rest, settled⟩ := (never_wakes_rest law idle).rows count i old (rows.count.symm.trans read) lt oldRead
  exact ⟨reported.rest mem (idle.1.row i old oldRead) fewer rest, fun h => reported.row_settled (settled (high.mp h))⟩

/-- A clock step to a time in the lower half keeps the clock's half. -/
theorem tcp_clock_step {host : Tcp TM B G C O} {clock now : U64} (low : now.val < seq.FAR.val / 2)
    (step : clock.val = max host.clock.val now.val ∨ clock.val = max now.val host.clock.val)
    (below : host.clock.val < seq.FAR.val) :
    (seq.FAR.val / 2 ≤ clock.val ↔ TcpClockHigh host) ∧ clock.val < seq.FAR.val := by
  unfold TcpClockHigh
  constructor <;> omega

end Rows

end TcpTop
