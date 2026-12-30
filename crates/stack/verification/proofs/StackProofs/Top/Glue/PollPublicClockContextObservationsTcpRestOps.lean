import TcpLayer.Top.Wake.Never
import StackProofs.Top.Glue.PollEntryPrefixPullRuns
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Top.Calls.FailedV6
import TcpLayer.Top.Wake.QuietRow
import TcpLayer.Effect.Tcp.PullReport
import TcpLayer.Effect.Tcp.PullReportLoop
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec

/-! # What a poll does to a resting TCP host without a TCP arrival

A resting host stays at rest through the device MTU, the lesson about a path,
`unblocked`, a failed IPv6 lookup, the pull of its reports, the wait of held text, and `prepare`, which
answers no segment. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_tcp Machines.Storage
open TcpTop (TcpClockHigh TcpHostRest TcpHostSound TcpRowRest TcpRowSettled tcpRowsDeferred)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM B G C O : Type}

/-- A resting host with the facts of a reached TCP state. A half-open connection whose SYN,ACK
waits has no user timeout. -/
structure TcpHostIdle (mem : memory.Memory TM B G C O) (host : Tcp TM B G C O) : Prop where
  rest : TcpHostRest mem host
  sound : TcpHostSound mem host
  untimed : ∀ count (i : Usize) row,
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok count → i < count →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows i = ok (some row) →
    row.incarnation.state = .SynReceived → TcpEffect.undelivered row = true → row.settings.user_timeout_ms = seq.FAR

/-- A resting host has no timer, so a SYN,ACK can wait in the clock's upper half alone, where a row at rest has no user
timeout. -/
theorem TcpHostIdle.of_rest {mem : memory.Memory TM B G C O} {host : Tcp TM B G C O} (rest : TcpHostRest mem host)
    (sound : TcpHostSound mem host) : TcpHostIdle mem host := by
  refine ⟨rest, sound, fun count i row counted inside read halfOpen waits => ?_⟩
  obtain ⟨still, settled⟩ := rest.rows count i row counted inside read
  rcases settled (sound.armed count i row counted inside read halfOpen waits still.wake) with
    closed | listens | ⟨-, -, -, -, off⟩
  · exact nomatch halfOpen.symm.trans closed
  · exact nomatch halfOpen.symm.trans listens
  · exact (sound.row i row read).untimed off

section Rows

variable (mem : memory.Memory TM B G C O)
local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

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
    (reported : TcpRowReported row next) (sound : TcpTop.RowSound row) (fewer : deferred' = true → deferred = true)
    (rest : TcpRowRest mem deferred row) : TcpRowRest mem deferred' next := by
  cases reported with
  | same => exact ⟨rest.wake, fun h => rest.mark (fewer h), rest.owes⟩
  | reported reports changed wait soft =>
    exact ⟨rest.wake, fun h => rest.mark (fewer h), fun owes =>
      ⟨(rest.owes owes).1, (plan_reads_no_report mem row reports changed wait soft).trans (rest.owes owes).2⟩⟩
  | clocked now =>
    exact ⟨rest.wake, fun h => rest.mark (fewer h), fun owes =>
      ⟨(rest.owes owes).1, TcpTop.plan_nothing_later mem sound now (rest.owes owes).2⟩⟩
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

/-- A host that keeps its ring and its deferral, or drops it, and whose rows only
changed their reports stays at rest at any clock in the lower half. -/
theorem TcpHostIdle.of_rows {host next : Tcp TM B G C O} (idle : TcpHostIdle mem host)
    (rows : TcpRowsReported mem host.rows next.rows) (owed : next.owed_len = host.owed_len)
    (ring : next.owed = host.owed)
    (fewer : tcpRowsDeferred next = true → tcpRowsDeferred host = true)
    (high : TcpClockHigh next ↔ TcpClockHigh host) (clock : next.clock.val < seq.FAR.val) :
    TcpHostIdle mem next := by
  have untimed : ∀ count (i : Usize) row, (rowOps).count next.rows = ok count → i < count →
      (rowOps).row next.rows i = ok (some row) → row.incarnation.state = .SynReceived →
      TcpEffect.undelivered row = true → row.settings.user_timeout_ms = seq.FAR := fun count i row read lt readRow => by
    obtain ⟨old, oldRead, reported⟩ := rows.row i row readRow
    have := idle.untimed count i old (rows.count.symm.trans read) lt oldRead
    cases reported <;> exact this
  refine ⟨⟨owed.trans idle.rest.owed, fun count i row read lt readRow => ?_⟩,
    ⟨idle.sound.counted.imp fun _ read => rows.count.trans read, clock, by rw [ring]; exact idle.sound.ring,
      fun i row readRow => ?_, fun count i row read lt readRow => ?_⟩, untimed⟩
  · obtain ⟨old, oldRead, reported⟩ := rows.row i row readRow
    obtain ⟨rest, settled⟩ := idle.rest.rows count i old (rows.count.symm.trans read) lt oldRead
    exact ⟨reported.rest mem (idle.sound.row i old oldRead) fewer rest, fun h => reported.row_settled (settled (high.mp h))⟩
  · obtain ⟨old, oldRead, reported⟩ := rows.row i row readRow
    have sound := idle.sound.row i old oldRead
    cases reported with
    | same => exact sound
    | reported | clocked => exact sound.frame id
    | settled => exact sound.frame nofun
  · obtain ⟨old, oldRead, reported⟩ := rows.row i row readRow
    have armed := idle.sound.armed count i old (rows.count.symm.trans read) lt oldRead
    cases reported <;> exact fun halfOpen waits stopped => high.mpr (armed halfOpen waits stopped)

/-- A clock step to a time in the lower half keeps the clock's half. -/
theorem tcp_clock_step {host : Tcp TM B G C O} {clock now : U64} (low : now.val < seq.FAR.val / 2)
    (step : clock.val = max host.clock.val now.val ∨ clock.val = max now.val host.clock.val)
    (below : host.clock.val < seq.FAR.val) :
    (seq.FAR.val / 2 ≤ clock.val ↔ TcpClockHigh host) ∧ clock.val < seq.FAR.val := by
  unfold TcpClockHigh
  constructor <;> omega

end Rows

section Operations

variable {mem : memory.Memory TM B G C O}
local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "TcpLay" =>
  Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal

theorem TcpHostIdle.same {host next : Tcp TM B G C O} (idle : TcpHostIdle mem host)
    (rows : next.rows = host.rows) (owed : next.owed_len = host.owed_len) (ring : next.owed = host.owed)
    (mask : next.deferred_mask = host.deferred_mask) (clock : next.clock = host.clock) : TcpHostIdle mem next :=
  idle.of_rows mem (by rw [rows]; exact .refl mem _) owed ring
    (by unfold tcpRowsDeferred; rw [mask]; exact id) (by unfold TcpClockHigh; rw [clock])
    (by rw [clock]; exact idle.sound.clock)

/-- Clearing the deferral of a resting host changes no row. -/
theorem TcpHostIdle.clear_deferred (law : RowsLawful rowOps) {host next : Tcp TM B G C O} {count : Usize}
    (idle : TcpHostIdle mem host) (countRead : (rowOps).count host.rows = ok count)
    (run : Tcp.clear_deferred mem host = ok next) :
    TcpHostIdle mem next ∧ next = { host with rows := next.rows, deferred_mask := 0#u8, deferred_at := seq.FAR } := by
  obtain ⟨rows, cleared, countEq, read⟩ :=
    TcpLayerTopTimersDeferred.clear_deferred_spec mem law host (fun _ => ⟨count, countRead⟩)
  obtain rfl := Library.ok_inj (cleared.symm.trans run)
  refine ⟨idle.of_rows mem ⟨countEq, fun i row readRow => ?_⟩ rfl rfl ?_ .rfl idle.sound.clock, rfl⟩
  · have lt : i.val < count.val := by
      by_contra past
      have := law.2.2.1 rows count i (countEq.trans countRead) (by omega)
      rw [readRow] at this
      cases Library.ok_inj this
    obtain ⟨old, ⟨_, oldCount, _, oldRead⟩, eq⟩ := (read i row).1 ⟨count, countEq.trans countRead, lt, readRow⟩
    refine ⟨old, oldRead, ?_⟩
    have rest := (idle.rest.rows count i old countRead lt oldRead).1
    have : row = old := by
      rw [eq]
      unfold TcpLayerTopTimersDeferred.walkRow
      split
      · rename_i marked
        unfold TcpLayerTopTimersDeferred.clrRow
        have zero := rest.mark marked
        split
        · rename_i set
          exact ((bne_iff_ne.mp set) zero).elim
        · rfl
      · rfl
    rw [this]; exact .same
  · intro h
    unfold tcpRowsDeferred at h
    simp only [bne_iff_ne, ne_eq] at h
    exact (h (by apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp)).elim

theorem TcpHostIdle.unblocked (law : RowsLawful rowOps) {host next : Tcp TM B G C O}
    (idle : TcpHostIdle mem host)
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem host = ok next) :
    TcpHostIdle mem next := by
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked at run
  split at run
  · obtain ⟨count, countRead⟩ := idle.sound.counted
    exact (idle.clear_deferred law countRead run).1
  · cases Library.ok_inj run; exact idle

theorem TcpHostIdle.set_device_mtu {host next : Tcp TM B G C O} {mtu : U32} (idle : TcpHostIdle mem host)
    (run : Tcp.set_device_mtu mem host mtu = ok next) : TcpHostIdle mem next := by
  unfold Tcp.set_device_mtu at run
  cases Library.ok_inj run
  exact idle.same rfl rfl rfl rfl rfl

theorem TcpHostIdle.learned {host next : Tcp TM B G C O} {lesson} (idle : TcpHostIdle mem host)
    (run : Tcp.Insts.Fictionet_coreLayerLearnsTooBig.learned mem host = ok (lesson, next)) :
    TcpHostIdle mem next := by
  unfold Tcp.Insts.Fictionet_coreLayerLearnsTooBig.learned at run
  cases (Library.ok_pair_inj run).2
  exact idle.same rfl rfl rfl rfl rfl

theorem TcpHostIdle.failed_v6 (law : RowsLawful rowOps) {host next : Tcp TM B G C O} {now : U64} {token : U128}
    (idle : TcpHostIdle mem host)
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem host now token = ok next) :
    TcpHostIdle mem next := by
  obtain ⟨counts, read⟩ := TcpLayerTop.failed_v6_rows law run
  rw [(TcpLayerTop.failed_v6_frame run).1]
  refine idle.of_rows mem ⟨counts, fun i row readRow => ?_⟩ rfl rfl id .rfl idle.sound.clock
  change (rowOps).row next.rows i = _ at readRow
  rw [read i] at readRow
  obtain ⟨old, oldRead, readRow⟩ := Library.bind_ok_inv readRow
  cases old with
  | none => cases Library.ok_inj readRow
  | some old =>
    refine ⟨old, oldRead, ?_⟩
    obtain rfl := Option.some.inj (Library.ok_inj readRow)
    dsimp only
    split
    · exact .reported _ _ _ _
    · exact .same

/-- Taking a report changes the row's reports and nothing else. -/
theorem tcp_take_report_reported {row next : conn.Conn B G} {report}
    (run : conn.Conn.take_report mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (report, next)) :
    TcpRowReported row next := by
  have shape : ∃ reports, next = { row with reports } := by
    obtain ⟨_, reports, ran, _⟩ := TcpLayerTopCloseSpec.take_report_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row
    exact ⟨reports, (Library.ok_pair_inj (run.symm.trans ran)).2⟩
  obtain ⟨reports, rfl⟩ := shape
  exact .reported reports row.changed row.incarnation.wait_v6 row.incarnation.soft_error

private theorem reported_write (law : RowsLawful rowOps) {rows : C} {index : Usize} {o : Option (conn.Conn B G)}
    {back : Option (conn.Conn B G) → C} (borrowed : (rowOps).row_mut rows index = ok (o, back))
    {next : Option (conn.Conn B G)}
    (reported : (o = none ∧ next = none) ∨ ∃ row row', o = some row ∧ next = some row' ∧ TcpRowReported row row') :
    TcpRowsReported mem rows (back next) ∧
      ∀ (j : Usize), j ≠ index → (rowOps).row (back next) j = (rowOps).row rows j := by
  rcases reported with ⟨rfl, rfl⟩ | ⟨row, row', rfl, rfl, reported⟩
  · rw [law.2.2.2 rows index back borrowed]
    exact ⟨.refl mem _, fun _ _ => rfl⟩
  · obtain ⟨found, _, read, borrowed'⟩ := law.1 rows index
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj (borrowed'.symm.trans borrowed)
    obtain ⟨count, readBack⟩ := law.2.1 rows index row back borrowed row'
    refine ⟨⟨count, fun i next readRow => ?_⟩, fun j ne => by rw [readBack j, ite_eq_right ne]⟩
    rw [readBack i] at readRow
    split at readRow
    · rename_i eq
      subst eq
      cases Library.ok_inj readRow
      exact ⟨row, read, reported⟩
    · exact ⟨next, readRow, .same⟩

private theorem pull_loop_reported (law : RowsLawful rowOps) (count : Usize) (rows : C) (owed : Bool) (index : Usize)
    {p next owedNext} (run : Tcp.pull_report_loop mem rows owed count index = ok (p, next, owedNext)) :
    TcpRowsReported mem rows next ∧
      ∀ (j : Usize), j.val < index.val → (rowOps).row next j = (rowOps).row rows j := by
  generalize distance : count.val - index.val = n
  induction n using Nat.strong_induction_on generalizing rows index with
  | _ n ih =>
  subst n
  rw [TcpEffect.Tcp.pull_report_loop_eq] at run
  by_cases inRange : index < count
  · obtain ⟨at1, added, nextVal⟩ := Loop.loopIndex_next index count inRange
    have less : count.val - at1.val < count.val - index.val := by
      change index.val < count.val at inRange
      omega
    obtain ⟨o, back, _, borrowed⟩ := law.1 rows index
    have ne {j : Usize} (lt : j.val < index.val) : j ≠ index := fun eq => by subst eq; omega
    -- the later walk starts at the next row, so the row written here is read back unchanged
    have follow {written : Option (conn.Conn B G)}
        (reported : (o = none ∧ written = none) ∨
          ∃ row row', o = some row ∧ written = some row' ∧ TcpRowReported row row')
        (run : Tcp.pull_report_loop mem (back written) owed count at1 = ok (p, next, owedNext)) :
        TcpRowsReported mem rows next ∧
          ∀ (j : Usize), j.val < index.val → (rowOps).row next j = (rowOps).row rows j := by
      obtain ⟨here, others⟩ := reported_write law borrowed reported
      obtain ⟨tail, kept⟩ := ih _ less (back written) at1 run rfl
      refine ⟨⟨tail.count.trans here.count, fun i row read => ?_⟩, fun j lt =>
        (kept j (by omega)).trans (others j (ne lt))⟩
      by_cases before : i.val < at1.val
      · rw [kept i before] at read
        exact here.row i row read
      · have : i ≠ index := fun eq => by subst eq; omega
        obtain ⟨old, oldRead, step⟩ := tail.row i row read
        exact ⟨old, (others i this).symm.trans oldRead, step⟩
    rw [ite_eq_left inRange, borrowed, Std.bind_ok] at run
    simp only [uncurry_apply_pair] at run
    cases o with
    | none =>
      rw [added, Std.bind_ok] at run
      exact follow (.inl ⟨rfl, rfl⟩) run
    | some row =>
      dsimp only at run
      split at run
      · obtain ⟨⟨report, taken⟩, take, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        have reported := tcp_take_report_reported take
        cases report with
        | none =>
          rw [added, Std.bind_ok] at run
          exact follow (.inr ⟨row, taken, rfl, rfl, reported⟩) run
        | some report =>
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, same⟩ := Library.ok_pair_inj run
          obtain ⟨rfl, _⟩ := Prod.mk.inj same
          obtain ⟨here, others⟩ := reported_write law borrowed (next := some taken) (.inr ⟨row, taken, rfl, rfl, reported⟩)
          exact ⟨here, fun j lt => others j (ne lt)⟩
      · rw [added, Std.bind_ok] at run
        exact follow (.inr ⟨row, row, rfl, rfl, .same⟩) run
  · rw [ite_eq_right inRange] at run
    obtain ⟨_, same⟩ := Library.ok_pair_inj run
    obtain ⟨rfl, _⟩ := Prod.mk.inj same
    exact ⟨.refl mem _, fun _ _ => rfl⟩

theorem call_time_low {now : U64} (low : now.val < seq.FAR.val / 2) : Machines.callTime now = now.val := by
  unfold Machines.callTime
  have := seq.FAR_val
  have : U64.max = 18446744073709551615 := U64.max_eq
  omega

/-- The clock moves on, no further than a time that is not high. -/
private theorem TcpHostIdle.tick {host : Tcp TM B G C O} {now clock : U64} (idle : TcpHostIdle mem host)
    (low : now.val < seq.FAR.val / 2)
    (moved : host.clock.val ≤ clock.val ∧ clock.val ≤ max host.clock.val (Machines.callTime now)) :
    TcpHostIdle mem { host with clock } := by
  rw [call_time_low low] at moved
  have below := idle.sound.clock
  exact idle.of_rows mem (.refl mem _) rfl rfl id (by unfold TcpClockHigh; dsimp only; omega) (by dsimp only; omega)

/-- A pull of one report keeps the host at rest. -/
theorem TcpHostIdle.pull (law : RowsLawful rowOps) {host next : Tcp TM B G C O} {now : U64} {report}
    (idle : TcpHostIdle mem host) (low : now.val < seq.FAR.val / 2)
    (run : (tcpLayerTakes mem).pull host now = ok (report, next)) : TcpHostIdle mem next := by
  rw [show (tcpLayerTakes mem).pull host now = _ from TcpLayerTopClosePull.takes_pull_spec mem host now] at run
  split at run
  · have begun : TcpHostIdle mem (if host.clock.val < (TcpLayerStepClock.clockAt now).val then
        { host with clock := TcpLayerStepClock.clockAt now } else host) := by
      split
      · exact idle.tick low (by rw [← TcpLayerStepClock.clockAt_val]; omega)
      · exact idle
    rw [TcpEffect.Tcp.pull_report_eq] at run
    obtain ⟨count, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨p, rows, owed⟩, loop, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    exact begun.of_rows mem (pull_loop_reported law count _ _ _ loop).1 rfl rfl id .rfl begun.sound.clock
  · cases (Library.ok_pair_inj run).2
    exact idle.tick low (TcpLayerTopClosePull.quietClock_between host now)

/-- A whole run of report pulls keeps the host at rest. -/
theorem TcpHostIdle.pull_run (law : RowsLawful rowOps) {host next : Tcp TM B G C O} {now : U64}
    (idle : TcpHostIdle mem host) (low : now.val < seq.FAR.val / 2) (run : TcpPullRun mem now host next) :
    TcpHostIdle mem next := by
  induction run with
  | stop pulled => exact idle.pull law low pulled
  | step _ pulled _ ih => exact ih (idle.pull law low pulled)

/-- The walk that lets held text wait moves the clocks of a resting host alone. -/
theorem TcpHostIdle.held_text_waits (law : RowsLawful rowOps) {host next : Tcp TM B G C O} {now : U64}
    (idle : TcpHostIdle mem host) (low : now.val < seq.FAR.val / 2)
    (run : Tcp.held_text_waits mem host now = ok next) : TcpHostIdle mem next := by
  cases (TcpEffect.held_text_waits_effect mem).mp run with
  | timed => exact idle
  | walk _ counted walk =>
    have clock := TcpLayerStepClock.effNow_val host now
    rw [call_time_low low] at clock
    obtain ⟨high, below⟩ := tcp_clock_step low (.inr clock) idle.sound.clock
    let at_ (rows : C) : Tcp TM B G C O :=
      { host with text_untimed := false, clock := TcpLayerStepClock.effNow host now, rows }
    suffices ∀ {n i : Usize} {rows last : C},
        Loop.LoopFold n (TcpEffect.HeldTextStep mem host.key host.micros (TcpLayerStepClock.effNow host now)) i rows last →
        (rowOps).count rows = ok n → TcpHostIdle mem (at_ rows) → TcpHostIdle mem (at_ last) from
      this walk counted (idle.of_rows mem (.refl mem _) rfl rfl id high below)
    intro n i rows last walk counted idle
    induction walk with
    | done => exact idle
    | @step i _ rows turned _ inside one _ _ rest =>
      have reported : TcpRowsReported mem rows turned := by
        cases one with
        | vacant borrowed => exact (reported_write law borrowed (.inl ⟨rfl, rfl⟩)).1
        | @row row _ _ borrowed held =>
          obtain ⟨_, _, read, again⟩ := law.1 rows i
          obtain ⟨rfl, -⟩ := Library.ok_pair_inj (borrowed.symm.trans again)
          obtain ⟨_, rfl⟩ := TcpTop.heldRow_quiet mem (idle.sound.row i row read)
            (idle.rest.rows n i row counted inside read).1.owes held
          exact (reported_write law borrowed (.inr ⟨row, _, rfl, rfl, .clocked _⟩)).1
      exact rest (reported.count.trans counted) (idle.of_rows mem reported rfl rfl id .rfl idle.sound.clock)

end Operations

#print axioms TcpHostIdle.unblocked
#print axioms TcpHostIdle.failed_v6
#print axioms TcpHostIdle.pull_run
#print axioms TcpHostIdle.held_text_waits

end StackGlue.Poll
