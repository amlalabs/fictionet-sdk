import TcpLayer.Effect.Tcp.PullReport
import TcpLayer.Effect.Tcp.PullReportLoop
import TcpLayer.Lemmas.Close.Pull
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Top.Calls.FailedV6
import TcpLayer.Top.Wake.NeverWakes

/-! # The calls that leave alone a host that never asks to be woken

The device MTU, the lesson about a path, `unblocked`, a failed IPv6 lookup, the pull of a report and the wait of held text. -/

open Aeneas Aeneas.Std Result fictionet_core
open fictionet_layer_tcp Machines.Storage
open TcpLayerTopInv (tcpTakes)

set_option autoImplicit false

namespace TcpTop

variable {TM B G C O : Type} {mem : memory.Memory TM B G C O}

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "wake" => Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem

theorem never_wakes_same (law : RowsLawful rowOps) {host next : Tcp TM B G C O}
    (idle : TcpHostSound mem host ∧ wake host = ok core.num.U64.MAX)
    (rows : next.rows = host.rows) (owed : next.owed_len = host.owed_len) (ring : next.owed = host.owed)
    (mask : next.deferred_mask = host.deferred_mask) (clock : next.clock = host.clock) :
    TcpHostSound mem next ∧ wake next = ok core.num.U64.MAX :=
  never_wakes_of_rows law idle (by rw [rows]; exact .refl mem _) owed ring
    (by unfold tcpRowsDeferred; rw [mask]; exact id) (by unfold TcpClockHigh; rw [clock])
    (by rw [clock]; exact idle.1.clock)

/-- Clearing the deferral of a resting host changes no row. -/
theorem never_wakes_clear_deferred (law : RowsLawful rowOps) {host next : Tcp TM B G C O} {count : Usize}
    (idle : TcpHostSound mem host ∧ wake host = ok core.num.U64.MAX) (countRead : (rowOps).count host.rows = ok count)
    (run : Tcp.clear_deferred mem host = ok next) :
    (TcpHostSound mem next ∧ wake next = ok core.num.U64.MAX) ∧
    next = { host with rows := next.rows, deferred_mask := 0#u8, deferred_at := seq.FAR } := by
  obtain ⟨rows, cleared, countEq, read⟩ :=
    TcpLayerTopTimersDeferred.clear_deferred_spec mem law host (fun _ => ⟨count, countRead⟩)
  obtain rfl := Library.ok_inj (cleared.symm.trans run)
  refine ⟨never_wakes_of_rows law idle ⟨countEq, fun i row readRow => ?_⟩ rfl rfl ?_ .rfl idle.1.clock, rfl⟩
  · have lt : i.val < count.val := by
      by_contra past
      have := law.2.2.1 rows count i (countEq.trans countRead) (by omega)
      rw [readRow] at this
      cases Library.ok_inj this
    obtain ⟨old, ⟨_, oldCount, _, oldRead⟩, eq⟩ := (read i row).1 ⟨count, countEq.trans countRead, lt, readRow⟩
    refine ⟨old, oldRead, ?_⟩
    have rest := ((never_wakes_rest law idle).rows count i old countRead lt oldRead).1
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

theorem never_wakes_unblocked (law : RowsLawful rowOps) {host next : Tcp TM B G C O}
    (idle : TcpHostSound mem host ∧ wake host = ok core.num.U64.MAX)
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked mem host = ok next) :
    TcpHostSound mem next ∧ wake next = ok core.num.U64.MAX := by
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked at run
  split at run
  · obtain ⟨count, countRead⟩ := idle.1.counted
    exact (never_wakes_clear_deferred law idle countRead run).1
  · cases Library.ok_inj run; exact idle

theorem never_wakes_set_device_mtu (law : RowsLawful rowOps) {host next : Tcp TM B G C O} {mtu : U32}
    (idle : TcpHostSound mem host ∧ wake host = ok core.num.U64.MAX)
    (run : Tcp.set_device_mtu mem host mtu = ok next) : TcpHostSound mem next ∧ wake next = ok core.num.U64.MAX := by
  unfold Tcp.set_device_mtu at run
  cases Library.ok_inj run
  exact never_wakes_same law idle rfl rfl rfl rfl rfl

theorem never_wakes_learned (law : RowsLawful rowOps) {host next : Tcp TM B G C O} {lesson}
    (idle : TcpHostSound mem host ∧ wake host = ok core.num.U64.MAX)
    (run : Tcp.Insts.Fictionet_coreLayerLearnsTooBig.learned mem host = ok (lesson, next)) :
    TcpHostSound mem next ∧ wake next = ok core.num.U64.MAX := by
  unfold Tcp.Insts.Fictionet_coreLayerLearnsTooBig.learned at run
  cases (Library.ok_pair_inj run).2
  exact never_wakes_same law idle rfl rfl rfl rfl rfl

theorem never_wakes_failed_v6 (law : RowsLawful rowOps) {host next : Tcp TM B G C O} {now : U64} {token : U128}
    (idle : TcpHostSound mem host ∧ wake host = ok core.num.U64.MAX)
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6 mem host now token = ok next) :
    TcpHostSound mem next ∧ wake next = ok core.num.U64.MAX := by
  obtain ⟨counts, read⟩ := TcpLayerTop.failed_v6_rows law run
  rw [(TcpLayerTop.failed_v6_frame run).1]
  refine never_wakes_of_rows law idle ⟨counts, fun i row readRow => ?_⟩ rfl rfl id .rfl idle.1.clock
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
private theorem take_report_reported {row next : conn.Conn B G} {report}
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
        have reported := take_report_reported take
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

theorem callTime_low {now : U64} (low : now.val < seq.FAR.val / 2) : Machines.callTime now = now.val := by
  unfold Machines.callTime
  have := seq.FAR_val
  have : U64.max = 18446744073709551615 := U64.max_eq
  omega

/-- The clock moves on, no further than a time that is not high. -/
private theorem never_wakes_tick (law : RowsLawful rowOps) {host : Tcp TM B G C O} {now clock : U64}
    (idle : TcpHostSound mem host ∧ wake host = ok core.num.U64.MAX)
    (low : now.val < seq.FAR.val / 2)
    (moved : host.clock.val ≤ clock.val ∧ clock.val ≤ max host.clock.val (Machines.callTime now)) :
    TcpHostSound mem { host with clock } ∧ wake { host with clock } = ok core.num.U64.MAX := by
  rw [callTime_low low] at moved
  have below := idle.1.clock
  exact never_wakes_of_rows law idle (.refl mem _) rfl rfl id (by unfold TcpClockHigh; dsimp only; omega) (by dsimp only; omega)

/-- A pull of one report keeps the host at rest. -/
theorem never_wakes_pull (law : RowsLawful rowOps) {host next : Tcp TM B G C O} {now : U64} {report}
    (idle : TcpHostSound mem host ∧ wake host = ok core.num.U64.MAX) (low : now.val < seq.FAR.val / 2)
    (run : (tcpTakes mem).pull host now = ok (report, next)) : TcpHostSound mem next ∧ wake next = ok core.num.U64.MAX := by
  rw [show (tcpTakes mem).pull host now = _ from TcpLayerTopClosePull.takes_pull_spec mem host now] at run
  split at run
  · let begun := if host.clock.val < (TcpLayerStepClock.clockAt now).val then
      { host with clock := TcpLayerStepClock.clockAt now } else host
    have rested : TcpHostSound mem begun ∧ wake begun = ok core.num.U64.MAX := by
      dsimp only [begun]
      split
      · exact never_wakes_tick law idle low (by rw [← TcpLayerStepClock.clockAt_val]; omega)
      · exact idle
    rw [TcpEffect.Tcp.pull_report_eq] at run
    obtain ⟨count, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨p, rows, owed⟩, loop, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    exact never_wakes_of_rows law rested (pull_loop_reported law count _ _ _ loop).1 rfl rfl id .rfl rested.1.clock
  · cases (Library.ok_pair_inj run).2
    exact never_wakes_tick law idle low (TcpLayerTopClosePull.quietClock_between host now)

/-- The walk that lets held text wait moves the clocks of a resting host alone. -/
theorem never_wakes_held_text_waits (law : RowsLawful rowOps) {host next : Tcp TM B G C O} {now : U64}
    (idle : TcpHostSound mem host ∧ wake host = ok core.num.U64.MAX) (low : now.val < seq.FAR.val / 2)
    (run : Tcp.held_text_waits mem host now = ok next) : TcpHostSound mem next ∧ wake next = ok core.num.U64.MAX := by
  cases (TcpEffect.held_text_waits_effect mem).mp run with
  | timed => exact idle
  | walk _ counted walk =>
    have clock := TcpLayerStepClock.effNow_val host now
    rw [callTime_low low] at clock
    obtain ⟨high, below⟩ := tcp_clock_step low (.inr clock) idle.1.clock
    let at_ (rows : C) : Tcp TM B G C O :=
      { host with text_untimed := false, clock := TcpLayerStepClock.effNow host now, rows }
    suffices ∀ {n i : Usize} {rows last : C},
        Loop.LoopFold n (TcpEffect.HeldTextStep mem host.key host.micros (TcpLayerStepClock.effNow host now)) i rows last →
        (rowOps).count rows = ok n → (TcpHostSound mem (at_ rows) ∧ wake (at_ rows) = ok core.num.U64.MAX) →
        (TcpHostSound mem (at_ last) ∧ wake (at_ last) = ok core.num.U64.MAX) from
      this walk counted (never_wakes_of_rows law idle (.refl mem _) rfl rfl id high below)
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
          obtain ⟨_, rfl⟩ := heldRow_quiet mem (idle.1.row i row read)
            ((never_wakes_rest law idle).rows n i row counted inside read).1.owes held
          exact (reported_write law borrowed (.inr ⟨row, _, rfl, rfl, .clocked _⟩)).1
      exact rest (reported.count.trans counted) (never_wakes_of_rows law idle reported rfl rfl id .rfl idle.1.clock)

end TcpTop
