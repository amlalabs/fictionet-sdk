import TcpLayer.Effect.Tcp.HostAbort
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.HostClose
import TcpLayer.Effect.Tcp.HostOpenActive
import TcpLayer.Effect.Tcp.HostOpenPassive
import TcpLayer.Effect.Tcp.HostReceive
import TcpLayer.Effect.Tcp.HostSend
import TcpLayer.Effect.Tcp.HostSet
import TcpLayer.Effect.Tcp.PullReport
import TcpLayer.Effect.Tcp.PullReportAt
import TcpLayer.Lemmas.Close.Pull
import TcpLayer.Lemmas.Close.Spec.HostCloseSpec
import TcpLayer.Lemmas.Walk
import TcpLayer.Top.Join.ResolutionHost

/-! # The calls of the host keep the number of rows

Every host call (`host_call_keeps_count`) and a pull of a report leave the row table with the count it had. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- `host_call (.OpenPassive row port bound)` keeps `Rows.count`. -/
theorem host_call_open_passive_keeps_count (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {row : Usize} {port : U16} {bound : fictionet_interface_streams.tcp.TcpBound}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now (.OpenPassive row port bound) = ok (ans, s')) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨now1, s1⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have hR1 : s1.rows = s.rows := (step_clock_rows clock).1
  cases (TcpLayerHostOpenPassive.host_open_passive_effect mem s1 row port bound ans s').mp run with
  | vacant | refused | busy => exact congrArg _ hR1
  | gone _ _ _ flush _ slot =>
    exact (congrArg _ (laws.rows.2.2.2 _ _ _ slot)).trans ((rowsKept_flush_row_reset laws flush).2.2.trans (congrArg _ hR1))
  | opened _ _ _ flush _ slot _ _ | failed _ _ _ flush _ slot _ _ _ =>
    exact (laws.rows.2.1 _ _ _ _ slot _).1.trans ((rowsKept_flush_row_reset laws flush).2.2.trans (congrArg _ hR1))

/-- `host_call (.OpenActive ...)` keeps `Rows.count`. -/
theorem host_call_open_active_keeps_count (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {row : Usize} {la ra : fictionet_core.addresses.Address} {lp rp : U16}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now (.OpenActive row la lp ra rp) = ok (ans, s')) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨now1, s1⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have hR1 : s1.rows = s.rows := (step_clock_rows clock).1
  rw [TcpEffect.Tcp.host_open_active_eq] at run
  simp only [TcpEffect.open_active_on_device_eq] at run
  repeat' (first
    | (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
       first
       | exact congrArg _ hR1
       | exact (congrArg _ (laws.rows.2.2.2 _ _ _ (by assumption))).trans
           ((rowsKept_flush_row_reset laws (by assumption)).2.2.trans (congrArg _ hR1))
       | exact (laws.rows.2.1 _ _ _ _ (by assumption) _).1.trans
           ((rowsKept_flush_row_reset laws (by assumption)).2.2.trans (congrArg _ hR1)))
    | (have hb := Library.bind_ok_inv run; obtain ⟨_, _, run⟩ := hb); split_pairs
    | (simp only [Aeneas.Std.uncurry_apply_pair] at run)
    | (split at run))

/-- `host_call (.Set nm setting)` keeps `Rows.count`. -/
theorem host_call_set_keeps_count (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName} {setting : fictionet_interface_streams.tcp.TcpSetting}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now (.Set nm setting) = ok (ans, s')) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨now1, s1⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have hR1 : s1.rows = s.rows := (step_clock_rows clock).1
  rw [TcpEffect.Tcp.host_set_eq] at run
  obtain ⟨⟨o, back⟩, hMut, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact (congrArg _ (laws.rows.2.2.2 _ _ _ hMut)).trans (congrArg _ hR1)
  | some row =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      rw [(laws.rows.2.1 _ _ _ _ hMut _).1, hR1]
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        rw [(laws.rows.2.1 _ _ _ _ hMut _).1, hR1]
      · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        rw [(laws.rows.2.1 _ _ _ _ hMut _).1, hR1]

/-- `host_call (.Abort nm)` keeps `Rows.count`. -/
theorem host_call_abort_keeps_count (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now (.Abort nm) = ok (ans, s')) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨now1, s1⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have hR1 : s1.rows = s.rows := (step_clock_rows clock).1
  rw [TcpEffect.Tcp.host_abort_eq] at run
  obtain ⟨⟨o, back⟩, hMut, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact (congrArg _ (laws.rows.2.2.2 _ _ _ hMut)).trans (congrArg _ hR1)
  | some row =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨res, row2⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases res with
      | Ok _ =>
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        rw [(laws.rows.2.1 _ _ _ _ hMut _).1, hR1]
      | Err _ =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        rw [(laws.rows.2.1 _ _ _ _ hMut _).1, hR1]
    · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      rw [(laws.rows.2.1 _ _ _ _ hMut _).1, hR1]

/-- `host_call (.Close nm)` keeps `Rows.count`. -/
theorem host_call_close_keeps_count (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName} {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now (.Close nm) = ok (ans, s')) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := by
  rw [TcpEffect.Tcp.host_call_eq, TcpLayerStepClock.step_clock_eq, bind_ok, uncurry_apply_pair,
    TcpLayerStepClock.stepped_eq] at run
  obtain ⟨_, _, _, ran, found, -, vacant, stale, owned⟩ := TcpLayerTopCloseSpec.host_close_spec mem laws.rows _ _ _
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (run.symm.trans ran)
  cases found with
  | none => exact congrArg _ (vacant rfl).2.1
  | some row =>
    by_cases is : TcpEffect.ownsName row nm.generation
    · obtain ⟨_, _, _, wrote, -⟩ := owned row rfl is
      exact wrote.1
    · exact (stale row rfl is).2.2.1

/-- `host_call (.Release nm)` keeps `Rows.count`. -/
theorem host_call_release_keeps_count (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now (.Release nm) = ok (ans, s')) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨now1, s1⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have hR1 : s1.rows = s.rows := (step_clock_rows clock).1
  rw [TcpEffect.Tcp.host_release_eq] at run
  obtain ⟨⟨o, restore⟩, hNm, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have hRest : ∀ x, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (restore x).rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows := by
    unfold stream.Tcp.named_mut at hNm
    obtain ⟨⟨o0, back⟩, hMut, hNm⟩ := Library.bind_ok_inv hNm
    simp only [Std.uncurry_apply_pair] at hNm
    cases o0 with
    | none =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj hNm
      intro _; exact congrArg _ (laws.rows.2.2.2 _ _ _ hMut)
    | some row =>
      obtain ⟨_, _, hNm⟩ := Library.bind_ok_inv hNm
      obtain ⟨_, _, hNm⟩ := Library.bind_ok_inv hNm
      split at hNm
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hNm
        intro _; exact (laws.rows.2.1 _ _ _ _ hMut _).1
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hNm
        intro x; cases x <;> exact (laws.rows.2.1 _ _ _ _ hMut _).1
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    rw [hRest none, hR1]
  | some row =>
    obtain ⟨closed, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    rw [hRest (some closed), hR1]

/-- Every host call keeps `Rows.count`. -/
theorem host_call_keeps_count (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {call : fictionet_interface_streams.tcp.TcpHostCall} {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now call = ok (ans, s')) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := by
  cases call with
  | OpenPassive => exact host_call_open_passive_keeps_count laws run
  | OpenActive => exact host_call_open_active_keeps_count laws run
  | Set => exact host_call_set_keeps_count laws run
  | Abort => exact host_call_abort_keeps_count laws run
  | Close => exact host_call_close_keeps_count laws run
  | Release => exact host_call_release_keeps_count laws run
  | _ =>
    rw [TcpEffect.Tcp.host_call_eq] at run
    obtain ⟨⟨_, s1⟩, clock, run⟩ := Library.bind_ok_inv run
    have same : s1.rows = s.rows := (step_clock_rows clock).1
    simp only [Std.uncurry_apply_pair, TcpEffect.Tcp.host_send_eq, TcpEffect.Tcp.host_receive_eq] at run
    repeat' (first
      | (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
         first
         | exact congrArg _ same
         | exact (congrArg _ (laws.rows.2.2.2 _ _ _ (by assumption))).trans (congrArg _ same)
         | exact (laws.rows.2.1 _ _ _ _ (by assumption) _).1.trans (congrArg _ same))
      | (have next := Library.bind_ok_inv run; obtain ⟨_, _, run⟩ := next); split_pairs
      | (simp only [Std.uncurry_apply_pair] at run)
      | (split at run))

/-- `Tcp.pull_report_at` keeps `Rows.count`. -/
theorem pull_report_at_keeps_count (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {p : fictionet_core.layer.Pulled (fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport
      fictionet_interface_streams.tcp.TcpError)}
    (run : Tcp.pull_report_at mem s now = ok (p, s')) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := by
  rw [TcpEffect.Tcp.pull_report_at_eq] at run
  obtain ⟨⟨_, s1⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have same : s1.rows = s.rows := (step_clock_rows clock).1
  have counts := run
  rw [TcpEffect.Tcp.pull_report_eq] at counts
  obtain ⟨count, read, _⟩ := Library.bind_ok_inv counts
  obtain ⟨_, _, _, pulled, out⟩ := TcpLayerTopClosePull.pull_report_spec mem laws.rows s1 count read
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj (run.symm.trans pulled)
  rcases out with ⟨_, _, skim⟩ | ⟨_, _, _, _, _, _, _, skim, _, _, _, _, counted, _⟩
  · exact skim.1.trans (congrArg _ same)
  · exact (counted.trans skim.1).trans (congrArg _ same)

#print axioms host_call_open_passive_keeps_count
#print axioms host_call_open_active_keeps_count
#print axioms host_call_set_keeps_count
#print axioms host_call_abort_keeps_count
#print axioms host_call_close_keeps_count
#print axioms host_call_release_keeps_count
#print axioms host_call_keeps_count
#print axioms pull_report_at_keeps_count

end TcpTop
