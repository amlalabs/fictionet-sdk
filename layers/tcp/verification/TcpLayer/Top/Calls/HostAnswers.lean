import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.HostOpenPassive
import TcpLayer.Effect.Tcp.HostOpenActive
import TcpLayer.Effect.Tcp.HostSet
import TcpLayer.Effect.Tcp.HostAbort
import TcpLayer.Effect.Tcp.PullReportAt
import TcpLayer.Effect.Tcp.PullReport
import TcpLayer.Effect.Tcp.PullReportLoop
import TcpLayer.Effect.Tcp.Settle
import TcpLayer.Top.Join.ResolutionHost
import TcpLayer.Top.Join.ResolutionHost.HostOpen

/-! # Answer shapes of TCP host calls

What `Tcp::host_call` answers for `OpenPassive`, `OpenActive`, `Set`, `Abort` and `Release`, and how
each changes `Tcp.generation`:
* `OpenPassive` and `OpenActive` answer either `Named { row, generation }` on the asked row with a
  strictly larger generation, or `Refused` with `generation` unchanged;
* `Set` and `Release` answer either `Taken` or `Refused ConnectionDoesNotExist`, keeping `generation`;
* `Abort` answers either `Taken` or `Refused`, keeping `generation`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- `host_call (.OpenPassive row port bound)` answers either `Named { row, generation }` with a
strictly larger generation or `Refused` with `generation` unchanged. -/
theorem host_call_open_passive_answer (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {row : Usize} {port : U16} {bound : fictionet_interface_streams.tcp.TcpBound}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now (.OpenPassive row port bound) = ok (ans, s')) :
    (∃ g, ans = .Named { row, generation := g } ∧ s.generation.val < g.val ∧ s'.generation = g) ∨
      (∃ e, ans = .Refused e ∧ s'.generation = s.generation) := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨now1, s1⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have hGen1 : s1.generation = s.generation := (step_clock_rows clock).2
  cases (TcpLayerHostOpenPassive.host_open_passive_effect mem s1 row port bound ans s').mp run with
  | vacant | refused | busy => exact .inr ⟨_, rfl, hGen1⟩
  | gone _ _ _ flush _ _ =>
    exact .inr ⟨_, rfl, (rowsKept_flush_row_reset laws flush).2.1.trans hGen1⟩
  | failed _ _ _ flush _ _ _ _ _ =>
    exact .inr ⟨_, rfl, (rowsKept_flush_row_reset laws flush).2.1.trans hGen1⟩
  | opened _ _ _ flush next _ _ _ =>
    have hGenF : _ = s.generation := (rowsKept_flush_row_reset laws flush).2.1.trans hGen1
    have grown := TcpLayerScoreboard.add_ok _ _ _ next
    rw [hGenF] at grown
    have one : (1#u64).val = 1 := rfl
    exact .inl ⟨_, rfl, by omega, rfl⟩

/-- `host_call (.OpenActive row la lp ra rp)` answers either `Named { row, generation }` with a
strictly larger generation or `Refused` with `generation` unchanged. -/
theorem host_call_open_active_answer (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {row : Usize} {la ra : fictionet_core.addresses.Address} {lp rp : U16}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now (.OpenActive row la lp ra rp) = ok (ans, s')) :
    (∃ g, ans = .Named { row, generation := g } ∧ s.generation.val < g.val ∧ s'.generation = g) ∨
      (∃ e, ans = .Refused e ∧ s'.generation = s.generation) := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨now1, s1⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have hGen1 : s1.generation = s.generation := (step_clock_rows clock).2
  rw [TcpEffect.Tcp.host_open_active_eq] at run
  simp only [TcpEffect.open_active_on_device_eq] at run
  repeat' (first
    | (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
       exact .inr ⟨_, rfl, hGen1⟩)
    | (have hb := Library.bind_ok_inv run; obtain ⟨_, _, run⟩ := hb); split_pairs
    | (simp only [Aeneas.Std.uncurry_apply_pair] at run)
    | (split at run))
  all_goals
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    first
    | exact .inr ⟨_, rfl, hGen1⟩
    | exact .inr ⟨_, rfl, (rowsKept_flush_row_reset laws (by assumption)).2.1.trans hGen1⟩
    | (have hGenF : _ = s.generation := (rowsKept_flush_row_reset laws (by assumption)).2.1.trans hGen1
       have grown := TcpLayerScoreboard.add_ok _ _ _ (by assumption)
       rw [hGenF] at grown
       have one : (1#u64).val = 1 := rfl
       exact .inl ⟨_, rfl, by omega, rfl⟩)

/-- `host_call (.Set nm setting)` answers either `Taken` or `Refused ConnectionDoesNotExist`, keeping
`generation`. -/
theorem host_call_set_answer {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName} {setting : fictionet_interface_streams.tcp.TcpSetting}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now (.Set nm setting) = ok (ans, s')) :
    (ans = .Taken ∨ ans = .Refused .ConnectionDoesNotExist) ∧ s'.generation = s.generation := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨now1, s1⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have hGen1 : s1.generation = s.generation := (step_clock_rows clock).2
  rw [TcpEffect.Tcp.host_set_eq] at run
  obtain ⟨⟨o, back⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨.inr rfl, hGen1⟩
  | some row =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact ⟨.inr rfl, hGen1⟩
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨.inl rfl, hGen1⟩
      · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨.inl rfl, hGen1⟩

/-- `host_call (.Abort nm)` answers either `Taken` or `Refused`, keeping `generation`. -/
theorem host_call_abort_answer {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now (.Abort nm) = ok (ans, s')) :
    (ans = .Taken ∨ ∃ e, ans = .Refused e) ∧ s'.generation = s.generation := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨now1, s1⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have hGen1 : s1.generation = s.generation := (step_clock_rows clock).2
  rw [TcpEffect.Tcp.host_abort_eq] at run
  obtain ⟨⟨o, back⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨.inr ⟨_, rfl⟩, hGen1⟩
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
        exact ⟨.inl rfl, hGen1⟩
      | Err _ =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨.inr ⟨_, rfl⟩, hGen1⟩
    · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact ⟨.inr ⟨_, rfl⟩, hGen1⟩

/-- `host_call (.Release nm)` answers either `Taken` or `Refused ConnectionDoesNotExist`, keeping
`generation`. -/
theorem host_call_release_answer {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now (.Release nm) = ok (ans, s')) :
    (ans = .Taken ∨ ans = .Refused .ConnectionDoesNotExist) ∧ s'.generation = s.generation := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨now1, s1⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have hGen1 : s1.generation = s.generation := (step_clock_rows clock).2
  rw [TcpEffect.Tcp.host_release_eq] at run
  obtain ⟨⟨o, restore⟩, hNm, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have hRest : ∀ x, (restore x).generation = s1.generation := by
    unfold stream.Tcp.named_mut at hNm
    obtain ⟨⟨o0, back⟩, _, hNm⟩ := Library.bind_ok_inv hNm
    simp only [Std.uncurry_apply_pair] at hNm
    cases o0 with
    | none =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj hNm
      intro _; rfl
    | some row =>
      obtain ⟨_, _, hNm⟩ := Library.bind_ok_inv hNm
      obtain ⟨_, _, hNm⟩ := Library.bind_ok_inv hNm
      split at hNm <;> (obtain ⟨_, rfl⟩ := Library.ok_pair_inj hNm; intro _; rfl)
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨.inr rfl, (hRest none).trans hGen1⟩
  | some row =>
    obtain ⟨closed, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨.inl rfl, (hRest (some closed)).trans hGen1⟩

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
  | vacant slot => rw [congrArg _ (laws.rows.2.2.2 _ _ _ slot), hR1]
  | refused _ slot => rw [(laws.rows.2.1 _ _ _ _ slot _).1, hR1]
  | busy _ slot => rw [(laws.rows.2.1 _ _ _ _ slot _).1, hR1]
  | gone _ _ _ flush slot _ =>
    rw [congrArg _ (laws.rows.2.2.2 _ _ _ slot), (rowsKept_flush_row_reset laws flush).2.2, hR1]
  | failed _ _ _ flush _ slot _ _ _ =>
    rw [(laws.rows.2.1 _ _ _ _ slot _).1, (rowsKept_flush_row_reset laws flush).2.2, hR1]
  | opened _ _ _ flush _ _ slot _ =>
    rw [(laws.rows.2.1 _ _ _ _ slot _).1, (rowsKept_flush_row_reset laws flush).2.2, hR1]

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
       | (rw [congrArg _ (laws.rows.2.2.2 _ _ _ (by assumption)), hR1])
       | (rw [(laws.rows.2.1 _ _ _ _ (by assumption) _).1, hR1]))
    | (have hb := Library.bind_ok_inv run; obtain ⟨_, _, run⟩ := hb); split_pairs
    | (simp only [Aeneas.Std.uncurry_apply_pair] at run)
    | (split at run))
  all_goals
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    first
    | exact congrArg _ hR1
    | (rw [congrArg _ (laws.rows.2.2.2 _ _ _ (by assumption)), hR1])
    | (rw [(laws.rows.2.1 _ _ _ _ (by assumption) _).1, hR1])
    | (rw [congrArg _ (laws.rows.2.2.2 _ _ _ (by assumption)), (rowsKept_flush_row_reset laws (by assumption)).2.2, hR1])
    | (rw [(laws.rows.2.1 _ _ _ _ (by assumption) _).1, (rowsKept_flush_row_reset laws (by assumption)).2.2, hR1])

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
    rw [congrArg _ (laws.rows.2.2.2 _ _ _ hMut), hR1]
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
    rw [congrArg _ (laws.rows.2.2.2 _ _ _ hMut), hR1]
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

private theorem pull_report_loop_keeps_count (laws : TcpStorageLaws mem) (count : Usize) :
    ∀ (left : Nat) {t t' : Rw} {b b' : Bool} {at_ : Usize}
      {p : fictionet_core.layer.Pulled (fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport
        fictionet_interface_streams.tcp.TcpError)},
      count.val - at_.val ≤ left →
      Tcp.pull_report_loop mem t b count at_ = ok (p, t', b') →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t' =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t := by
  intro left
  induction left with
  | zero =>
    intro t t' b b' at_ p bound run
    rw [TcpEffect.Tcp.pull_report_loop_eq] at run
    have done : ¬ at_ < count := by intro h; change at_.val < count.val at h; omega
    rw [ite_eq_right done] at run
    obtain ⟨_, pair⟩ := Library.ok_pair_inj run
    obtain ⟨rfl, _⟩ := Prod.mk.inj pair
    rfl
  | succ left ih =>
    intro t t' b b' at_ p bound run
    rw [TcpEffect.Tcp.pull_report_loop_eq] at run
    split at run
    next less =>
      obtain ⟨⟨o, back⟩, hMut, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      cases o with
      | none =>
        obtain ⟨at1, hAdd, run⟩ := Library.bind_ok_inv run
        have hAt1 : at1.val = at_.val + 1 := by
          have sum := UScalar.add_equiv at_ 1#usize
          rw [hAdd] at sum; simpa using sum.2.1
        have hBack : back none = t := laws.rows.2.2.2 _ _ _ hMut
        rw [hBack] at run
        exact ih (by change at_.val < count.val at less; omega) run
      | some row =>
        split at run
        · obtain ⟨⟨o1, c⟩, _, run⟩ := Library.bind_ok_inv run
          simp only [Std.uncurry_apply_pair] at run
          cases o1 with
          | none =>
            obtain ⟨at1, hAdd, run⟩ := Library.bind_ok_inv run
            have hAt1 : at1.val = at_.val + 1 := by
              have sum := UScalar.add_equiv at_ 1#usize
              rw [hAdd] at sum; simpa using sum.2.1
            exact (ih (by change at_.val < count.val at less; omega) run).trans (laws.rows.2.1 _ _ _ _ hMut _).1
          | some report =>
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, pair⟩ := Library.ok_pair_inj run
            obtain ⟨rfl, _⟩ := Prod.mk.inj pair
            exact (laws.rows.2.1 _ _ _ _ hMut _).1
        · obtain ⟨at1, hAdd, run⟩ := Library.bind_ok_inv run
          have hAt1 : at1.val = at_.val + 1 := by
            have sum := UScalar.add_equiv at_ 1#usize
            rw [hAdd] at sum; simpa using sum.2.1
          exact (ih (by change at_.val < count.val at less; omega) run).trans (laws.rows.2.1 _ _ _ _ hMut _).1
    next done =>
      obtain ⟨_, pair⟩ := Library.ok_pair_inj run
      obtain ⟨rfl, _⟩ := Prod.mk.inj pair
      rfl

/-- `Tcp.pull_report_at` keeps `Rows.count` and `generation`. -/
theorem pull_report_at_keeps_count (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {p : fictionet_core.layer.Pulled (fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport
      fictionet_interface_streams.tcp.TcpError)}
    (run : Tcp.pull_report_at mem s now = ok (p, s')) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
    s'.generation = s.generation := by
  rw [TcpEffect.Tcp.pull_report_at_eq] at run
  obtain ⟨⟨_, s1⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have hC := step_clock_rows clock
  rw [TcpEffect.Tcp.pull_report_eq] at run
  obtain ⟨count, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, t', b'⟩, loop, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
  exact ⟨(pull_report_loop_keeps_count laws count _ (Nat.le_refl _) loop).trans (congrArg _ hC.1), hC.2⟩

/-- `Tcp.settle` keeps `Rows.count` and `generation`. -/
theorem settle_keeps_count (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize} {did : Bool}
    (run : Tcp.settle mem s at_ = ok (did, s')) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
    s'.generation = s.generation := by
  rw [TcpEffect.Tcp.settle_eq] at run
  obtain ⟨o, -, run⟩ := Library.bind_ok_inv run
  cases o with
  | none => obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact ⟨rfl, rfl⟩
  | some row =>
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact ⟨rfl, rfl⟩
    · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨o1, back⟩, hMut, run⟩ := Library.bind_ok_inv run
        cases o1 with
        | none =>
          obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
          exact ⟨congrArg _ (laws.rows.2.2.2 _ _ _ hMut), rfl⟩
        | some old =>
          obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
          obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
          exact ⟨(laws.rows.2.1 _ _ _ _ hMut _).1, rfl⟩
      · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        dsimp only at run
        split at run
        · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact ⟨rfl, rfl⟩
        · obtain ⟨s1, flush, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨o1, back⟩, hMut, run⟩ := Library.bind_ok_inv run
          have hFl := rowsKept_flush_row_reset laws flush
          cases o1 with
          | none =>
            obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
            exact ⟨(congrArg _ (laws.rows.2.2.2 _ _ _ hMut)).trans hFl.2.2, hFl.2.1⟩
          | some old =>
            obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
            obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
            exact ⟨(laws.rows.2.1 _ _ _ _ hMut _).1.trans hFl.2.2, hFl.2.1⟩

#print axioms host_call_open_passive_answer
#print axioms host_call_open_active_answer
#print axioms host_call_set_answer
#print axioms host_call_abort_answer
#print axioms host_call_release_answer
#print axioms host_call_open_passive_keeps_count
#print axioms host_call_open_active_keeps_count
#print axioms host_call_set_keeps_count
#print axioms host_call_abort_keeps_count
#print axioms host_call_release_keeps_count
#print axioms pull_report_at_keeps_count
#print axioms settle_keeps_count

end TcpTop
