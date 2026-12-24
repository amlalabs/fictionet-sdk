import TcpLayer.Effect.Tcp.HostAbort
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.HostOpenActive
import TcpLayer.Effect.Tcp.HostOpenPassive
import TcpLayer.Effect.Tcp.HostSet
import TcpLayer.Effect.Tcp.PullReport
import TcpLayer.Effect.Tcp.PullReportAt
import TcpLayer.Effect.Tcp.PullReportLoop
import TcpLayer.Lemmas.Walk
import TcpLayer.Top.Join.ResolutionHost

/-! # The calls of the host keep the number of rows

An OPEN, a `Set`, an ABORT, a RELEASE and a pull of a report leave the row table with the count it had. -/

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
  rw [TcpEffect.Tcp.pull_report_eq] at run
  obtain ⟨count, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, t', b'⟩, loop, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
  exact (pull_report_loop_keeps_count laws count _ (Nat.le_refl _) loop).trans (congrArg _ (step_clock_rows clock).1)

#print axioms host_call_open_passive_keeps_count
#print axioms host_call_open_active_keeps_count
#print axioms host_call_set_keeps_count
#print axioms host_call_abort_keeps_count
#print axioms host_call_release_keeps_count
#print axioms pull_report_at_keeps_count

end TcpTop
