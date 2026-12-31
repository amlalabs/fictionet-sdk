import FictionetLayerIp
import IpLayer.Lemmas.DropTo
import IpLayer.Inv.Reports
import IpLayer.Top.Multicast.TableList

/-! # The reports of groups still due (`GroupReports`)

`add` puts one last in place of one about the same group, `drop_first` takes the first away, and `left4` and
`left6` count the groups left whose report is still due. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerTop IpLayerWire FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerMulticast

open IpLayerReports

private theorem next (at_ : Usize) (small : at_.val ≤ 32) : ∃ n, at_ + 1#usize = ok n ∧ n.val = at_.val + 1 :=
  Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))

/-- The report at `at_`, and the reports due from there on. -/
private theorem report_at {r : reports.GroupReports} (fits : r.len.val ≤ 32) {at_ : Usize} (more : at_.val < r.len.val) :
    ∃ report, Array.index_usize r.reports at_ = ok report ∧
      (dueOf r).drop at_.val = callOf report :: (dueOf r).drop (at_.val + 1) := by
  have inside : at_.val < r.reports.val.length := by simp; omega
  obtain ⟨report, read, value⟩ := Library.ok_of_spec (Array.index_usize_spec r.reports at_ inside)
  refine ⟨report, read, ?_⟩
  have place : at_.val < (dueOf r).length := by rw [dueOf_length fits]; exact more
  rw [List.drop_eq_getElem_cons place]
  simp [dueOf, firstCalls, value]

/-- A loop that counts the reports of which `beside` says so. -/
private theorem count_loop {r : reports.GroupReports} (fits : r.len.val ≤ 32) {loop : Usize → Usize → Result Usize}
    {beside : reports.GroupReport → Result Bool} {counts : MulticastCall → Bool}
    (body : ∀ count at_, loop count at_ = if at_ < r.len then (do
        let report ← Array.index_usize r.reports at_
        let one ← beside report
        let count' ← if one then count + 1#usize else ok count
        let at' ← at_ + 1#usize
        loop count' at') else ok count)
    (agrees : ∀ report, beside report = ok (counts (callOf report))) : ∀ (n : Nat) (count at_ : Usize),
    r.len.val - at_.val ≤ n → count.val ≤ at_.val → at_.val ≤ r.len.val →
    ∃ left, loop count at_ = ok left ∧ left.val = count.val + (((dueOf r).drop at_.val).filter counts).length := by
  have done (count at_ : Usize) (past : ¬ at_ < r.len) :
      ∃ left, loop count at_ = ok left ∧ left.val = count.val + (((dueOf r).drop at_.val).filter counts).length :=
    ⟨count, by rw [body, ite_eq_right past],
      by rw [List.drop_eq_nil_of_le (by rw [dueOf_length fits]; scalar_tac)]; rfl⟩
  intro n
  induction n with
  | zero => exact fun count at_ gap _ _ => done count at_ (by scalar_tac)
  | succ n ih =>
    intro count at_ gap few inside
    by_cases more : at_ < r.len
    · obtain ⟨report, read, rest⟩ := report_at fits (at_ := at_) more
      obtain ⟨at', step, value⟩ := next at_ (by omega)
      obtain ⟨count', step', value'⟩ := next count (by omega)
      rw [body, ite_eq_left more, read, bind_ok, agrees, bind_ok, rest]
      cases one : counts (callOf report) with
      | true =>
        obtain ⟨left, ran, sum⟩ := ih count' at' (by omega) (by omega) (by scalar_tac)
        refine ⟨left, by simp [step, step', ran], ?_⟩
        rw [sum, value, value', List.filter_cons_of_pos one, List.length_cons]; omega
      | false =>
        obtain ⟨left, ran, sum⟩ := ih count at' (by omega) (by omega) (by scalar_tac)
        exact ⟨left, by simp [step, ran], by rw [sum, value, List.filter_cons_of_neg (by simp [one])]⟩
    · exact done count at_ more

private theorem bne_not {ty : UScalarTy} (a b : UScalar ty) : (a != b) = decide (a ≠ b) := by
  by_cases same : a = b <;> simp [same]

/-- `left4` counts the IPv4 groups other than `group` that were left and whose report is still due. -/
theorem left4_spec {r : reports.GroupReports} (fits : r.len.val ≤ 32) (group : U32) :
    ∃ left, reports.GroupReports.left4 r group = ok left ∧
      left.val = ((leaving4 (dueOf r)).filter (· ≠ group)).length := by
  obtain ⟨left, run, value⟩ := count_loop fits (counts := fun | .leave4 left => decide (left ≠ group) | _ => false)
    (loop := reports.GroupReports.left4_loop r group) (fun _ _ => by rw [reports.GroupReports.left4_loop])
    (beside := fun report => reports.GroupReport.leaves4_beside report group) (fun report => by cases report <;> first | rfl | exact congrArg ok (bne_not _ _))
    _ 0#usize 0#usize (Nat.le_refl _) (Nat.le_refl _) (Nat.zero_le _)
  refine ⟨left, run, value.trans ?_⟩
  simp only [UScalar.ofNatCore_val_eq, Nat.zero_add, List.drop_zero]
  induction dueOf r with
  | nil => rfl
  | cons call due ih => cases call <;> simp [leaving4, List.filter_cons] at ih ⊢ <;> grind

/-- `left6` counts the IPv6 groups other than `group` that were left and whose report is still due. -/
theorem left6_spec {r : reports.GroupReports} (fits : r.len.val ≤ 32) (group : U128) :
    ∃ left, reports.GroupReports.left6 r group = ok left ∧
      left.val = ((leaving6 (dueOf r)).filter (· ≠ group)).length := by
  obtain ⟨left, run, value⟩ := count_loop fits (counts := fun | .leave6 left => decide (left ≠ group) | _ => false)
    (loop := reports.GroupReports.left6_loop r group) (fun _ _ => by rw [reports.GroupReports.left6_loop])
    (beside := fun report => reports.GroupReport.leaves6_beside report group) (fun report => by cases report <;> first | rfl | exact congrArg ok (bne_not _ _))
    _ 0#usize 0#usize (Nat.le_refl _) (Nat.le_refl _) (Nat.zero_le _)
  refine ⟨left, run, value.trans ?_⟩
  simp only [UScalar.ofNatCore_val_eq, Nat.zero_add, List.drop_zero]
  induction dueOf r with
  | nil => rfl
  | cons call due ih => cases call <;> simp [leaving6, List.filter_cons] at ih ⊢ <;> grind

/-- Two reports are about one group when their calls name the same. -/
private theorem same_group (a b : reports.GroupReport) : (do
      let x ← reports.GroupReport.group a
      let y ← reports.GroupReport.group b
      icmp.same_hop x y) = ok (decide ((callOf a).names = (callOf b).names)) := by
  have four (x y : U32) : natBytes 4 x.val = natBytes 4 y.val ↔ x.val = y.val :=
    ⟨natBytes4_inj _ _ (by scalar_tac) (by scalar_tac), fun e => by rw [e]⟩
  have six (x y : U128) : natBytes 16 x.val = natBytes 16 y.val ↔ x.val = y.val :=
    ⟨natBytes16_inj _ _ (by scalar_tac) (by scalar_tac), fun e => by rw [e]⟩
  have apart (x : U32) (y : U128) : natBytes 4 x.val ≠ natBytes 16 y.val := fun e => by
    simpa [natBytes] using congrArg List.length e
  cases a <;> cases b <;>
    simp only [reports.GroupReport.group, (addrOf_v4 _).1, (addrOf_v6 _).1, bind_ok, IpLayerDropTo.same_hop_spec,
      (addrOf_v4 _).2, (addrOf_v6 _).2, callOf, MulticastCall.names, four, six, apart, (apart _ _).symm, Prod.mk.injEq,
      Bool.false_eq_true, Bool.true_eq_false, true_and, false_and]

/-- Writing a report past the first `n`, at place `n`, puts it after them. -/
private theorem firstCalls_put {reports_ after : Std.Array reports.GroupReport 32#usize} {at_ : Usize} {report : reports.GroupReport}
    (inside : at_.val < 32) (wrote : after = reports_.set at_ report) :
    firstCalls after (at_.val + 1) = firstCalls reports_ at_.val ++ [callOf report] := by
  subst wrote
  simp [firstCalls, take_set_next _ _ _ (show at_.val < reports_.val.length by simpa using inside)]

private theorem firstCalls_put_drop {reports_ after : Std.Array reports.GroupReport 32#usize} {at_ : Usize}
    {report : reports.GroupReport} (wrote : after = reports_.set at_ report) {past : Nat} (before : at_.val < past) (n : Nat) :
    (firstCalls after n).drop past = (firstCalls reports_ n).drop past := by
  subst wrote
  simp [firstCalls, ← List.map_drop, List.drop_take, List.drop_set_of_lt before]

private theorem write (reports_ : Std.Array reports.GroupReport 32#usize) (at_ : Usize) (report : reports.GroupReport)
    (inside : at_.val < 32) : ∃ after, Array.update reports_ at_ report = ok after ∧ after = reports_.set at_ report :=
  Library.ok_of_spec (Array.update_spec reports_ at_ report (by simpa using inside))

private theorem add_loop (report : reports.GroupReport) : ∀ (n : Nat) (r : reports.GroupReports) (kept at_ : Usize),
    r.len.val ≤ 32 → r.len.val - at_.val ≤ n → kept.val ≤ at_.val → at_.val ≤ r.len.val →
    ∃ after len, reports.GroupReports.add_loop r report kept at_ = ok (after, len) ∧ len.val ≤ 32 ∧
      firstCalls after len.val = firstCalls r.reports kept.val ++
        ((dueOf r).drop at_.val).filter fun old => decide (old.names ≠ (callOf report).names) := by
  intro n
  induction n with
  | zero =>
    intro r kept at_ fits gap few inside
    refine ⟨r.reports, kept, by rw [reports.GroupReports.add_loop, ite_eq_right (by scalar_tac)], by omega, ?_⟩
    rw [List.drop_eq_nil_of_le (by rw [dueOf_length fits]; omega)]; simp
  | succ n ih =>
    intro r kept at_ fits gap few inside
    by_cases more : at_ < r.len
    · obtain ⟨earlier, read, rest⟩ := report_at fits (at_ := at_) more
      obtain ⟨at', step, value⟩ := next at_ (by omega)
      have same := same_group earlier report
      obtain ⟨x, group, same⟩ := Library.bind_ok_inv same
      obtain ⟨y, group', same⟩ := Library.bind_ok_inv same
      rw [reports.GroupReports.add_loop, ite_eq_left more, read, bind_ok, group, bind_ok, group', bind_ok, same, bind_ok, rest]
      by_cases about : (callOf earlier).names = (callOf report).names
      · obtain ⟨after, len, ran, small, calls⟩ := ih r kept at' fits (by omega) (by omega) (by scalar_tac)
        refine ⟨after, len, by simp [about, step, ran], small, ?_⟩
        rw [calls, value, List.filter_cons_of_neg (by simp [about])]
      · obtain ⟨kept', step', value'⟩ := next kept (by omega)
        obtain ⟨moved, update, wrote⟩ := write r.reports kept earlier (by scalar_tac)
        obtain ⟨after, len, ran, small, calls⟩ :=
          ih { r with reports := moved } kept' at' fits (by dsimp only; omega) (by omega) (by scalar_tac)
        refine ⟨after, len, by simp [about, update, step, step', ran], small, ?_⟩
        rw [calls, value, value', List.filter_cons_of_pos (by simp [about])]
        dsimp only [dueOf]
        rw [firstCalls_put (by scalar_tac) wrote, firstCalls_put_drop wrote (by omega), List.append_assoc]; rfl
    · refine ⟨r.reports, kept, by rw [reports.GroupReports.add_loop, ite_eq_right more], by omega, ?_⟩
      rw [List.drop_eq_nil_of_le (by rw [dueOf_length fits]; scalar_tac)]; simp

/-- `add` puts a report last, and takes out an earlier one about the same group. -/
theorem add_spec {r : reports.GroupReports} (fits : r.len.val ≤ 32) (report : reports.GroupReport)
    (room : ((callOf report).reportedLast (dueOf r)).length ≤ 32) :
    ∃ after, reports.GroupReports.add r report = ok after ∧ after.len.val ≤ 32 ∧
      dueOf after = (callOf report).reportedLast (dueOf r) := by
  obtain ⟨reports_, len, run, small, calls⟩ := add_loop report _ r 0#usize 0#usize fits (Nat.le_refl _) (Nat.le_refl _) (Nat.zero_le _)
  simp only [firstCalls, UScalar.ofNatCore_val_eq, List.take_zero, List.map_nil, List.nil_append, List.drop_zero] at calls
  have length := congrArg List.length calls
  simp only [List.length_map, List.length_take, Array.length_eq, MulticastCall.reportedLast, List.length_append, List.length_cons,
    List.length_nil] at length room
  have inside : len.val < 32 := by scalar_tac
  obtain ⟨len', step, value⟩ := next len small
  obtain ⟨after, update, wrote⟩ := write reports_ len report inside
  refine ⟨{ reports := after, len := len' }, ?_, by dsimp only; omega, ?_⟩
  · unfold reports.GroupReports.add
    rw [run]
    simp only [bind_ok, uncurry_apply_pair, lift]
    rw [ite_eq_left (by simp [Slice.len]; scalar_tac), update, bind_ok, step, bind_ok]
  · dsimp only [dueOf]
    rw [value, firstCalls_put inside wrote, MulticastCall.reportedLast, firstCalls, calls]; rfl

private theorem drop_first_loop : ∀ (n : Nat) (r : reports.GroupReports) (at_ : Usize),
    r.len.val ≤ 32 → r.len.val - at_.val ≤ n → 1 ≤ at_.val → at_.val ≤ r.len.val →
    ∃ after, reports.GroupReports.drop_first_loop r at_ = ok (after, r.len) ∧
      firstCalls after (r.len.val - 1) = firstCalls r.reports (at_.val - 1) ++ (dueOf r).drop at_.val := by
  have done (r : reports.GroupReports) (at_ : Usize) (fits : r.len.val ≤ 32) (inside : at_.val ≤ r.len.val) (past : ¬ at_ < r.len) :
      ∃ after, reports.GroupReports.drop_first_loop r at_ = ok (after, r.len) ∧
        firstCalls after (r.len.val - 1) = firstCalls r.reports (at_.val - 1) ++ (dueOf r).drop at_.val := by
    have last : at_.val = r.len.val := by scalar_tac
    refine ⟨r.reports, by rw [reports.GroupReports.drop_first_loop, ite_eq_right past], ?_⟩
    rw [List.drop_eq_nil_of_le (by rw [dueOf_length fits]; omega), last, List.append_nil]
  intro n
  induction n with
  | zero => exact fun r at_ fits gap _ inside => done r at_ fits inside (by scalar_tac)
  | succ n ih =>
    intro r at_ fits gap least inside
    by_cases more : at_ < r.len
    · obtain ⟨report, read, rest⟩ := report_at fits (at_ := at_) more
      obtain ⟨at', step, value⟩ := next at_ (by omega)
      obtain ⟨before, sub, value'⟩ := Library.ok_of_spec (Usize.sub_spec (x := at_) (y := 1#usize) (by scalar_tac))
      obtain ⟨moved, update, wrote⟩ := write r.reports before report (by scalar_tac)
      obtain ⟨after, ran, calls⟩ := ih { r with reports := moved } at' fits (by dsimp only; omega) (by omega) (by scalar_tac)
      refine ⟨after, by rw [reports.GroupReports.drop_first_loop, ite_eq_left more, read, bind_ok, sub, bind_ok, update, bind_ok,
        step, bind_ok, ran], ?_⟩
      rw [calls, rest, value, Nat.add_sub_cancel]
      dsimp only [dueOf]
      rw [show at_.val = before.val + 1 by scalar_tac, firstCalls_put (by scalar_tac) wrote, firstCalls_put_drop wrote (by omega),
        List.append_assoc]; rfl
    · exact done r at_ fits inside more

/-- `drop_first` takes the first report away. -/
theorem drop_first_spec {r : reports.GroupReports} (fits : r.len.val ≤ 32) :
    ∃ after, reports.GroupReports.drop_first r = ok after ∧ after.len.val ≤ 32 ∧ dueOf after = (dueOf r).tail := by
  have less := Library.usize_saturating_sub_val r.len 1#usize
  by_cases none_ : r.len.val = 0
  · refine ⟨{ r with len := core.num.Usize.saturating_sub r.len 1#usize }, ?_, by dsimp only; omega, ?_⟩
    · unfold reports.GroupReports.drop_first
      rw [reports.GroupReports.drop_first_loop, ite_eq_right (by scalar_tac)]; simp [lift]
    · simp [dueOf, firstCalls, less, none_]
  · obtain ⟨reports_, run, calls⟩ := drop_first_loop _ r 1#usize fits (Nat.le_refl _) (Nat.le_refl _) (by scalar_tac)
    refine ⟨{ reports := reports_, len := core.num.Usize.saturating_sub r.len 1#usize }, ?_, by dsimp only; omega, ?_⟩
    · unfold reports.GroupReports.drop_first
      rw [run]; simp [lift]
    · dsimp only [dueOf]
      rw [less]
      exact calls.trans (by simp [firstCalls, dueOf])

/-- `drop_first` leaves one report less. -/
theorem drop_first_len {r after : reports.GroupReports} (run : reports.GroupReports.drop_first r = ok after) :
    after.len = core.num.Usize.saturating_sub r.len 1#usize := by
  have loop : ∀ (n : Nat) (r : reports.GroupReports) (at_ : Usize) {reports_ len}, r.len.val - at_.val ≤ n →
      reports.GroupReports.drop_first_loop r at_ = ok (reports_, len) → len = r.len := by
    intro n
    induction n with
    | zero =>
      intro r at_ _ _ gap run
      rw [reports.GroupReports.drop_first_loop, ite_eq_right (by scalar_tac)] at run
      cases Library.ok_inj run; rfl
    | succ n ih =>
      intro r at_ _ _ gap run
      rw [reports.GroupReports.drop_first_loop] at run
      split at run
      · iterate 3 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨at', step, value⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        rw [step, bind_ok] at run
        have same := ih _ at' (by dsimp only; scalar_tac) run
        exact same
      · cases Library.ok_inj run; rfl
  obtain ⟨⟨_, _⟩, dropped, run⟩ := Library.bind_ok_inv run
  cases loop _ _ _ (Nat.le_refl _) dropped
  simp only [Std.uncurry_apply_pair, lift, bind_ok, ok.injEq] at run
  cases run; rfl

end IpLayerMulticast
